import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s23710 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 112155286732824) (lf 57349) (lf 57349)) (node (lf 1466419) (lf 8456421428) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 1130531059751780372) (lf 14832853149) (lf 14832853149)) (node (lf 3211535) (lf 8560145025396877279270) (lf 3211535) (lf 3211535))) (node (node (lf 112711552835717) (lf 1026943867054456856) (lf 112711552835717) (lf 112711552835717)) (node (lf 106115691421857) (lf 112163071639628) (lf 106115691421857) (lf 106115691421857)) (node (lf 9003074085041039229092) (lf 16443441336) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3391821)) (node (node (lf 120407060603027) (lf 85770363371548) (lf 120407060603027) (lf 120407060603027)) (node (lf 119311039013063) (lf 9150611991234194735176) (lf 119311039013063) (lf 119311039013063)) (node (lf 130307430383788) (lf 8559955859918876213260) (lf 130307430383788) (lf 130307430383788)) (lf 3506553)) (node (node (lf 1008911880453079196) (lf 11543593046) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 16040845519) (lf 125351439925334) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583272) (lf 7010510428015306260502) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1008908577555300359))) (node (node (node (lf 1335443) (lf 1008908577555300376) (lf 1335443) (lf 1335443)) (node (lf 16577454265) (lf 126450951569460) (lf 16577454265) (lf 16577454265)) (node (lf 123160269373598) (lf 1130514567479771162) (lf 123160269373598) (lf 123160269373598)) (node (lf 3375389) (lf 1044943977549987910) (lf 3375389) (lf 3375389))) (node (node (lf 1187981) (lf 94568469659676) (lf 1187981) (lf 1187981)) (node (lf 15235342531) (lf 123158187999318) (lf 15235342531) (lf 15235342531)) (node (lf 135805324288199) (lf 1130514570298343492) (lf 135805324288199) (lf 135805324288199)) (lf 3359067)) (node (node (lf 1279038238836817932) (lf 1116978477951549468) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1663051) (lf 112158642454604) (lf 1663051) (lf 1663051)) (node (lf 860241) (lf 7010456383720266088468) (lf 860241) (lf 860241)) (lf 3506559)) (node (node (lf 1351717) (lf 102260219002932) (lf 1351717) (lf 1351717)) (node (lf 123709085524113) (lf 9150621008329054142554) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056315) (lf 8560289131788860375062) (lf 2056315) (lf 2056315)) (lf 5772050443))) (node (node (node (lf 13221601413) (lf 12885934104) (lf 13221601413) (lf 13221601413)) (node (lf 34638576115755) (lf 900822185827434554) (lf 34638576115755) (lf 34638576115755)) (node (lf 123709622460577) (lf 1130534359092019232) (lf 123709622460577) (lf 123709622460577)) (node (lf 3391797) (lf 8560172060188781084734) (lf 3391797) (lf 3391797))) (node (node (lf 12013756563) (lf 85770363109404) (lf 12013756563) (lf 12013756563)) (node (lf 125907571875973) (lf 125357211500644) (lf 125907571875973) (lf 125907571875973)) (node (lf 7047274597) (lf 1130534361910591562) (lf 7047274597) (lf 7047274597)) (lf 3375461)) (node (node (lf 2080595991) (lf 918836590108311610) (lf 2080595991) (lf 2080595991)) (node (lf 44535388921869) (lf 136347495612500) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023669) (lf 936849887495585812) (lf 2023669) (lf 2023669)) (lf 837755296490422283)) (node (node (lf 7046750245) (lf 918844280247222324) (lf 7046750245) (lf 7046750245)) (node (lf 1531287650685304900) (lf 1117018059967381604) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2007277) (lf 8560145022098342395936) (lf 2007277) (lf 2007277)) (lf 1117015860944044043))) (node (node (node (lf 352267) (lf 112158642372632) (lf 352267) (lf 352267)) (node (lf 12685107373) (lf 981886980462428218) (lf 12685107373) (lf 12685107373)) (node (lf 15369789635) (lf 1130525563401519142) (lf 15369789635) (lf 15369789635)) (node (lf 3178821) (lf 8560289160376162697290) (lf 3178821) (lf 3178821))) (node (node (lf 47830836387863) (lf 1116998271174115356) (lf 47830836387863) (lf 47830836387863)) (node (lf 1035941177416278210) (lf 1117002666804412488) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 136904835899593) (lf 1103512766159634536) (lf 136904835899593) (lf 136904835899593)) (lf 3285391)) (node (node (lf 1318945) (lf 109962706206792) (lf 1318945) (lf 1318945)) (node (lf 7449747535) (lf 126450951569492) (lf 7449747535) (lf 7449747535)) (node (lf 958565) (lf 8781559987581718446100) (lf 958565) (lf 958565)) (lf 11543756811)) (node (node (lf 837765199679471754) (lf 1117004865827602484) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 52232909840411) (lf 1130514566540247052) (lf 52232909840411) (lf 52232909840411)) (node (lf 141303889002688) (lf 7674728330355460833316) (lf 141303889002688) (lf 141303889002688)) (lf 1026906483658555416)))) (node (node (node (node (lf 548875) (lf 123151745187864) (lf 548875) (lf 548875)) (node (lf 1466515) (lf 119853881704500) (lf 1466515) (lf 1466515)) (node (lf 1826911) (lf 1130512368188047382) (lf 1826911) (lf 1826911)) (node (lf 3326223) (lf 8781587019075087368230) (lf 3326223) (lf 3326223))) (node (node (lf 1216014782356865030) (lf 1117018059967332376) (lf 1216014782356865030) (lf 1216014782356865030)) (node (lf 9445602264933595545760) (lf 112163071803468) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 134705745166440) (lf 1892455) (lf 1892455)) (lf 3211601)) (node (node (lf 6862900449933387776138) (lf 1035913683047989276) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15638012103) (lf 109959619362888) (lf 15638012103) (lf 15638012103)) (node (lf 8523735143) (lf 7674539165976971395084) (lf 8523735143) (lf 8523735143)) (lf 3375485)) (node (node (lf 2886000675) (lf 119858311184474) (lf 2886000675) (lf 2886000675)) (node (lf 6510223439) (lf 1117019159478976598) (lf 6510223439) (lf 6510223439)) (node (lf 141303956300009) (lf 999900282413105174) (lf 141303956300009) (lf 141303956300009)) (lf 12885590023))) (node (node (node (lf 1089541) (lf 1116994970222805016) (lf 1089541) (lf 1089541)) (node (lf 12819259543) (lf 8456585268) (lf 12819259543) (lf 12819259543)) (node (lf 1843297) (lf 1130525562596212762) (lf 1843297) (lf 1843297)) (node (lf 3522845) (lf 118761215950928) (lf 3522845) (lf 3522845))) (node (node (lf 14027071633) (lf 837755296490618908) (lf 14027071633) (lf 14027071633)) (node (lf 55531042021443) (lf 136352327729238) (lf 55531042021443) (lf 55531042021443)) (node (lf 131407143526567) (lf 1130517868967493702) (lf 131407143526567) (lf 131407143526567)) (lf 3490139)) (node (node (lf 121506572230797) (lf 112161729380404) (lf 121506572230797) (lf 121506572230797)) (node (lf 58829979607107) (lf 1008918475173527628) (lf 58829979607107) (lf 58829979607107)) (node (lf 958547) (lf 972865490374623252) (lf 958547) (lf 958547)) (lf 102258473893895)) (node (node (lf 125905692565637) (lf 102263037575220) (lf 125905692565637) (lf 125905692565637)) (node (lf 1008921229187940496) (lf 1117012562812010586) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 1007675) (lf 828753601236353050) (lf 1007675) (lf 1007675)) (lf 136347495596043))) (node (node (node (lf 188423) (lf 1026930672914726936) (lf 188423) (lf 188423)) (node (lf 11585104751532957909018) (lf 8412634134196832010298) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 8302034753247350751392) (lf 1103496268921569316) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3522869) (lf 972891881472655422) (lf 3522869) (lf 3522869))) (node (node (lf 46730922074131) (lf 837755298235498524) (lf 46730922074131) (lf 46730922074131)) (node (lf 1026930679425286276) (lf 136352327729258) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 8121032807) (lf 1103509466014089296) (lf 8121032807) (lf 8121032807)) (lf 3506533)) (node (node (lf 6375596055) (lf 1116994973712973882) (lf 6375596055) (lf 6375596055)) (node (lf 1495239061920104460) (lf 1035947767908483156) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2056439) (lf 7231979442191768993812) (lf 2056439) (lf 2056439)) (lf 1008892084880637959)) (node (node (lf 1400875) (lf 1026930672914726964) (lf 1400875) (lf 1400875)) (node (lf 52232641470535) (lf 1117019159881777254) (lf 52232641470535) (lf 52232641470535)) (node (lf 1941693) (lf 828753601907441700) (lf 1941693) (lf 1941693)) (lf 126450951569419))) (node (node (node (lf 1400971) (lf 126450682986520) (lf 1400971) (lf 1400971)) (node (lf 12684992669) (lf 1035930175990972474) (lf 12684992669) (lf 12684992669)) (node (lf 1876069) (lf 1130511270018580522) (lf 1876069) (lf 1876069)) (node (lf 3162439) (lf 8781695128555888640080) (lf 3162439) (lf 3162439))) (node (node (lf 10604437650) (lf 900805693153017884) (lf 10604437650) (lf 10604437650)) (node (lf 1646665) (lf 1026930672914841672) (lf 1646665) (lf 1646665)) (node (lf 136355080077512) (lf 5903624713299868942348) (lf 136355080077512) (lf 136355080077512)) (lf 3457393)) (node (node (lf 1297054836638056472) (lf 109962706534472) (lf 1297054836638056472) (lf 1297054836638056472)) (node (lf 6375989319) (lf 8456585300) (lf 6375989319) (lf 6375989319)) (node (lf 2007269) (lf 1044953870738718740) (lf 2007269) (lf 2007269)) (lf 112155286732811)) (node (node (lf 1062952877763674276) (lf 123151745450036) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 12765696389844702937114) (lf 720657312494387220) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3252619) (lf 8560226089090658467876) (lf 3252619) (lf 3252619)) (lf 85770362912792)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136347495333912) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1387172460461703188) (lf 1035951066443415604) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825364451415) (lf 1130531059885998102) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277079) (lf 118760007991358) (lf 3277079) (lf 3277079))) (node (node (lf 1695889) (lf 126452293746712) (lf 1695889) (lf 1695889)) (node (lf 5033730115) (lf 119859653066836) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 138004682702958) (lf 61029808136231) (lf 61029808136231)) (lf 3391829)) (node (node (lf 8043618172539877081226) (lf 981870489130188828) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 128107668906181) (lf 1035940071327039564) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040902862) (lf 7010501415318493364236) (lf 16040902862) (lf 16040902862)) (lf 3473789)) (node (node (lf 12013838499) (lf 123156846067808) (lf 12013838499) (lf 12013838499)) (node (lf 6510223433) (lf 136347898544214) (lf 6510223433) (lf 6510223433)) (node (lf 141303956185273) (lf 7305766419586253045782) (lf 141303956185273) (lf 141303956185273)) (lf 12885934091))) (node (node (node (lf 4630683653) (lf 12885590040) (lf 4630683653) (lf 4630683653)) (node (lf 1107989974287270054) (lf 105565599219770) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1585320401457250336) (lf 138001058627616) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3277089) (lf 127557845844072) (lf 3277089) (lf 3277089))) (node (node (lf 1812127763) (lf 85767544537116) (lf 1812127763) (lf 1812127763)) (node (lf 55531042086981) (lf 1035947773948379226) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407143297191) (lf 1103509465343000646) (lf 131407143297191) (lf 131407143297191)) (lf 3277151)) (node (node (lf 8117414157133615939724) (lf 123156845822004) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 120410282221763) (lf 9150621000632472748108) (lf 120410282221763) (lf 120410282221763)) (node (lf 974899) (lf 972867689397911572) (lf 974899) (lf 974899)) (lf 119852807421963)) (node (node (lf 125355399856260) (lf 12885606452) (lf 125355399856260) (lf 125355399856260)) (node (lf 6107619411) (lf 1035951066711900256) (lf 6107619411) (lf 6107619411)) (node (lf 2105595) (lf 972867690203217952) (lf 2105595) (lf 2105595)) (lf 7114244107))) (node (node (node (lf 1179780) (lf 109959619084312) (lf 1179780) (lf 1179780)) (node (lf 105015911211163) (lf 102261695610938) (lf 105015911211163) (lf 105015911211163)) (node (lf 9445746396616225063072) (lf 1130534359360454692) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3473723) (lf 8560289153779092930622) (lf 3473723) (lf 3473723))) (node (node (lf 46732801187861) (lf 9150422815860589019164) (lf 46732801187861) (lf 46732801187861)) (node (lf 56630687899719) (lf 918844280918343752) (lf 56630687899719) (lf 56630687899719)) (node (lf 860261) (lf 138003609223262) (lf 860261) (lf 860261)) (lf 3424615)) (node (node (lf 12819112095) (lf 12886310998) (lf 12819112095) (lf 12819112095)) (node (lf 8117504253868195217548) (lf 1026943867054456916) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056419) (lf 8560145015501272629268) (lf 2056419) (lf 2056419)) (lf 11543150603)) (node (node (lf 1342130966965346314) (lf 109959619084340) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 12618104422856248672278) (lf 138003608412254) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 69826438225983) (lf 936849888569327652) (lf 69826438225983) (lf 69826438225983)) (lf 8456585227))) (node (node (node (lf 1206980094170578948) (lf 119852807929880) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 12953575611) (lf 1116994970625966138) (lf 12953575611) (lf 12953575611)) (node (lf 13134604253569890156580) (lf 138003206193194) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3342663)) (node (node (lf 153933775577108) (lf 8486421093999130017820) (lf 153933775577108) (lf 153933775577108)) (node (lf 57729796874309) (lf 109959619199048) (lf 57729796874309) (lf 57729796874309)) (node (lf 13355992209000575549514) (lf 828743704692031500) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 3424627)) (node (node (lf 123705863954589) (lf 11543429204) (lf 123705863954589) (lf 123705863954589)) (node (lf 14027448519) (lf 1035947767908483158) (lf 14027448519) (lf 14027448519)) (node (lf 8121147479) (lf 6125012669280108625942) (lf 8121147479) (lf 8121147479)) (lf 123154631229492)) (node (node (lf 1062952877763625100) (lf 136347495596084) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 122610245066907) (lf 101165002874900) (lf 122610245066907) (lf 122610245066907)) (node (lf 3514795) (lf 909828290939273254) (lf 3514795) (lf 3514795)) (lf 109962706092056)))) (node (node (node (node (lf 1597573) (lf 918836583665713176) (lf 1597573) (lf 1597573)) (node (lf 12416606375) (lf 1035953265466703924) (lf 12416606375) (lf 12416606375)) (node (lf 123710025195727) (lf 1130496975293464602) (lf 123710025195727) (lf 123710025195727)) (node (lf 3522841) (lf 999906881764573252) (lf 3522841) (lf 3522841))) (node (node (lf 1433759) (lf 94568469397532) (lf 1433759) (lf 1433759)) (node (lf 14161584323) (lf 12885770324) (lf 14161584323) (lf 14161584323)) (node (lf 128108608643239) (lf 1130517868430622782) (lf 128108608643239) (lf 128108608643239)) (lf 3539285)) (node (node (lf 15944730714125) (lf 1026906485403975708) (lf 15944730714125) (lf 15944730714125)) (node (lf 14564335817) (lf 1008918473160179788) (lf 14564335817) (lf 14564335817)) (node (lf 131407076245678) (lf 936849886958714892) (lf 131407076245678) (lf 131407076245678)) (lf 3383707)) (node (node (lf 15235080355) (lf 11543756906) (lf 15235080355) (lf 15235080355)) (node (lf 123709085573321) (lf 1026940568922259546) (lf 123709085573321) (lf 123709085573321)) (node (lf 9445854497302812360888) (lf 8560181045397803286550) (lf 9445854497302812360888) (lf 9445854497302812360888)) (lf 112155958018059))) (node (node (node (lf 1351813) (lf 125357211287576) (lf 1351813) (lf 1351813)) (node (lf 1107989973884518550) (lf 1116998273187381306) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 123710025113761) (lf 936836691275677728) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195179) (lf 1071984267011932264) (lf 3195179) (lf 3195179))) (node (node (lf 14161191059) (lf 1026906483658752028) (lf 14161191059) (lf 14161191059)) (node (lf 125907571876035) (lf 1026943873228505184) (lf 125907571876035) (lf 125907571876035)) (node (lf 9076870068535266164902) (lf 1130517869235929162) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993)) (node (node (lf 2214846491) (lf 136350985551924) (lf 2214846491) (lf 2214846491)) (node (lf 981896882577490058) (lf 123151745466452) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 811091) (lf 972868788909555732) (lf 811091) (lf 811091)) (lf 136347495104519)) (node (node (lf 15503515811) (lf 126456722931764) (lf 15503515811) (lf 15503515811)) (node (lf 14698569923) (lf 123153758896224) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 936849888300892192) (lf 2105589) (lf 2105589)) (lf 1117012562409111563))) (node (node (node (lf 1638544) (lf 1008918473160097816) (lf 1638544) (lf 1638544)) (node (lf 9224227824150619963546) (lf 1035930175722405946) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7181492323) (lf 1130507971215212582) (lf 7181492323) (lf 7181492323)) (node (lf 3277119) (lf 1044953874094161990) (lf 3277119) (lf 3277119))) (node (node (lf 10000416900) (lf 981890282352754716) (lf 10000416900) (lf 10000416900)) (node (lf 98531217821735768226848774) (lf 1008916274136907848) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 860233) (lf 134706148081774) (lf 860233) (lf 860233)) (lf 3441003)) (node (node (lf 14966579355) (lf 126456723505254) (lf 14966579355) (lf 14966579355)) (node (lf 1695823) (lf 123153758814292) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 8560172037099036901396) (lf 1859763) (lf 1859763)) (lf 11543863402)) (node (node (lf 102816082649251) (lf 1008918473160097844) (lf 102816082649251) (lf 102816082649251)) (node (lf 16644833497) (lf 1130491476795719692) (lf 16644833497) (lf 16644833497)) (node (lf 14093884496544365527102) (lf 7305766427282834440228) (lf 14093884496544365527102) (lf 14093884496544365527102)) (lf 105563585478680))) (node (node (node (lf 112710479126669) (lf 1008926169741606936) (lf 112710479126669) (lf 112710479126669)) (node (lf 12953575583) (lf 1035937878343729224) (lf 12953575583) (lf 12953575583)) (node (lf 130307766132901) (lf 134703329247300) (lf 130307766132901) (lf 130307766132901)) (lf 3490121)) (node (node (lf 85232590831888008332066826) (lf 1026906483659014172) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 114912455614661) (lf 981894678385999944) (lf 114912455614661) (lf 114912455614661)) (node (lf 109412288176132714901618730) (lf 7453151215494289850380) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3408249)) (node (node (lf 123708011454621) (lf 136350985551956) (lf 123708011454621) (lf 123708011454621)) (node (lf 14966972619) (lf 1035951066443415638) (lf 14966972619) (lf 14966972619)) (node (lf 16712130791) (lf 7010483406417541988374) (lf 16712130791) (lf 16712130791)) (lf 136348770959412)) (node (node (lf 12819226791) (lf 125351037157428) (lf 12819226791) (lf 12819226791)) (node (lf 9224371956933029609626) (lf 1103496267847827476) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244301) (lf 1044936279760633894) (lf 3244301) (lf 3244301)) (lf 136350985551896))))) (node (node (node (node (node (lf 155653) (lf 5637570584) (lf 155653) (lf 155653)) (node (lf 3959857203) (lf 1008926169741606964) (lf 3959857203) (lf 3959857203)) (node (lf 15101305037) (lf 1130488178931875862) (lf 15101305037) (lf 15101305037)) (node (lf 3244303) (lf 7674737338654227218470) (lf 3244303) (lf 3244303))) (node (node (lf 112711552966797) (lf 1117015860944044056) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115691389089) (lf 1008918479602712652) (lf 106115691389089) (lf 106115691389089)) (node (lf 9003056068993060733092) (lf 134705074077790) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3440973)) (node (node (lf 120409073885339) (lf 981870486714236956) (lf 120409073885339) (lf 120409073885339)) (node (lf 14027399367) (lf 1035937872572366920) (lf 14027399367) (lf 14027399367)) (node (lf 1957999) (lf 8781316788803793485836) (lf 1957999) (lf 1957999)) (lf 3539321)) (node (node (lf 1008911880453079184) (lf 136350985551958) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 8781650092566125297862) (lf 1117018059967332438) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1693419988264583272) (lf 855785094336987158) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 102261695397899))) (node (node (node (lf 1597587) (lf 1026922976333217816) (lf 1597587) (lf 1597587)) (node (lf 12416508055) (lf 1117019159478976564) (lf 12416508055) (lf 12416508055)) (node (lf 1008928926708908190) (lf 936833392740794394) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391773) (lf 1071965575314260038) (lf 3391773) (lf 3391773))) (node (node (lf 10805715085) (lf 1026915283510263836) (lf 10805715085) (lf 10805715085)) (node (lf 14161633475) (lf 125357211287638) (lf 14161633475) (lf 14161633475)) (node (lf 135805324288167) (lf 134704671522884) (lf 135805324288167) (lf 135805324288167)) (lf 3391835)) (node (node (lf 88521223397517) (lf 102266124582964) (lf 88521223397517) (lf 88521223397517)) (node (lf 58829174317131) (lf 9150566957436944203852) (lf 58829174317131) (lf 58829174317131)) (node (lf 202317522337872) (lf 972862191839690772) (lf 202317522337872) (lf 202317522337872)) (lf 85763786211339)) (node (node (lf 3557072931) (lf 981886979388424244) (lf 3557072931) (lf 3557072931)) (node (lf 1008921229322191048) (lf 1035947769519194202) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1040507) (lf 6125039693076896153626) (lf 1040507) (lf 1040507)) (lf 119852807913483))) (node (node (node (lf 11074183301) (lf 918844280247222296) (lf 11074183301) (lf 11074183301)) (node (lf 34638576115739) (lf 8486403096093294919738) (lf 34638576115739) (lf 34638576115739)) (node (lf 141302345441441) (lf 1130507971080994852) (lf 141302345441441) (lf 141302345441441)) (node (lf 3424565) (lf 7674737351848366751806) (lf 3424565) (lf 3424565))) (node (node (lf 14161240211) (lf 864793393505976348) (lf 14161240211) (lf 14161240211)) (node (lf 125907840311429) (lf 126456722964582) (lf 125907840311429) (lf 125907840311429)) (node (lf 8121032807) (lf 134704671621200) (lf 8121032807) (lf 8121032807)) (lf 3391845)) (node (node (lf 4228112411) (lf 981886984891613242) (lf 4228112411) (lf 4228112411)) (node (lf 42336231399437) (lf 8456421460) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056437) (lf 999900282278887444) (lf 2056437) (lf 2056437)) (lf 918820090991050763)) (node (node (lf 860199) (lf 109956800512052) (lf 860199) (lf 860199)) (node (lf 1531287650685304852) (lf 125352782151780) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 2007261) (lf 972891879459389472) (lf 2007261) (lf 2007261)) (lf 125351439925259))) (node (node (node (lf 614411) (lf 5772050456) (lf 614411) (lf 614411)) (node (lf 12685107357) (lf 9150566947541339553850) (lf 12685107357) (lf 12685107357)) (node (lf 15369789603) (lf 1130534359494672422) (lf 15369789603) (lf 15369789603)) (node (lf 3195205) (lf 1044953874765250640) (lf 3195205) (lf 3195205))) (node (node (lf 10256524826167014998022) (lf 105563586281500) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 126457260597442) (lf 109959619182664) (lf 126457260597442) (lf 126457260597442)) (node (lf 136355080093924) (lf 1130534363923857512) (lf 136355080093924) (lf 136355080093924)) (lf 3375473)) (node (node (lf 53328528793629) (lf 981894681473007688) (lf 53328528793629) (lf 53328528793629)) (node (lf 5302214727) (lf 1117019159478976596) (lf 5302214727) (lf 5302214727)) (node (lf 958549) (lf 972891878654083092) (lf 958549) (lf 958549)) (lf 102258474123275)) (node (node (lf 95119232770189) (lf 112158642372660) (lf 95119232770189) (lf 95119232770189)) (node (lf 50033349713947) (lf 1130525561656688652) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 972885282657959972) (lf 3162371) (lf 3162371)) (lf 1035913683047514136)))) (node (node (node (node (lf 286739) (lf 125351036878872) (lf 286739) (lf 286739)) (node (lf 12550824099) (lf 1117012562409111604) (lf 12550824099) (lf 12550824099)) (node (lf 53332690034775) (lf 936831193717538838) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162391) (lf 882809992917844030) (lf 3162391) (lf 3162391))) (node (node (lf 1187979) (lf 125352782102552) (lf 1187979) (lf 1187979)) (node (lf 1153027620231151776) (lf 1117004870659801164) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 61029942616135) (lf 138004280049768) (lf 61029942616135) (lf 61029942616135)) (lf 3260753)) (node (node (lf 8043492070650799079562) (lf 85770363387932) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 119311039013061) (lf 1117002667207360584) (lf 119311039013061) (lf 119311039013061)) (node (lf 8523735119) (lf 972862191302819852) (lf 8523735119) (lf 8523735119)) (lf 3391869)) (node (node (lf 3422871587) (lf 1026943871886327904) (lf 3422871587) (lf 3422871587)) (node (lf 53331750395977) (lf 126452293746774) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905775456441) (lf 1044936278686892054) (lf 136905775456441) (lf 136905775456441)) (lf 12885606407))) (node (node (node (lf 1409392645) (lf 102263037575192) (lf 1409392645) (lf 1409392645)) (node (lf 12013854871) (lf 136347898544180) (lf 12013854871) (lf 12013854871)) (node (lf 53332689952801) (lf 1130531060154433562) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 999913478834339920) (lf 3178785) (lf 3178785))) (node (node (lf 1204243) (lf 105563585675292) (lf 1204243) (lf 1204243)) (node (lf 46734412161093) (lf 12885934166) (lf 46734412161093) (lf 46734412161093)) (node (lf 127008828350631) (lf 134704671539270) (lf 127008828350631) (lf 127008828350631)) (lf 3539291)) (node (node (lf 6936696433977169445004) (lf 11543412788) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 99739700883462732043010058) (lf 8486529206778466173004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1007735) (lf 828752501322055700) (lf 1007735) (lf 1007735)) (lf 102258473893899)) (node (node (lf 94569074278532) (lf 109964048269364) (lf 94569074278532) (lf 94569074278532)) (node (lf 1728595) (lf 1026943867457142880) (lf 1728595) (lf 1728595)) (node (lf 2056411) (lf 936849887898239002) (lf 2056411) (lf 2056411)) (lf 8456405003))) (node (node (node (lf 319495) (lf 1035937872303685656) (lf 319495) (lf 319495)) (node (lf 11585104749883086422042) (lf 102260353433658) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9445746397716005191840) (lf 1130517866685792292) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3359035) (lf 8560226103384309628990) (lf 3359035) (lf 3359035))) (node (node (lf 29139004497941) (lf 8043618171436002656284) (lf 29139004497941) (lf 29139004497941)) (node (lf 1026932878448541828) (lf 12885934186) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274569) (lf 1071971068376105040) (lf 7047274569) (lf 7047274569)) (lf 3539301)) (node (node (lf 6375858207) (lf 102266125140026) (lf 6375858207) (lf 6375858207)) (node (lf 1495237412451287052) (lf 119853881704532) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023651) (lf 7305766418486741418004) (lf 2023651) (lf 2023651)) (lf 85769020735499)) (node (node (lf 58827831861283) (lf 1035937872303685684) (lf 58827831861283) (lf 58827831861283)) (node (lf 65427317907527) (lf 136347898544234) (lf 65427317907527) (lf 65427317907527)) (node (lf 1810621) (lf 7010510435711887654948) (lf 1810621) (lf 1810621)) (lf 126452293746699))) (node (node (node (lf 1663115) (lf 7114227736) (lf 1663115) (lf 1663115)) (node (lf 1564735) (lf 9150620990736868098106) (lf 1564735) (lf 1564735)) (node (lf 57731139018789) (lf 1130512369530224682) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211591) (lf 1044957173837004894) (lf 3211591) (lf 3211591))) (node (node (lf 18143619768341) (lf 8412616103305648078876) (lf 18143619768341) (lf 18143619768341)) (node (lf 44535120453701) (lf 1035937872303800392) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076801099) (lf 6051198665889813790732) (lf 61030076801099) (lf 61030076801099)) (lf 3482023)) (node (node (lf 10625756950164884652056) (lf 981896880496263244) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 7449731143) (lf 136347898544212) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 1071975468502990868) (lf 2023543) (lf 2023543)) (lf 5637570571)) (node (node (lf 1062944631225090188) (lf 125351037141044) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12765696388194831515674) (lf 1130491477332590612) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260675) (lf 855785095410728998) (lf 3260675) (lf 3260675)) (lf 11543150616)))) (node (node (node (node (lf 1138821) (lf 8456142872) (lf 1138821) (lf 1138821)) (node (lf 11363716796102272647188) (lf 123152416636980) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825364451407) (lf 1130491477735243802) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326231) (lf 1044939579503476798) (lf 3326231) (lf 3326231))) (node (node (lf 1302667) (lf 136347495776280) (lf 1302667) (lf 1302667)) (node (lf 5033746499) (lf 123158187999316) (lf 5033746499) (lf 5033746499)) (node (lf 108203214782563847118798918) (lf 1130511271360757822) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3424597)) (node (node (lf 1286173) (lf 8412724189696705167388) (lf 1286173) (lf 1286173)) (node (lf 14564270277) (lf 112157300260940) (lf 14564270277) (lf 14564270277)) (node (lf 16040902830) (lf 7231862344203410636812) (lf 16040902830) (lf 16040902830)) (lf 3506557)) (node (node (lf 15235063971) (lf 1117018063457157220) (lf 15235063971) (lf 15235063971)) (node (lf 12396644407632502292552) (lf 8412724223781565628506) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 141303956054201) (lf 7674701301061115166742) (lf 141303956054201) (lf 141303956054201)) (lf 109956934729735))) (node (node (node (lf 4630814725) (lf 12885606424) (lf 4630814725) (lf 4630814725)) (node (lf 1107989974287270038) (lf 981890284366020666) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 193520556703776) (lf 1130507970812559392) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227943) (lf 130856380727406) (lf 3227943) (lf 3227943))) (node (node (lf 10134659219) (lf 85767678754844) (lf 10134659219) (lf 10134659219)) (node (lf 55531042021381) (lf 119859653197914) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076870068535266394310) (lf 1130531063107223622) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 125355869110324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 8043708269824413548682) (lf 1117004865827848268) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1007715) (lf 828753600833699860) (lf 1007715) (lf 1007715)) (lf 7113736199)) (node (node (lf 125355869642884) (lf 119859653066804) (lf 125355869642884) (lf 125355869642884)) (node (lf 5839151123) (lf 9150621011627589025888) (lf 5839151123) (lf 5839151123)) (node (lf 2056429) (lf 828753601639006240) (lf 2056429) (lf 2056429)) (lf 8456421387))) (node (node (node (lf 13422952580) (lf 112155823800344) (lf 13422952580) (lf 13422952580)) (node (lf 102816351084699) (lf 1116994970223018042) (lf 102816351084699) (lf 102816351084699)) (node (lf 1859683) (lf 1130496976098770982) (lf 1859683) (lf 1859683)) (node (lf 3522875) (lf 972891881875308612) (lf 3522875) (lf 3522875))) (node (node (lf 85771907383428) (lf 837755301054070812) (lf 85771907383428) (lf 85771907383428)) (node (lf 56630687883331) (lf 8486421118188385828936) (lf 56630687883331) (lf 56630687883331)) (node (lf 8121032805) (lf 134705745428584) (lf 8121032805) (lf 8121032805)) (lf 3457383)) (node (node (lf 14966595743) (lf 119859653738586) (lf 14966595743) (lf 14966595743)) (node (lf 8707854109071898132620) (lf 1035951066443415636) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056403) (lf 7453367392674450538516) (lf 2056403) (lf 2056403)) (lf 102266124582919)) (node (node (lf 10994736881380117200906) (lf 112155823800372) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 136904298930377) (lf 1103463281961631756) (lf 136904298930377) (lf 136904298930377)) (node (lf 14093884496544902529118) (lf 118759605174308) (lf 14093884496544902529118) (lf 14093884496544902529118)) (lf 136347898544139))) (node (node (node (lf 9887797112474035109892) (lf 125351037157400) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 106115691405487) (lf 918844288031883336) (lf 106115691405487) (lf 106115691405487)) (node (lf 13134604255219358924836) (lf 1130525563669954602) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3408201)) (node (node (lf 1269787) (lf 85767679016988) (lf 1269787) (lf 1269787)) (node (lf 1477237857281687620) (lf 8265123239698251857992) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 13355992209000575549482) (lf 7010429357724455305228) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 3506547)) (node (node (lf 123708011454623) (lf 123156845822036) (lf 123708011454623) (lf 123708011454623)) (node (lf 14966989007) (lf 1117012562409111638) (lf 14966989007) (lf 14966989007)) (node (lf 8523800679) (lf 7010456384819777716246) (lf 8523800679) (lf 8523800679)) (lf 125351036878859)) (node (node (lf 11745452199) (lf 8456405044) (lf 11745452199) (lf 11745452199)) (node (lf 122610245001371) (lf 138001058529300) (lf 122610245001371) (lf 122610245001371)) (node (lf 3383707) (lf 936849888703545382) (lf 3383707) (lf 3383707)) (lf 11543412760)))) (node (node (node (node (lf 1204363) (lf 102260219002904) (lf 1204363) (lf 1204363)) (node (lf 12416606359) (lf 125351439925300) (lf 12416606359) (lf 12416606359)) (node (lf 123710025195679) (lf 138001058578458) (lf 123710025195679) (lf 123710025195679)) (node (lf 3195163) (lf 1071964475802632260) (lf 3195163) (lf 3195163))) (node (node (lf 1695903) (lf 837764099160358940) (lf 1695903) (lf 1695903)) (node (lf 15235326147) (lf 136352327729236) (lf 15235326147) (lf 15235326147)) (node (lf 135805726957799) (lf 1130525565012131902) (lf 135805726957799) (lf 135805726957799)) (lf 3359063)) (node (node (lf 18143888187405) (lf 9150620974244193681436) (lf 18143888187405) (lf 18143888187405)) (node (lf 15638077641) (lf 1026932871938097228) (lf 15638077641) (lf 15638077641)) (node (lf 7449944145) (lf 1044936278015803404) (lf 7449944145) (lf 7449944145)) (lf 3408255)) (node (node (lf 12013887651) (lf 136350985601144) (lf 12013887651) (lf 12013887651)) (node (lf 123709085556937) (lf 9150612001129799385178) (lf 123709085556937) (lf 123709085556937)) (node (lf 9445854497302812229816) (lf 8560199059796312801302) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 112157300195339))) (node (node (node (lf 1613957) (lf 126456722931736) (lf 1613957) (lf 1613957)) (node (lf 16711688377) (lf 105565599547450) (lf 16711688377) (lf 16711688377)) (node (lf 141302345490593) (lf 134704671227936) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260715) (lf 7305793463174249873470) (lf 3260715) (lf 3260715))) (node (node (lf 10403111059) (lf 1035913683047710748) (lf 10403111059) (lf 10403111059)) (node (lf 125907840311491) (lf 1035951072483262560) (lf 125907840311491) (lf 125907840311491)) (node (lf 9076870067985174806694) (lf 138003206455370) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145)) (node (node (lf 2214846487) (lf 11543756852) (lf 2214846487) (lf 2214846487)) (node (lf 981897982089117834) (lf 125351037157460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 855785094202769428) (lf 811059) (lf 811059)) (lf 136347495104523)) (node (node (lf 15503581351) (lf 12885770292) (lf 15503581351) (lf 15503581351)) (node (lf 14698569875) (lf 1117015861346893920) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 1044936279357980704) (lf 2105581) (lf 2105581)) (lf 119855223881739))) (node (node (node (lf 1138699) (lf 1026932871938015256) (lf 1138699) (lf 1138699)) (node (lf 9224218816401005428890) (lf 8265123232001670463546) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6913024067) (lf 1130512369261789222) (lf 6913024067) (lf 6913024067)) (node (lf 3309887) (lf 1071975471858434118) (lf 3309887) (lf 3309887))) (node (node (lf 85771907383428) (lf 1026926278626541596) (lf 85771907383428) (lf 85771907383428)) (node (lf 127007083520195) (lf 1026930672914825288) (lf 127007083520195) (lf 127007083520195)) (node (lf 136904835916005) (lf 138004682965102) (lf 136904835916005) (lf 136904835916005)) (lf 3457387)) (node (node (lf 12819095703) (lf 136352328155256) (lf 12819095703) (lf 12819095703)) (node (lf 5436465227) (lf 125351439925332) (lf 5436465227) (lf 5436465227)) (node (lf 1728691) (lf 7674737328758622568468) (lf 1728691) (lf 1728691)) (lf 136350985551879)) (node (node (lf 783720904639398026) (lf 1026932871938015284) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 16644776136) (lf 1103472078054785036) (lf 16644776136) (lf 16644776136)) (node (lf 17249018081) (lf 7674701308757696561188) (lf 17249018081) (lf 17249018081)) (lf 900805692213133336))) (node (node (node (lf 112711552868493) (lf 1026940568519524376) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819325103) (lf 109964048547912) (lf 12819325103) (lf 12819325103)) (node (lf 128108474179749) (lf 138001998348358) (lf 128108474179749) (lf 128108474179749)) (lf 3195211)) (node (node (lf 85232590957989897410068490) (lf 1035913683047972892) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 119310502125765) (lf 8486511190180933402696) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906676941) (lf 7674512144379207122956) (lf 15906676941) (lf 15906676941)) (lf 3424633)) (node (node (lf 123708011454609) (lf 11543756884) (lf 123708011454609) (lf 123708011454609)) (node (lf 16040714443) (lf 123152416637014) (lf 16040714443) (lf 16040714443)) (node (lf 2040055) (lf 828752501456273430) (lf 2040055) (lf 2040055)) (lf 8456142859)) (node (node (lf 16040452263) (lf 126450683002932) (lf 16040452263) (lf 16040452263)) (node (lf 9224362949183415074970) (lf 134704671129620) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260685) (lf 1071957877524906022) (lf 3260685) (lf 3260685)) (lf 102258474123288))))) (node (node (node (node (node (lf 155659) (lf 5771788312) (lf 155659) (lf 155659)) (node (lf 1532083) (lf 1026940568519524404) (lf 1532083) (lf 1532083)) (node (lf 15101304989) (lf 134702523662358) (lf 15101304989) (lf 15101304989)) (node (lf 3260687) (lf 8191291208715307974694) (lf 3260687) (lf 3260687))) (node (node (lf 7526974222789667537028) (lf 123153758814232) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 141300197744801) (lf 1026932878112227404) (lf 141300197744801) (lf 141300197744801)) (node (lf 9003074083391570215076) (lf 122058139721822) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457357)) (node (node (lf 120409073901723) (lf 1008892084881113116) (lf 120409073901723) (lf 120409073901723)) (node (lf 128107668906183) (lf 1035937873914544200) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960551) (lf 7010438364923710062604) (lf 7449960551) (lf 7449960551)) (lf 3187075)) (node (node (lf 1008911880453062800) (lf 1008926174841929818) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1712209) (lf 125352782102614) (lf 1712209) (lf 1712209)) (node (lf 206716307161204) (lf 882806692101259286) (lf 206716307161204) (lf 206716307161204)) (lf 1116994970222805003))) (node (node (node (lf 1597603) (lf 1035930175722176536) (lf 1597603) (lf 1597603)) (node (lf 16577405095) (lf 126452293746740) (lf 16577405095) (lf 16577405095)) (node (lf 123160269275294) (lf 1130517866014703642) (lf 123160269275294) (lf 123160269275294)) (node (lf 3440925) (lf 936859785516154954) (lf 3440925) (lf 3440925))) (node (node (lf 1319057) (lf 94568469839900) (lf 1319057) (lf 1319057)) (node (lf 15235375299) (lf 126456722931798) (lf 15235375299) (lf 15235375299)) (node (lf 128108608413863) (lf 1130514570432561222) (lf 128108608413863) (lf 128108608413863)) (lf 3440987)) (node (node (lf 103914654638235) (lf 12886310964) (lf 103914654638235) (lf 103914654638235)) (node (lf 58829979623499) (lf 8412724216084984234060) (lf 58829979623499) (lf 58829979623499)) (node (lf 974965) (lf 828750302298767380) (lf 974965) (lf 974965)) (lf 11542921227)) (node (node (lf 6778429477) (lf 1008908577555300404) (lf 6778429477) (lf 6778429477)) (node (lf 1008921229322190992) (lf 1117012562409242714) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1007723) (lf 7010483408616565243930) (lf 1007723) (lf 1007723)) (lf 126450682986507))) (node (node (node (lf 13221666949) (lf 109956800512024) (lf 13221666949) (lf 13221666949)) (node (lf 34638576050203) (lf 900822187169611834) (lf 34638576050203) (lf 34638576050203)) (node (lf 141302345375905) (lf 1103489671851704356) (lf 141302345375905) (lf 141302345375905)) (node (lf 3473717) (lf 972886383914434622) (lf 3473717) (lf 3473717))) (node (node (lf 7748434236364146507923) (lf 7379535384781250838556) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1026932878649893058) (lf 1117019164310962278) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 7047274569) (lf 999913474338046032) (lf 7047274569) (lf 7047274569)) (lf 3424613)) (node (node (lf 6375596059) (lf 1026922981165400122) (lf 6375596059) (lf 6375596059)) (node (lf 44535388872717) (lf 1008926169741606996) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 1044936278552674324) (lf 2007267) (lf 2007267)) (lf 85767544340491)) (node (node (lf 860197) (lf 109956934729780) (lf 860197) (lf 860197)) (node (lf 12544308434414017740820) (lf 1117018060370149476) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007229) (lf 8560226086891635212320) (lf 2007229) (lf 2007229)) (lf 1117018059967332363))) (node (node (node (lf 1155211) (lf 119852807913496) (lf 1155211) (lf 1155211)) (node (lf 12953559213) (lf 981886981804605498) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 138001058709546) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 1071975472529522768) (lf 3227973) (lf 3227973))) (node (node (lf 84023517438318590189256710) (lf 7527172387765978988572) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 126457663258823) (lf 981894675970048072) (lf 126457663258823) (lf 126457663258823)) (node (lf 128108541542600) (lf 5534689831825006821388) (lf 128108541542600) (lf 128108541542600)) (lf 3408241)) (node (node (lf 53328528793625) (lf 1035937877001551944) (lf 53328528793625) (lf 53328528793625)) (node (lf 6375989323) (lf 126452293746772) (lf 6375989323) (lf 6375989323)) (node (lf 958517) (lf 8560226080294565445652) (lf 958517) (lf 958517)) (lf 12885327879)) (node (node (lf 130303739125901) (lf 5772050484) (lf 130303739125901) (lf 130303739125901)) (node (lf 12765696389844703002698) (lf 1130534357749841932) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195139) (lf 972886382169604132) (lf 3195139) (lf 3195139)) (lf 85769020735512)))) (node (node (node (node (lf 548883) (lf 126450682724376) (lf 548883) (lf 548883)) (node (lf 12550824083) (lf 119855223881780) (lf 12550824083) (lf 12550824083)) (node (lf 69825498701915) (lf 134704671146006) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211543) (lf 891817192172601406) (lf 3211543) (lf 3211543))) (node (node (lf 1302673) (lf 126450951569432) (lf 1302673) (lf 1302673)) (node (lf 1153027620096901280) (lf 112163071967308) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 61029942616103) (lf 130854232694894) (lf 61029942616103) (lf 61029942616103)) (lf 3342673)) (node (node (lf 8043618172539944263818) (lf 8265123215508996046876) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 128107132035269) (lf 1008918473160163404) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438324327) (lf 7010483400919983849484) (lf 69826438324327) (lf 69826438324327)) (lf 3416479)) (node (node (lf 11208532131) (lf 123156845903968) (lf 11208532131) (lf 11208532131)) (node (lf 5436448841) (lf 136347495776342) (lf 5436448841) (lf 5436448841)) (node (lf 136905775325369) (lf 1071957876451164182) (lf 136905775325369) (lf 136905775325369)) (lf 12885606411))) (node (node (node (lf 2483134469) (lf 109964048269336) (lf 2483134469) (lf 2483134469)) (node (lf 12819161239) (lf 900825491073204282) (lf 12819161239) (lf 12819161239)) (node (lf 193520556818512) (lf 1130534358689366042) (lf 193520556818512) (lf 193520556818512)) (node (lf 3211553) (lf 1044949475108126800) (lf 3211553) (lf 3211553))) (node (node (lf 1543675923) (lf 900805692213329948) (lf 1543675923) (lf 1543675923)) (node (lf 55530505183301) (lf 1008926176184107098) (lf 55530505183301) (lf 55530505183301)) (node (lf 135805726941383) (lf 999907976779907142) (lf 135805726941383) (lf 135805726941383)) (lf 3162463)) (node (node (lf 8117288054694580748428) (lf 11543429172) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99740291233317385788735498) (lf 9150611993433217990732) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 7010501419716539875348) (lf 974947) (lf 974947)) (lf 112155286503435)) (node (node (lf 125355869642914) (lf 112163071557684) (lf 125355869642914) (lf 125355869642914)) (node (lf 5839167571) (lf 9150612004428334268512) (lf 5839167571) (lf 5839167571)) (node (lf 2056379) (lf 8560145018799807512602) (lf 2056379) (lf 2056379)) (lf 119852807929867))) (node (node (node (lf 581639) (lf 109958276907032) (lf 581639) (lf 581639)) (node (lf 105016045559963) (lf 1008908577555513402) (lf 105016045559963) (lf 105016045559963)) (node (lf 9445746397716005126304) (lf 134704671260708) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3391803) (lf 999917877283504190) (lf 3391803) (lf 3391803))) (node (node (lf 46731190542357) (lf 8486340029205837201436) (lf 46731190542357) (lf 46731190542357)) (node (lf 1026932878649892996) (lf 136352327778424) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8121032805) (lf 1130534362313244752) (lf 8121032805) (lf 8121032805)) (lf 3359079)) (node (node (lf 10805829787) (lf 109964049088584) (lf 10805829787) (lf 10805829787)) (node (lf 112713566560397) (lf 1117012562409111636) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 7674701299961603538964) (lf 2023635) (lf 2023635)) (lf 1116978477548142603)) (node (node (lf 1342104577679573002) (lf 109958276907060) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 52232641372183) (lf 138000118751274) (lf 52232641372183) (lf 52232641372183)) (node (lf 9445858999802391134396) (lf 7674593222366639472676) (lf 9445858999802391134396) (lf 9445858999802391134396)) (lf 136347495776263))) (node (node (node (lf 1155085) (lf 136347495596056) (lf 1155085) (lf 1155085)) (node (lf 69823216705567) (lf 1116994970223198266) (lf 69823216705567) (lf 69823216705567)) (node (lf 13134604255219359170628) (lf 1130514568553513002) (lf 13134604255219359170628) (lf 13134604255219359170628)) (node (lf 3227975) (lf 1071978771601277022) (lf 3227975) (lf 3227975))) (node (node (lf 1261025489527685140) (lf 8486403079600620503068) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 57729259987013) (lf 109958277021768) (lf 57729259987013) (lf 57729259987013)) (node (lf 61030076604459) (lf 6124985642184786214924) (lf 61030076604459) (lf 61030076604459)) (lf 3359091)) (node (node (lf 1297089471455674396) (lf 1008918478260535372) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 7449862223) (lf 1008926169741606998) (lf 7449862223) (lf 7449862223)) (node (lf 8523817079) (lf 8781695095570539806740) (lf 8523817079) (lf 8523817079)) (lf 5771788299)) (node (node (lf 1062952877763674252) (lf 126450682986548) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 104576584825607806998102042) (lf 1103472078591655956) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3350935) (lf 882806693175001126) (lf 3350935) (lf 3350935)) (lf 102266124582936)))) (node (node (node (node (lf 1204357) (lf 105565598990360) (lf 1204357) (lf 1204357)) (node (lf 1387172460461588500) (lf 1117015860944044084) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 105784551419033653416149022) (lf 1130493676758532122) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408153) (lf 1071961177267748926) (lf 3408153) (lf 3408153))) (node (node (lf 1433739) (lf 8456585240) (lf 1433739) (lf 1433739)) (node (lf 13356277955) (lf 125357211287636) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798886) (lf 1130512370872401982) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3473749)) (node (node (lf 18143888236565) (lf 9150593952646429409308) (lf 18143888236565) (lf 18143888236565)) (node (lf 15638012101) (lf 1117004865827668044) (lf 15638012101) (lf 15638012101)) (node (lf 16040706222) (lf 828753600296828940) (lf 16040706222) (lf 16040706222)) (lf 3539325)) (node (node (lf 11476983971) (lf 126455380951142) (lf 11476983971) (lf 11476983971)) (node (lf 114912858317001) (lf 1008926170412744794) (lf 114912858317001) (lf 114912858317001)) (node (lf 136904835801273) (lf 972881983183503382) (lf 136904835801273) (lf 136904835801273)) (lf 109956934729739))) (node (node (node (lf 1155205) (lf 119859653066776) (lf 1155205) (lf 1155205)) (node (lf 1107986675349635222) (lf 1035933479894564922) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123710025179345) (lf 1130512368859136032) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260711) (lf 1044957171689521246) (lf 3260711) (lf 3260711))) (node (node (lf 10403094675) (lf 981870486713958428) (lf 10403094675) (lf 10403094675)) (node (lf 97926090784102505085681668) (lf 1117012567241195610) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9076870068535266394278) (lf 1130534361642156102) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3375457)) (node (node (lf 8117414157133615890572) (lf 126455380754484) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 927853687049044106) (lf 112158642618444) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007699) (lf 7010510426915794632724) (lf 1007699) (lf 1007699)) (lf 7113736203)) (node (node (lf 6912532515) (lf 123158187999284) (lf 6912532515) (lf 6912532515)) (node (lf 6107586627) (lf 1035951068054077536) (lf 6107586627) (lf 6107586627)) (node (lf 2056413) (lf 855785095008075808) (lf 2056413) (lf 2056413)) (lf 1008926169741606923))) (node (node (node (lf 13422952580) (lf 112155958018072) (lf 13422952580) (lf 13422952580)) (node (lf 9224227824150620029098) (lf 102263037788218) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6913040483) (lf 134702523793446) (lf 6913040483) (lf 6913040483)) (node (lf 3211583) (lf 8560226107782356140102) (lf 3211583) (lf 3211583))) (node (node (lf 85771907383428) (lf 105563585937436) (lf 85771907383428) (lf 85771907383428)) (node (lf 98530627489893313900199942) (lf 9150503904843137646664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8121032777) (lf 127557845344360) (lf 8121032777) (lf 8121032777)) (lf 3359083)) (node (node (lf 10671579287) (lf 123158188621920) (lf 10671579287) (lf 10671579287)) (node (lf 8707854107422429315212) (lf 123152416637012) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 7674728321559367811092) (lf 2056371) (lf 2056371)) (lf 11543429131)) (node (node (lf 102816082665643) (lf 112155958018100) (lf 102816082665643) (lf 102816082665643)) (node (lf 136354476007624) (lf 1130484879725854732) (lf 136354476007624) (lf 136354476007624)) (node (lf 14093884496544902529086) (lf 1044936279626416164) (lf 14093884496544902529086) (lf 14093884496544902529086)) (lf 94568469200920))) (node (node (node (lf 1207006482449645572) (lf 126450683002904) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 106115691405471) (lf 109964048367688) (lf 106115691405471) (lf 106115691405471)) (node (lf 128108474425509) (lf 1130534359763107882) (lf 128108474425509) (lf 128108474425509)) (lf 3424585)) (node (node (lf 50031738724379) (lf 981870486714220572) (lf 50031738724379) (lf 50031738724379)) (node (lf 1477237857751474246) (lf 8486484168583169130568) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 13355992209000575352874) (lf 7231790286609372577804) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 3252619)) (node (node (lf 106113677893777) (lf 125355869110356) (lf 106113677893777) (lf 106113677893777)) (node (lf 16040730831) (lf 119855223881814) (lf 16040730831) (lf 16040730831)) (node (lf 8523800663) (lf 8559982887014198624278) (lf 8523800663) (lf 8523800663)) (lf 7113965579)) (node (node (lf 12819226795) (lf 119852807929908) (lf 12819226795) (lf 12819226795)) (node (lf 9224371956933029675210) (lf 1130507970007253012) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3178765) (lf 118759605190694) (lf 3178765) (lf 3178765)) (lf 119858310889496)))) (node (node (node (node (lf 1335435) (lf 102260353220632) (lf 1335435) (lf 1335435)) (node (lf 12819308711) (lf 1117018059967332404) (lf 12819308711) (lf 12819308711)) (node (lf 123160269373646) (lf 1130507970409906202) (lf 123160269373646) (lf 123160269373646)) (node (lf 3277083) (lf 118760544862278) (lf 3277083) (lf 3277083))) (node (node (lf 1695919) (lf 105564660269084) (lf 1695919) (lf 1695919)) (node (lf 13624729795) (lf 12885934164) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777095) (lf 1130531062570352702) (lf 131407277777095) (lf 131407277777095)) (lf 3424599)) (node (node (lf 1279039888305635348) (lf 1116978477548781596) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 15638143177) (lf 1035940071327055948) (lf 15638143177) (lf 15638143177)) (node (lf 909417) (lf 972881982512414732) (lf 909417) (lf 909417)) (lf 3441023)) (node (node (lf 15235113123) (lf 105565598990388) (lf 15235113123) (lf 15235113123)) (node (lf 114912724066449) (lf 1026940570264436826) (lf 114912724066449) (lf 114912724066449)) (node (lf 9187586568371679461560) (lf 972891878788300822) (lf 9187586568371679461560) (lf 9187586568371679461560)) (lf 1117004865827602443))) (node (node (node (lf 10000375941) (lf 12885770264) (lf 10000375941) (lf 10000375941)) (node (lf 16644571321) (lf 7527172404258653405242) (lf 16644571321) (lf 16644571321)) (node (lf 123709890961569) (lf 999887086058979360) (lf 123709890961569) (lf 123709890961569)) (node (lf 3309867) (lf 7674728344649111994430) (lf 3309867) (lf 3309867))) (node (node (lf 12013723795) (lf 85769020932124) (lf 12013723795) (lf 12013723795)) (node (lf 125907840344261) (lf 123158188245088) (lf 125907840344261) (lf 125907840344261)) (node (lf 1908841) (lf 999910175803162698) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 4228128799) (lf 105565599924282) (lf 4228128799) (lf 4228128799)) (node (lf 1679437) (lf 126450683002964) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 882806691967041556) (lf 679987) (lf 679987)) (lf 94568469200907)) (node (node (lf 126455515504802) (lf 136352327729204) (lf 126455515504802) (lf 126455515504802)) (node (lf 119860928987282) (lf 9150621013826612281444) (lf 119860928987282) (lf 119860928987282)) (node (lf 2105565) (lf 1071957877122252832) (lf 2105565) (lf 2105565)) (lf 123152416636939))) (node (node (node (lf 106507) (lf 1035940071326973976) (lf 106507) (lf 106507)) (node (lf 9224227823600260169882) (lf 8412697184591615311930) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6913024035) (lf 1130514568285077542) (lf 6913024035) (lf 6913024035)) (node (lf 3350935) (lf 8781695123058330501190) (lf 3350935) (lf 3350935))) (node (node (lf 10470203524) (lf 1035933477881298972) (lf 10470203524) (lf 10470203524)) (node (lf 127007486189767) (lf 1035937872303784008) (lf 127007486189767) (lf 127007486189767)) (node (lf 128108608659657) (lf 1071978764957499486) (lf 128108608659657) (lf 128108608659657)) (lf 3506539)) (node (node (lf 14966579351) (lf 12886311038) (lf 14966579351) (lf 14966579351)) (node (lf 5436465223) (lf 1117018059967332436) (lf 5436465223) (lf 5436465223)) (node (lf 9224480056518695862450) (lf 8560181044298291658772) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 136350985551883)) (node (node (lf 837765199746654346) (lf 1035940071326974004) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 136354476007624) (lf 1130496974353940492) (lf 136354476007624) (lf 136354476007624)) (node (lf 17249018049) (lf 972881984123027492) (lf 17249018049) (lf 17249018049)) (lf 981870486713761816))) (node (node (node (lf 95118293049477) (lf 1117012562409111576) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819325087) (lf 109964048711752) (lf 12819325087) (lf 12819325087)) (node (lf 130307497435301) (lf 138002266783818) (lf 130307497435301) (lf 130307497435301)) (lf 3342667)) (node (node (lf 102815008792731) (lf 85769021194268) (lf 102815008792731) (lf 102815008792731)) (node (lf 128106595147973) (lf 9150593976835685220424) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906676909) (lf 972858892767887372) (lf 15906676909) (lf 15906676909)) (lf 3449251)) (node (node (lf 864779649745649808) (lf 125355869110358) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 14966972615) (lf 1117015860944044118) (lf 14966972615) (lf 14966972615)) (node (lf 2023655) (lf 7010501420816051503126) (lf 2023655) (lf 2023655)) (lf 102260219002891)) (node (node (lf 16040583343) (lf 7114244148) (lf 16040583343) (lf 16040583343)) (node (lf 15101305051) (lf 1130525562193559572) (lf 15101305051) (lf 15101305051)) (node (lf 3326221) (lf 7674701309857208188966) (lf 3326221) (lf 3326221)) (lf 12885327896))))) (node (node (node (node (node (lf 286731) (lf 119852807651352) (lf 286731) (lf 286731)) (node (lf 1466531) (lf 1035947767908483124) (lf 1466531) (lf 1466531)) (node (lf 14832738461) (lf 138001058545686) (lf 14832738461) (lf 14832738461)) (node (lf 3293455) (lf 8560226090190170095654) (lf 3293455) (lf 3293455))) (node (node (lf 7527046280383705464964) (lf 1035953265466703896) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1153027620231151800) (lf 1035940077366984780) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 9003074085041038983332) (lf 138003608961118) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3178833)) (node (node (lf 120409073868947) (lf 1026906483659030556) (lf 120409073868947) (lf 120409073868947)) (node (lf 14564270279) (lf 1117002666804592712) (lf 14564270279) (lf 14564270279)) (node (lf 8523735147) (lf 7010456379322219577356) (lf 8523735147) (lf 8523735147)) (lf 3219847)) (node (node (lf 2885984291) (lf 1117012565899018330) (lf 2885984291) (lf 2885984291)) (node (lf 44535523156041) (lf 126450951569494) (lf 44535523156041) (lf 44535523156041)) (node (lf 206716307144808) (lf 936849887629803542) (lf 206716307144808) (lf 206716307144808)) (lf 102263037575179))) (node (node (node (lf 873787397950750852) (lf 102261695397912) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 16577405079) (lf 136347495776308) (lf 16577405079) (lf 16577405079)) (node (lf 122610177917086) (lf 138003206062106) (lf 122610177917086) (lf 122610177917086)) (node (lf 3490077) (lf 999910180299456586) (lf 3490077) (lf 3490077))) (node (node (lf 1712273) (lf 1116987276057837596) (lf 1712273) (lf 1712273)) (node (lf 1613893) (lf 12885770326) (lf 1613893) (lf 1613893)) (node (lf 131407143526599) (lf 936857581996605510) (lf 131407143526599) (lf 131407143526599)) (lf 3473755)) (node (node (lf 121506840682651) (lf 109962706092084) (lf 121506840682651) (lf 121506840682651)) (node (lf 58829979639883) (lf 9150593979034708475980) (lf 58829979639883) (lf 58829979639883)) (node (lf 958563) (lf 7010483405318030360596) (lf 958563) (lf 958563)) (lf 9328558104)) (node (node (lf 125905692565667) (lf 1116994970222805044) (lf 125905692565667) (lf 125905692565667)) (node (lf 1008921229322158224) (lf 119855224012890) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1007707) (lf 972865490777276442) (lf 1007707) (lf 1007707)) (lf 7114227723))) (node (node (node (lf 13221798021) (lf 1008916274136809496) (lf 13221798021) (lf 13221798021)) (node (lf 32439015923739) (lf 900822188511789114) (lf 32439015923739) (lf 32439015923739)) (node (lf 9445746397716005191888) (lf 1130514568150859812) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3506485) (lf 8560181067388035842110) (lf 3506485) (lf 3506485))) (node (node (lf 1220629) (lf 7527109337371195686940) (lf 1220629) (lf 1220629)) (node (lf 918844288368394372) (lf 126456723128422) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 860263) (lf 1130525566220091472) (lf 860263) (lf 860263)) (lf 3457381)) (node (node (lf 4228112407) (lf 102266124976186) (lf 4228112407) (lf 4228112407)) (node (lf 1495239061920104516) (lf 1026940568519524436) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007251) (lf 1071957876316946452) (lf 2007251) (lf 2007251)) (lf 981870486713761803)) (node (node (lf 162734700544036) (lf 981894675969933364) (lf 162734700544036) (lf 162734700544036)) (node (lf 1531287650685190164) (lf 1117019159479009382) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 1941725) (lf 1044953871544025120) (lf 1941725) (lf 1941725)) (lf 125352782102539))) (node (node (node (lf 1269899) (lf 125351037141016) (lf 1269899) (lf 1269899)) (node (lf 12953559197) (lf 1026922978078392378) (lf 12953559197) (lf 12953559197)) (node (lf 15504007331) (lf 1130507971483648042) (lf 15504007331) (lf 15504007331)) (node (lf 3342661) (lf 8560289163674697580624) (lf 3342661) (lf 3342661))) (node (node (lf 10256777031044682629126) (lf 900805693018800156) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 126457663250626) (lf 1008916274136924232) (lf 126457663250626) (lf 126457663250626)) (node (lf 136355080093896) (lf 5682263784414951669772) (lf 136355080093896) (lf 136355080093896)) (lf 3441009)) (node (node (lf 53328528777241) (lf 109962706370632) (lf 53328528777241) (lf 53328528777241)) (node (lf 7449731147) (lf 136347495776340) (lf 7449731147) (lf 7449731147)) (node (lf 2040053) (lf 999917874464931860) (lf 2040053) (lf 2040053)) (lf 12885327883)) (node (node (lf 846771849111306380) (lf 119852807913524) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12765696389844703002650) (lf 1130488178797658132) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3227907) (lf 972891879727824932) (lf 3227907) (lf 3227907)) (lf 1116978477548142616)))) (node (node (node (node (lf 548899) (lf 7113965592) (lf 548899) (lf 548899)) (node (lf 1387172460461703204) (lf 1026943867054456884) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825498701911) (lf 1130525562327777302) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227927) (lf 936853188446388286) (lf 3227927) (lf 3227927))) (node (node (lf 1433745) (lf 1117019159478976536) (lf 1433745) (lf 1433745)) (node (lf 4765294659) (lf 12885606484) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 134706147819630) (lf 57731273252903) (lf 57731273252903)) (lf 3375445)) (node (node (lf 8043618171440365453450) (lf 9150566931048665137180) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 14027399365) (lf 1026932871938080844) (lf 14027399365) (lf 14027399365)) (node (lf 69826438324303) (lf 972865489837752332) (lf 69826438324303) (lf 69826438324303)) (lf 3441021)) (node (node (lf 11476967587) (lf 1117015864433901664) (lf 11476967587) (lf 11476967587)) (node (lf 6510223437) (lf 8456585302) (lf 6510223437) (lf 6510223437)) (node (lf 141303956185305) (lf 7231979443291280621590) (lf 141303956185305) (lf 141303956185305)) (lf 12885770251))) (node (node (node (lf 4630618117) (lf 112163071557656) (lf 4630618117) (lf 4630618117)) (node (lf 855785096216887446) (lf 105565599203386) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 193520556818464) (lf 1130496975696117792) (lf 193520556818464) (lf 193520556818464)) (node (lf 3244321) (lf 1071971072872398928) (lf 3244321) (lf 3244321))) (node (node (lf 3422724115) (lf 918820090991247388) (lf 3422724115) (lf 3422724115)) (node (lf 55531042054213) (lf 1026940574693621850) (lf 55531042054213) (lf 55531042054213)) (node (lf 135805726941351) (lf 1130525565549002822) (lf 135805726941351) (lf 135805726941351)) (lf 3244383)) (node (node (lf 8117414157133615939732) (lf 119858310889524) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 120410416455883) (lf 1026932873683042380) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 7674584206371291693076) (lf 974931) (lf 974931)) (lf 5637341195)) (node (node (lf 1026915284114751620) (lf 12885590068) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107603027) (lf 1026943868799320160) (lf 6107603027) (lf 6107603027)) (node (lf 25502367860) (lf 828752502127362080) (lf 25502367860) (lf 25502367860)) (lf 123151745466379))) (node (node (node (lf 13490069637) (lf 1117002666804314136) (lf 13490069637) (lf 13490069637)) (node (lf 105015911276715) (lf 1026922976333430842) (lf 105015911276715) (lf 105015911276715)) (node (lf 9445746397715736690848) (lf 1103509463061299236) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3440955) (lf 1044953873557291070) (lf 3440955) (lf 3440955))) (node (node (lf 46732801155093) (lf 837755299711893532) (lf 46732801155093) (lf 46732801155093)) (node (lf 1630279) (lf 918844280784126024) (lf 1630279) (lf 1630279)) (node (lf 7047258185) (lf 134705074339934) (lf 7047258185) (lf 7047258185)) (lf 3408231)) (node (node (lf 10805829783) (lf 12886310996) (lf 10805829783) (lf 10805829783)) (node (lf 8707854109071898132676) (lf 119855223881812) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023603) (lf 972881983049285652) (lf 2023603) (lf 2023603)) (lf 85770362912779)) (node (node (lf 1342130965958639626) (lf 1117002666804314164) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 12618104422856248672326) (lf 138001460928574) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 69826975227967) (lf 855785095276511268) (lf 69826975227967) (lf 69826975227967)) (lf 136347495776267))) (node (node (node (lf 42333143932933) (lf 8456405016) (lf 42333143932933) (lf 42333143932933)) (node (lf 174826577149982) (lf 102263037968442) (lf 174826577149982) (lf 174826577149982)) (node (lf 13134604255219359170596) (lf 1130517867088445482) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3260743) (lf 1071984269159415912) (lf 3260743) (lf 3260743))) (node (node (lf 153933305790484) (lf 918820091528314908) (lf 153933305790484) (lf 153933305790484)) (node (lf 57729796874311) (lf 1117002666804428872) (lf 57729796874311) (lf 57729796874311)) (node (lf 58830516477995) (lf 6272559594774731063308) (lf 58830516477995) (lf 58830516477995)) (lf 3391859)) (node (node (lf 106113677910173) (lf 1117004869317623884) (lf 106113677910173) (lf 106113677910173)) (node (lf 14027448523) (lf 1026940568519524438) (lf 14027448523) (lf 14027448523)) (node (lf 8121147495) (lf 5903651740395191353366) (lf 8121147495) (lf 8121147495)) (lf 119852807651339)) (node (node (lf 8707709974640019669132) (lf 7114227764) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122610245066955) (lf 1130496974890811412) (lf 122610245066955) (lf 122610245066955)) (node (lf 3482023) (lf 891813892429758502) (lf 3482023) (lf 3482023)) (lf 12886310936)))) (node (node (node (node (lf 1335429) (lf 900822184887795736) (lf 1335429) (lf 1335429)) (node (lf 12819308723) (lf 123153758814260) (lf 12819308723) (lf 12819308723)) (node (lf 105785658228184424664121374) (lf 1130494776270176282) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3490073) (lf 936856486981271620) (lf 3490073) (lf 3490073))) (node (node (lf 1695883) (lf 136347898544152) (lf 1695883) (lf 1695883)) (node (lf 13624713411) (lf 126456722931796) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777123) (lf 1130514569895690302) (lf 131407277777123) (lf 131407277777123)) (lf 3490133)) (node (node (lf 18143888236557) (lf 1008892086894460956) (lf 18143888236557) (lf 18143888236557)) (node (lf 128107668971721) (lf 112158642438220) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407076245678) (lf 855785093665898508) (lf 131407076245678) (lf 131407076245678)) (lf 3359103)) (node (node (lf 12013854883) (lf 136350985551978) (lf 12013854883) (lf 12013854883)) (node (lf 123709085573325) (lf 1008926171754922074) (lf 123709085573325) (lf 123709085573325)) (node (lf 9445854497302812360920) (lf 8560145016600784257046) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 109958276907019))) (node (node (node (lf 1220741) (lf 123158187999256) (lf 1220741) (lf 1220741)) (node (lf 1107989974287171734) (lf 105565599383610) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 123710025179297) (lf 1130514567882424352) (lf 123710025179297) (lf 123710025179297)) (node (lf 3408169) (lf 1071978769453793374) (lf 3408169) (lf 3408169))) (node (node (lf 12013707411) (lf 1008892084880834588) (lf 12013707411) (lf 12013707411)) (node (lf 97926681079912863791333380) (lf 119859653361754) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076843046387410583718) (lf 936859781019861066) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408225)) (node (node (lf 1302559) (lf 11543593012) (lf 1302559) (lf 1302559)) (node (lf 981897982156300426) (lf 1117004866230616140) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 1007667) (lf 7674593213570546450452) (lf 1007667) (lf 1007667)) (lf 9329000472)) (node (node (lf 1324114368157466630) (lf 125357211287604) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 6107586579) (lf 1117015860944126048) (lf 6107586579) (lf 6107586579)) (node (lf 2056381) (lf 882806692772347936) (lf 2056381) (lf 2056381)) (lf 119853881704459))) (node (node (node (lf 1638532) (lf 981896874993221656) (lf 1638532) (lf 1638532)) (node (lf 9224227824150620029082) (lf 1008908577555529786) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7181475939) (lf 138001058676774) (lf 7181475939) (lf 7181475939)) (node (lf 3244351) (lf 8781587036667273412678) (lf 3244351) (lf 3244351))) (node (node (lf 10470203538) (lf 105563585953820) (lf 10470203538) (lf 10470203538)) (node (lf 98531217785703672605851654) (lf 109956934828104) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 991337) (lf 138004280311912) (lf 991337) (lf 991337)) (lf 3391851)) (node (node (lf 12819095707) (lf 125357211877476) (lf 12819095707) (lf 12819095707)) (node (lf 8707854109071898083468) (lf 1117015860944044116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 972885281584218132) (lf 1859795) (lf 1859795)) (lf 11543592971)) (node (node (lf 102815948431523) (lf 981896874993221684) (lf 102815948431523) (lf 102815948431523)) (node (lf 15034163400) (lf 1130488178260787212) (lf 15034163400) (lf 15034163400)) (node (lf 14093884496544902398014) (lf 7231979450987862016036) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 837755296490422296))) (node (node (node (lf 95118293082253) (lf 136347495612440) (lf 95118293082253) (lf 95118293082253)) (node (lf 12953575599) (lf 109964048384072) (lf 12953575599) (lf 12953575599)) (node (lf 130307766132933) (lf 138001461477438) (lf 130307766132933) (lf 130307766132933)) (lf 3457353)) (node (node (lf 85231410240267290920763402) (lf 1008892084881096732) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1477237857751474244) (lf 981894677043822664) (lf 1477237857751474244) (lf 1477237857751474244)) (node (lf 13355992207350703931434) (lf 7305577262904345001996) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3375481)) (node (node (lf 123705863938193) (lf 126455380754516) (lf 123705863938193) (lf 123705863938193)) (node (lf 13893198023) (lf 1026943867054456918) (lf 13893198023) (lf 13893198023)) (node (lf 7986798679) (lf 6125039690877872898070) (lf 7986798679) (lf 7986798679)) (lf 136347495333899)) (node (node (lf 16040452267) (lf 123151745466420) (lf 16040452267) (lf 16040452267)) (node (lf 9224371956933029675162) (lf 1130514567077117972) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195149) (lf 999900283486847014) (lf 3195149) (lf 3195149)) (lf 125355869110296)))) (node (node (node (node (lf 1597579) (lf 981886979388424216) (lf 1597579) (lf 1597579)) (node (lf 12819308695) (lf 125352782102580) (lf 12819308695) (lf 12819308695)) (node (lf 1008928926708908190) (lf 1130512368456482842) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3293467) (lf 999907981276201030) (lf 3293467) (lf 3293467))) (node (node (lf 927837191354318986) (lf 918828892453175324) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 14161600707) (lf 119859653066838) (lf 14161600707) (lf 14161600707)) (node (lf 131407277777063) (lf 1130534361105285182) (lf 131407277777063) (lf 131407277777063)) (lf 3490135)) (node (node (lf 1279039888305635340) (lf 85770363551772) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 8560262142083443769540) (lf 1117004865827684428) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 909393) (lf 8560145011103226118156) (lf 909393) (lf 909393)) (lf 3473791)) (node (node (lf 8338730055520019054755) (lf 900822184887795764) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 123709085556881) (lf 1035947768177016922) (lf 123709085556881) (lf 123709085556881)) (node (lf 9445854496202495295672) (lf 8560226081394077073430) (lf 9445854496202495295672) (lf 9445854496202495295672)) (lf 112158642372619))) (node (node (node (lf 11074117765) (lf 136352327729176) (lf 11074117765) (lf 11074117765)) (node (lf 1531963) (lf 900822185693216826) (lf 1531963) (lf 1531963)) (node (lf 123709890896033) (lf 1130525562998865952) (lf 123709890896033) (lf 123709890896033)) (node (lf 3375413) (lf 972885284402790462) (lf 3375413) (lf 3375413))) (node (node (lf 14161207443) (lf 1116978477548339228) (lf 14161207443) (lf 14161207443)) (node (lf 112713432342661) (lf 1035953271506518116) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047274597) (lf 1130525565817438282) (lf 7047274597) (lf 7047274597)) (lf 3539297)) (node (node (lf 6375612447) (lf 900822191598796858) (lf 6375612447) (lf 6375612447)) (node (lf 44535388921925) (lf 7114244180) (lf 44535388921925) (lf 44535388921925)) (node (lf 111830139851395718072385586) (lf 891813891221798932) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 85765396856843)) (node (node (lf 319525) (lf 12885934132) (lf 319525) (lf 319525)) (node (lf 46734814781461) (lf 1035953267077333092) (lf 46734814781461) (lf 46734814781461)) (node (lf 2105533) (lf 972881983854592032) (lf 2105533) (lf 2105533)) (lf 1117015860944044039))) (node (node (node (lf 221195) (lf 1117004865827602456) (lf 221195) (lf 221195)) (node (lf 12953559227) (lf 8486484160886587736122) (lf 12953559227) (lf 12953559227)) (node (lf 15504023779) (lf 1130517866820010022) (lf 15504023779) (lf 15504023779)) (node (lf 3547567) (lf 1044953874362597450) (lf 3547567) (lf 3547567))) (node (node (lf 1237015) (lf 105563586117660) (lf 1237015) (lf 1237015)) (node (lf 113263121064130) (lf 109958277005384) (lf 113263121064130) (lf 113263121064130)) (node (lf 136904835915977) (lf 1130534363252768862) (lf 136904835915977) (lf 136904835915977)) (lf 3539307)) (node (node (lf 14966841503) (lf 109962706190408) (lf 14966841503) (lf 14966841503)) (node (lf 6376005711) (lf 125352782102612) (lf 6376005711) (lf 6376005711)) (node (lf 991349) (lf 7674755343157132083220) (lf 991349) (lf 991349)) (lf 136350985707640)) (node (node (lf 837764100167843978) (lf 112157300195380) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1794139) (lf 1130507969470382092) (lf 1794139) (lf 1794139)) (node (lf 17248821441) (lf 8560145024297365651492) (lf 17248821441) (lf 17248821441)) (lf 1008892084880637976))) (node (node (node (lf 112710479093893) (lf 119855223881752) (lf 112710479093893) (lf 112710479093893)) (node (lf 864796144299262110) (lf 112163071623244) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 9003074085041039229124) (lf 138002669437008) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3375437)) (node (node (lf 102814874558611) (lf 1116978477548601372) (lf 102814874558611) (lf 102814874558611)) (node (lf 13490512069) (lf 1008916276150272072) (lf 13490512069) (lf 13490512069)) (node (lf 15906480301) (lf 8191020978444014092300) (lf 15906480301) (lf 15906480301)) (lf 3473785)) (node (node (lf 1008894837821505680) (lf 126455380754518) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 16040714439) (lf 1035953265466703958) (lf 16040714439) (lf 16040714439)) (node (lf 2039929) (lf 828753600967917590) (lf 2039929) (lf 2039929)) (lf 981886979388424203)) (node (node (lf 1071961176664260774) (lf 136347495612468) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14832853197) (lf 1103509461987557396) (lf 14832853197) (lf 14832853197)) (node (lf 3162383) (lf 972881984257245222) (lf 3162383) (lf 3162383)) (lf 109955995041816))))))
set_option maxRecDepth 524288 in
private def p23710 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1936386864c8e6f3d947ae470b8e1a1c2c2d7419983322f9c01b8051011e029c7a08733984a147c616468d806e3a5a308c68d0cba17f20d1c04301b106660cc80c70fca16dc2da813318fa3c620ccc9bb183608ec0cc880f144e068c60a8f59185616dc2d881bf0c22305a0cccc1b0b6e16c40cc81a3182a06fc0e28c171856184610e828b014a309c0e7c31d00b1068e60d80c71eae3da20ccc5a10b5a209c0d18c17037e30540cc826b1ed1068e39a85ad0e6e1ccc60d80c7044608746018c1d028e3cf430886e10c763da460a81a3039e30647b5c19503e607827b4c5b70b623da474b828a9ed3031c2db85b5007e04cc47ec7e5101e27bc06688bc8fcb1f9406580cf11f91f9643580d10fc93d9e214841c8b07160c7b2c5af0df21c343854f63802a00d409a810e9e173c2c0b64f618dc218127afc08d1e4d17c62f8869687530ea42174f5d8ada160a7adc71b0d471c343514f598a8615442d984bd09a6120450d4f5797ce0a0c60980eb043e300a37dc6fd0df53d5630380889ea71a7c35e87208d231c343484f518aca080c1084f4f8aaa152411c45d78aea103c2eb4f4d8406083a7a5cc9706ce327a7a4c3750a293d1e60c84ed18413d1601c8f3e9e870e0428a4f41806e3cfa5f5c1fd0a292f660c681aa97af2f645f58bd5022a2f5a5f5c11b022e2f9a5eccbeb182604645ec41998aca066279fc051012214520ccc20303313cf607180b1015a2f9a75cc0391d713cee18180588c671bd43194f39831213b40e74f378a3e317a79ac04901123c140734199841e0664124464b8e32192a799c0a90882060a798c42718e517de38385f69d0b14fc2d78e850dd93cbe2f985d69e5b157c2f98eea9e5739dc3604f1588de14fc78a86c09e531c1c31c4f1382f20a32671c139022e02240398cdb8bfe1c142fa4c8780a631f62db85b5006a00dc09945ed8ce202242f6860898f7180c0444c6581120b5c3018c5b8dea19b2618c04b009a316a603c5ab084d17a666d8f1f1e26087463281c1043a07e42db85b10b5a01842f4828d04fe08b4046813702be055c6038c3119c603ac028803717e51d660588f028bd3070466d821d1e3e07e42d6815104fe08b42f4460f80723a4a2f4cc071e520504058804900c21d6463e809f06b2022430185e90c1e039c28f8c7f06e60dc464383cd18f531f6054851f18fd1d66035875909da31f2794cc1b1dea3c6c00a817500a13c9e01b80509e073c0c0444f238dea183a671cc071836012405880e319c63c1630786f50c053c0e3028eaf01c53b6602f80611831182e382860a99b700d466d4ce3980e321c024836d01111876370861c99b707e410e80510b6e16c42d6808d01463c120e0ced91e4e31447818f2318c60704671803500aa0c7466d4f279e0600fc79180509e073c7c7814f258e0e186a78fc5b70b6616b40f681f100d207d478f4f239e0616dc2d985ad0116023c05081ed1e4307c478fc18f03c119a638286689e3b1c1c3004f0b81123c2c3154f1b8b5a16ac086c06702193c6605080509e2f055c77a46358c221b8431a4f0399223c0c0d68c51037e08746314f158e321bb2789c5ad036701a40d94f118e361b5e38686d6836707d40ee41ad835a005c0d94f0f8626015a786c06701760442785c7050bfd3c263008088996b16ac1b48365196a3adc6604f038b6615442a18cdb1e06015c18e831308fd3c1e0fc86e9831a06f22f7c5ef0dd13c16146827e9e0716cc2a88543007200ec2424f018ada175477fce790b013bf614a82e29df7006401281aa9df300ec1874ef78ae61c5e2ea85f38e2e17cc384c7090b5d3bd62d685ab1de7019c0884ed9843a32420ccced90c95065e0cb81990ab917c62f887009de3059c2174eef80f20d5a776c0f502393bae2b68eda8c831c343204ee98ac60eb41e14ee78aee0b441e74ee5813a1092771c57b0ace177411d859a9dc3064c0134edf885a3b76348870d0d6d3b6e2d185d69db31c6431f4ea78422190e2d78ea70c8516162af85849daf0b4472d46f18de214fa76ac6250d271bf434946178be2185a769c68f0d431c643504ed182f2114234dc7190d353b3e2d6825704b2082c0ed4ecd8c4a3b2e37e86429d93101c03c817702613b1e13385cc9d8b07cc0ed4ec38b46174c29187170e321b8a1d4c6fb0dfa1ae21d1c3a301220ea2760c563075a0f0275fc01500460b1a75ec191031e3ad275dc2571d6a01a40c781f503b53ae618e80569d6f01ac1bb829d0675096e2d6826104b53ad62d6825a9d6709942e64eb18122026c0bf4eaf8dc21842756c097004d3aae2b084731d5316bc3628ea78dfa1c3a0c9c19103261572752c37705bd3a8e0548ea18632014a74fc0a5029e05f274ec381013d3a6e2bc859c9d3302940a7817e9d2f029402846ad8e0a1ab274ac0b301a9061620183568303061404681809d270c6c02a459f8ace167a748c31500a91116222843f0b9910861b983a7011a108a20ec4210136107221cc15308720dcc211430f814e0c3c0294e8f880e09a42e64e8d880e1732745c5a7064a3a261f28e878b5e1a84742c7190e113a0e2d3832509e93a0637c86c38e1a1b0a73fc4030b9939f62d3832507d539ee05c80c3025d0e861cc83a1013d39e637b8e778e321c5a73ac0c3021539ce2d3840b07620f922c0c55f0b0139c61c68391164d) (q (ReplayFast.packedGroup 6 0x319c00981de8827327c1f1c51d1939077e05385b70b6616b418d860f00aa005c01a81f103bd0c9e64f851f1931073662c81d3039907fe0fb851883a70e047b88c06839b16c42db828b19360f840e68bfd014e16dc2d585b312a607a40e1860f19390736619813900be012c64d83650112181437086b107c2140c2d88bcf0b6a16ac2d08c99089a10ac5cb84150aea1c5a0bfc17f039a07fc0e9424387c63a120ffc1ff0b5610e479b85ab08723eb45f141d3839a074c62e8fad0825074e0e681d3198e01a42db85b30b5a29a40478fad03e23e2c0ef41ff9f5a090a0e9c1cd02fe074c21181ff18a631844b583270c0e3e62211c1cd0aaa15247d241ff82fe07340e981cd06ce108c051806502fe07fc2d585ad013e143c12284ed12d6181c530450f9efe0dc44b54423809607340bf814300be3d3c1938f7f014a25ac1b88c870111074e2db85ab0b6616b47b08cdf1f5a0f840f48942839b05fc2db85550a9216c414581cd03a631740258ab71efa32fa0e9c1cd0aaa15247be81d28487090c63141d383a63eba0eec5ab0b5a28cc51b83e109da337a0e6c5b10b6e0a2c0bf81430b56073462e8cc100962f4455b8cbf03ba30dc02f85b70b6a16ac5f0813114d2045c04e88e311be108c28784291e152ade61b8cc10286017c2db85b50b5616b465a85d101122adc51d85ff01ea1c14471862b18fa04c40b680a1085632e47508cba97a333042d885b7051616b46368245146e141c51d41cd82fe07340e98c310b562f442138c6306e63cda5e8c5ab17a2077621380690b5a02741b981dd03c62f8e28f81bf18952f462d58bd1084d014e21480a1006a05b408980850736014a5e8c0690b5a02740ee81e3048706fc62841d382fe3e842d885b7051616d40988a69011e090c2db85b50262310461f81d31e4e2f5a121c5ab0b4216b45f2894117a2090c5f14be58b56337c74b8be4986316ac7c88a6980d216dc2d985ad1e4207724a0c5ab1f0107360bf814300be07fc7d7894100ca028404f837306fa30c4607824514d23eac30087070c7207340c481d118c525060bf85b10b6e0a2c2da85b30b5a07b40988f83128129a65348ca89297091402f8fa6928316ac2d085ad18ea2f3461788c397ba090e08b88d91186238c12188de82ff16cc2db817f00d207dc2d681dd03c2063c0f880171e31104e0df8c4682ff3dcc0a1805f02fe3174636804b031209146378cc7070f31b42db85b50b5616cc2d681ed17c2250c0e6894b0c721c1c3008089082632fc21c8cb906a60d744a08ca5070e0d1449f82ff194131be63682450b6e16ac2d8828b1f1a251e2d585ad146628ec7bd8cbe82ff16ac6378fb1087205fc7d083268c0f0f8401a8ea30b5610e46684327848a050c02f85b70b5616cc2d681ed12861d4c4a383e1064e181c630417f81523cc40bf844118e13ec663783750b56109c7d74c1b8286017c2d58bdd185e045c0b688df11b218c41938c1a9f5f16c42db828b1f423e3e2db85b50b6616b40f681311f0616ac5ee8c2f18e63a5e08b83e111b1331e01a8e9698df3e3c4b5cfa10b6e16d42d585b30b5a07b41a9896b048a3ec46378faf198d3ec62db85b303da16ac2d68be31f5f0f844a14c6f8b5a0d044a0496b8b6e16cc0f685ab17ba31cc63783e1068225aa7d6c0391d2d3c767d58f1d198d3eae1ad80889f5316c42da844d0b5630bc6398c6f07c210ac55646078312181c0444fa78c7207327d2c14f04713dfe7bf8c729f470dcc04f4f8b802e01422e7c03500a9090e12183e30b9e3e2a7cdcc9b186616d42d585b1089a32642158b949d3f3cc474f4f479e8e0662798cc7d1d2d3a6600a8e96990f16ac30286e10d623cc46368c7506ce306463385d107c23dfc20b84291d3231c41838c869eff31d42a8854918d612ec7cd8f7e9f4300d478c4f9f86b20d8c2588c949f3b0dec7c94f9b98ea12446294f998b5616b412285d114c90ca614983289f2f011406a4f058cd619ee383867a866f01ac19b4ccd81123c140724c5f8b560cee035833a94d332e466684ed14d1074631c81d094d30b3c2a885490b5a29a462f44b183f612c20e8c24500be07427cac3811f2707ec28a4f91813a109a7c7c5ab1f1b0e042134a69897612445344f8b89d63a1264fc1c1193d3e2604485ff0e0a17d403a4c0f98de147c63a4c098b5a01a40fb81e1004a16ac1bd833a97fb0dd40fb8514816330246358c950162091407d46098c1202220e8c4ed03a103de6078bfd17c602c408c80f69e8f3d1c616432989da0cb20e9c5ab0ba20f84488400f848a003400780fb0652074a7c3c0890c0a1b8432c826e9f0b17fc0444f83848a24f27c0c5d107c22ada1e5c3cb07923a127bfc5ab18ce31b42e883e117453df60ae82388ddf1c34377853e9ef710445184f79852a0b1a7bbc04301a53dd6122826e9ee7026c7b8c0990a293dbe302808899b7336c03844b18962146265ac36d19693c761b280888c7b00440448f1d0bc9181e30381cd0d6618f27b6c0e902b608c27b5c0b31ed13d867b08c2c9ed305740744f61848a31d24d0c0cd019626827aec0b31ead199637a86649eb3063c0f64f57829e03a2338c65d0ce1336e66d80888fcb01a43f24f41848a073279ec3b108160f9a613c40b175d307603081cc98373d840444c038abe3d725f3cef5016a04d23f2c5ad1ed5) (ReplayFast.packedGroup 6 0xd1403946a9814e3a4a008ceaf00211a7e2ca83da8d3b0f34073469780720142342c48f03d70a3c16b41e783d617240f346818042036a14dc29b0532157233ec5f30ba519e628786778c0a10b233acf5f01d119b605980e8846f1654273422f845e153c11b466780ba3e22331c5a31e5d197e0308f408653018c194465d8b463cb232dc5ad1d7502c609d80b08cb3010c0d546578b463c0227cc5a509f113d62d284f489ef169427b44f38b4a13ca278c5a509e10fb62d383ec87d3169c1f443e58b4e0f92238c56108e101d602e807481f3017c07c40fb80be03ea16bc04d05ad01c602e807085ab013416a42d9809a0b620dbc04b036d039e02480e681cb0124072432b80c60caa039c05d00e519561c783468427159410942118aca084210ac56504290f1e2b183c6878b158c1e243c38ac60f0a107c565041d0cb6031832c8ba7168c2e943eb8b4e0faa1f3c5a707cd092e2d4824a849316a412445878abe161a1e0c563078117562d185d48bb3168c2ec44738ac211ca236c56108d911be2b0846e8ca71bf437846498dfa1b4231cc6fd0d3918c637e86748c531bf436246278e1a1a02311c70d0c45121637a84848c3f1c147c244818e0a120230dc65f0ca5186632f86488c1f197c31446078cbe1862302c6bd0d75180e35e86a88c031af434f45ff8d7a1a5a2f5c6bd0cf1179e35e86268bcb1bac36d45e38dd61b4a2ebc6eb0d09173e37586768b5f1bac36344878e32121a2d0c7190da9167638c86cc8b37197433345998dc21ac22cbc6e10c61120e38384828a871c1c331453f8e2a16ba287c7130b5d13be38885ae89db1c3c2d744b18de614fa243c6ed0a7d00462f58010890b179c00844838bca0042240c5e3002111fe122814304dd104e2b28f4c87f7169c79e43f98b46175a1fbc0691d890fd62b38e9a866701ac199408780ca021a1f1c56909010cd60358334867301ac19c41e180d207820edc06903b5095e2d682568797159c2cb43878b560fda1b2c5ab07f10c9e2d583fa861f16ac1fa408580ca0212181c56908fd09762b4848684b315a424142558ad21212123c5670b31077e2b3859c83bb159c2cd41d38b5a09720e8c5ad04b107362d682548333019c73a410b80ce042a084c0670211043e033810e830f0a74752412d814e183a095c12d0b9604aa0bfc441030105f67918656822310dc07bc1530849038e758842481131acc32d40538cba19f2007c00f00ce16ac2d68053029a3a640884053801e038c04485b70b6a014478c808d00a5038e05a8f5f1de902c605680eb01c5022601b80670b6e16d42d585ad1ec5014e09a8f1a801f05fc3f2800f1e8e07ec7a281fb182a144c0e2849f1855003e007817f00a602943f28c970b6e16d42d98fad00a207a401b803518fa00ec5fa8bdf0112324a007c0530aaa152400780b11d3e08ca058c0a50b6a150c2a485b100b2014463e818102fa08f41e981530b2e0c6c223400f80a602940e6824502fe1f940a185b70b6616b47d6805103d200dc01a8c7d001e3dd432a870701622fdc5f08119113502c60e88c51030e252a007c17f00a602942d885b7050e014401a8037002e016417485b30fca3eb40f481cd048a050c76c81fb033206f40e9848904463d0c7ba86570cb6196437a86b30dc219b430f863b01ee003c6238187070d003e0a1800f06ca0f8416b80b0839b014c0bf87e5014a31b42db85b50b663eb402881e9006e00d463e803b17de2f74634808986aa04641a1889e80a705fc3f28ed90b6e16cc0298c9718ce022464f84ed039a029c0ee8055006e00e401a8c7d03d22f5c45241dd993e0c6c1f141cd80a6325c0bf87e51db20c9c044c1fb1e923e7c61981390fca066464a804d0112181437086b118ce2f3c2d885b50b5616842d68c991f260e042268c9b07c210ac7cd8a5b082a13bc12383ca80a716c42db828b02fe1f942d6805318da091451d8a37128e3e542838cc080a705fc2d885b70516073420980530606019412281df014e1f942db85430b5615442d9830f00aa0c6c23f81dd087207a4043839b083910e60c681b086071f942db85b303da16b47c141af831a06ba029c0a70b6216dc14587e518ea014c18185cf185e2f342db85b50b5616842d681311185014e3f28c2f128231cc1b381431db216ac635804d011217fc382862b08720194029841c887301344a08c730b6e16d42d581311ece306a209c17f0b6216dc14587e5039a303c12281df082601442d58423811a024421344139f52077612281dc839b05fc0fd8f490399077e2da85ab0b6616b401b803518fa00ec5eb83551196233c19288c6839b05fc0cc81fb0b6216dc14581430fca3b647c9809107023e3c7d481cd006a3c7430086030e0e1bd430d86390cda003c28987e503320734244849f03be0ba402a41df83be0b5c65485211965077e1b1835b1951074e2d68752839b16c42da844d0b5a01346358caf195230d4122842b0f0106661bf84b082ff06640bf8c171f5a06fc60a419982fe305c0cc81d3039a1cca0ccc17f0b6216dc1458c170332073605381bf038630543078c2a833330a46098c21033216d42d585b10b663094226842b155a0c945418fa106a505fe0bf81cd18b23eb40df8c42839b05fc64b805f186604e40e68f4b0826316402580890c021c1c31c8c9f064e029c18d8f3900aa))) (q (ReplayFast.packedGroup 6 0x14242838b029dff15f422f84b29603136426b8b009d2b00dc74a432b8ada3bfc2e9429185220cfc195449d893a3e3a1fbc19507ed228e05281ce806700cc178846b056d144e44c81a511451446288809d0a253fa6147835d068a00bc37986670bf2038462d82d49fcf016402b80911fcb006416f4fe3880e04d27b2cf650b0d3f861d783c0992f325c2194fdf87e6042a7eec1ab04a9342e08d81151a153f6e08d80729fb3117c1814fd78c3208527eacef508e53f4e0818fd1840a095a337c66f18b63abc63d800501c93f3e22f83e29f9b13a4273845f04a9338e02f8ce29b4704ec6d14fcb8ada174a7e4c4ff01060d5a7e3c29306553f1637c8641041d3ede1318fb69f8715ec11d8f369f8313f42e64fbf819e0f1a7decc4b0c6b3bd410740e7836e18d40734c5198a21ad225cc51509713eee33b8eda9f7314242e946778cee1c82630c26918c13ede2008103025d3ed612f828a9f6710042e64fb1819e3e9c7d7ce991ea13eae22f84b69f5310b434d86b49f4f033c7744fa5827a09ba7cfc2051f37098412b4f9982aa03a27c8c40102693dfe01a8f7e9e1f00ec7874f8f86fe0b827c4c09b0122060a746c2631d193e161f080fa9f070a942ae4f81808a0b2a7bfc0a100a93df60bd839f08993dee27785e509e1318e2f286a691f3097c63147e19ef63df43f080cf11f13df606580d110cd3dee40588b9019a27aa7bac5ad04be17327b8c56f0b013ace2ef8eb29ecf00dc02b4f6388ae11b27b0c52f0a623a727adc405089932560a88c949e9f10347a785390a5e07f62788f110ba507060e081fd0a253d3e2068c691e953d362e485c7026204bc01e80869e43117c7904c2987c60c0c0238c28985f141c22b8c2f09e13d2e20683e49e8f141422c84f09e8709a427f808303d93d0615c82c1004d190e2b286429e7b18a43734f398af23cde2ee82469e631c2c29a83c29e5f1a3c34d83d09e5b03347744f2189ba0c0a78ec3911d093c6e64b842e802300440584f1987361142258c4b11e2b17fc1e04f0b80ca006c00980671e0b03640994f018bfe12c277bc40706a529860638a609deb16bc3224ebb84ce01940338eba986330c429f46438c86104a76cc55f11853b1622b846e9d7710140bc813094c3157c28784ed0bfe2982758c32509e13a96268846e9d470c941f24ea1875e0f0a74fc32509ed3a761e18e9b84223a6630c86989d2f019400d801300ce03640954e93802600740d54e91876239f224bc4970ab93a162778e758bde148a693c4ef0b5e11b2690c5e509e5343e009801d036134364a584f2997f16a43854cbb997e32ec69381191a1932fe65f8da49a130e9c1a94d0784063a9a668c40d07cd17c62f883c2999b046c08a8d08979b2f342764cc7984a0f02660c55f0b021be4361870b0a6611ba65fcd210236341a65dc115022e33ca65cc1191a1d32d60f98195037932ce2d1850d1ded066e0cd819d0ab932be212808d074932a6782832c994b15cc2ea4ca182a6027a64fc3af07cd327622b847099370d0419f8cf499333d6c1f34c978c0a143a64ac06903ea027a649c0c11de5321e0248ccc98fb011c0134c7588ca31ce2be855c98e30dac24582d698df027404881bd002e0152636c4f318d709ac0e481cc98d3180c39086a70bca141c2788c678a5a174a631c271040a0732630c407010604d262ec4d709a2287262cc33f0859314e3478c519cee174a44fc26b113d312e22a846e988f16743604c37875a30da621c4551e29310620783f9085e30fe3028720986f0fe41e186930e3903762ee85cc81af037400a80d6986b141c2ea47cb8af60f2a3e4c5e517dd1e963e585a300c601843e48bef0bca1e94619c56309dd30c63078120985f11b4615c6290db10b362b284ee858b0b1400c82cc98530a5c1634c258bfe143a60dc5d706953056206842e9827168c3854c0f8d221b0c236853907810fb620883ec980f0eb434883c089eb1c242d084f497fb13bc2f284f697ef155c1f18303008e0a64163464f8c9e3b2c7a84bf58e020f0a5f7c50709e90a260bc828897cb09ac12b4bdf88022f7a5f1c691081e2f8635b842c97bf040c1c34bdd88c6009a5ebc51b0ba52f4620683e88e0317fc3808584979f017c0318781075e1a945e6c69307852ade2b6858494c31bec1e1852f0b09296e2318461004d28ee13085cc82e305dc0b8809e946f0e140b0844c92d70344090494b8bca13ba4a3c53f0a561612125c7090406192c12549438406092a4a0c06300ba229246fc06300c2226a465c5a50ac213ba463c6fb0db1230e7b28584914b0e3c1a4489f82c20a2244dc45709ed1e061d783ea8ea700540d547338b92172c1a7471987fe0c9a38ac29505f60b7a389c04101091c4602181b08e1f17dc335470d82a602a47d1460b8056012403880b10c1617d2038c11b00e11c1e2b481b08e0b101409a46fd82aa02ec084462d89fe0d520ccc3f10331113e048808f0a29112622785bd089105ae038862d02d51bd601d8e908de700bc1a280748de300f406c46ed86320162375c3df083d12b61b98424894f129c256855c85430a8414f855c8dc30a6c16346db86e60c641d346d5802a03a2369c35f0c3d1b4613f86cd84c6081475a46c784ea027a35ec15f0d7918b62fb862c8d8b0df417346bd83fa3a7235dc37d05c91ace01080d88d63) (q (ReplayFast.packedGroup 6 0x1d862008761128213ec03c50d984ae073407e80ff07ee432286acb4b21aa2d82778c40f1de1435e0b38f1aa1ab10347dc50d382ce0472868c5650c4a183c765853f0a6e0842839c40d20e5433e208840d16f9433675a825703ea076a2c1c55f0b05432e13581d09f8b14c47e24eeb840a09ec0e64be59dd603cc5f24f118a1a42547888ca49daf159c2d682050af615724bbc97b12be25dc76b8970a037406c0ed50c981d208e2863ce731681431628786031ce62d0a861c3b11681430684a8f1121713c567b18f150d913bbe2038eeea17f158c3854ea99d523d8a85ec0cf0785406e231901aa163186485850bb8562331a746c5ad1d1942e628685730ba542de1d78cc6a16b0ac460750b388222dda858c531041d42be07981d0a15b033440950ab8a82151425950a98392226a853c1bf19d93276068908f193942960e488f8a147081447c82710af608ec1fb8230a11b103c2e94e99875a3a625eec25d07c60b0c5ee5027870a325a77acef504290d3630286010bfe15d41d6840f204d01e613183ff211a0cbc0818761070e155c2ad865b04ae09541a682c3026201e464a50a18ab2196a84fc3d70795331e2b18cc69e0b158c84f850e8fb7033c3ed407980f23c1284fc5ff1f4d3a6e74d8fa6a13b31ac2ea509b8ada168c84347618802098c3b04f8385463e0a84ccfd70a7d425e27785e5212b116428684f0928325047ad870104c6040c782509384be08141388256928300840118940a1230344827508f8d921b2c30c85ff211e084a827cf61209d423e29e83c4a11b0eec0838386a117069462550898c8e18642ff853f0a6a0f12843c565118531d62d6820518e942162078f1aa107392472282eb1c7d42062d284571d5211ba7bdc5a508ae3dea83fc0d1179d28ee2d68a3aa0fb0dbc1d3507b88220f9283cc5750822198a83bc33b06de0d5a7ffcfff11b541d6011833aa0e7103c5b7507184ca0372837c6d90c523d8a836c55f0ac228727e6cfcd04b941ae010802303c2027419d50558132026c82a506981e6250a833c02300320362832c39109b2148a831c2bd182d41861ce809ea0bf159c2ed85cca0bb15c45c2505b81fa04c282cc5a920af159468347a78bfe1b22294c7a70a4e14a427b8c6307d51e9e3848bfd0d421e9a0cec19d031e0f8a82ac1e1004a0cea81dc9e7207627ba7b8c4c31ee1414e15e8f20a0a3055405d810aa09f16147f9c6f90c821a447f94e999d320f0a826c0a9074d3f167e28586a0532f2c5d285a3205140ee81d89f2a09713347b250498df2161a819c4db08be40ca5bdc41116f5411e06882149fb3136c7ec5045984a0f12821c391192d40a674390288ca703cc135865304023e6a820c6d7207f1b94291503d8722148a7dcc5731f7140ee61689e8a073115c31b50378d0640d60df8494a06715e425950318a122b0a817cd470a3e3502816c50916c140ae76582148fd3034406787e8a0530ebc7a5502787820f3c175842ca04b0ebc3c08ed30781408e06880cf0fb140865db840d17491ad635086b4a03f00640d840dd8ace037280ec09903052d962828b6489f3116428684f8a037063c12a501981a23ba280bc39b07a6111a80ac2bd04a9404e283865697eb15c45fa42bf857e0d5a808c5e50e3e1752807c2c303520952806c55f0ac627c2805c509194940260a6809ea00f0b0c1ab47df819e03443ef4bfd8b4a2ff239bc5a30e6d40162d190038ada3b62800c6f90b013ffe0b388389ffb03447fc4ffb918e2fba7fcc3c71fef3a6410a4195832a07cc0f04ff5816a036a76bc50d1dad3fbe2d28fee9fe70f0c7f8c53d0421092e2d4824a9fdf115c5fe4c318ac603446184fed8b463f6e2b688c29f9315c44614fbd987610ac6674f998b4616945144f85897e3ef2657c373195d3d3e0168074985b141c7a74c21828a3e12038c02b00e10fb61d883ec86530d8c194479f88021e7a148c35b0521307e0ac8fde983300ac7ed4c17880e3f22604c0bb1f311a0e25f8c4a81630124058410f80be16ac0318c211d6e307c0308c190fca305c6048c2d0aa21524341410d8b5616b40878023021a026c19d8157001d06660ac81988e031c040438f5b802e00644a0c1db013a0cd23d3c53907d51e7e08183648ec3040c3a5c3870ab63ad239ac05f00c2250a380c08f0122076c01283348d07124425d87a486930df438a411f89ea1c043b0805f00c61cd43cf85650b8e16ec02e894106921ef41c2868308a21f440b081790b461d2c29f860f023d1e5e128828a8e6b1d843c747018bae1d842b284ef0b461f42341c7610f3e1e9c341879707a61f3c39a87010f611a0e031805d071a0aac1a486830d263b043d847018ae21c047d34ea58eae13f43e1494b82f23d6a3b0c06300c2252c46f8bef0ec213f43e3494b8b4a15944a5479f8aca018c0308ea509f61e6c2d2894b17de1e7a752cea50aca1f0c2d2894b00c601845f787c69d4b3fb427f8ea50f353fb63ab8ea591be115c36c87758c5218da3b4c205046118de0d28ea489eb13d43b484ff0ea113d627a8fed0ee6018c02e83490cfe168431b44f59fda1dcc28f856100c601843ba85a509e93fb627e87508c6f237c3ba41c7838e312c36186369b4f008400a81b097b300e45ec4d0b8562327265ccd0b1972369a7f5c5770ae215d45e44f8f96062c142828b089607) (ReplayFast.packedGroup 6 0x148c1c2834f054e0f1406788368753040c4c241d983b214bc1d4900d0e96278450a8a27071e1694380474b9282098c297810307524034200876108123e64530874b1f323c6a798c091084929867cc89ef1f9627ca4a0c3a9142616948068ba2875314bc081909307511d2e0b08a61025d0ea62b283a91e622502380c70b0d6e040c2008263192e10b40b0840902621d2c38083649e6307642978f310ec13d6e2d185a517953cc64bc826302061024200820504ae433413580172276031c7ad838f085a1adc3488f309eb72ccc59b85a50a0e1c2c38d85d892830ea42b28bb70b4a1c2c38d852f176e040c1318761177610242838fd10bb11c0e1bc833483eb3ad412b81f5203519761558ec08753098c2978103224a10040ec876108121c0c4a0826b075219744bd494184c6040c87281d100d23b947674703957a040c20082630b46197413581d104ae156c10083271eb63a9c063913a8753159487f904f0e06031c30c913b026604bc0208161075225023b0c10308021d841b24e8b8b4a1c2a62cc1d1039213ca297c52f201a316450591131f9227d262cc52f18b227c40ec89e1142a40341d78a2722223a2a62cc52f201a31648148205218d3f2e28387091cee3f2a863c26303b214bc80690c72226143c2ff860322893a1e0798e87227d431e4e990f913e540a67f68a2898b3444c5d1cfc913ed2c5e50989d92226282628787090c0639dc2d090ea9187033c750452f83b214bc4c388c30aca251c28785ff075e0f0c06390b7054e1c242d08e770c06098c5048b17226e03cc1028c6c962f2c9c8758bba941342dc4a3850f0c0a2edc5e58b332052103462c48c3928e1594287860316ae2d9c58a8325218d14be5048b170aca436c5d1852f11852f865bd8ab09747159486d84ed0df63b2c66382a721362f84298856f1746117c4a04be1a1b6421a58bd09b169d28260ec8b17141112062408661056d2c5e5f08b169283161c4a0820ea283068412c50c588be09625f0cbe1196708141d785a70aca143c85b85ff0c060a9c1e180c718da03cc66883fb1cfa2e3a5f0c205075e169c2b2850f216e17fc30182a70786031c63680f317c131b6131914297c333441fd8b20962f08142d385650a1e180c58b83af04c62f841928e7d01e63ad40e48bfd0a5a14ec13190cd002e159427686fb0b023a9c25e80c7228244ba5f0d09b16512dee659850d08b231b258bd09b17712c4e5bd83e694132c4c50485a70aca098c58b8325218a159413184f6962f08142d3856516d215b4206850f0cc6180c135825701e60fec59f4b139412159458b85a70e1239dc589856d081a43ca504c5a70aca2c3428787090c0639dc2d08b5916aa098c875438b875e0aac1c5914b1fc20c943488a0917c1452e155838b07820d1c8a4c5d70d2925060d08940a28f3a1c64f514584c60ebc89f90b7078603cc15380c72287449432d90cd04aa005c8a0c5c7227544fe668878113c60c94514513d93a6279c81dc9ef064a40ea89dc12f0266028c04351398756331a89bccd10f022cdc1928bcaa26b0ebc73e501ba036076c899c017004a0b1a898c5a70b4a2e52897d1250cb60f8a639c56908be31ca86dc5a521b544b63818619041e14dc29888c299a30ebc668512b8a6e083a883c46308c2441a75ec263224a13ec18183e305763af4883503d93d240f44e14b4b8b4e16945a55007880e13ec03f9006a253101c27d801900fe0b0c83b51278a0e419286ad0d516d144962ac846321991c6606c910a83b3098c0ec810300f2439420384fb084a025c197837d0702448c38c82bb057a0b0c2a685570ab60eec0138eb507ee067425d84e6a1cb024c872512386e60cbc1a7407989f601e43cf4d0980ca01ac04580971a1144861d68cc6a23f019c884511da20e43de01083bd21ed446e10581cc83b313ec88d81d9057a0b0c15d8263040a424c47c8fdd01fa03fc1fb90c90afa441c273819ca23717848654fdd80ce007486641d989f63f740ec511981d208ba0ecd0cb0bc2101c27d907700ca01fc47c901b03b2441a7eec025003211847ee47718ee2441a88bc38f07222702504ca29081a282288ac4590a0a13ca889c5a70b4a2822888c40b13fd443e1bc8424a21b4434506840b14014436207840d13e9438e19290e2a217098c880825702a204ba7b2c55f1ec9442612b81d100d2082a883c2630416009c882c0ff2199082e105820d004d440e231819e9d4f15947535101825e04cc0518182928f169c2d28ba48e071c0c4a350ff8a6e14c48435077a0ee0d5287ec7090d4239f287dc297066943e619284f6a1ef15a42d6820b08c61572616c32518591d660248758a1eb103c2ba90f38a0e174a7f8cff107cd43c622c850d18da3292857c1c9215d43be26d81dea1db03cc12b50c984e2081486450eb8a0e0c9474190df09e20724135853903a203cc73e50a18606428412e50e99cee42e2873c4b7096a0dfc16f50e58132057c767505389f6414a865c56909f63a327a5c26b21b113de2d287090d4213bc2f2840d17a23d2c07985390a5e13dc33181c92195438e1d8841118d20f920c9c193035541ee1d8907aa1b315ec102826321b1438627d8fd8a1bf141c278852d0ba9437632285af0c6d436e2d185a7174d3f160638161025d33067e28cc0a16f169c85b4fd184d63f424a0c4bd04b1)))) (q (q (ReplayFast.packedGroup 6 0x412a736ce811d891c6673680790e32262a767cf01078916667b7859908291c668518718954315d41d8841119323b6a38cce6d0e3243641358aa09d7b03ac1e84ea984c600848824aa18ac22af4556907915411c6685187188e97141c3a54e6da14639b274dc0f3025d3a1e7958ec49cf3069449d42438e121a84385871b0aea0fe41fd824304d603cc1008256992f0e3c64b4c67881a158c3858e790e36319a73cc40d0e161c2438d86a10b42176466884f304d642ba736ce6d01e61c6473c895c98a315d42838c51085d39e64a8895307f6180c3908f4b07f139b638c82630ace08142bd819a9a4315843854cb38a0e4044636c45709e5316622b8c1b8a0e13ca5f1c50514491c6638c8bdf8802040c1318bdf064e43948874be18b4a331a5dcc5a51d5118d631a8ec48d7f181c35f4b97814a04d25cac4ef08ae34825bdc0cf10651ace00b86b2872b0e548304b218f022c6663184f0868f0c941a34b17814a01624ebc32505623f84812869501e617948548eb4930b0ac4890492f881610ba0cdc5ad219a3ad40108025077a066a43cc56121011d8600b802116411c061c683468753306c353434d825e1bc40984283819e3fe20ecc303008e06aa06ec3ad1e5d01e6141834d020601e40ec89ef0ec203744f984090e02141c25e84db09c240f44f690e90dc50a0e1a6810300f2098c0ec828309f63e645cb4283869a03761d4876103b210042d6826301ba177408190e5084a025c04e809106f23b3c7a683270506153412381dd09c20f5a3b8c5851cf217522c7c0a90306026c1d2452f81d610ba1a6c34d00f224ba1a6c34d00f2163c43c91290a5e13ec15e84e10606118c230877090f3163c03c826313d2285c2b18b168b1f0d342c782bd225213ec297826309c242841818067220d163e2978079227a158c86d8e8713090d361a6852e88431a84079913487171b5c73b90f0869b428c1a684db00f20e2c865858f136a24ec4d9840d126e144428389271cda10841c88e6487170d3403c82630716284c4f48a170ac621e21c5c92f071626b21a6c07912560d3427d84071a122c641538079216e24ba1a6c34d00f2275c4ec4b6d8d420f9a4ebc34d00f2274c1a6807913ae158c86d80790e12143c35085ff040a45121a6c07904c60d32504cbe31d810d3686d834d142e284c4f48a030ac628221a6d0db069a0e2e81d838b16da27321a6ca0d13ce271c2b1850f069a27d25b6c3250ac60ebc27b914b13a12c8606c913a96271a943498fe095ef0e445674941881e3ee203cc1d9214601e238cc1030802098c38c465ba27614b6020813280f301e41d4c10304c607642009125040a14b476b407980f2196c1d444778556331a1d4c477075215940ec8b13128126267a083029283436c38485a10a1e180c385871b04c608144a080f315ee2f844c44af795ee13dc2068cd1064a42e45884b1388ee01e41d481d904c608147ee8b19054e44a427d90db16262db45908b4e96db42dc4bd4b19a25213ec88383029627098c27d8205225e03cc7ee912921b6159458987090b422c64590d10706063b5c153913896332dec5a44b1384c608147ee840d0a1e180c88383e707563b5a57bc3fb164244d45a1447780f20ea40ec865b08ed26561e18fc51e35196e0ec857908be098c2b485ad040a3b5c32d894101fe265458985bb048e43641de821d054212da4cac45f1dae15e45fb85bb213d25de10e81cc8cb7098c1028fdd08be13ec89483030576447223bd0db0aca098c23b89410e16143c079871b0c06435432d8b3519662e9a32dccd1156511de131820509f644bc07990db0e16143c38d860321aa2acc668899883eb443c193407983b201e40fa85a509b6138425e83a90aca1c2c3728af70b4a159438586e50a0e148c1c7839114e501e60fa81d908ee01e41318103224a432c2c784fb09b6144427082051dae196c1d582550d760a9c2d28cc712ed258e2b98aea88ef07640fa84db09c20ea41318b950b4a15944a7870b0a1e1b94301896312d211dc4ca496399a2449c4b14af794fa2b1c23bc50520c907d658c8af704c6040c89281d909c2081476b81f5219a0eec23b801701b231b257bc1d909c2136c1d4856521b61c2c38d90d515ee03cc131912516da076258cc1d904c613ec54c8b1902062e5c2d18aca972f44941028ed70cb60eac12a82a7198d2c661d481d909b62a64270826316322e56079912516db098c10290cd1dae2ca6010802507792c662b28af7a1b61c2c28786e50c0626646688b9f15ee14248324a61858209624c6c0cf1d351c662ad852d8776433400b8718875307648518abd075215940ec82630b46263438587090e3616844c287610812141c2e985d90a5a09ac62c498584c62506102857b219a009487b48798b46076413184db0e16143c384871b0c06168443c8761081242e455d487992da43ac4c2474b8a0a2ed2380c40709f6098c85082bd0586342475e43a983b2428c081913101e615941d4850f0c061c043a5894114c22db4782887896273f6415c83bc94c30ebc73e83e708222c624a0cb29226a2e5a3a5cb45161a39f41d88b388e031594898850f0c062d545ca8bb9075e2c4a1d4c973157a13ec0819129131a44c42b2850f0c0613b4349870b0dca03cc033850707520ebc3c083210e02441c18182a7216d1c0620384fb097a) (q (ReplayFast.packedGroup 6 0x3cf62918f3d08d9426e61a908784d60a1a795d00b1e561a0a814c4570b5e1794814846ea08341042785081808e3b225ebc6b70e362f5c21650798bb60f4c1e54b958ac22e5232ac65522923b027d1c0a702be3e8a837c0a508a141b61b1829305a90a0614282810b991a760a4869c9d333a647a85065834a3e121d9c0ad07660f42830c26304ad413e2af8cbea09703d41fd42498406092281fc3ad079d40f62d48203090d17c62f88580a0771b0c36b8c4b205331b40d081c903d1406e22a871b0e3a1b0c3249036a02f100c80b40e581d60392316c0830c592dce2018b729297177c4a5500f89fe403a4c2c40113093f6e27e8fda94cb168c5324a6f8b4629ba809c56520d93aa62d68ea89fd301247f450118ac23c6a781c0491e0519be024866e81cb04ec072500d80723b8206ac0451d7e03527fcc0d11ea13bb60ea81d09d9b3bb47668f509fdf00ec02b4fed80ca01ac1aa46d18a9a153c062409584c6019c0348093012a1b4488f44af895e15727f5c26702f21c127f0c3af07893f762be84b69fb7118c0d383e2833b06740f04fd5811e40727e8c14d1de53f2e09a81311f9302d40d14fc5804e03fc88449819fd626027b6c40f0cf129be2d485a514dd29962d385a914c93d360a88c4103053d2e03380691d693c662df81349d9301ac7644985820226125f3c5cd17ce04c278ac42506c91ac6023830283b300bc35841918ab206440ec4ee782ae3bca3a9c0210ea53b2614b80268e6f157c39b4ead8672118414b825481cb02b40724ea9804a00842d58ef31e2e026c740cc5f001d39e67b682349cdb15948064e1783f206f2659c331069d2c8e20083bb02022c8c3818326964710045918387066a04047564c998a9a439a633c57d17ea1572631c0bf0ab93106047808d04fd2fd61038209004d2f960fd81bc8ee315b43b84bdf82b609fa5e0c3b108223b9a5d6c0831ded2ea62ad8230849715941254ba7900e10444024b9b808a03625a0c57b16812e66202905e96db02dc05c855c968308241184b3f82a209fa316c4070c592c8e200830e9597165470b49d780ee04c24c2c3bb070d26062b78b8a8d8f09cc3634947855e2ee23cfcfd5041d1d8671487198a3e38ca2b8c45709e1048e091856b80f2177c0bc826307f309c41454123840a0fe409190db1d010fe613181230206095c13583f88a0315c42c143f9899a15841fc873715950fe6266901312b90f9e2d185a516d1048e102812283371b0c81f4123824614047ad8263033609d438c84f71eb615841f389d7128d0f9e59b83f9163d09d61318103219a01e4202876083373d6c2b0826316822dac0cd83f91699066e5b38b6b168215d4131810304ae3ad413581c91965048e091819b04ea3d6c2b0826307ce2e345e583f917490f9e0cd827500f2177c0bc8f5b1d521584202826307ce15ac27b879f16822e6c577839b129610241a680f316da1c223cfcf5b0ac2098c1fc456b84ea261a275c5750b0a174a1f3c0790bbe2e445b58ba9075a2e6c585839b1296102444b9093145603cc1f38fa683372b244cd826303362ad428389830aea13aa1a8c5791731066e131810304ae09ec13e879e8247428c59181230af6098c2b0835107be159c0cd80f30ad50f9e76983e68ad701e4202856b21b209ac55089808ad70ebc2d385db0ac21c2485b86a1055e0f9c4c28b0886a3169c59f83f916d1048e591857b0ad60ebc5cd83df0ace01e4131819b01e603f409183510a0e2ddc53b4351875e2e6c4b441238bb610141e9839b202e2dcc1e58427024612f41bc83511e292e6e15784cf1e292e662ed83d312f7137c1e5456b84c62e642b5897b0a0e25c4275c41116ee174c079871b09d63ad25ccc3df0ace098c0cd80f312f6141c4b88b778aea10441d88c990ba52c8e8518b2296e7176c1e98f1884eb098c081825704e609d43cf4b23a1b209ec13e879f12a5261620490168f3f098c7ee807902063b2404f832f08321e7a4a3cb6721762cca38ccb73130a2c8a280c26300f210142d6850120bd1bde4a38b4d16e63c1443e44f7875e430a1cfc39f072e027a1fcc4110ded090e6318e7c80f30fe403c82431756169438c8b771759090e03c871907f2090c5e08bc30ada2d6c1318b81075a103c1028b9b09ee2e625cdc20504860fe403c8b5b17020eb45e187191782098c081840104ae09ac6208fc517e9090e12185a507f201e45cd9087213641725cdc55f1fb6287a4cac55f1f910fe610283f89323169487e46f78762143c83c860304d643b41f343f987f21bdc121909b13211bde1fc89308b0b3d4c1e844f78b0a1be437b86a31cee2f941f344eb83921b5c63643f9848615847f682430abe25ec1fc90db09d62e9c51484ed0d26230c44a44eb89a639e473643f99e5e090c2af83f921b6412a1fcc99904862a7413181031d6a0724200855f0b4a13b47f7869306420c9c3cf83ab08122652121c20517be1c6403c8f5b178a2eb45ae85631782098c385871b07f22e6c27b8c6709d6090c5c143f984c6040c12b826b07f22e0a5efc71917be263a797c10321252f7e38c85611eb6098c5ef899b132e261c22b84f70486260a5efc7190ac23d6c131810317be095c135899b0e161c6c1fc898297bf156c5ef4b778abe3f245bb4f018c220e4a1a8c2a706a13b5e8378c6c9cdb39b42c34e818ac2) (ReplayFast.packedGroup 6 0x2f467280ab047e0944679869d02fa3e920edc37b03c2041c19d40c5818a33b40df8ceb038633f475c8d00818b0d9c06281f303f233bc0ed8cf2818b031464d4367843e33dc00d800506b20dac1ae8d0319f607ec16cc0a7013d03164508cf3018a340424f8d03043e33dc1b581db19de0b6405e8ce500be05040248f8683b702f4672805f028201247aa808908fd0316079821f19ee02f400d8005097a03140fd836706b20d740ed4367817a087c07984bd018a12a4672814100be33dc02480ab0046005400d800517aa2f4c7b78eaf0d3a33fc1c08685084d0b6611f8194818b1b447f684b30aae031210fc023043e0dc41bf8cfb1a0633f416c82e3060a1bd216cc21f06e233ec67e837f1a060b74678851b0d3e340210fc02305b20b7a05ec0bd0313005407dc08f00a102f605e821f19e502f605d8ce7017a02ac010826b01f60d9c30e849707020dec0c48cfe892f03ec5ed8ced017e02f45ea8bd3094e125c0e18d00894f146407d418999f23084122818886cf03ec05d8ce702862f6c676804b00be02fc05e8bd517a63dbc1b3835d06b633dc67c84a705390d9e05d8ce70286017c5ed8ced00963dbc00d800506b2076e7c5809e8313076c67740fb9a0602ec673814304d62f6c676804b017a00840ed8cef0312091432f805f015618ec794861d1e1203ec1b5836707be33dc75b8cf883b707847cd81da9f17029c67d4c9b804206f2451c1bd095f12a425741d39f360fdc0e946858776319a337c00501d108de244848f1a020c7411b449b8cde0b52002c00519ee228c67e42d9860e33f2002cc9b01ce33ec1ae800519ca0554673805f026e126c676804b18f6316c0ab8cfc800b039c67d835d093633b4025813719fa00141e68cff02b2339c02f8c7b18b6326c0abc2e9063a0c4c680868519e900160738cfb06ba126c676804b026e02340028cf302ae339c02f8f8b18f6316c16c82e900b13e2e67e849b19da02347c5400581ce33ec1ae8cfd093633b404680051f17123c0e78d009937023402c4c7d860243f2003c00719f9228e04d808d060e3f9402a449b98fa023424d88a300b1126e0dc8d01038a33ac01c81b108be06ac77c849a98fb023404c8f8b0379228e18e8cfc8c670f3416c41b785260b5a073c6ed19f9002e67e88a31a02001e376849a800b051c024800518f63cd4319800b036d0016002800701cd318e05e8c628deb146c680421f843e33c235ec06118f50a6e14d8c7c852342b4026835b00c60a4463d813d027e04e46798cff19ce019c28f8d03089e1af230fc2630e090a461ad829318b60b5c244804d00c60a4467f813f0856187c34386f50a3e023c04885171a050a46148813b027233946048ce685230134031835b1e1219ec30f8cfd063a3ae467590a719ee326c2148f0f00b233d404680910dd60a42853c6bb094a429a64dc35b0d0e3c3c67a8c9b05d60e4a856c2eb19ea00ec17480568deb0d741c986f51935228e4518cfc9e070c6c02c4c498a3e340a622c51f19f52f6e1118cf087df0de41f748a1843a33c244cc1c3037e3404675851f025a33ea24dc52119f509263278248892f126c24b486f989231141a28bda8fe71fa443747d58faa1fcc45080cf11311fce06580cd12551f563f987d501a21faa6afc407069d355664d8d5486873c0c6af834319f53c0e1a2833f19f131c61478c70990f15a421c40ad815a3c0a47dc03d01b50036643866f001a0b523f1c7e311f6033c45d47e98fd242b44604191847206440d6513181820422897c1bd0471258e2ba8962985330a41624f15802e00941644d2381a23a9a65cccb91a452c661928b1907c9024e04b809300d6019c78a512b9dd2158c6124f7b8ac23dea747c4ff1d1d3fb62a785590965342627d8d09057a3fb27a5c2051e95449e0348067040a096a892c3fd064d447e045801300a1446e034806704c207425eec4fb17b930be27d830286a70d5c1a982a7064230ba884c2612212075c88d5109804e041c884479784c21e5c0f6511d84a61572889c9f1056227824c5c1a5131544460d288fea21f14ec1074eab8ad2159c27448ff88e61b2c30c912b1d5519a60bc844a8cc319a433048bf91fe033c45f4e878afa08e2729ce8718690fbe15183ef067533062668cc095972b2c729510783ae096a660c1a5198144162d384ec9b4313f41f14145828205146d05101885605b276dc5c70b9204c200ec025003a005c131911a8b0b15d42c28edaa1ff0ff4202810a928b171c2e581ec924725140d28922a1bf3a0414b800e9753158c2b288028bab13ec12e45278a9a2ea20fbc1f703c114962d285250bca13c486f85270be5149638f84ef0a4a175287ec37105c937266e48dd5037e37e26e4c1c50386372287cc01900a9348e67e8d23022e34a25dec4d71779064e01c8192977b13442638bbca1ef06f41128196a1db099c09850eb87be042a6b9c13d1ae543a6149836305ad17f60758cf08b370d1460c80330b3617f2376c0a70dd906ae01c81b10356439627e8302830702940a78182a1b3029c18d83a71efe0e8c1b78354a1ab176c22850cb88be136c1f150c7a202053c09750c3806e03621bbc0a503050a761bb829d05cd20ce419816711ad42e655e884102ce238a857c2970e0542a61b683610859428e2dd8fd8a14315ec12342a58aae0e1c19382a50e05))) (q (q (ReplayFast.packedGroup 6 0x694268866e8d7b134435e4bb98ac22ee2634cef921b1295626e8fce9203374c0df8df48fe7117c10f47e98fd21fcc48080cb13e526862838e8480872db402147fb9352234c0688a548c4b268463487fa8c43047431286211d961a847f84cb3814e3c0a45fccb3117e033406589f0996721b43f380d1102132866c58d7b08d6361264dc5630aca26ba64cc55903f13256707851f1c2918d610181a50c6931c60689056931315641048988846f0abc11b4c6f8dda0d5a634cc691192033c3eb4c6981a2032c40d42fd84aa0bf41f147e39a7636d40758d828c6715cc3f1436986d218ca591c575211919a60108b2287f3155c1fc412388d2048a1b1c3631f8d17b62a285ec829f177c334401f829e3cca009c01f002526062bf89809893176c80b4c4582aa3c32258c563096114a62d3852898430bac7f44c1f84c63f125edc26503e12f562b2912c97a7158c8444b23802a2c8a1fcc3b91931025613283f88027004c04a4bcd87fe32ca4c0c56d13012be61ff912295e72b9457c840f15e525160d681b1031e2512514c55f0aca282a021c0431dc1289e02481471ea917b62a585590aa217b250dc3850642357a509c509128233742f949fd881e3eea24ec079090313fc746443793fa28a42ba84371426103c24e445d88aa117424049ef88d2138a4ddc5091d09203e2af870a82a7137c79c40e382a6038a24ecf9913de203c1d68437093a284a49bc45f1f563e5425946318372067a21bc9bb1436289c2ed863104763b8c21b828d04ca24da5d6c23b05190a2611d82889443142480d8fb89437401451449df880a3b424e6c0c71d3518c631885db145240145134631945227343188737144d27363188bcc917b09a40418fcb03e118c631889ba86ff158c1bf4631975a0f4c4e689fd13de22f45e984d90dca1a4432e89df0dce18c417b82f5054e0abc1688a1b21c228825e9cbad07a6273426c89fd13de22f45148bd30ce61a4432e89df08063df402c4bd38a46140c2848a2105ee0bd415782cf2066286a5d6c9bb175a3b8c5134bad975a28a47cc856d0b0517c606685f0979b135c5134669880a19a25d6c4bd09ae1f2c51348bd917a27ba530c4ff147522f640783851f32158c5308447080a22f40668c251dd227f2530c80f14c2277c4fe85631f320eb45d6837f11792eb61c28403089a05e44dd4a6194523e641c689cd07a6400c51348b78ad23f02451c4db1f8522862838509178d22665e48505179521a61ff84fb06620aec1aa437586ea0e9a3f1c4590a1a12523d9c46703c1066e283819b1ec51e7e77a86828deb069477a863683f308cc11a81f9000d090e192824309e11b462b18bcc8d7b069434fc56509de14fc2d78619221e11ba28cc04d0a311a762d18f048d0b032c06788d48cdf080c3cf45d5857a175232fc2a105bd18ee4e082b11385187e1ae8ce28c3b1f8c30e80cd01a2203230ec869019627b22fec5df1ee9042e0528c94810b02d4085403d807a02122f6c2a105c51466638836b0bd9129e01c8056894b0e3c291449d8ac613b45e68f1b0c723af224dc2b108d9125e22f84dd14c111fe134812e884f0e3473a441f8a563d921bfc0cd17990dee06680cf116d0dce1b988f50196279a1b9c0cd019e22d21b3c06b06f232821acc20519250ca62a6855b04650a262ef826705110b5e2bd829b981208ca148c32518d20fa2128c4bf08aa3cf211bc0d11f5e0f1a10fc4fd04a907ce15383210c5907ae1d682b10781057e0af842483b7169c2b19146832f13fc5d641578ab2152c11840e784ce0a2a062c5bd1e3102f60c6829a800f065c0de4005800a001c680400d80760142005c57d096500160ed8d03000a33dc1848009893a006402b400583b6340c0738cfb001633a40628ce5027601241ae8cfd063a00142fe8fef1d7233d4675800918f6316c0ab817d046e33b2004c06119de06fc676849f196900160ed8d0301ce33ec0058ce9052233e41bd80c519ca02f40028009079a33fc006805f19ce307c1f9841f0c3e3bca006c00b19d2031467280e719f633f418e835d0276012463d8c5b02ae3ae467681bf19d500260058ce9018a33940738cfb19fa0c741ae813b001207ac0064009818a33940738cfb06ba002c674813b19fa0c74004849b03d70bac7f78cf483b7039c62241898612129463782e482fb0d7417581ea82af0d7402c8f0f00ae023c67a801705d60a3c0de848905ad031633780bd8046087c67b80c519ce02f41ac836906c607cc67f40bd817a33940ab813b001633a20abc0bd19ca33f4024818904a2340c0ed8c7b18b605f4676821f19ee00540ab425182fa226467641f399f20fcc19d417d82fa33fc12881f319de07ec6818061017a339402481f919e6051c304805306520274002842686530314673821f19ee0f7c1f9832919f109461288c49018a339c06180c100422f545e988a285b30e04088425182fa33fc00d800519f60dcc16c417d82fa33b41b380bd19ca052410f8cf7079a031467380ab1e6a0184677825103290d9e679821f19ee02ac05e8ce50d3a3c8c0be8ced02920f340248f350d7a33bc0f981db1a0617443d941db818a339c011802100c2018c67781db19f105f605e8ce50292087c67b8049002a002c67488991a0605f4304867119fa055e0ab805682fb00840308cef03ee0314673821f19ee) (ReplayFast.packedGroup 6 0x28862688a20972b16945ca46d3827e1b4a710c13f2201132626487369c2f446c88448cf919e3d9266ac2af055a214a48fccd51ec917c629a85a507ce247c2f888949c2b29bc7b24dc78e36426a528c3d91c61233e26b85a90a5614d42d288cf14a217c44134dc39f5a0a32674c52119d136d60bc84051fd602d48764d719ae23d222b8c5c70b6615745b685709b4b072412d4da384c604d24a5c5bb0b7e07a2185c94b0616053a0cfc1d7033d2e4e8398b929b3f0ebc7514d9b8b46366a6cec2b11519366e2d2891e869745241a54d99884611326c5c0411fd50d6660483590471361615d8c2e9b0732d40f44d7b82f609941454d7988be3eac14a90e68be717cc5914d77880a177c7634d6f817a0c3a49bc20521e10be627e8eb283f343140fc830b05f1118e05c8b9a85f33f3c2e385bb218a11446b7844c83f33f3c2e385bb218a114422582f9126d056e2a585590aa2155c2b481f9016603a404c815b08c535d62a582389ae7023c3894d71811e02741d24d6f869224da0ddc1bb0a29357e88f84bd1e82296c181446388c606f40ab4d2785fe006c7d54d1b894e3fbc12e4bb588162ed2681c325212d340606886d0975f0ff42e643298652001a5c9cbaf172533fe0468f30980f301c38d476984f609f404f4585884a056419341d3840a1da414d81d2807f07a401f81ec846310441d88231046a09ac06f858499fb302411c4cfb83723f725ebc40f1dd21a445eb4cf7881e157c3858bd68e2f168c38b4bc38b4616945e14cf38a0e1292678c40308a133ae579840d08222b9a66bc269199b020c2038130990f177c0bc80e698f715846934c658d8216846364c6388aa1bd23f2c7e5026527de13489f69857302486347db97ca1f6a1bfc3ad06fd30467fb8fa697cb034406687fe97b30ac44214bd3864a3dea5ccca6102452b6e1c7867893932b6c4868ae910923c144e44b2d82c2409a580c4ff20e1280e48686bc93ef13fc04181ee93af42d4824498b84ca0a32486c5a30b4a2c22482c381084909461588250865b126c3d381ea80a7014c19647e59fa204d23acc5a71d111c4663180e8856b0a3c15a470f9c3a37d42488e328dfb177c1338f128c8716a4321466187a63b8a32cc2631fa518be1ef83328c2715ec83c461184d2020c27f81f08c1b09a427e8b9888bb116c22e452d82ea275a022c0450a59055637e80bb02aa4322305c2bd185d17a65e982110a6e14f48224571818644ea2a1c54b04b1149667585228957118c0c683e2895330ac2b8447d9fc6101c2e483568873262c49843ef921a24142088916877716fc097436b80ce40221b4d10d13ee280a1adc5e91d010b2e2688b00845714846dd401b8036129a112c345005e0bac147817d0cc20ada0dbc70f02f906c602f8758835f141c29241ab84c207320a2c60d0a860ada0a1c4d1165901d61ad83410726184403a4137809a0dac63240fb8b56157405ec3bb0772009a021c0390362117c0d5401b8072014404786e900360634021849f095206aa021c0bd0312010a05ec03900a2023c374818d19e206c2021c03900a2023c374801b031a12ac0d5401b862a00e4028808f0dd20bfc00d818d223e03ec2be8137017a1484021413780a2023c2a88f3f096502f601c8051011e1ba42be911f190e063405e8b6d08be06c207dc20919f5010e021911f06263be47d68fa101f604dc6ce81450286370c05880eb199a3c8c3178168828b0c4c77c821d1c5104de01c8051012215f4643818d045a08ac86f80bd017e33f207dcef91ac5010e17f8039190e063407d826b00a2023c04886e921be04dc2548043036104de77f843881f703ec0fd8f4481f73be418982ff031a10e477f8e171c91006e77c801b01f6367c77c82231c5903ee01c818d036203ec09b80971f2504de23e82b901f606345f284a905960bfc00d82250072321c4c48f41026e08b405f800f18cd04de15c8be5095212240fd835d009a0ba46088d9b19e6010c03181b71aea316c63d81371f1a051207dc039031a06bc07d42cb9f3a0a5c0c68039035e06f404e81b1057a0cd2112cd990446388207dc0fb0379006e00d83131f5a371a021c2b900ce3d040618c668037006c18982ff05d200e46438043044a1f9465a81af095235a405886130ce2396424480690c160da414b8c6707de39aa112cbd906260894374857d003600e421c847d05960142305c35d1a010b2e05081ed0b7e09941e5823d1a36182c6a241af8afa0bfc01c8eff19ee12cc0d784ff08ca0b2a112c03901f5010e77c83131cc5006e1898cff0036008c05c8039190e06340288e3119ae023c38886590dd2089427e804299ff00e467f80509a0306dc72f4cff807206340458cfa99fb31cc0d84675816619d267dcf41036133de67b843899f300e40d84439807210e267bceff05fe3c82021cfcf08be010a538cf771f2e095201fc03f0361051e2d185a914e104e60a38139028235da0a3cda31ae1050e0a181410276051c6d2414399ee04e40a18d7899ef35cc6b74cf58aca034484c4cf3804e06f41dd8c7299e3137477f470f8e1e1bca677c08d01360e9a4fbca17082227da5d7d0b3175d33b6206840b15e133ae19f84f0918f3dc4463911499d3147473248a1914204aa673c12b026a10047734c4598e606f2450cf9118892266450889899cb020c27f90768cdf)) (q (ReplayFast.packedGroup 6 0x141c21b41958f6606547ee465f814e0d5a00ec1d70039196e13881d2857f21e421b407f880e01fc15f463181fe3ad21cec39d1ddd189683a8ef28be316ec145452b81660d32292c025203d14660d681f889a7103c481446381a22cea221c5a30cbd00f601e81f0887f0ac41e2441f99820fde26b8e6487e3168c27643e799aa21221e0c0cf182108862338220874315d467b42c18b4a340a152c2ed0a3106c618a8d26828305040d842958aea27f213dc1130c4909e6103898884ef04d405a8ee683f3135c0fc4275856232720fcc1f919821cdc0208bc320ba3b6210bcff9161d07e68028041143e134c4f189d713e507de2838524837314244ee419f80ce01ac1b240d584ce354a043c2691d6d010606a80871e7e010426b857f047a13741898e30810f135c02080870b0e1be43488f450781056e7648d6e81ab07dc020815b04d215fc06a85e11d6e09e20adc0d5042e07da0aac20519fa095a06ac4d71c2a07dc202804109ae15a42bf826302aa035410f854b047a06e40ad8c091f4204ca06ac1f7040a010400984d703f2055406a84fd1d5a15a42028a3b04c614440cf80211ec209f413d83a104ea110c21d82ff1e7909d60fb80410026135c0fc815504c6067c07f8405026201dc1608050833f13f410282c11e82296c6c1819e82ab081413a815483f3010426b857f07b607e206ac269080a040c152825b043e075c06a8045017907e6273823d1c6106e611e82c68367168c2d28b8e810f3d9429585810df2160c59a8ea307cd010602081f704ce09dc22f8f3f09ba125c52a857d1b42171c0fc8079010e06cc1108f0b057215a45fa85711e81021e2e385b3057215f422f82670ad23c2c6338bf508c615c432d80871e823cc40dc823883f315f426e817903f109de1f88277052a07dc13380411e9623e484980fd03ae32d407f8f61043e152c8644295852a07dc26b8c8707ed0fc61388276858f155c2a88c9883ef135c0fb4299996a33aa0fbc41f03ed0a5613884d7130229bc2c1427989ae05520fbcf650e6e17c20aad0db1ec9053e5b68a7081ab44948578386808315a406a845f02aa099c02084fd03d207c410f807d0afa44cc1638299052a31d40ca81f7097501060aa857f01aa01047e6814f042f01e413b414f8b8e16cc13386fd02f2321c10b827104f231cc73d834d1de60fc41ed814e808303540aa857d09ae15a402083f780f23852020cebf04ce101437e8179190e0d3410b827117363c5c57e80410dc1055606a845f0ad2055427e826503d207c410f804122660b1c6b9829918e909de26b8e1482ab03540aa88ce8443081c31841558afa081413888f921260fdc0aa8e8681ab035426b857f07ba139c48f40d58afe035475d8c8704ee0f6c0a78fa313bd03562bf80d501ae13f426b8d6881ab035474d825c81ab15a475f80d504ce101437e8179190e0d3410b822117363c5c6c586e081ab3afc89985690afe035427e826503d210fc6b940d589ae15fc06a8d6989ce0f6c3ea8d68887f177c12f82710bfa0a2c21f909321fe05640a683db08913d8616082b9183d0c361868311088d273689a89cd1d413d260688f611fe616027a2c5351ec9399673284369e7f13748624b358abe1c2c39b85a516690f061e0873715393cf6224838302e100f60f4803d1e6b023c0f04d7397b635cc0f04977996a25da799c5df175d28de2048a369e631c446048f6901360cd41b24f19872a0d5a637cf0f18dd3c4e2688ec4919f135c4674c6f8b9617247d08c6e9e1b3e840f64f0390fa0c9442f4c6598ca3b1276ac4d116b9032606484849d7b0e842284ce5880e3392721c4cf1d792bfe76a8f2c90872bfc4214ceb99d6095a71dc45509291cce1c28732884f109c34a4dc19aa2365c0758dc097b3224c2838896909321145ec884886ab41f41aa40878fca021c0468ef2988f11542498c4708dd04467c4811096cb2d94283902c9aa716ac7d942ef9aa60bbc71d82f11c85354e7238d531c953bfe68f8e4b068a3902738c08f0122145a5b2cb6516d119f62d1867c9cdf141c5b54a098722282256ace7115a935565e48bb3081e2e226a9c2eb1c810bbe17782ed1c7933b62ed81dc975f16ac5d74c278b4e16a45314b9d976e103c5c64a67984e2e720fac1f5070d197e2d48a66801f16d42d585b3001e437c32f4343868635546a94ce780460b2257ec0c519ce0a2a0adc45f02b52b5656a838f15f9211e20382c49087210c1c7884699d73024117405380a6182257fc391071a216232fc357066d1286250865e95e733ac5798ced15fd12a62548ec49cc7029c02c4ce999d239bc28f8e629deb0f347114ee189b63ce2482cf731209251e2b089469da302a41d24ec7881e396235fc6bf01e13af62b184ef0b5e0abc2368539198d3ade2d58401116d0a5e080802680d318447a18c17032e063c0348047052e420460f898520d50e6e1cd906280cb01a403281ec9d5f14e41e24ea3855624320f7c06900ca07ba6d2c2011b493a6e2bf84e69d1b3dfc0f84e8988f6305a5cbc0591efe3d9c5cb4e75a0461a144184e6b982e3b240cb4e658b4a3d925f2c1a512491f6e5f287db11592ae67ff8ab89cbf159481e4b99880e2e62296c2650a5939662b98a2097bb36145ee49df8bbe277a334c0230cd136162308d849a1b169468642d784760b5a716c4d12035) (ReplayFast.packedGroup 6 0xcc3f18d3b183217e462d86650086016402b808d0da9010e174831d060e384c706828f068500ce3768e0f1ece0c742908e12800f001c7088007009e029c7078fa10086345c6e78f0f1c161bcc1a285f90cca02ac7b3831d060e384c706828f006502ae003804f014e0584046808f18ee159c3f180e9004208245a080bf037a12bc64a404f800e3e8468b80431b9e0164028803b006e382c69d8e110dda073c1838e0f1c263834147859a8087001c01c8051014e010c2908e0e8087001c7088eb91c25001e0038489015600e400d84a700a2137c0478091018a010c7278307009e391a062c4df0af20bfc25c4043894e137c01c8051003615e4021845f089e12d2021c03900a2029c046808b094e0d4426f801b0af2010c1e5831f0b7a16fc2ee82db036e277c2284043894e137c00d8579060e12dc2338042815702ac06286ed1e1e089417785211bb50bbe23585211c79089600380ab018a3c3c37684891f420bbc18381c51bb634446eb82251bb10bbe0558057002a01640468f6701d2071406942e39b1e03ac6a440c5815612f40038579079616fc7d085bb02c2176c2ee90cb036e03142de82ee836f134455c40ab800e02ac26f85951ece064628d82231bfe06fc6ee40c9837e34b2055c0070912393c0278e47060e3f9a027cfa11a3e1bb47878e4b036e3902003c04f1e1e16342ca80ab0ace3e840b08191026a03242e3825d0072001a0c8c5c904d2099c17180510116023c0c89067218619d45fa8021225d06467d08161025630241ac801b03210d660b08dc104ba0d6406942e384ce09a42e48fa102c200e401b825d025630242fa80d281930b8c0b08fa10156013c0d6858d0b2a159c0648007006e04ac60480d31b820d665f284c7157d001e7d08135080216d474b8051011e0234003835902aa04ac450906708a32fd411c42e381563e840b0826905c600e44a28134868705f425f82b6866734d40758d8085c702ac1348fa102c2121409a404f81563e840b0804f1e4e0d0a027c57b01563e840b0804f06660f2a027c16101563e84771859108a2013c27087cb026a3b8c7d082e3090a1b1209ac2ef02691f2e13481ad0d8b37742facbe512ad11467d081611ece0d0e693851a866716f42df80c505df04c4073c0b5218503262ee80e681573e840b080ab0bb6032401c84a700a20f4c045808f011a3af4171c57b128a13841e540c981563e840b080c90b2a16343768f0f07a63d9c02c805705c6023c0468017002a0bbc0de80e91b8208e42ac82052262096465d88eb098223b2064c0ab0bb61f2c05585db1f42058465982b508a2112467883fd0bea3d9c02c80570a36024400c90510d76088c1998cbb210623b447280c9068517d62fa80d70a3517d627081610bb632cc22883fd1f423a548288cbb090a144c6ee44858b96171c0f840ab847602aa069cd2d01d635f2055c57b015600dc7938e9501a6023c01080b7225d02ae0558a671f42146c111848519660ad46a780c99a3a37fc02581b501910ad618a8fee819300ac08d805d1c9238fc1a281d90bf217d43698e4d01920c2435d40c98cca38fc8418e45056a0a3c0644485898e393a055ca671f4205842ca86ed1e1e035c2638d511a3e392c7208eff1b8200ac02e8c19044617e42fa8e01009606d43698e511ed2008c05586c5090a0a3c7234a6791ba059c55d451b9b2a03ac6a7447783623c82236ca6717262e121e7c4571cfa090c35286a70c52175c236851b068d05161d6847681630eb42b9840f1646240c275871b0e3a1c8434886390c0a3ba41e7842f006202c416981448a5f103c1d68b2309d61c6c39086910c0a14bc7744e8789f640526b4c5df0ad235a273fc565213139ee2888dbc94cf2e4c5334e659f1239c480e85169c2b016465980a521a9339e00a8ce69b173e840f84d7380b2029c8374d6f9f1241326b4c4fb1cfd0b8e17282e3012243e2676c57b19d9349e604812a9a0716fc2de80c5026605341bb4cfd8a4238ba67bc40103e933ae6a08d3d05d634fa66ac7e90a121872123c4db048d08860eb822097cf09a427f8083080e2f9a269c40d09a532767ed802703522f7264cc4e11f8531d62068edf1d4131ce2d18500987f16ac1ff8b00982b30fc60a4c438a1215cc2048ec2987f3b747504b0f9de230fc4a0430f8af6176c123429f8d760a74171829f061d286e7a98fb88eb311646864679875e169c85b86790eb20a9c50d433186622c3a399c2a70e6530ae2068b9c9823103c5ce4c078ac615944e145ed8bda3bf41814b9d885a30fc7dc429b840a0a6c12b4b29880e13ec5f34007800e06f248cc919173a287a003cb29000d2f3615d82c317e92e760688b5e966b158c2b289ea961f0ee45e683ff095a0c3a497c91d01a22d9a35ac3fb0d6a24ba32dc97901a2229a14cc265040a196c47c82710afa0a6257ec1a5124d29c60d2892a83e7066c0f9904094b73ba476e8ef093fb331c29c8c7a913f103c2ba85a3210a227c33146e99cf23c1c3748233013203a21aac35507450ca62bd8567065208ba450c66d11411fae0d287ea93bf19b461542d7840a09c416b909293af16ec2e4828c937716a42d2882693130abc4e949818aea104433e491f8b463db2481cc071645233e2d189ba90f315dc2848849881e19f23d9cb3705622daa39bcb9d17951bf62b08c428dc3))))) (q (q (q (ReplayFast.packedGroup 6 0x7846f84009814e37cc04881ed001237e417881f4801307b4174800903e637ea0fac7151bd907ce053851f1be507b617480a71be637bc1758fef1bd9078e0538df301220cf41a090fb1be1078608981171b5202d47ef419d98022ffc2e6412d88ae020c1a9838503e5027626d809c82030d9c386819681b3144471c40d38266072483440a9a1ba083a04ec4fb0af6159c2d58fd920a6117c1618bcd0aba03ec25583f8812f1f6c42288e70196270a03dca67107501562a8900f09fa01ec18182bd1efe16dc02a808f14d207b203dc5b509fa01ec04b847b03c604b41ab40978b6e15542a885490aa613f412382bd1d1901ee2db84fd03da1544807807b00a1022e2b482690106025c666808b09023a3c5948ea9013207847a1408b9e86022c2d8809718c209a466680b500ce020c2b4861100860aec434862d1f06094c82a8c92811716c404b8c6104d2333405a80670ad215342a5900f01162f7410f8589057a0aec63384e681173d0c04b8c6104d2333405a80670106010c15d88690c5a022c82a8ef28117025c6308269199a02d403380431b0a162404188691e86022c07e80d30bc1025e041840704d213f42b48097013a0094011801910d239ac22285ad0151027604b808304d213f42b4809d072e111478f8e80813b025c803839b02ee015204bc08b1f120274203808304d215a404b85e1093a3a3c0438c5f2252008c054c0d90fc9025e0458f89013a04046c28096813b065c0548280812f101c684809d01163e2404b833a820313848268e890c2102760218610812f022c7c480f71309022e041840704d2022c04b86110352069c23d862d182e0dbc04e817502de027c7a181d5020204cc0ce802301b1067613484070106022c30881a9034e025c23d862d182e0dbc04e816f1e8605d404f81d5020204cc0bc802719ca02e40fa41018c4a21a414b409d8c2209a46308fc91999025e045808309fa02745ed408b80d6022c04b8ebb050102766c28269193a027463080b5199902767a1816f02ea020c6c28c9d1b6a06a47ed840709fa067404e8281067602f40808cf68503065c31682bd074d06762b48a69033a0a0460f431f8a6a14dc74e41af864a06ba147c28f15890bbe2b185e880ff13fc1ca807f1cd50b8e0b38c148427084c847864708e217fc75742b78aca13b2147ca23051e29ac1018b63111e26345c4428f978e16945c4888f051e246c1bf8b62853315942d28d0d0a763a9a147c271190e223c5c48bb3179235545118565178e169484980f321ea435c38d891b0d463cbc1fd8ba0851338dc77a8d8c848f15a412a85b30ab9089e7388058844b103c33b8b228437158459a41fb87be10720e0cb311f722cda0c8c65b127106260d68155189d05f60b3840d0c4105564c981a51271039e2bc90ee81a707540eb9129073e39aa064c53f2162160a062c579048d02ae32086910189013e4e2896101a603240278aeb15e2142453b80ab15d2039c30681c10511039e53b80d30bba02ac57480c9010e2b940278aeb15e214242b48ae715e610740738ad1185a2bb2073c5dd1d1e144466f40d395e2013c57584c915dd032656b88e915e225840648aef14ee243411d829918e22902064c04f09922baa062c2110a7a42f205fc20512ee0552055c0ab1482080c027906515d502ae11f804f15e2258c575845515da14340d284c108de31942548c470d8241b42ce866b092a3ca40da8c1c80e3159465f404f95da013c53b89c50aca1e543c98af10a0e01c457488a315de300c32b832b0df21bfc0a585ef0a460d7c7aa8089197e09ba038c1a52072319436581c90c3223e42098a40809f29dc25e84d715de08ec79c404b93a2104c52340438352069c01340338af608f2016c5a30fd22fc2003c1fb21ee086425740059f4200cc021802d0156064418e81cf00ae023400a800501d6001c0748d04800f010c019802d0156064418e8057002a073c04680e90066010c01680ab0322073c046831d00ae005400280eb017e00a4659804f000e0b8c6c88d9300e20d1402540bf831203a419981bf01a500160218fa1006600b40558191063a015c0148015039e0234659804f000e00146a48d4d068a1bcc0258d4b03120324074833280970bac02540ab805a010c65980331f4200e475c80510a3602340488227001e02ac2a385570e2102ae01680431d723e84659803900a2024400780330a36089c10d808d01d20084383855d08ea369a016c0430066001c7b380371e4e0c74047802d1bba08f406c8021016a1d4c6d3909304ca11e40f08f0c805b3d9c0218309063a0ba4659804f000e3e847228d1d1c7e39241a2802d1e9e38fc025c5f90cca316c147817d056e12244f74043809e00cc7d080ab1c82347c05f8f671e4e029c725804b0086393c70083070446391c6108d9680973e8402780ab017e3c9c0538eff1c963d9c68f8e410036380402580c51c8e0c1c72740c5805e0d7467180e71b5902fe02780ab1c823e8468f802f006605847278dc10dda088c7258eff1c02012c02184a7060e3024723861f1b5902ae01981c5038602fc062801b1bfe1bb405540c59b96088c06940bf838a070c79380a7015714846ed801b1bf9013e77c8f0f009e3922021c1bf0085013e7f783151e1e148472740438386377a019cfa102c2345c70886ed1e1e383c705802f068a) (q (ReplayFast.packedGroup 6 0xd9e0d2810886c7213c0f0c4d7121a0782161c4e105862dca1b0c2a71ffa04221acc39118210d4e1c0800281b715dc06d4169827a05a2171c0cd05c50d2623b8a54833f152c0cf43458bbe35ea1a1c46719f505b62b7816c868317242b8433b8aea2f5a163c5a30be5067e2a282c682b7067c0ad43338196434a064c55f01910cc62b284ed05de3b2c153914104290be67a480a085b3116475841cb886e24c44da82650396283c22b84d1142e141c16c85af0bca17bc8148f6309fe07dc4ec42d98396232c50741cb936a072c4518a150abe16945d141cb926216944da8265142214140e58a150bba08ec50b85110ae632343858dc68397284426389b50ade231c85281ca84930ae479041cb8576160482786f882433dec742833f18f501be19280f51d9a09247a8813d0c8a18fc32385e50d42192c2f38e7d07d2250c0908539076a0edc0e5806f09e20db431e42d38aca143a0ccc19922390afe7bf80591fde197a15dc9a50142208414b8a56853f1bd429986bc852f263429b8f04850335042ca8d6284a73fdc1e242479cea22aa10fc50704490426084824710220aec33087fc82131ffc40181091002087c40582b1071a133c607867305ed087e140821f04a60a5c08488010ffe0e345d488cf10250a06129881309c2184c140421f84a613643ff8813098e0a041a8880c8213204c40285750212204410f858117521bec1f8410990260a0415f87ff0212202c40185a31c8504264098281057e1ffc20188050212203428482d105a60be414f82d90b2a144472d42f9900a204c4038ba714362f0216cc7ff100a0a7c40682d1102614242888e2285a7201415f87ff0212203416884c51026142427d85ed0a22397215fc813100a15d41a88b731892203420482bf10161384161cfad0ba90afe510881285770a04409429782122032140c80517522024609871b21ea10da139c6e1044904263ff8805021220045d488030cba1a4c7cc84ec8213117c26d87ff100a30bc40182a702122024504881282132014393809d100e204c20883510ffe20142ba88030212200432e868f086e39dc879410988be136c3938c2f054e027408442539022091e21b85a509ae1404402422984c224da10fc4d5098613343ff880d20a6202a0fac0d105dd07ce7748fbf0556013a0f6cf031125078e35883e283c3140402741d98ac619f20c3c5cb039a074410690fe82db15cc2bb8b90827f1fac3fb407f83aa01fa096c507080e13fc09641398b4615d41d68ece822f103c62840dd81ba3e9a056c575081e0eb42d18563210a44ac48f850f0cfa198c09e860106c202b41e841159efe04d2083c56905f1041612f81d504e60742040c56907fe13ec2fe909311f209c4083810503aa020470b82bb0661020627d8019058602048078c9d1e32117c2734109a16e201a07cc0d11225039626b858681a7101c134808301a627da06dc2d308b6124a060c40320bd02864f48a9300eb02845a8856500ea3f0c4518c99097a2d4c56c8b5901822c341c688ce818325cc03a8b5901422d444518b530a120b5c5268c3f01162d1447b80f516ee2ce2051c5a30d79028635e85a316b102162538d8a80eb2d542d28b5720062d62039c1a50d7a14dc7c240498d3e0afa017ce071cd2124472a402b9c12123c72b40038b0a1072000c003007237240008059063a37d2004c61501e1000e0288001830e00bc6fb80a51b66029c6f9842b06be002402483930d16165c710802b1a6602946d98001011a044c08b80028093029c6f9834503c637b2015c0a71be600bc6fb80a51b6610ac1af80090056046c0428ded03c63c04039400187be01240508da90002345408b8074800300041ef80a11b52012408980a31b66045469980b711f5028602481130002023406082050211012603a80a11a2a029c6f9802f1bee0d7c0008009085604fc0248deb045235fc0428ded01b610543578f2301ca34cc0f08df481b700bc6fb8091079a07cc6f74085868a3c040ec4049805e37dc0538df31c4200bc6fb813f014e37cc215835f0c561ab420b85d1089e37ea017c049010a36cc00080a11a2a00bc08b811b1b5234cc060803701b50126089802f827237b400080851b6603e42ac854f014e37cc0468c5518ae028468a802f068a07642fd859702da0e2438880490ccd04e600080851b6603e40538df3014200ec68a805d1bea0d246f7804d06ba04e40f08d330056336a0f0c3131ecd04e60898117023636a47fa8d3281f304f409d8deb045235fa042c0a71be637d428f82d91bf500060008df4800702146d44001800207d46f780a11a2a3c3c6f680a71be60d140528db3014e37cc1ae8009011a33fc211842907be0e4c3448f250cf617dc0f683631832000c6f88d3307e607847b58da9027203e20f6c08d183201cc1b181ec83eb00040538df318ae3154048821f060a128435d400183ea000210fc5211bf107d66fb80a71be610ac03a40019bee00046f780a11a2a01d402e804d014e37cc1af800901221b4c3438393067a0d041a28df121f637b2000c001030f028468a4001800201d60528db2800301740538df31bee0d7c004816103ea1b4c000818700ea37c20c3c0a7030e0a741838309089237e41fa84d70f7d07d600480a71be602443438393068a37b40f9c7151be900260048df4809301246bf41ed9a66) (ReplayFast.packedGroup 6 0xd84086879086c3168c086806300c21e3c5f785e5059a1d9a169c09f03aa3baa125c0cf014107ce2d382d2823f180c2b0850e821b092c1b08ee307a60434087c26702f2101408a410d84960d841b7810d021e13d4084873f0ea241c406683fd179e1dba087c10d1dc60f4c2ef810f04ca0e4c08f8380821f017c02e873d0e4a0df43aa410d821a043a08fc567023e2ebc0f9872320fe1cc20f9c05f00ba033c5e781f30e8e1a64307896a8727100c580438180be01743a1872d0f320df657f896a86df0d843b5872f0e8a032c1c983a486c30dbc1b0874c86df1f3c3bb836f06fa1f1446f86df0c361cd4138878486fb1d7412585df00be018c03080870a521ee21b7cc870497092c1b7837d0e760dbc125837d0f721ddc3d480cf179d0df61c083a10ed60df4355861b0e6a0e9616b877c8743047c02f806300c21e0481286a7054e17941d0843711be1dec3b984f91fb21e921d0c06300be1e04355861b0d4e175c3528693179e17742b3805d1186034439a872b0e461274452872c87030e043d643938c9e1cd21c0c7310ede1e8c7d882d70efd0df602f80630f0239cc3d0436f84961f043da87af0762017c03183eb03961aac30d873505ae0aea125c36f05ae17742b3824b0f0e168c3be876300be0174618811f01aa1d02125c5dd0ace092c1be81ca8497017c030824a86fb1dec27a876d01aa000c39f436f80c601843e987770f9e0dbc3c287350f9219421b7c3611e5e1d321b0c7770fa6168c3d4805f00ba30c21acc1091ea2004219ecf5903e1082e013820b220d0b0e6db8dbb08d636ba15ec1cb0212059c45542839d4e080c4a4401d803a01e210bc4c709a2221a109c3091fcd04de1f7840f026d04fe21c813f02ce144a0fec403058613ec15f41d981ae3e843468134838f06944918e9912e9068e26081c683170694158821282c72e5c2e3808482bb3e8434b81f082b3369c0d14141a10e1c5a058c40f0a120d645ce838f1d8e02c209bc40b1221045e21e810681b716a464b4071855e0a0a029c2b111fd000e20785a300062b6c001833d071e089428584290aea103c03880db083a32bc1ef811702ce058c029842502b2057461181411815014e1bc837d196e329c031804d0526014a08bc42901b6000c19e8caf071e044c0718c3881b7000c19e838f044a142c28484290aea103c0388cc507460ba406d8c3d08623b4435b837106de1a8c6568cbd20960a4c65490e881b710a41d182e902c6036c1b8836f195a32f41498063026d036e05383a480e3141c33e8071195e2414665407199ba35c466240038b46000c2b0840f0aea19f428386bd086d000e00185a300e22d6c1d68d01086d01c620785750a0e086c33e400381b611a427d807105d20af4829811709c2144430585570316076428489410e42181477880b110d614241ff840f08524304001887883b30ffc270860b08a6155c8298511057a13ec20785750b4610a40ec8b230e361c843028ef1111a07f438580038642337457c800283b3414c10b418b80e2045c06d9053081e15d40c581d901ea2ddc10bc507193240c20eccb9f1692141c0ec418b8852107406d807120a6144420785a31425045e06d807120a60ba42348361051e1424058905306c20a3c4a087210c0a3bc4436407181b60d84207807107220d6410f842d0d6e190408b84fb086e3fe420981a121962d8208bc641086e3fe45b3407186c2103c2ba80710e36174c87a8a7b160e228c7c7407180e20d8c0b38117086d036e06d8393042e062c1c0840f0b460e840b39011072e2caa1d0c85d072f137c7e143818b462a1469086b71de220ba10bc5a3042e270435e89c8842f103c2d18391085a1adc3208d21042e276a06dc39302260e0406d8a730722087c54440db81b615e426d84290bba427a1c0c3930b460e5c1c090bf0d6e3bc43964397993229fa1c9c3610f3a2c541c0c5a3217e1adc77880ac86c3168c1d08c7283170ba42848ec712821c8430280b11de2214a06dc0db03162b4c4a0871b0c8227047fc8ace8317036c207839106b210b435b864113ba3fe458840db91e20d6447240318e962ec2008c1090022208c051882a80230e4c15d801110320e3c08485651056247c40e4011872e00441b684db10361f5c27d8fcf0342117c1b08c2e802320941c982bb10560e9c41585090ae60e4c15d85a307021cac3948fb90e361c7438f87210d2218e432485ef0c0a12941da881b103a158c774842f075a3b0406d83b3006213ac22e86ef092a062c00843b587222e721d3c40f10390e6e2bc897a87270db41c9866110290e4e1b685db0ace0e4c1cd83a709f60ed406a8814876b206c41585a30fae09ec895881c874f209c40d83630702251c411439b87361f5c084881f1056168c40d83af1a010e6e1c9882706c60e0440d894710460e5e04587ec87270d8c40c8ba91056168c1c088270a0e0e347424381903620744dd838105760e4c1539120872712f41b683930c260d8a1c9c81d09a2208c4dd881b06da13140a2882521c220621c0c827070220aa1b6c82710560db44144389808206845ea43818212159428382c710390db61b6855f1d150db62b684d720010ade2d182b686c721343f88363105a1774132810906da08ec16b88a3102e2144425857300e2371a1b6c10906c6272481c81a50d96186420982d7102d))) (q (ReplayFast.packedGroup 6 0x27ec5c585a310ea2cf40678ea6808327ec020820305ae2962020c9fb00822dfc0d2828f00822dfc07286f90d86135c09c4041851e27ec4bf8265029e2de42b484fd1e662dc42d384d7074201040d080c8829f27ec1478b3d029e2dfc4bf80e509ae424437f89090bde022c58e8b8719e62e2a0a7c28f13f6039437c86c309ae069409ccec5170d043603183b31535018e0318a97021a26bc09c9053152a053c73a829e829f253c0318a97021a04e48298a9509a22a740968a98827329fc0318a97021a0d44050838f19362a3c48f8a9c821b253c53a8831021a098409c8163074904e654e85a3027226ba086c10d145d04e609c86bd152904e64a78063152e136c1e2410d929e018c54b810d08be13f41c940638272131c0318a9507662a6c4a78c9b153a15cc2d183b7029e0f141d48a8e878b13f42bd90791a35053e64d84fd09c229d41a5814e876f122428884c700c62a541d98a9b129e26bc64d8a9d0b46036464884e114ea053c30680d71cea351a1dac26320bd064e1af819287030e0413743b3a00a2a7209cc5051531018e54e846909120ecc0318138876715cc28483a79c5a3292031c509097e0e9c29180630dc90e9e1af814b0ae6142425f87890326022413783b30c8a0e9c71d86cf00c71b0c03189ae874f06fc1d343b38ae6142425f84550b5e178c81b43a9909202821d3c413135d0e9605088d5135e326c342816701ae06045f4904283d73a9c29e86d082d304f40b4859703d5090e22c82428443069c110438987120fda1d0c40300aa041a1c9c4a71fde095207dc205224e385c01280fa870302240c9400f9882003a0a7cf1d014102b62b4814e80b7016c056434380b6289a152c05b05490d0602d859885ff016c24142dd80b618220f5c05b1edd06c602d8f088327016c7aa406f80de006c26e845f03620c0c2d990e500de15a42be8fab096a0b745f58527032506c6037857d036101be79f82ff00b607ac88f8f3f14aa16cc15c856908be125c6338bf50b9213746d0836d09ae414c2be83431e8203ec0618341219a24e43ad896f132e229c0c8898700de25220f5c4dd20a6117c2b4857d191607ac1c0834307260db479f8a55092e368415c875f1e822fd45b68341032235121c9c45f09ba0e041c941eb8702117c0f584dd0727006c7ee438189ba0c1c71841bb8afa3f740dd84b283170ac40d2818b0a7614f423887a7087d02062b2838f01010df65608d9d15390dbe31d82ad131105162d1814486db03142dd90ca86c30b4454f434b8b2a38542e5808480a70694029433d96ea2d3c506829710fd0b1e58b82c68157033c05540a98a6614dc0d280a884eb3f0c13282751b86006c2ef80010386294219dc33d19f109d67d082748617135c76a427584ca09d2163cfa104ca129c13ac9d703e10846067833a83db147467e41eb9d0e010209cca95153a396454b410d935e043454a412f952232644f38b4716961af2086c5a90d79034e48e85071241021e1c7821e80db225c5ec806d110604242b282c710ed020632181c51d0901b63fc805b010e21f4086885f00da1f9c0408893107e042439c886d117e04bc44484fd00de0db40698ecb0d2608447f08201054e09c484988f904aa1fcc65a90511ae904be436806d021a217c3f388930212069413a4087912e0ff42d58109112620fc2ef856507e218a43fc8265116e40e4444406d907e177c036812f010e1fe2097c06d021a217c0408893107e21f40f6886d025e04e414787f30ff104e60bc840504ce3d1c36c86dd0d26180c4e6412f90fa21b408681ed107e05e4202826710be224c153812f061610245898d9e825f0a9c1b18ebf0e020d34210867e80db04bc0638889107e05e4202810d10be224c43682b103d601b487680f3027221f47f08ed3226904e641f8179080a07ac03690ed1112043442f886d056204bc063889308ae04242b28103112e0044101813910ed07ae097810d20ce3e04444885f10da0ac40638081021207ac33486f1034a344a0f5c85f10fa07b41a58fe0825f224c4448457021a217c097886d0562004444b886d0212080c44985a510ee0eb42ba84b0825f20fc133840502f204bc0798feb00da043442f88931f6e21f40f6886d05620ea489a410d8102043430887f8821b100c040883f0bbe042445f81eb06da16b412f8d6911121fe453080d7021907ae45f9059021104360d28bec810320fc1b781eb018e020445f80831fd502060d0810906c21b2c30c808103d622fc1b086c10d42217c0f580c706de20fc449840502f211fc7db80f302190d861b088891126068442f8d0b10d90dbe0d6836186c23b2c06943618ff207ac2b481a1107e042427e841306da16b46bb88be83d70684084902b01a5043643e8e9110ed034e084856507e2225a040c4130021018e260908a80c3348c29e8d0080bf031c069405d8bfe07aa02dc10d01ca0dbc37c805b0dae237c0868cc1086d016e37c806100b61be4030843680b71be41be85690d461f441c0825f1d4a1d5c02d87bd1e660d8202dc6a30c4e04342bf805b00be018c02e88a517a21e6c04087b68703193439a878280c31a8c326862300be018c02e80610ef61cd43c382710f5625ac3c0874f0cb21eea1bec7c300c21f1a1b7c10d0f1e16944ca878c80c3043403180611ff62ada1b0c05f00c61edc1f687b0821b) (q (ReplayFast.packedGroup 6 0x25e35e887a8127013c16b88b51346072c4fa80030679013e19e8661000e0b5c7e1823b009e0424008886510e21f7411b814510f6215c1d087f4809f035c1b9804e80bb032c06788f4809f084c15a8cb319d5012e505804b14c6080c613890f1a462d32025c33d130e09c45d28a0b121e08140d581c90a0e0a640688b4c805f04b4091400d8ad2159c02584e9009600bc00685690a8a15042b3831d0612138c25d82231901012e006804b009e0c6400680f5001a0c1c06a404b8ace0f6c2b48567012500be2b48567009600bc02e80938596334a02eceab005f00340258cd900ba0c6c017405d80960034027ccd90a3a334a025c04b001a15a42b3804f00ba42ac0498bbd001a03d2049c0a7086a1b6a02ec31d1d55013e2b3830707b5012e02586ed009e012c0538c0d199e3cec669800d19b232ac85580a4809f32cc025c5690ace0174025804f012e00342b48567060e32c48558bbc80bb003416780932156017466c8c0d199e334c052c3cd091604e202ec56707b20b3c04b8313001a024c85585b90b82170c2b485c50ace1134052810f0d1a2ef402e815d0faa0672087c00d191e30146418c8918f2052415240978ace0f6a049c5690ace012c027c31d09d1012e0068cd9005f147c661400d8ad217142e0800d007206b4383818f1e190036017800d0b8615a42e285670b82012c18c8313063a3e840f88357009e0554437809280bb159c7d08feb0479012e00685690b8a159c2e08c4d1b160552017cb17001a170c2b485c50ace17042538f7f022a07c445f80d70095003601780a50b8615a42e285c100ba135c0ae8fa1001a14641ab831b0632334a02ecb17005f140c0178409012e135c195805d0fd1025e04b85c30b82129c15f81f8812f025c02e810e812f0c6418e809700ba035a04bc5b90b82170c2e28bf90a420672017c02f00bb170c2e28096805f00bc09b831b0632017209bc1410ace0f6409b414381421f7c0e541378282140c0878c3b199e330c1af8fbd0142072c1bd80d10e92245c0b48770821f035c5fd402f8282170c2b48007021e050c6678cc3005e3ef465180a1039600ec67382c91f2e00945fd815b01a204da0a1c56707b900be2b48cc31f7a0bc405082af005d05062e185b9089a1bb4225410f814e0dd207accc90a3e338206ac5690a8a15042b384b3177902767378b66812f3e8409a40938ad2159c0a1405d89ae334a027c5690ace0622025c15517d9011e0668a5a800f001c02e810f008e024c1b1804f0096025c7a886470bfe027456e8f2d11d9027602e81e11146272450180468127078402e82d70126025c1b1804f008e012c52188c5147e3cb434c80f51fad024e003810f00bb0d8c0278141013a024c023805d01ea0f0202ec00700ba078447380d5147d0506023809306c603d420986470bfe013c7d38a74813b011c04980f5013a08540658362813b3b2c04e82b7008d03d602e81e10342069486589c881ab1014196409d80962c140278047013a27240d2804f06c60f04571409d83c20d8c023805d21963f640d082a715c6033c1d68252808f270c4d581e10096272c45189c9009e0eb4023805d121a42ec15f89c0808f001c486840321762702003c90d008e272400386bd0395001e023800707522742003c0471392001c603805d03c20ea44e189c7081a26ac16b8fc3133e05040ed80f50cf222b2023c0070096011c4e58add15ea0d8c46185ff03e5011e0f0805d094e432a003c00703c2011c11d894c800f0784023823b1356078402385ab013a03542b3805d04d2354c2c883a903c201742b38fd908be022c0f18f7917ee40cc0038fdc81ab02740f0805d121a025c06a86bd1392432c0d08e7e81ab0784023823b135502760f080470476024e0258a78808f078406a805d04523f6486584db08be031402385bd012602748998f791d7e2fdc614903306a6056a114c04b160a2bec4e58add0452033c02d804e8453012c4e5890d03d5035606a89c9121a1af44d540d581aa27240f0890d05ae1af44e881cb07c6267a06ac9c900ba07842b38a03115a26ac2ee80d482830b141b783a3076e2b2a025cc07076a012c2b98229028209940f085dd1d1608ec6e34141876a08a413281e10bba012c2b98489086e15947c78140845329ec1da804b13561594745871b121a1c242d082290d9e131c31981bf0c8628b2025cb0908b20ed4244805d03c224344e885651f1e343429f81c90c3229f413282d703d2068402543e38006013a0a0c23b02810ed6493894d06c6257c0f0804f1f620b5c49f432d8b5a0ed202ec32d00ba26aa196ca03139201742e485bb0b66171c45b894c8243115c09042878b5e0b3202ec28709fa27240f084ff1f8612f416b804f06c60f8c22b832d207218d43648a3f00ba28f2196c9c1065a270a1f1c437148a3ec456f428792d2078411d85c90b760a1c0628b030a2232340a0857312c90a1e4b481e11f8612f411d85c90b76272457e804f050e09ac2ba8e5312cd0ede88b81ca83c307841db43c58a0e0eca1dbc9cf15c2013c585869d00d90ece36c871d213a31621d4ca0313910e96068829e85f30de407b402f83960be4489402b805600ba13bc26704ee43b20a7c109115e03344e9407580ea3ec415d4137826e0fbc269890a805700ac246848b1c0504e60208aa48193138483c40418082) (ReplayFast.packedGroup 6 0x6be1608e6d076a0cb402082c902c6168c619850f0bca180c0b1800d04f606bc11e82451d050ed61d983a1059509b622f857d04d90ece1608163039600342d190bf0e3643d419d43a9983631ac61a43938b460dfa1c6c28b21ea00321c4c4cf000d0e062bd86ed07950dee4dc8abf146a18d456142ad855a001a1bac1cb057610e432142bf841a18c20f9c28b02c6062c0be41db83ae31940ed8ed6801b003415f40e581ca07ca04ec0e50139075e07281d680eb039403a406d81ca01b2141c0e5050506460728190851f0394147415581ca05520e0c0e503810dce07287b286d3039456a414781ca051a1b1c0e5117d0d86072889886af039427b435381ca3d6a1a1c0e5219d0d060728778867b03945be433b81ca27fa199c0e514710cc60728b14865b03944f0432b81ca2c7a191c0e515150bbe0728b26859b039448a42cb81ca26f2164c0e5134d0b0607289f0857f039456442b781ca25e215ac0e5131d0abe072895a855703944cd429981ca2b32145c0e5166d08de0728b9083ef03945dd417d81ca2daa0b2c0e514a5058e0728a2a823b0394470411381ca2342056c0e51241018e072898280bf039449c400d81ca2d9c072806314da003448e8bcb0ac60fc47658236801b10dc072800d053207845db8bcb2042018c5368f5b0aca0fc429f8ecb0c36017c56d8b3280c7039421b800d00822f2c849827101e601b4031891d015a2edc2ef811302c23ed2089c0e5086e424c079806d00c6247406590d1023902b6065817c80c70394036909301e608fc0f08bb701ca00340208bcb0f9a2e340fb86b516ee05942858380801b10dc072828b05563cbc072829904ca13f40ad82ab0b56018c22f843711f2424c138857d001a058c056892f0352125c39b83d51acd018e072829904ca13f40ad8bb700c62ccc1c78f5b051e226426385230bde0b3421b406381ca0a6421b808b123a13f4072829904ca056c5db82ab212603cc03680e502262f2c199862300c62e32155c0e516ce29b403684370543033c82c429981ca265a145cf5b0d7a075a143ceed013d09ee07286e1145509de4c2804084db16b410280a684a73dfc19d422988c6241a0d9c4a519e62f8a007c0910b5a003a072d0050366157c07286f90e1616944cc41b384a64014114808b01ca1be4348855f04da1c2c6cd8f99203206ca136ce8b16d1094e1c48228847b141c1928e7d0a7213c211bcff9086d08a607286f9083e2f0c40742238d2e3cd4786420384da2672100c2ab000d07e60fc85b304ce362a0fcc5b50b5616c42d682671f5a0a2c7d0827683ef2f2c5508b8c83e7294c82c89f083c33e846da90c31fd5076e0d081f903ae069488941d7970601b450e829716b907367db8040833b1594384407f89fa098410281a703ae360c881401d880e020c05285ad033209840e6801d00fd01d60ce8075178906762d28b6b0ac6022c4908a2b01a2143c2ff8ee9172101d651585a5050e069403a419989fe100c070418f8932128c053418989fe0afa0b4c51f206902a64d88169154602a44d881690d7a2a8a0b4caab031205a4540810d1362159455385a50f1630cc2f285ef031e04e422f84db16f60cc20b4c9b10332235c55385a502d106660458950831f3a2c38d8507058242542638ca51f720c8c252814b068105a608680d102d1017e2098f510342017a0c4caab200a2aa20b7c6d70d86115c0fb8f6282d30a7c55182ef20b20a9c51882cd19ea3a9c85f85e503422544100871b0fe6098409c8aa721e22aaa07dc5a503d5003600680fa82c700340cc415d801a2f9a0adc00d1e6505260068f82828b00345cc4141801a1272097c00d0bf904560068e8e821f003480640f5801a28ea070c00d1d65037600682a081ab003422240d3801a1732053c00d0ab9025e13d88c9019e22a203acf131795018e38d86b716463bc4069404f87fe0102025c5dd04ce0a32020c04b014e013c11d85dd04ce0a340208b16809f013c55880411366001c05384cb106a01d45568063072202ac339836105e901d605380410bb6012c20280f4809f013c557804108be012c1c98b170b8e043a038c26902c5013e02089b3000e029c41a81a500e2018a020c0a700823264053833d153e018c0278aad00ea14bc41a4075867a141c559404f814e013c020c0a700820f4c7718a9f0282029c1e98ee313660d445588455067a15d402581a50982142472c8637188e254c3608629079209a472f80d48083050419e85a30082025c0844041808204541b44041867a029c03a8a9f0476054c72c804080eb0cf40538075155a26cc03185750a5e3e9c06e80cf1f621a440708c370d6e42a41378089068501d619e80a705ae08ec0a9812f028a14bc03a81ca828b05147d88509140d05162848a5e8283029c5578b6f10f62d1c5028fb105ae297209bc3d319d9048e2628006822b028c19e410f8b92045207ace6300b22c5c6cc40d5955e2acc5198507040a0eca053c0a7200a0cf2053c6f714150296131816f20b5024e1c6800680c30abc003404b867a4014025404f89c2184a025c0610096236402589b3067a168c027406180962ad202ecf7f00ae016458b8d731972005404690fe809f012c03080628097013c514804b01ca1bec1f8833c809f013c06b809305ae3f0c11d8ee307ae1384532841d012e01746a186bd08d9)))) (q (q (ReplayFast.packedGroup 6 0xc840d781c9001a226c36c86290d263d8c7f0830a80cb00740f08065021a007402181e103ae0ac41914065803a07840368043005e075c102825b0392003422b80650db21a4c0338fe10219019e05e80cf021901962798e9f076d00be00e840504c60194099802f04ee430a017c01d03c2004c131840500ca04c40338177005d019e202826303a2095c0ea855b02e209ec0204065803a0784009840504c601f403b806504f6019c122828680cf007420281e1002601f4032827b00ee1da2032c277008208f4105402f84f61da200ec263003a00bc27f81410bc20194035402f803a040c849801d0442040c13185e101ea00bc0e8825703ca156c09882bf05f20102017c01d0442040c03a82630b5a09ac01781e5049e04c40a88067012a3e242124067801a0c84788828f0afa05247c48334805f040c366401d803a098c01784ff028217840328068805f01d400e804303ae0034283802f17a60bba017c00d0086075c22b8561185a0cac61685a3076215d41c6871b0dae1bbc6d28c1a803b01d402181d709a20074096800c803b01d4079801d05de0bcc148800c803b010c0eb801d00ea168c08f401d803a03cc03a807f0019007610280ff01e6019c03a804303ae098c04f81410bc20034138801d071200ba04fc205081a0cc464f86a70c061794390800d076e316463585d880ff0c945e8907b067901d604f8221014a17841a985ad04c6034c03f8075051602fc15f804106f2057c07b81d103ca04c205fc04303ae0eac85d817c814b01fc849409f80ea07dc006828b064a02f42d3819d0d4239cc11b407f820603cc03a804303ae0034145817d06e60ba203ac075001901a62038083014a050427f826319ae04cc082852d050a04040348257072a0d541068b9a80d7101c04180a50206335c082852d0202027c14d80948087010c006808b04c601fc283806b053101fe05e84fd02420c942b285a5220a1c2476585a109e23a0c29d81c9041e06840f4404380d6004c13185ad0206088402188b70bc2091413d843b026201dc169406b80d6040c849406b83c207ec0f0808b00d602fc070807f029d038604581e1017e13f47908361051e00341ab909301e6090c03682ef06620a2c297832a817f152c05f90e50afa139a05fc369022e0032035c0bf00d6098c5cb40bf817e0a3c0f0808b001a13f452a8f21049213740d381a9054e0c9c0918325025e398409480e0829f098c1388f4b1ec104be6af80ff212502fe244826304e202fa094c343071e07da091c2ef06620a2c19585071205045e15380e105de0a2c10f832a81c30d5c19283470cfe1a841f2834303ee05f432a823680d716f427e90930252049c3cb404587163892021c2210206098c04a8277008201ac2ab82a309fa082c021804504a9025608182210591017e0208703057d00f602f84fd022e099404a812303d2072402f84fd01c20e840f08097051e003422c85a709fa14441b0803d09e60cc42f28c32807b0994006832d06c20c946b0803d002e1a02070c1b301c1048e09182710689048e02f84fd04ca02540f78117025e048c36385df1f69048e0bd81730d8e027c0ea8186812b045c2ef8123012a23e4849817b03aa0daa091c05f034e13f4132822281c3078c07041178246045c048869682470a3c006845900be0e84204827b06ae0d8458c812185160cc40ad832a822f0a3c0068459022e0e64048805f074213f42ef83610a2204842a8846101c2078c1938383059e05b4091825d097a124c36785e30dae1c7c16c828b038210441954123874213f40f0871317b504861cc84fd1b42095417e830d05720e0c19381e2822f0a3c273812303c2025c1b0851101ae35b202fc1d700be0a3c04b8c630179017e04b81d7051e05543cf805e815b058c06880ac812f078404b866106c5025e0f0826707721f540f083631dc61fa40cc81170fc223f419b81210336024c0a7866f05ae025a090c06106de048415680cb11dd025e04b8010877307841b185df0476262c3ea426783c2177c2db826706c62c5c5d642678cc207841b1417984ce05e42ef8bac876f141c14543b5908e368a1c8cd8701d636e21c5ce2b07c236aa1c3c1d7034a02f40aa436584c6040c75a4341897a184c5de42f3868607dc205823685d30ebc1e742d585d20b52003c2f3000d0bd617a800685ef0bdc00342eb85d6001a178c2f1000d0bb6176800686730e4400342d185a2001a19bc4d9000d0cbe1ef83bc865b0f7c19b432787be0ce2020c38700810b261b28040857f0c9c020429b865e010213dc4190081091620d80408207040c020423d87720102110c4010081078e1fe8040836716ac020407f844201fa0d7c263057d02fe05f829a805b035c016415b8ac62602090c46907cd02f60b1827b017a075c00690130b46056c1968c5d0241056e0b1827b017a075c00685a3202613bc62e84ff1ef60c842d18bb913421ccc81440bd82c60d0427e83b5065a06bc0ad845f001a09ec1368221058206cc02080bd0352078c24b833b097a001c213865c8367438c19d415b851e06bc13083b5065a13f40b18509001a0b2c0d981cb02b60104736823d058106ce14784c702c606cc37286e3040a0e2a11ec4590ae6168c16c8325075e1b6459086531e2106be0d785ab047a0ff408382ca847b0ed419681631cda072c1c7891f0675) (q (ReplayFast.packedGroup 6 0x1bb402c80571a7a3504048801905d60b8469f404f801a1774843900a800700347708153005e027c00180ab009e246405680a5067237440068ee1000e15942ee81ad04ca227a052c097000e028e07c80a0809f02ac027802f000e028c3fd85a9014902ee01780070fc2028c3f440ab801a000c0a98ee101560b1c0d640ab805e035c6954003801a054c027809f1dc2001c0d28443000602ec05e8339017e024c06180ab14922c6c7d8885a8187001c3fb897d1f62248a05fc06b000d02f60068f39005e035c14040bb800e15946838a4e8007003400381a5009e3b840178097123202b405d80d10142000c52740bb801a00bc00381a51dc2025c056891902a615944898339123d02b61148006814b0034770802f000e1af448c409f801a1bb4771409d80c219ba009c07d0a12004a041c5730aea04e2017c00d1f8600bc0ba81cf1dc501561c78af6809f0b5c006404b801a150c79b402f80960032003c09d001a001c02a89d3009e00bc08486610396278c2978153037101560068055086e013c01786610396021c64c8a1e80ab003421b804f005e19840e58055010e27ca02ac437009e0ac41d68be0809f00344f2800713aa00bc02782b1193227e2027c00d005e19840e5800713aa0e3c7718fc3001a0c4418b8aca805f003411d802e809300342ca8fe70dda01246ae82f11ab5012617682eb1ac900be006802f01ae3b8c1eb80971fde34f47f386ed1a7e0bac6a0402f801a3b8c0f083d6800f00347718007005e05e41eb402f801a012400381090cc2072c01784371256013c49a85050a5e24ea027c39700190126003892d005f00342ee81f90229001e0068007005e326400681090cc2072c4fc89eb1172011c50f402f801a00bc0038049114624ca024c02f000e01244fc8a1f0156072c19c82728093228c006402f801a012404f808300aa0e8458081cb009e0294500802f0271029619c80a504e62892041c049000e27e450c8a1f0106072c055c4030311029619c840b0aee0b447d4903e813f003402480071dc627ac1d083d680930034003804913ca27ac4f689f3010607f40e54083881e020a024c92d066e042402488bb07262892024c00d1dc60f5c2018109000e012479681fd1171012600682d10aee025c2ee86950d1e1a642e7869b0c0e0bd481f8a3701e1001e00680070212035c33081cb0092027404f80cd17e62fc41bf892d1602013c1718a00813f00340a98661039622cc45d8ec71181027611d800c8093003400388b1047600344f281090cc2072c0a989ed161e27ca003c1090712003477183d708060624003806113e6168c5388048800f003477183d7012e10dc7b186c10d9239dc30b85eb0bfe0f1c4f289f30aea141c0778007079a174a04ac2f7181e19ca022c62f0089020e19c8b9c80fb092c0e540779c3638bc1758e2280df01bc82c82ba80df098c10285630b4613bc3848ea70bca39dc29d853107522eaa036cbab01a203ea004c0cf01560022031c4c700c601b409c89b9098e04341088ac680db0cdc268806f136e02a4268810d04222b02031c1cb098e134419b80a1019e018c037806b81f62eaa031c0a1019e03ec5d84043801a15e426d80c51af2428a017c3391855007604c8ee4802715d46298ee8801b003419d81630b460b040218013012e44aa009c3b3001b018c009800d00d600ba009c043003a0d4c2b28c250025018e006836320b1004e00682b703223ba4031400d808601dc00681e10026051c0418643070e022c036807c810701dc006801302ca01b6067806c80fb028404e8081066101de0068013005f03940a381ea801b00bc03b800d028e0aac2b28043012e1c2c38d82b521ea018a03bc147050501962d18563075a15d4243403f80c200fa021c10d00860ccc03e82ae80870b2c150806c807f0e244fe403d807e06344a54023827210445da401d85ae025484982d7003a0984032802300ee09c47d0809e80470b5c00e803d0afa09840328363001a23e40e4909301e609c410285ad0176030c11c826d031e075c01181990105008e0118042813f17c40f84043801a07ec1798fa103e213fc0218327064a1344730403d85ae0d84288801d06c6035c01e83d91ad502560d08013017a0d8c1a98e7e80cb01f42d6806503c6041c0068097033223e40e4808383ae07cc28381d708ae31b40ed86d9012a0c2a032c205017a020c00680130a0e019404f81d70a0e01f48528b94813f168c2b284fd1f9e1fcc52a84bd1d0a0a9c19c82cd03ea0282032c00d04c2027c0eb84fd0aca07a40e48064813f0a3c22c85730eea0f12041c0bd002615941a984ed0d26020a04ac6290d263ba419584d10935020e0be8237015a3ba203fc6e50dc61b5c73b83a880fb02f4009811d001a0d4c08685650e161c6c38485a1040a0984691853b0a620ea414c4077829a43aa03acd191b5604646a04065851e0194006406b822603440b24069871e0282033c221008101961b08758805f004c157801d8ad6004e032801304d600bc08180f3003a0784550829880cb00740f080a880870cac14583b716ed004e10281ab0392075402181d7003a0784017810300ca003407e80f3002615844c884570ac22ff45ca8321076e0e7c0cb4065875e0432017c02f003a10142d6804303ae098c03284ff0106335c06a8133030a3bdc06382a71736) (ReplayFast.packedGroup 6 0xe61eb8000804f3a4c77d8753007202f401340ad8276102420880ac80631424018409f8a3e38da028c88b00e60422000c09f000100d619c8028800300d4098815301ba16ec2de80010e3231a40144001806a054c24f8001026203742df85bb01de039c02881bf1ba500f651286bd177d00d601e8511023a32d4065801b03ce252c01a80b7029104760008901038600e471880b78d521d8201ec5111c6604d470e870f0a1238cc05b8e31023a00f42dd8158807b00f40acc0ab01b9047607682d1023900f62df8cb5007a025a09ac0b71c6204d41b88760826b0c2417240b7897a02da089c205022501a61008068823b14145c740e3846a08bc1028176817b005c02b40b78156038a054c563000d003e0078f670151018e00380610402047201bc5bd0b7e0762007c0b7006e02a4007868d01ae3e840ac8263026a121403140b7806e02a479380ab218602cc05b81670471018e0ac8063018602ee0148de901ca379a031c4bd017602f201bc0a9001e00a47938037223e023c06b90c30436419c359821d037a307c0b18a6f0a1e17fc67f82771d42001a001c00300c506be0018246801b0e0400641ab80060dea0d4c00312a9069e0018202833b4284006407b800601ea0cdc36d00190666001837c82ff000c0bf4197869600320c8c0031fa9063e00182bc81830304006418d80063d320c4c0030b1d061e0018d6e830b000c4a8418380063992073c0e7001906060018d0282fb0c3c006417b800639d20bcc003157105de0018b3e803f000c00f4175800642e20b9c003030505c6001837682db000c419416ba0f200320b3c003188105960018f8882c70d44006415f8006442a0add05f00190556001903082a70fd4006415180061d920a7c3d3001905262cf800c828f0f2c006413f8b22003209dc5db001904de2c5800c826315e4006412f80062a32096c003157504a600188dc8247000c471412180062a0a08fc003150d04760018a848237000c45541198006236a08bc0031139044e001827e8223000c0c0410d800620ba083c0031071041600187d88207000c41b4101800620f207fc003108103f600189b881f3000c4db40f7800626fa07ac003107503ce0018abe81e3136c00640ef89be0032076c4e1001903962ca800c81c7077c00640dd83ba003206ac0031249034e00189568197000c4ac40c580062b0205cc59300190246001899c8067000c49e402b800628d2007c02b00063c9c7d0800f1e4e023c86186b3017202dc622402b801a138401580bb1b9a070c6f4402b80561d4c861402b81ae069c27e8269005616b4111402b8006003427e80d704d200a4270860d03b23c9c7af8f0d0066419c110809106921bac0ff82e70056008c73381c31c0902a600682810151030e00185f4816b000c0db40a99aca070c0e28d37003634ba023c003021a02d40628003016a042406580c301aa02a42ba840f075a011c21688ab0d6e1ae434886a30c723ba406983d1040603ac00680290b2a10a42ba840f044a3b0481f80dd01c20a946e240e18006044206ec2a51ccd03560848d63019a035400680030152089460885031372137c67440d5800622ac038892481a7081483080f319a2040a065c26b018a02d2061c0c7016a0324001840f085a1adc34880c28193000c05440c580060a5405440c39dd2043205fc6bf086502f60e18dcc817706fc0e28e06816b072c001800d021215ec0868c9b016a035c45580cd001a02ec19b82811ac902ee00680030bb60f4c1cd80c913720d0446740b5801a15ec00180b504d2249205ac405172e003400185db07a60e6c064844713720d0462140ad83c6111a055c57b0019010602082bf06f2057a03ac00d00060824010857b037a08d45ef8b40808b09a4110834c8053000c02288410152000c0228029021a016c41b403b88fa3f8c01d8ce71e2a17247648ef680a3094c0d640459c5202b405d8fa101563c3c03a83911a8200dc861906701ae014405a8edb01220e7467f804504ed01d60018fa1015619d46048d41025601d412340ad815602b205dc00d0156027c1e980ad9ece015c02c8d41002a023407483908157003463f8b17026e000c0068b170d1a3e840c08fd506ee060c68181512142137c194409f99da0032014c00d014a027c6a0802919d9029600187ee813f035c202826903b100a600683d308523dfc58b805700b234646dc80150052023408d816b01d204ec6c3409780062572027cc9710c1012e0018abc805f000c4d6401984320372003c10d0007003411d800d1dc6000c04b83d7193202ea001c00d009e00bc06b8003000e3b8c04f83ad014a006433083c31f621a3c34c8e770c0e012c07682d70576059c46989411199012e006802f01ae02ac69f8ee300060064330804f079a350c67f80e31a4a0c74189869704ea012c09f8d2a815700347718003005e035c00c83051f850296006804f013e0eb41e186990c320b5c1ac409f801a3f0c0068ee3000600bc06b80190cc2013c00384e1014a027c132825f035a071c69540a5800e0a7c5af409f801a0284027802f01ae17742078d4301c60a32027c00d0006001c04f80a502722d0c055826505ae292c7a8863f1cee013a055c09f12e1029604f802f000e218c06588f2813f003404f8ee3063a3f0a04fc00d005e00b40038ee307ae025c0f540199fde))) (q (q (ReplayFast.packedGroup 6 0x33d47958117019603bc7bf809d00c204ac019824d028a0ed4382801d07463782002c005012e000400680ef019615cc0768309062a0c6c2d180d3000e06b40618001002612f46d88d311bc602ec6f2813d05660aa41df804d06ba068c37e81b1036a02bc17f400d800e0004009802700ae016400b808f001a008c698400d837e004c01180c31a7203c40de4005814a000400980051b7d000e2888d6a8003006c0008003002209842d684fd01fe0424080800d0206032428385a3000e0eb448182251a02021c1538385020a305c086400d82b60304064800d03c5004627e80ff02120044055802502d6346a012c025021a022c0bd9058804b040c2d180810a0e040200dc00101490036871810c8007000408480ff020e168c1b384d10d3d00060018001019e001a001c007001a072c064800301ed0036055816b01ee04ec00080c7001a011c049801b1fde2c5c7d0807108fa24a2000c001004a02ac07b800702d6072c06480038dc214ba000c0ab004a00a400380f7066e00b409d814700e2035c0008002805b072c19c800f017e31d41d18187031e088406e402981aa00960038021863e07aa000c0490001007e0cb8000803304fc0004015826e0002009c0e50001002e00580ef162d002e0008019003e086c009800b088202e40bf8015028229bc59640198002004c0058441017205fc00a81410322007c1eb8301032a3d0c1ba40158026002c220818880170054088800b0442169c010801f080e058410d802d06ea001c78d840d075e0664663400b803200c400584650aae007c0108013002a00a40888263004a04940b08c6f00be086c1ba8f1b08160322018c0150322059428a4019803200540098165060e0b7a00cc001005216dc0988019006100a600a8029022100c62328013002a04c425b82db07ad00b6010801500f20442014cfa10d1a05c40a68132804b168c04b40218d1a00540888021040a09a40b28025024e3e7c0858eb4804b00540888021040a057c0a6817080430004009801502ca044405c818d0042305c86f81148043001c00a801f0436058401280290b4600b40188021057500c610d8c96805b168c64b81ca8053086c01680290396036c4d4402d802222142d4804e8053033c0c580c4804b04bc2d1802f03d6033c42c805b10a9008e06a80cf014900861508102803f004c00a816508be007c01082fb0375008622f8fad04b1007e00983d7002b04c40b58b16802704c40a3813b017a0442001cfef1ab10006001817d0002053c00a8213039e004c78786ed006200a424f851f00ed006e00380cd035d00560018001029e005402b40038006006c0108f7f00023c3c3768b171ece00a423e8843003e34f403480350241008607780bd0339006e0018001003603bc18c8111005a00a41158007031e05d4064802103d6033c02d4021828607aa00dc003003600841c28023000e2f0c07c81eb01522464051891f0451008e01083850712001c03080948043000c014801b0672072c02580a10b4600fc051806a8037066c00d8042803f01f41d180e70052033c02a401d812602da001c0ab000611a400e85251a1e369c374855b0aaa043a00ec01d003e010401c800100060c74234819d19420b0c01080eb017a00dc05a402188d204240d282171ba9007e0558191003a038c0c181650222067c0de8cb500420094103835b0466029c0c6832f06c90076036801f004607ec00e8f691ed6073403a4023981201b400f8051007a008c13b8045019500f60008039181201b400f806f033a0c5c01480510272037c0018469190a147c033803c80df16f42df852b00dd007e028806d000203840c1801f1eae00a413b8023013d0146604805102e601b40638fa1025501be2de83ba80a301440378503010619d469240838002007c7ae902e80df01bc0c18f5d1a8d01be6928dbd013219b2028c003097e1584028850900de072c08480c90a5e001a028c46900a20324003829701ed01be2d1808300de07ac050406f8a12233c215867c80db035c088802d00da349400381eb031d01b606b806d02221fa466a8e7b0286001c058816c80db044430e811c808300041898038806302ac73c8205011a059c88c40138156016402b808f011a005c00a81bd01d239e4089822e800700041eb80310192000c0418013000e14bc2838154802704d4207805b16ca19f2001c0130006224407688950a0a131c06c4003802603b40648041144a10dc282800301b1010614b8006806303240e58031110a0a5c05040318396032400980ab00020f5c05080ed033a16ec2de85110062036488f827900da097418181a1008207b418086430576074c13e822d095a0a22020c557015608d40ab823118120102036c1cb0aca0a9c760869307e1004e0098873167627e406780fb1701004e03680f30812031400989410e361a4407c806f0162219a037cfa7000d01b604d80c5081e072c050888100fa01b40378912802702840098880813700e4000831d0135019e6c48c0909d60eac1d88066813703cc01c809b1c3e38d424585111c6d026e000821b060a0a7463e82fb033a389c0148e190b7616f419f834f165e21e459240998132026c28b41358a22158c5b28c8c823b01ec69240e78746445c01440dd89fe22f201ac3a3006902f67d08037030102de19c896c816b04446a280b51a49) (ReplayFast.packedGroup 4 0x35c003800d0232034400140098036003400380d10002004c00284fd0022122406b80030a1203fc004801f02e9006e0008013002212240d780d7024614241138d6a80330064000401780e6003200ac4e5000100460768000801b035400680f901ee004407e85a3000e0004077803e8023004407c400d81ee001c0008013003203b407880fd0a120034134810901ae032408d852f00ba072a008c0d50002131c244846909ca03dc00885a30ae614240488e2d194a069c0848017002a10da00bc00704d203241bf811a802b14242b98e2d2016396422a815101aa001c00a835f05ba19c400b801b0d9e124c0b4868318ca12a436082410526019416a401b8a1205bc81d84ff005d005e22a86e50dce1b0c32481691895005600382510a4600bc37284ff2075004607b80fd0a1215cc0a880d5000212f411f8261040a004407c84551cb238b4805814b04de10dc044807f0326148a008c261001b000407684fd010900160008005162e0c6c04b800b014a000407680cb030a034c28480070a5e06a40008013015a3962002c097000a00047b380ef019614242b980ed01a63c9c047801521861acc10480b3037a08e413583a6800b001404b80070002004c00680ed01e2032c2848059004639c46b5400d81aa09ac2d180070002006406981ad0186)) (q (ReplayFast.packedGroup 3 0x140d28001097a002400380030cde11cc3658619001603bc0158145208e04a2005c00d000a002400084bd034a11cc3658619002a002c00981a5042a031c630817a802700640028001097a00340d284730d9618643378009000e08540688033028a045a004c005000212f4003800900c244440064009800212f40038003001a03bc029811e800b041c00180f3000e00340678001097a03bc0028f670011001600c8007000603cc0778013001a033c0058f671efe398c694803b19e205e2001c0070006005c0068107019e0082001c00500060044038400980c60b146ac80131aad000e00080130012005c24480c50a12) (ReplayFast.packedGroup 2 0x140088005000203c400180cb000e001400084fd003d001e002800101e2000c0968005000203c400680030672001c07a80cf001e02fc0c38cef074601ec065801902b9001600c8001097a001400480070006002c03080ef002605140d5401380020014003800b00c203bc001800d074a04a2005c019001a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23710 : (runProg 6 (evenMask 217) (s23710,get4 s23710 0) p23710).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4433 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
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
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6273 := (m.poolC false [12, 39] [57] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 54] [57] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [36, 39] [57] 0 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 54] [57] 0 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h20 h24 h28 h30 h44 h46 h54 h56 h64 h68 h76 h84 h90 h91 h106 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u24 (R u20 Z1189 20) 24) 56)
  have u22 := (R u56 (R u24 (R u20 Z1195 20) 24) 56)
  have u32 := (R u56 (R u24 (R u20 Z1200 20) 24) 56)
  have u8 := (R u56 (R u24 (R u20 Z1201 20) 24) 56)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have good : Claims4 f s23710 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4788 u76 76) u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1235,(R (R (R Z5389 u90 90) u107 107) u127 127),Z1235,Z1235⟩,⟨(R u126 Z2384 126),Z6164,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3384,Z7603,Z3384,Z3384⟩⟩,⟨⟨Z292,(R Z4883 u76 76),Z292,Z292⟩,⟨Z1635,(R (R Z5599 u32 32) u107 107),Z1635,Z1635⟩,⟨Z2608,(R (R Z6554 u28 28) u44 44),Z2608,Z2608⟩,Z3672⟩,⟨⟨Z632,(R (R Z5020 u106 106) u127 127),Z632,Z632⟩,⟨Z1849,Z5696,Z1849,Z1849⟩,⟨(R (R Z2821 u117 117) u120 120),Z6899,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3863⟩,⟨⟨(R Z807 u76 76),(R (R (R Z5281 u22 22) u107 107) u117 117),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u71 Z2023 71),(R (R Z5803 u107 107) u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3092 u44 44) u64 64),Z7218,(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,Z4393⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4819 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z1374 91),(R (R Z5408 u90 90) u117 117),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6272,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3451,(R Z7752 u28 28),Z3451,Z3451⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4927 u22 22) u106 106),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u65 Z1701 65),(R (R Z5618 u32 32) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2647,Z6608,Z2647,Z2647⟩,Z3733⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5056 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1871,(R (R Z5724 u107 107) u127 127),Z1871,Z1871⟩,⟨(R u56 (R u24 Z2897 24) 56),Z7059,(R u56 (R u24 Z2897 24) 56),(R u56 (R u24 Z2897 24) 56)⟩,Z3885⟩,⟨⟨Z864,(R (R Z5330 u90 90) u106 106),Z864,Z864⟩,⟨Z2074,Z5830,Z2074,Z2074⟩,⟨Z3124,Z7290,Z3124,Z3124⟩,(R (R Z4555 u106 106) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4837 u32 32) u76 76) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1458,(R Z5523 u107 107),Z1458,Z1458⟩,⟨Z2498,Z6348,Z2498,Z2498⟩,⟨Z3564,Z7774,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4951 u90 90) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1754,(R (R Z5642 u32 32) u127 127),Z1754,Z1754⟩,⟨(R u20 Z2670 20),Z6672,(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3775⟩,⟨⟨(R u7 Z716 7),(R Z5224 u22 22),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1928,(R (R Z5759 u106 106) u107 107),Z1928,Z1928⟩,⟨(R u121 Z2949 121),(R Z7132 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4067⟩,⟨⟨(R u20 Z974 20),(R Z5352 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R (R Z2157 u44 44) u46 46),(R Z5858 u117 117),(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,⟨(R u126 Z3204 126),Z7459,(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4667⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4858 u76 76) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u126 Z1535 126),(R Z5562 u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u121 Z2541 121),Z6440,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3632,Z7840,Z3632,Z3632⟩⟩,⟨⟨Z500,(R Z4989 u32 32),Z500,Z500⟩,⟨(R Z1814 u67 67),(R Z5670 u106 106),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2706,Z6710,Z2706,Z2706⟩,Z3823⟩,⟨⟨Z758,(R (R Z5249 u22 22) u107 107),Z758,Z758⟩,⟨(R u7 Z1987 7),(R (R Z5779 u106 106) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7162,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4251 u22 22) u127 127)⟩,⟨⟨(R Z1075 u117 117),(R Z5371 u90 90),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2310,Z6080,Z2310,Z2310⟩,⟨(R (R Z3315 u120 120) u127 127),Z7541,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩,(R Z4745 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4792 u76 76) u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R (R Z5393 u90 90) u117 117),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2401,Z6208,Z2401,Z2401⟩,⟨Z3390,Z7626,Z3390,Z3390⟩⟩,⟨⟨(R (R (R u7 Z317 7) u8 8) u23 23),(R Z4892 u76 76),(R (R (R u7 Z317 7) u8 8) u23 23),(R (R (R u7 Z317 7) u8 8) u23 23)⟩,⟨Z1655,(R (R Z5604 u32 32) u117 117),Z1655,Z1655⟩,⟨Z2613,(R Z6562 u28 28),Z2613,Z2613⟩,Z3690⟩,⟨⟨Z646,(R Z5024 u107 107),Z646,Z646⟩,⟨(R u68 Z1854 68),(R (R Z5704 u117 117) u127 127),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u56 Z2830 56),Z6927,(R u56 Z2830 56),(R u56 Z2830 56)⟩,Z3873⟩,⟨⟨(R u1 Z823 1),(R (R Z5291 u22 22) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u56 Z2038 56),(R Z5809 u107 107),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨Z3102,(R Z7254 u28 28),Z3102,Z3102⟩,(R (R Z4429 u32 32) u106 106)⟩⟩,⟨⟨⟨Z35,(R Z4824 u76 76),Z35,Z35⟩,⟨(R u91 Z1379 91),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2454,Z6284,Z2454,Z2454⟩,⟨Z3458,(R (R Z7759 u28 28) u44 44),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z369 71),(R Z4938 u90 90),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1720,(R (R Z5623 u32 32) u107 107),Z1720,Z1720⟩,⟨Z2652,Z6636,Z2652,Z2652⟩,Z3739⟩,⟨⟨Z687,(R (R Z5197 u22 22) u90 90),Z687,Z687⟩,⟨Z1888,(R Z5737 u127 127),Z1888,Z1888⟩,⟨(R u57 Z2936 57),(R Z7078 u44 44),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R Z3993 u76 76)⟩,⟨⟨Z909,(R (R Z5339 u90 90) u127 127),Z909,Z909⟩,⟨(R Z2082 u120 120),(R Z5837 u127 127),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7322 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,(R Z4583 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4843 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1470 u30 30),Z5536,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2502,Z6382,Z2502,Z2502⟩,⟨Z3570,(R Z7787 u44 44),Z3570,Z3570⟩⟩,⟨⟨Z444,(R Z4969 u106 106),Z444,Z444⟩,⟨(R Z1762 u106 106),(R (R Z5648 u32 32) u117 117),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u20 Z2675 20),Z6682,(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3782⟩,⟨⟨(R u7 Z723 7),(R Z5233 u22 22),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5763 u106 106),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2954 121),Z7137,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4093⟩,⟨⟨Z1023,(R Z5357 u90 90),Z1023,Z1023⟩,⟨Z2200,(R Z5868 u127 127),Z2200,Z2200⟩,⟨(R u126 Z3208 126),(R Z7491 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R Z4695 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4863 u76 76) u106 106),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u126 Z1546 126),(R Z5577 u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2560,Z6464,Z2560,Z2560⟩,⟨Z3642,Z7848,Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z4993 u107 107),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨Z1818,(R Z5674 u107 107),Z1818,Z1818⟩,⟨(R (R Z2718 u84 84) u120 120),Z6886,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,Z3829⟩,⟨⟨(R (R Z779 u8 8) u32 32),(R (R Z5257 u22 22) u127 127),(R (R Z779 u8 8) u32 32),(R (R Z779 u8 8) u32 32)⟩,⟨(R u7 Z1995 7),(R (R (R Z5785 u106 106) u117 117) u127 127),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7168 u44 44),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4271 u90 90)⟩,⟨⟨(R Z1124 u88 88),(R (R Z5375 u90 90) u106 106),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R Z2319 u46 46),Z6111,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3322,Z7559,Z3322,Z3322⟩,(R (R Z4750 u76 76) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4797 u76 76) u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5398 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2413,Z6228,Z2413,Z2413⟩,⟨Z3427,(R (R Z7737 u28 28) u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4897 u76 76) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u1 Z1666 1),(R (R Z5609 u32 32) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R Z6568 u28 28),Z2632,Z2632⟩,Z3708⟩,⟨⟨Z651,(R Z5035 u127 127),Z651,Z651⟩,⟨Z1858,(R Z5712 u106 106),Z1858,Z1858⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z6950,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3877⟩,⟨⟨(R u65 Z845 65),(R (R Z5297 u22 22) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u56 Z2047 56),(R (R Z5816 u107 107) u127 127),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3115,Z7258,Z3115,Z3115⟩,(R (R Z4467 u32 32) u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4828 u32 32) u76 76) u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u91 Z1389 91),(R (R Z5512 u32 32) u107 107),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6312 u28 28),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3472,(R (R Z7764 u28 28) u44 44),Z3472,Z3472⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4942 u90 90) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1729,(R Z5627 u32 32),Z1729,Z1729⟩,⟨Z2658,Z6646,Z2658,Z2658⟩,Z3754⟩,⟨⟨Z702,(R (R Z5201 u22 22) u90 90),Z702,Z702⟩,⟨Z1902,Z5745,Z1902,Z1902⟩,⟨(R u57 Z2941 57),(R Z7091 u44 44),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4019 u76 76)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5343 u32 32) u90 90) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),(R Z5843 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3195 126),(R Z7407 u44 44),(R u126 Z3195 126),(R u126 Z3195 126)⟩,(R (R Z4607 u107 107) u117 117)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R Z4848 u76 76) u127 127),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1487,(R (R Z5547 u106 106) u117 117),Z1487,Z1487⟩,⟨Z2506,Z6400,Z2506,Z2506⟩,⟨Z3594,Z7794,Z3594,Z3594⟩⟩,⟨⟨Z459,Z4977,Z459,Z459⟩,⟨Z1773,(R Z5654 u107 107),Z1773,Z1773⟩,⟨(R u56 (R u20 Z2679 20) 56),(R Z6692 u44 44),(R u56 (R u20 Z2679 20) 56),(R u56 (R u20 Z2679 20) 56)⟩,Z3787⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5238 u22 22) u32 32) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1972,(R Z5768 u106 106),Z1972,Z1972⟩,⟨(R u121 Z2958 121),Z7143,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4191 u22 22) u90 90)⟩,⟨⟨(R (R Z1047 u22 22) u23 23),(R (R Z5362 u90 90) u127 127),(R (R Z1047 u22 22) u23 23),(R (R Z1047 u22 22) u23 23)⟩,⟨(R Z2212 u44 44),Z5942,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3231,(R Z7526 u28 28),Z3231,Z3231⟩,(R (R Z4719 u117 117) u127 127)⟩⟩,⟨⟨⟨(R (R Z268 u8 8) u22 22),(R (R Z4868 u76 76) u107 107),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,⟨(R u91 Z1580 91),(R Z5586 u127 127),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2585 u54 54),(R Z6480 u44 44),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3651⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),Z5007,(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1830,(R (R Z5679 u107 107) u127 127),Z1830,Z1830⟩,⟨(R Z2740 u54 54),(R Z6891 u28 28),(R Z2740 u54 54),(R Z2740 u54 54)⟩,Z3837⟩,⟨⟨Z788,(R (R (R Z5268 u22 22) u106 106) u107 107),Z788,Z788⟩,⟨(R u71 Z2010 71),(R Z5791 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3021 57),Z7175,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4288 u90 90)⟩,⟨⟨(R Z1128 u88 88),(R (R Z5380 u90 90) u106 106),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2334,(R Z6131 u28 28),Z2334,Z2334⟩,⟨Z3337,(R Z7591 u28 28),Z3337,Z3337⟩,(R (R Z4772 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4815 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z1369 91),(R Z5403 u90 90),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨Z2429,Z6248,Z2429,Z2429⟩,⟨Z3439,(R Z7745 u28 28),Z3439,Z3439⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4921 u22 22) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5613 u32 32) u106 106) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2643,Z6584,Z2643,Z2643⟩,Z3715⟩,⟨⟨Z657,(R Z5046 u127 127),Z657,Z657⟩,⟨(R u68 Z1862 68),(R Z5718 u107 107),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z6996 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3881⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5309 u22 22) u117 117) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z2061,(R Z5824 u117 117),Z2061,Z2061⟩,⟨Z3119,Z7276,Z3119,Z3119⟩,(R Z4519 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4832 u32 32) u76 76),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z1393 91),(R Z5519 u32 32),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2489,Z6329,Z2489,Z2489⟩,⟨Z3519,(R Z7768 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z422 65),(R Z4946 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1741,(R Z5632 u32 32),Z1741,Z1741⟩,⟨Z2664,Z6656,Z2664,Z2664⟩,Z3760⟩,⟨⟨(R u7 Z707 7),(R (R Z5206 u22 22) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1922 u117 117),(R (R Z5754 u106 106) u107 107),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z2945 57),(R Z7103 u44 44),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4041 u76 76)⟩,⟨⟨(R u91 Z958 91),(R (R Z5347 u32 32) u90 90),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u121 Z2126 121),(R (R Z5849 u117 117) u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),(R Z7448 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4643⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R Z4852 u76 76),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1497,(R Z5554 u107 107),Z1497,Z1497⟩,⟨(R u57 Z2518 57),Z6416,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3610,(R Z7828 u44 44),Z3610,Z3610⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),(R Z4983 u32 32),(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨Z1790,(R Z5665 u106 106),Z1790,Z1790⟩,⟨(R u56 (R u20 Z2685 20) 56),(R Z6698 u44 44),(R u56 (R u20 Z2685 20) 56),(R u56 (R u20 Z2685 20) 56)⟩,Z3805⟩,⟨⟨(R u71 Z746 71),(R (R Z5242 u22 22) u32 32),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1977,(R (R Z5773 u106 106) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2962 121),Z7150,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4240 u22 22) u117 117)⟩,⟨⟨Z1060,(R Z5366 u90 90),Z1060,Z1060⟩,⟨(R (R (R Z2291 u76 76) u106 106) u107 107),Z6044,(R (R (R Z2291 u76 76) u106 106) u107 107),(R (R (R Z2291 u76 76) u106 106) u107 107)⟩,⟨(R Z3235 u64 64),Z7532,(R Z3235 u64 64),(R Z3235 u64 64)⟩,(R (R Z4738 u32 32) u76 76)⟩⟩,⟨⟨⟨Z288,(R Z4876 u76 76),Z288,Z288⟩,⟨(R u91 Z1585 91),(R Z5593 u32 32),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2599,(R Z6538 u28 28),Z2599,Z2599⟩,Z3658⟩,⟨⟨Z621,(R Z5015 u106 106),Z621,Z621⟩,⟨Z1845,(R Z5686 u127 127),Z1845,Z1845⟩,⟨Z2745,Z6895,Z2745,Z2745⟩,Z3859⟩,⟨⟨Z800,(R (R Z5275 u22 22) u106 106),Z800,Z800⟩,⟨(R u71 Z2018 71),(R Z5797 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3046 121),Z7193,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4308 u90 90)⟩,⟨⟨(R u71 Z1172 71),(R (R Z5384 u90 90) u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2345,Z6150,Z2345,Z2345⟩,⟨Z3375,(R Z7595 u28 28),Z3375,Z3375⟩,(R (R Z4782 u22 22) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4789 u76 76) u90 90) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1242 57),(R Z5390 u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u126 Z2388 126),Z6172,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3385,Z7613,Z3385,Z3385⟩⟩,⟨⟨Z293,(R Z4887 u76 76),Z293,Z293⟩,⟨Z1638,(R Z5601 u32 32),Z1638,Z1638⟩,⟨Z2610,(R Z6558 u28 28),Z2610,Z2610⟩,Z3674⟩,⟨⟨Z635,(R Z5021 u107 107),Z635,Z635⟩,⟨(R u68 Z1851 68),(R Z5698 u117 117),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2825,Z6900,Z2825,Z2825⟩,Z3864⟩,⟨⟨(R Z809 u76 76),(R (R Z5283 u22 22) u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z2024,(R Z5805 u107 107),Z2024,Z2024⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7248 u28 28),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,(R Z4407 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4820 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1375 91),(R Z5410 u90 90),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2451 u127 127),Z6273,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3452,(R Z7753 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z362 71),(R Z4931 u22 22),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1703 65),(R (R Z5619 u32 32) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2648,(R Z6614 u44 44),Z2648,Z2648⟩,Z3735⟩,⟨⟨Z680,(R (R Z5194 u22 22) u90 90),Z680,Z680⟩,⟨Z1874,Z5730,Z1874,Z1874⟩,⟨(R (R u56 (R Z2899 u54 54) 56) u64 64),(R Z7064 u44 44),(R (R u56 (R Z2899 u54 54) 56) u64 64),(R (R u56 (R Z2899 u54 54) 56) u64 64)⟩,(R Z3975 u76 76)⟩,⟨⟨(R u20 Z866 20),(R Z5332 u90 90),(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R Z2077 u120 120),(R Z5831 u127 127),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7294,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,(R Z4559 u106 106)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4838 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1459,Z5527,Z1459,Z1459⟩,⟨Z2499,Z6368,Z2499,Z2499⟩,⟨Z3566,Z7777,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z431 65),(R Z4966 u32 32),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1757,(R (R Z5643 u32 32) u117 117),Z1757,Z1757⟩,⟨(R u56 Z2671 56),(R Z6674 u44 44),(R u56 Z2671 56),(R u56 Z2671 56)⟩,Z3776⟩,⟨⟨(R u7 Z719 7),(R Z5227 u22 22),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1931,(R (R (R Z5760 u106 106) u107 107) u127 127),Z1931,Z1931⟩,⟨(R u121 Z2950 121),(R Z7134 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4079⟩,⟨⟨(R u24 (R u20 Z977 20) 24),(R (R Z5353 u90 90) u106 106),(R u24 (R u20 Z977 20) 24),(R u24 (R u20 Z977 20) 24)⟩,⟨(R (R Z2159 u44 44) u46 46),(R (R Z5859 u117 117) u127 127),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨(R u126 Z3205 126),(R Z7479 u44 44),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4679 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4859 u76 76) u106 106) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u126 Z1536 126),Z5564,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u121 Z2542 121),Z6448,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3633,(R Z7844 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R Z514 u27 27),(R (R Z4990 u32 32) u127 127),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1815 u67 67) u107 107),(R (R Z5671 u106 106) u127 127),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6712,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3826⟩,⟨⟨Z762,(R Z5250 u22 22),Z762,Z762⟩,⟨(R u7 Z1990 7),(R Z5781 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7163 u44 44),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R Z4259 u90 90)⟩,⟨⟨Z1108,(R (R Z5372 u90 90) u127 127),Z1108,Z1108⟩,⟨Z2313,Z6092,Z2313,Z2313⟩,⟨Z3317,(R Z7542 u44 44),Z3317,Z3317⟩,(R Z4746 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4793 u76 76) u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1279 121),(R Z5395 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2402,Z6213,Z2402,Z2402⟩,⟨Z3422,(R Z7733 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4893 u76 76) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1656 u88 88),(R Z5606 u32 32),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2619,(R Z6564 u28 28),Z2619,Z2619⟩,Z3692⟩,⟨⟨Z647,(R (R Z5028 u107 107) u127 127),Z647,Z647⟩,⟨Z1855,(R Z5707 u127 127),Z1855,Z1855⟩,⟨(R u56 Z2833 56),(R Z6928 u44 44),(R u56 Z2833 56),(R u56 Z2833 56)⟩,Z3874⟩,⟨⟨(R u1 Z825 1),(R Z5292 u22 22),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z2041,(R (R Z5810 u107 107) u127 127),Z2041,Z2041⟩,⟨Z3106,(R Z7255 u28 28),Z3106,Z3106⟩,(R (R Z4433 u32 32) u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4825 u76 76) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z1381 91),(R (R Z5417 u90 90) u127 127),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2463,Z6288,Z2463,Z2463⟩,⟨Z3469,(R Z7760 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z387,(R (R Z4939 u32 32) u90 90),Z387,Z387⟩,⟨Z1723,(R (R (R Z5624 u32 32) u107 107) u127 127),Z1723,Z1723⟩,⟨Z2655,(R Z6638 u44 44),Z2655,Z2655⟩,Z3741⟩,⟨⟨Z699,(R (R (R Z5198 u22 22) u90 90) u106 106),Z699,Z699⟩,⟨Z1893,Z5738,Z1893,Z1893⟩,⟨(R u57 Z2938 57),(R Z7085 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z3995 u76 76)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5340 u32 32) u90 90),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z2083,(R Z5839 u117 117),Z2083,Z2083⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7357 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4587 u106 106) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4844 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1472 u30 30),(R (R Z5542 u106 106) u107 107),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2503,Z6384,Z2503,Z2503⟩,⟨Z3589,Z7789,Z3589,Z3589⟩⟩,⟨⟨Z452,Z4971,Z452,Z452⟩,⟨(R Z1763 u106 106),(R (R (R Z5649 u32 32) u117 117) u127 127),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u20 Z2676 20),Z6685,(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3783⟩,⟨⟨(R u7 Z725 7),(R (R Z5234 u22 22) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5764 u106 106) u117 117),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2955 121),Z7138,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4107 u117 117)⟩,⟨⟨Z1041,(R Z5358 u90 90),Z1041,Z1041⟩,⟨Z2206,(R (R Z5871 u117 117) u127 127),Z2206,Z2206⟩,⟨(R u126 Z3209 126),Z7492,(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4864 u76 76) u106 106) u117 117),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1553,Z5579,Z1553,Z1553⟩,⟨Z2576,Z6468,Z2576,Z2576⟩,⟨Z3644,(R Z7849 u44 44),Z3644,Z3644⟩⟩,⟨⟨Z547,Z4996,Z547,Z547⟩,⟨Z1819,(R Z5675 u107 107),Z1819,Z1819⟩,⟨Z2731,Z6887,Z2731,Z2731⟩,Z3830⟩,⟨⟨(R Z780 u8 8),(R Z5260 u22 22),(R Z780 u8 8),(R Z780 u8 8)⟩,⟨(R u7 Z1996 7),(R (R Z5788 u106 106) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,(R Z7169 u44 44),Z3018,Z3018⟩,(R (R Z4275 u90 90) u106 106)⟩,⟨⟨(R Z1125 u88 88),(R (R Z5376 u90 90) u106 106),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R Z2320 u46 46),Z6112,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3323,(R Z7588 u28 28),Z3323,Z3323⟩,(R (R (R Z4768 u22 22) u76 76) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1312 u28 28),(R (R Z5399 u90 90) u117 117),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2415,Z6236,Z2415,Z2415⟩,⟨Z3430,(R Z7739 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4899 u76 76) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u1 Z1672 1),(R (R Z5610 u32 32) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2634,Z6572,Z2634,Z2634⟩,Z3710⟩,⟨⟨Z652,Z5036,Z652,Z652⟩,⟨(R u68 Z1859 68),(R (R Z5713 u106 106) u117 117),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6951,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,Z3878⟩,⟨⟨(R u65 Z847 65),(R Z5301 u22 22),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z2052 u8 8),Z5817,(R Z2052 u8 8),(R Z2052 u8 8)⟩,⟨Z3116,Z7260,Z3116,Z3116⟩,(R Z4477 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4829 u32 32) u76 76) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u91 Z1390 91),(R Z5513 u32 32),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6316,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3501,(R (R Z7765 u28 28) u44 44),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4943 u90 90) u107 107),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1732,(R (R Z5628 u32 32) u117 117),Z1732,Z1732⟩,⟨Z2660,Z6648,Z2660,Z2660⟩,Z3756⟩,⟨⟨Z703,(R (R Z5202 u22 22) u90 90),Z703,Z703⟩,⟨Z1919,(R Z5748 u117 117),Z1919,Z1919⟩,⟨(R u57 Z2942 57),(R Z7097 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R Z4033 u76 76) u117 117)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5344 u32 32) u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u57 Z2099 57),Z5845,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3197 126),(R Z7413 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩,(R (R Z4619 u107 107) u127 127)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R Z4849 u76 76) u106 106),(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1490,(R Z5549 u106 106),Z1490,Z1490⟩,⟨Z2507,Z6404,Z2507,Z2507⟩,⟨Z3596,(R Z7808 u44 44),Z3596,Z3596⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4978 u127 127),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1779,Z5658,Z1779,Z1779⟩,⟨(R u20 Z2681 20),(R Z6694 u44 44),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3789⟩,⟨⟨(R u71 Z740 71),(R (R Z5239 u22 22) u32 32),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1974,(R Z5769 u106 106),Z1974,Z1974⟩,⟨(R u121 Z2959 121),Z7146,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4197 u22 22)⟩,⟨⟨(R Z1049 u23 23),(R (R Z5363 u90 90) u106 106),(R Z1049 u23 23),(R Z1049 u23 23)⟩,⟨Z2285,Z6030,Z2285,Z2285⟩,⟨(R Z3232 u64 64),(R (R Z7527 u28 28) u44 44),(R Z3232 u64 64),(R Z3232 u64 64)⟩,(R Z4731 u127 127)⟩⟩,⟨⟨⟨(R Z269 u8 8),(R (R Z4870 u76 76) u107 107),(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1581,(R Z5587 u32 32),Z1581,Z1581⟩,⟨(R Z2586 u54 54),Z6484,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3653⟩,⟨⟨Z599,(R (R Z5012 u106 106) u107 107),Z599,Z599⟩,⟨(R (R Z1842 u4 4) u44 44),Z5680,(R (R Z1842 u4 4) u44 44),(R (R Z1842 u4 4) u44 44)⟩,⟨(R Z2741 u54 54),Z6892,(R Z2741 u54 54),(R Z2741 u54 54)⟩,Z3840⟩,⟨⟨Z794,(R (R Z5270 u22 22) u106 106),Z794,Z794⟩,⟨(R u71 Z2012 71),(R Z5794 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3029 57),Z7179,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4291 u90 90)⟩,⟨⟨(R u71 Z1167 71),(R (R (R Z5381 u90 90) u106 106) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2336,(R Z6132 u28 28),Z2336,Z2336⟩,⟨Z3341,(R Z7592 u28 28),Z3341,Z3341⟩,(R (R (R Z4774 u22 22) u76 76) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4816 u76 76) u106 106),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z1370 91),(R (R Z5404 u90 90) u117 117),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2431,(R Z6256 u28 28),Z2431,Z2431⟩,⟨Z3443,(R Z7747 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z331 71),(R Z4923 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1695 65),(R (R Z5615 u32 32) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2644,Z6592,Z2644,Z2644⟩,Z3716⟩,⟨⟨Z663,Z5049,Z663,Z663⟩,⟨(R u68 Z1863 68),(R Z5719 u107 107),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u56 Z2884 56),(R Z6999 u28 28),(R u56 Z2884 56),(R u56 Z2884 56)⟩,Z3882⟩,⟨⟨(R u65 Z854 65),(R (R Z5312 u22 22) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2067,Z5826,Z2067,Z2067⟩,⟨Z3120,Z7281,Z3120,Z3120⟩,(R Z4539 u117 117)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4833 u32 32) u76 76),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z1427 91),(R (R Z5520 u32 32) u127 127),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2490,(R Z6334 u44 44),Z2490,Z2490⟩,⟨Z3522,Z7769,Z3522,Z3522⟩⟩,⟨⟨(R u65 Z424 65),(R Z4947 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1744,(R Z5633 u32 32),Z1744,Z1744⟩,⟨Z2665,(R Z6660 u44 44),Z2665,Z2665⟩,Z3762⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5207 u22 22) u90 90) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1923 u117 117),(R (R Z5755 u106 106) u107 107),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2946 57),(R Z7128 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4043 u76 76)⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5348 u32 32) u90 90) u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R u121 Z2128 121),(R Z5852 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),(R Z7451 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R Z4647 u127 127)⟩⟩,⟨⟨⟨Z194,(R Z4853 u76 76),Z194,Z194⟩,⟨Z1498,Z5559,Z1498,Z1498⟩,⟨(R u57 Z2521 57),Z6424,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3611,(R Z7829 u44 44),Z3611,Z3611⟩⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R Z4985 u32 32),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨Z1794,(R Z5666 u106 106),Z1794,Z1794⟩,⟨Z2694,(R Z6700 u44 44),Z2694,Z2694⟩,Z3806⟩,⟨⟨(R u71 Z748 71),(R (R Z5245 u22 22) u32 32),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u7 Z1981 7),(R (R Z5775 u106 106) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2963 121),Z7153,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4245 u22 22)⟩,⟨⟨(R Z1072 u117 117),(R Z5367 u90 90),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u107 107),Z6046,(R (R (R Z2292 u76 76) u106 106) u107 107),(R (R (R Z2292 u76 76) u106 106) u107 107)⟩,⟨(R u126 Z3302 126),Z7534,(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R Z4739 u76 76)⟩⟩,⟨⟨⟨Z289,(R Z4877 u76 76),Z289,Z289⟩,⟨(R u91 Z1590 91),(R (R Z5594 u32 32) u117 117),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2602,(R Z6544 u28 28),Z2602,Z2602⟩,Z3663⟩,⟨⟨Z625,(R Z5016 u106 106),Z625,Z625⟩,⟨Z1846,Z5688,Z1846,Z1846⟩,⟨(R u126 Z2815 126),Z6896,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3860⟩,⟨⟨Z804,(R (R (R Z5276 u22 22) u106 106) u127 127),Z804,Z804⟩,⟨(R u71 Z2019 71),(R (R Z5798 u107 107) u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),(R Z7205 u28 28),(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R (R Z4311 u90 90) u127 127)⟩,⟨⟨(R u71 Z1174 71),(R (R Z5385 u90 90) u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2346,(R Z6154 u44 44),Z2346,Z2346⟩,⟨Z3376,(R Z7596 u28 28),Z3376,Z3376⟩,(R (R Z4785 u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5391 u90 90),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u126 Z2390 126),(R Z6194 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3386,Z7624,Z3386,Z3386⟩⟩,⟨⟨Z295,(R (R Z4888 u76 76) u127 127),Z295,Z295⟩,⟨Z1642,(R Z5602 u32 32),Z1642,Z1642⟩,⟨Z2611,(R Z6559 u28 28),Z2611,Z2611⟩,Z3675⟩,⟨⟨Z641,(R Z5022 u107 107),Z641,Z641⟩,⟨Z1852,(R Z5701 u127 127),Z1852,Z1852⟩,⟨(R u56 Z2826 56),Z6908,(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3866⟩,⟨⟨(R Z810 u76 76),(R Z5285 u22 22),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2030,(R (R Z5806 u107 107) u127 127),Z2030,Z2030⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7249 u28 28),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,Z4415⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4821 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z1376 91),(R (R Z5411 u90 90) u127 127),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6276,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3454,(R Z7754 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4933 u22 22) u117 117),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u65 Z1704 65),(R (R Z5620 u32 32) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2649,Z6632,Z2649,Z2649⟩,Z3737⟩,⟨⟨Z681,(R (R (R Z5195 u22 22) u32 32) u90 90),Z681,Z681⟩,⟨Z1879,Z5732,Z1879,Z1879⟩,⟨(R u57 Z2933 57),(R Z7072 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z3983 u22 22) u76 76)⟩,⟨⟨(R u20 Z879 20),(R Z5333 u90 90),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R Z2080 u120 120),(R Z5833 u117 117),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7298,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,(R Z4571 u106 106)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4839 u76 76) u106 106),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1461,(R Z5528 u117 117),Z1461,Z1461⟩,⟨Z2500,Z6370,Z2500,Z2500⟩,⟨Z3568,(R Z7778 u44 44),Z3568,Z3568⟩⟩,⟨⟨Z436,Z4967,Z436,Z436⟩,⟨(R Z1759 u106 106),(R Z5645 u32 32),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u56 Z2672 56),Z6677,(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3778⟩,⟨⟨(R u7 Z720 7),(R Z5229 u22 22),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1937,(R Z5761 u106 106),Z1937,Z1937⟩,⟨(R u121 Z2951 121),(R Z7135 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4083 u106 106)⟩,⟨⟨(R u24 (R u20 Z983 20) 24),(R (R Z5354 u90 90) u107 107),(R u24 (R u20 Z983 20) 24),(R u24 (R u20 Z983 20) 24)⟩,⟨(R Z2161 u46 46),(R Z5862 u127 127),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u126 Z3206 126),Z7481,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4687⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4860 u76 76) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u126 Z1541 126),(R Z5565 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),(R Z6456 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z7845 u44 44),Z3635,Z3635⟩⟩,⟨⟨Z515,Z4991,Z515,Z515⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5672 u107 107),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6884,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,Z3827⟩,⟨⟨Z765,(R Z5253 u22 22),Z765,Z765⟩,⟨(R u7 Z1992 7),(R (R Z5782 u106 106) u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7165,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4261 u32 32) u90 90)⟩,⟨⟨Z1112,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1112,Z1112⟩,⟨(R Z2316 u46 46),Z6100,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3319,(R Z7548 u44 44),Z3319,Z3319⟩,(R (R Z4747 u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4794 u76 76) u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u121 Z1280 121),(R (R Z5396 u90 90) u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2404,(R Z6218 u44 44),Z2404,Z2404⟩,⟨Z3424,(R Z7734 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4894 u76 76) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1658 u88 88),(R (R Z5607 u32 32) u127 127),(R Z1658 u88 88),(R Z1658 u88 88)⟩,⟨Z2620,(R Z6565 u28 28),Z2620,Z2620⟩,Z3696⟩,⟨⟨Z649,Z5029,Z649,Z649⟩,⟨Z1856,(R Z5710 u106 106),Z1856,Z1856⟩,⟨Z2836,Z6937,Z2836,Z2836⟩,Z3875⟩,⟨⟨(R u65 Z840 65),(R (R Z5294 u22 22) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u56 Z2042 56),(R (R Z5812 u107 107) u117 117),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3107,(R Z7256 u28 28),Z3107,Z3107⟩,(R (R Z4435 u32 32) u107 107)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4826 u32 32) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z1384 91),(R Z5509 u32 32),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6292,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3470,(R Z7761 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u1 Z389 1),(R Z4940 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1724,(R Z5625 u32 32),Z1724,Z1724⟩,⟨Z2656,Z6641,Z2656,Z2656⟩,Z3750⟩,⟨⟨Z700,(R (R (R Z5199 u22 22) u90 90) u107 107),Z700,Z700⟩,⟨Z1897,Z5741,Z1897,Z1897⟩,⟨(R u57 Z2939 57),Z7086,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4007 u76 76)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5341 u32 32) u90 90),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2086 57),Z5841,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7368,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4845 u76 76) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1476,(R Z5544 u106 106),Z1476,Z1476⟩,⟨Z2504,(R Z6386 u44 44),Z2504,Z2504⟩,⟨Z3591,(R Z7791 u44 44),Z3591,Z3591⟩⟩,⟨⟨Z453,Z4974,Z453,Z453⟩,⟨(R Z1764 u106 106),(R (R Z5652 u32 32) u127 127),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u56 Z2677 56),Z6688,(R u56 Z2677 56),(R u56 Z2677 56)⟩,Z3784⟩,⟨⟨(R u71 Z733 71),(R (R Z5235 u22 22) u32 32),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1957,(R Z5766 u106 106),Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z7140,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4115⟩,⟨⟨(R (R Z1044 u22 22) u23 23),(R (R Z5359 u90 90) u117 117),(R (R Z1044 u22 22) u23 23),(R (R Z1044 u22 22) u23 23)⟩,⟨Z2207,Z5906,Z2207,Z2207⟩,⟨(R u126 Z3210 126),Z7496,(R u126 Z3210 126),(R u126 Z3210 126)⟩,(R Z4713 u117 117)⟩⟩,⟨⟨⟨Z247,(R (R Z4866 u76 76) u106 106),Z247,Z247⟩,⟨Z1569,(R Z5582 u117 117),Z1569,Z1569⟩,⟨(R Z2581 u54 54),Z6472,(R Z2581 u54 54),(R Z2581 u54 54)⟩,⟨Z3645,(R Z7850 u44 44),Z3645,Z3645⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4997,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1821,(R (R Z5676 u107 107) u117 117),Z1821,Z1821⟩,⟨Z2735,Z6888,Z2735,Z2735⟩,Z3833⟩,⟨⟨(R (R Z782 u8 8) u32 32),(R Z5261 u22 22),(R (R Z782 u8 8) u32 32),(R (R Z782 u8 8) u32 32)⟩,⟨(R u7 Z1997 7),(R Z5789 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3019 57),Z7172,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4279 u90 90) u107 107)⟩,⟨⟨(R Z1126 u88 88),(R (R Z5377 u90 90) u106 106),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2321,Z6114,Z2321,Z2321⟩,⟨Z3328,(R Z7589 u28 28),Z3328,Z3328⟩,(R (R Z4770 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4813 u32 32) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5401 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2423,Z6240,Z2423,Z2423⟩,⟨Z3433,(R Z7740 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4900 u76 76) u117 117) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u65 Z1689 65),(R (R Z5611 u32 32) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2635,Z6576,Z2635,Z2635⟩,Z3712⟩,⟨⟨Z653,Z5040,Z653,Z653⟩,⟨(R u68 Z1860 68),(R Z5715 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6961 u28 28),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,Z3879⟩,⟨⟨(R u65 Z849 65),(R (R Z5306 u22 22) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2057,(R Z5819 u117 117),Z2057,Z2057⟩,⟨Z3117,(R Z7261 u44 44),Z3117,Z3117⟩,(R Z4479 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4830 u32 32) u76 76),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u91 Z1391 91),(R Z5516 u32 32),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2485,Z6324,Z2485,Z2485⟩,⟨Z3503,(R Z7766 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z418 65),(R Z4944 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1734,(R Z5630 u32 32),Z1734,Z1734⟩,⟨Z2661,Z6652,Z2661,Z2661⟩,Z3758⟩,⟨⟨Z704,(R (R Z5203 u22 22) u90 90),Z704,Z704⟩,⟨(R Z1920 u117 117),(R (R Z5749 u117 117) u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2943 57),Z7098,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4035 u76 76) u117 117)⟩,⟨⟨(R u20 Z921 20),(R (R Z5345 u32 32) u90 90),(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u57 Z2100 57),(R Z5846 u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3198 126),(R Z7444 u28 28),(R u126 Z3198 126),(R u126 Z3198 126)⟩,Z4623⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R Z4850 u76 76) u107 107),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1495,(R (R Z5550 u106 106) u127 127),Z1495,Z1495⟩,⟨(R u57 Z2509 57),(R Z6410 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3608,Z7825,Z3608,Z3608⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R (R Z4981 u32 32) u106 106),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨Z1787,Z5661,Z1787,Z1787⟩,⟨(R u56 Z2683 56),(R Z6695 u44 44),(R u56 Z2683 56),(R u56 Z2683 56)⟩,Z3801⟩,⟨⟨(R u71 Z742 71),(R (R Z5240 u22 22) u32 32),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1975,(R (R Z5770 u106 106) u117 117),Z1975,Z1975⟩,⟨(R u121 Z2960 121),Z7147,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4219 u22 22) u107 107)⟩,⟨⟨Z1051,(R (R Z5364 u90 90) u107 107),Z1051,Z1051⟩,⟨(R (R Z2289 u106 106) u107 107),Z6032,(R (R Z2289 u106 106) u107 107),(R (R Z2289 u106 106) u107 107)⟩,⟨(R Z3233 u64 64),(R Z7529 u28 28),(R Z3233 u64 64),(R Z3233 u64 64)⟩,(R (R Z4734 u22 22) u76 76)⟩⟩,⟨⟨⟨(R (R Z270 u8 8) u22 22),(R (R Z4871 u76 76) u107 107),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1582,(R (R Z5588 u32 32) u106 106),Z1582,Z1582⟩,⟨Z2590,Z6492,Z2590,Z2590⟩,Z3654⟩,⟨⟨Z609,(R Z5013 u106 106),Z609,Z609⟩,⟨(R (R Z1843 u4 4) u44 44),Z5682,(R (R Z1843 u4 4) u44 44),(R (R Z1843 u4 4) u44 44)⟩,⟨(R Z2743 u54 54),Z6893,(R Z2743 u54 54),(R Z2743 u54 54)⟩,Z3854⟩,⟨⟨Z798,(R (R Z5271 u22 22) u106 106),Z798,Z798⟩,⟨(R u71 Z2013 71),(R (R Z5795 u107 107) u127 127),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3030 57),Z7186,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4299 u90 90) u117 117)⟩,⟨⟨(R u71 Z1169 71),(R (R Z5382 u90 90) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2342,Z6136,Z2342,Z2342⟩,⟨Z3372,(R (R Z7593 u28 28) u44 44),Z3372,Z3372⟩,(R (R Z4776 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4817 u76 76) u107 107),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z1372 91),(R Z5406 u90 90),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6260,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3446,(R (R Z7750 u28 28) u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4924 u22 22) u32 32),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5616 u32 32) u106 106) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2645,Z6596,Z2645,Z2645⟩,Z3719⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5052 u117 117),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u68 Z1864 68),(R Z5720 u107 107),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u56 (R u24 Z2885 24) 56),(R Z7005 u44 44),(R u56 (R u24 Z2885 24) 56),(R u56 (R u24 Z2885 24) 56)⟩,Z3883⟩,⟨⟨(R u65 Z856 65),(R (R Z5327 u32 32) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z2069,(R Z5827 u127 127),Z2069,Z2069⟩,⟨Z3121,(R Z7283 u44 44),Z3121,Z3121⟩,Z4547⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4834 u32 32) u76 76) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5521,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2493,Z6337,Z2493,Z2493⟩,⟨Z3524,Z7771,Z3524,Z3524⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4948 u90 90) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1750,(R (R Z5637 u32 32) u127 127),Z1750,Z1750⟩,⟨Z2666,Z6661,Z2666,Z2666⟩,Z3763⟩,⟨⟨(R u7 Z713 7),(R (R Z5222 u22 22) u32 32),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1924,(R (R Z5756 u106 106) u107 107),Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z7129 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4055 u22 22)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5350 u32 32) u90 90),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R (R Z2131 u106 106) u107 107),Z5855,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u126 Z3202 126),(R Z7452 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩,(R Z4659 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4854 u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1499,Z5560,Z1499,Z1499⟩,⟨(R u57 Z2522 57),Z6428,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3613,Z7832,Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z492 u76 76) u90 90) u106 106),(R Z4986 u32 32),(R (R (R Z492 u76 76) u90 90) u106 106),(R (R (R Z492 u76 76) u90 90) u106 106)⟩,⟨Z1797,(R Z5667 u106 106),Z1797,Z1797⟩,⟨Z2695,Z6705,Z2695,Z2695⟩,Z3808⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5246 u22 22) u32 32) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u7 Z1984 7),(R Z5777 u106 106),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2964 121),Z7156,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4247 u22 22)⟩,⟨⟨(R Z1073 u117 117),(R Z5368 u90 90),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R (R Z2294 u76 76) u106 106),Z6056,(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,⟨(R u126 Z3303 126),(R Z7535 u44 44),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R Z4743 u76 76)⟩⟩,⟨⟨⟨Z290,(R Z4881 u76 76),Z290,Z290⟩,⟨(R u91 Z1591 91),(R (R Z5597 u32 32) u127 127),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2605,(R Z6548 u28 28),Z2605,Z2605⟩,Z3670⟩,⟨⟨Z628,(R (R Z5017 u106 106) u117 117),Z628,Z628⟩,⟨Z1847,Z5691,Z1847,Z1847⟩,⟨(R u126 Z2816 126),(R Z6897 u44 44),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3861⟩,⟨⟨(R Z805 u76 76),(R (R Z5279 u22 22) u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u71 Z2021 71),(R Z5800 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z7206,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4383 u106 106)⟩,⟨⟨(R u71 Z1175 71),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u126 Z2377 126),Z6160,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3380,Z7600,Z3380,Z3380⟩,(R (R (R Z4786 u32 32) u76 76) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4791 u76 76) u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5392 u90 90),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u126 Z2394 126),(R Z6196 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3388,Z7625,Z3388,Z3388⟩⟩,⟨⟨Z296,(R Z4889 u76 76),Z296,Z296⟩,⟨(R Z1654 u88 88),(R Z5603 u32 32),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2612,(R Z6560 u28 28),Z2612,Z2612⟩,Z3689⟩,⟨⟨Z644,(R Z5023 u107 107),Z644,Z644⟩,⟨(R u68 Z1853 68),(R Z5703 u117 117),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u56 Z2827 56),Z6923,(R u56 Z2827 56),(R u56 Z2827 56)⟩,Z3868⟩,⟨⟨(R u1 Z817 1),(R Z5290 u22 22),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2031,(R (R Z5807 u107 107) u117 117),Z2031,Z2031⟩,⟨(R (R (R Z3097 u28 28) u44 44) u64 64),(R Z7252 u28 28),(R (R (R Z3097 u28 28) u44 44) u64 64),(R (R (R Z3097 u28 28) u44 44) u64 64)⟩,(R Z4419 u127 127)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R (R Z4822 u76 76) u117 117),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u91 Z1377 91),(R (R Z5413 u90 90) u117 117),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6280 u44 44),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3456,(R Z7756 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4935 u22 22),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1712,(R (R (R Z5621 u32 32) u107 107) u117 117),Z1712,Z1712⟩,⟨Z2651,Z6633,Z2651,Z2651⟩,Z3738⟩,⟨⟨Z682,(R (R Z5196 u22 22) u90 90),Z682,Z682⟩,⟨Z1885,Z5736,Z1885,Z1885⟩,⟨(R u57 Z2935 57),Z7073,(R u57 Z2935 57),(R u57 Z2935 57)⟩,(R (R Z3988 u76 76) u90 90)⟩,⟨⟨Z897,(R Z5338 u90 90),Z897,Z897⟩,⟨(R Z2081 u120 120),(R (R Z5834 u117 117) u127 127),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7303 u44 44),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,(R (R Z4575 u106 106) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4842 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1464,(R Z5531 u127 127),Z1464,Z1464⟩,⟨Z2501,Z6380,Z2501,Z2501⟩,⟨Z3569,Z7780,Z3569,Z3569⟩⟩,⟨⟨Z440,Z4968,Z440,Z440⟩,⟨(R Z1760 u106 106),(R (R Z5646 u32 32) u127 127),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u56 (R u20 Z2673 20) 56),Z6680,(R u56 (R u20 Z2673 20) 56),(R u56 (R u20 Z2673 20) 56)⟩,Z3780⟩,⟨⟨(R u7 Z722 7),(R (R Z5231 u22 22) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5762 u106 106),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),(R Z7136 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4091⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z5355 u90 90),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R (R Z2162 u44 44) u46 46),(R Z5864 u117 117),(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,⟨(R u126 Z3207 126),(R Z7484 u44 44),(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4691 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4862 u76 76) u106 106),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u126 Z1542 126),(R Z5576 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2548 121),Z6460,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3641,Z7846,Z3641,Z3641⟩⟩,⟨⟨(R Z519 u27 27),(R Z4992 u106 106),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z5673 u107 107),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨(R (R Z2717 u84 84) u120 120),Z6885,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,Z3828⟩,⟨⟨Z771,(R (R Z5254 u22 22) u117 117),Z771,Z771⟩,⟨(R u7 Z1993 7),(R (R Z5784 u106 106) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7167 u44 44),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4263 u32 32) u90 90)⟩,⟨⟨(R Z1123 u88 88),(R (R Z5374 u90 90) u106 106),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2318 u46 46),Z6108,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3321,(R Z7557 u44 44),Z3321,Z3321⟩,(R Z4749 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4795 u76 76) u90 90) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5397 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2407,Z6224,Z2407,Z2407⟩,⟨Z3425,(R Z7736 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z321 71),(R Z4896 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u1 Z1663 1),(R (R (R Z5608 u32 32) u106 106) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,(R Z6566 u28 28),Z2623,Z2623⟩,Z3707⟩,⟨⟨Z650,Z5034,Z650,Z650⟩,⟨(R u68 Z1857 68),(R Z5711 u106 106),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2839,(R Z6942 u44 44),Z2839,Z2839⟩,Z3876⟩,⟨⟨(R u65 Z843 65),(R Z5296 u22 22),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u56 Z2044 56),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3114,Z7257,Z3114,Z3114⟩,(R (R Z4455 u32 32) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4827 u32 32) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z1388 91),(R (R Z5511 u32 32) u106 106),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6304,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3471,(R Z7762 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R u1 Z395 1),(R Z4941 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1726,(R Z5626 u32 32),Z1726,Z1726⟩,⟨Z2657,Z6644,Z2657,Z2657⟩,Z3753⟩,⟨⟨Z701,(R (R Z5200 u22 22) u90 90),Z701,Z701⟩,⟨Z1899,(R Z5742 u127 127),Z1899,Z1899⟩,⟨(R u57 Z2940 57),Z7090,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4011 u76 76) u106 106)⟩,⟨⟨(R Z913 u84 84),(R (R (R Z5342 u32 32) u90 90) u106 106),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2089 57),(R Z5842 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R Z7401 u28 28),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,(R Z4595 u107 107)⟩⟩,⟨⟨⟨(R u68 Z180 68),(R Z4847 u76 76),(R u68 Z180 68),(R u68 Z180 68)⟩,⟨Z1484,(R Z5545 u106 106),Z1484,Z1484⟩,⟨Z2505,Z6394,Z2505,Z2505⟩,⟨Z3593,(R Z7792 u44 44),Z3593,Z3593⟩⟩,⟨⟨Z456,(R Z4975 u117 117),Z456,Z456⟩,⟨Z1765,(R Z5653 u106 106),Z1765,Z1765⟩,⟨(R u56 Z2678 56),(R Z6690 u44 44),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3786⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5237 u22 22) u32 32) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1971,(R (R Z5767 u106 106) u127 127),Z1971,Z1971⟩,⟨(R u121 Z2957 121),(R Z7141 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4119 u127 127)⟩,⟨⟨(R (R Z1046 u22 22) u23 23),(R Z5361 u90 90),(R (R Z1046 u22 22) u23 23),(R (R Z1046 u22 22) u23 23)⟩,⟨(R Z2210 u44 44),Z5918,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3229,(R Z7522 u28 28),Z3229,Z3229⟩,(R Z4715 u117 117)⟩⟩,⟨⟨⟨Z265,(R (R (R Z4867 u76 76) u106 106) u127 127),Z265,Z265⟩,⟨(R (R (R Z1574 u23 23) u27 27) u32 32),(R (R Z5583 u117 117) u127 127),(R (R (R Z1574 u23 23) u27 27) u32 32),(R (R (R Z1574 u23 23) u27 27) u32 32)⟩,⟨(R Z2582 u54 54),Z6476,(R Z2582 u54 54),(R Z2582 u54 54)⟩,⟨Z3647,(R Z7851 u44 44),Z3647,Z3647⟩⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z5002 u106 106),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1824,(R Z5678 u107 107),Z1824,Z1824⟩,⟨Z2738,Z6889,Z2738,Z2738⟩,Z3835⟩,⟨⟨Z787,(R Z5266 u22 22),Z787,Z787⟩,⟨(R u71 Z2007 71),(R Z5790 u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3020 57),Z7173,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R Z4283 u90 90)⟩,⟨⟨Z1127,(R (R (R Z5378 u90 90) u106 106) u117 117),Z1127,Z1127⟩,⟨Z2332,Z6124,Z2332,Z2332⟩,⟨Z3335,(R Z7590 u28 28),Z3335,Z3335⟩,(R (R (R Z4771 u22 22) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4814 u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1368 91),(R (R Z5402 u90 90) u127 127),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2425,Z6244,Z2425,Z2425⟩,⟨Z3437,(R Z7743 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4903 u76 76) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u65 Z1692 65),(R (R Z5612 u32 32) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2640,Z6580,Z2640,Z2640⟩,Z3713⟩,⟨⟨Z654,(R Z5041 u127 127),Z654,Z654⟩,⟨Z1861,(R (R Z5716 u106 106) u127 127),Z1861,Z1861⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z6992 u28 28),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3880⟩,⟨⟨(R u65 Z851 65),(R (R Z5308 u22 22) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2058,(R Z5822 u127 127),Z2058,Z2058⟩,⟨Z3118,Z7263,Z3118,Z3118⟩,(R Z4499 u117 117)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4831 u32 32) u76 76),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z1392 91),(R (R Z5517 u32 32) u117 117),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2487,Z6328,Z2487,Z2487⟩,⟨Z3509,(R Z7767 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R u65 Z421 65),(R Z4945 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1735,(R (R Z5631 u32 32) u127 127),Z1735,Z1735⟩,⟨Z2663,Z6653,Z2663,Z2663⟩,Z3759⟩,⟨⟨Z705,(R (R (R Z5204 u22 22) u90 90) u117 117),Z705,Z705⟩,⟨(R Z1921 u117 117),(R Z5752 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z2944 57),Z7102,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4036 u76 76) u117 117)⟩,⟨⟨(R (R Z943 u23 23) u27 27),(R (R Z5346 u32 32) u90 90),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R u57 Z2102 57),(R Z5848 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3199 126),(R Z7445 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R Z4851 u76 76),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1496,(R Z5552 u107 107),Z1496,Z1496⟩,⟨(R u57 Z2512 57),(R Z6412 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3609,Z7826,Z3609,Z3609⟩⟩,⟨⟨(R (R (R Z489 u76 76) u90 90) u106 106),(R (R Z4982 u32 32) u107 107),(R (R (R Z489 u76 76) u90 90) u106 106),(R (R (R Z489 u76 76) u90 90) u106 106)⟩,⟨Z1788,(R (R Z5663 u106 106) u107 107),Z1788,Z1788⟩,⟨(R u56 (R u20 Z2684 20) 56),(R Z6696 u44 44),(R u56 (R u20 Z2684 20) 56),(R u56 (R u20 Z2684 20) 56)⟩,Z3803⟩,⟨⟨(R u71 Z745 71),(R (R Z5241 u22 22) u32 32),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1976,(R Z5772 u106 106),Z1976,Z1976⟩,⟨(R u121 Z2961 121),(R Z7148 u44 44),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4239 u22 22) u117 117)⟩,⟨⟨Z1054,(R Z5365 u90 90),Z1054,Z1054⟩,⟨(R (R (R Z2290 u76 76) u106 106) u107 107),Z6040,(R (R (R Z2290 u76 76) u106 106) u107 107),(R (R (R Z2290 u76 76) u106 106) u107 107)⟩,⟨(R Z3234 u64 64),Z7531,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4737 u76 76)⟩⟩,⟨⟨⟨Z287,(R (R Z4874 u76 76) u107 107),Z287,Z287⟩,⟨(R u91 Z1584 91),(R (R Z5589 u32 32) u107 107),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2598,(R Z6536 u28 28),Z2598,Z2598⟩,Z3656⟩,⟨⟨Z620,(R Z5014 u106 106),Z620,Z620⟩,⟨(R (R Z1844 u4 4) u44 44),(R Z5683 u117 117),(R (R Z1844 u4 4) u44 44),(R (R Z1844 u4 4) u44 44)⟩,⟨(R Z2744 u54 54),Z6894,(R Z2744 u54 54),(R Z2744 u54 54)⟩,Z3858⟩,⟨⟨Z799,(R (R Z5272 u22 22) u106 106),Z799,Z799⟩,⟨(R u71 Z2016 71),(R Z5796 u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3032 57),Z7189,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4307 u90 90)⟩,⟨⟨(R u71 Z1171 71),(R (R Z5383 u90 90) u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2344,Z6148,Z2344,Z2344⟩,⟨Z3373,(R Z7594 u28 28),Z3373,Z3373⟩,(R (R Z4778 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4818 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z1373 91),(R (R Z5407 u90 90) u127 127),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2449 u107 107),Z6268,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3447,(R Z7751 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4926 u22 22),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u65 Z1700 65),(R (R Z5617 u32 32) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2646,Z6600,Z2646,Z2646⟩,Z3722⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5053 u117 117) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1865,(R Z5723 u107 107),Z1865,Z1865⟩,⟨(R u56 (R u24 Z2888 24) 56),Z7007,(R u56 (R u24 Z2888 24) 56),(R u56 (R u24 Z2888 24) 56)⟩,Z3884⟩,⟨⟨Z859,(R Z5328 u90 90),Z859,Z859⟩,⟨Z2071,(R Z5828 u117 117),Z2071,Z2071⟩,⟨Z3123,Z7285,Z3123,Z3123⟩,(R Z4551 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4836 u32 32) u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1447,(R Z5522 u106 106),Z1447,Z1447⟩,⟨Z2495,Z6340,Z2495,Z2495⟩,⟨Z3563,(R Z7772 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z428 65),(R Z4950 u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1751,(R Z5638 u32 32),Z1751,Z1751⟩,⟨(R u56 Z2667 56),Z6664,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3764⟩,⟨⟨(R u7 Z714 7),(R Z5223 u22 22),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1925,(R (R (R Z5757 u106 106) u107 107) u117 117),Z1925,Z1925⟩,⟨(R u57 Z2948 57),(R Z7130 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u24 (R u20 Z971 20) 24),(R (R (R Z5351 u32 32) u90 90) u127 127),(R u24 (R u20 Z971 20) 24),(R u24 (R u20 Z971 20) 24)⟩,⟨Z2145,(R Z5856 u127 127),Z2145,Z2145⟩,⟨(R u126 Z3203 126),(R Z7457 u44 44),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4665⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4857 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u126 Z1530 126),Z5561,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u121 Z2535 121),Z6432,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3620,(R Z7838 u44 44),Z3620,Z3620⟩⟩,⟨⟨Z493,(R (R Z4987 u32 32) u117 117),Z493,Z493⟩,⟨(R (R Z1813 u67 67) u107 107),(R (R Z5668 u106 106) u117 117),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2700,Z6708,Z2700,Z2700⟩,Z3809⟩,⟨⟨(R u71 Z751 71),(R (R Z5248 u22 22) u106 106),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u7 Z1986 7),(R (R Z5778 u106 106) u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7158,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R Z4248 u22 22)⟩,⟨⟨(R Z1074 u117 117),(R (R Z5369 u90 90) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2295,Z6068,Z2295,Z2295⟩,⟨(R u126 Z3306 126),Z7537,(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R Z4744 u76 76)⟩⟩,⟨⟨⟨Z291,(R (R Z4882 u76 76) u127 127),Z291,Z291⟩,⟨(R Z1603 u127 127),(R (R Z5598 u32 32) u106 106),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2607,(R Z6552 u28 28),Z2607,Z2607⟩,Z3671⟩,⟨⟨Z631,(R Z5019 u106 106),Z631,Z631⟩,⟨(R u68 Z1848 68),(R Z5692 u127 127),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u126 Z2818 126),Z6898,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3862⟩,⟨⟨(R Z806 u76 76),(R (R Z5280 u22 22) u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u71 Z2022 71),(R Z5802 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3071,(R Z7217 u28 28),Z3071,Z3071⟩,Z4391⟩,⟨⟨(R Z1177 u88 88),(R (R Z5388 u90 90) u107 107),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u126 Z2382 126),Z6162,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3382,(R Z7601 u44 44),Z3382,Z3382⟩,(R (R Z4787 u76 76) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23710 ok23710)
