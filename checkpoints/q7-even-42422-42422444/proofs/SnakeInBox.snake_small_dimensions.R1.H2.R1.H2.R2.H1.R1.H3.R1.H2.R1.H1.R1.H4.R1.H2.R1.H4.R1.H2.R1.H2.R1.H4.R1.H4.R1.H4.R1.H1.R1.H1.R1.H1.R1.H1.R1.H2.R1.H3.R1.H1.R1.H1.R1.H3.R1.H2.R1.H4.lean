import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s19921 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 15435874390) (lf 286725) (lf 286725)) (node (lf 88859811120682653817520134) (lf 1044953870872805398) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 48934106488855) (lf 3359067)) (node (node (lf 112710479126669) (lf 909815090625380360) (lf 112710479126669) (lf 112710479126669)) (node (lf 1499315) (lf 127555698196516) (lf 1499315) (lf 1499315)) (lf 1013431976446263456) (lf 425995)) (node (node (lf 10537312389) (lf 6272568601973985820684) (lf 10537312389) (lf 10537312389)) (node (lf 175926222913568) (lf 1071965575314260038) (lf 175926222913568) (lf 175926222913568)) (lf 1859795) (lf 8486511165991677591580)) (node (node (lf 4228128799) (lf 1044943975133790228) (lf 4228128799) (lf 4228128799)) (lf 44535120437257) (lf 3293453) (lf 1671220))) (node (node (node (lf 1335435) (lf 765688905285599240) (lf 1335435) (lf 1335435)) (node (lf 1342097980609806346) (lf 828752502127362080) (lf 1342097980609806346) (lf 1342097980609806346)) (lf 8120901705) (lf 3359091)) (node (node (lf 1302667) (lf 972868784883023880) (lf 1302667) (lf 1302667)) (node (lf 105015777091735) (lf 909828290939273254) (lf 105015777091735) (lf 105015777091735)) (lf 127558718357668) (lf 126452897726536)) (node (node (lf 2214780937) (lf 7969759128750899150860) (lf 2214780937) (lf 2214780937)) (node (lf 9445602263833815416992) (lf 8191246189211708604484) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 136356019617974) (lf 119860458373160)) (node (node (lf 14966579351) (lf 7010483406417541988374) (lf 14966579351) (lf 14966579351)) (lf 114362968260748) (lf 3326235) (lf 1008918478931623990))) (node (node (node (lf 11074117765) (lf 972858889278226440) (lf 11074117765) (lf 11074117765)) (node (lf 7449485359) (lf 127555698163744) (lf 7449485359) (lf 7449485359)) (lf 1826911) (lf 3506559)) (node (node (lf 3288473609) (lf 118759604551688) (lf 3288473609) (lf 3288473609)) (node (lf 136352328261814) (lf 882806693846089776) (lf 136352328261814) (lf 136352328261814)) (lf 127008828350631) (lf 1035951068658057312)) (node (node (lf 10537361555) (lf 8191029990041315360788) (lf 10537361555) (lf 10537361555)) (node (lf 1613893) (lf 1044957172628963398) (lf 1613893) (lf 1613893)) (lf 1153058410315186360) (lf 981884785868357686)) (node (node (lf 1008911880453079196) (lf 7305658333195195957270) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 16040714443) (lf 3211569) (lf 119859653066816))) (node (node (node (lf 4899282953) (lf 127553415331848) (lf 4899282953) (lf 4899282953)) (node (lf 1450033) (lf 1044949473497317408) (lf 1450033) (lf 1450033)) (lf 1585320401457315920) (lf 9060401192)) (node (node (lf 1812127763) (lf 127556636950536) (lf 1812127763) (lf 1812127763)) (node (lf 1548461) (lf 1071984266475061296) (lf 1548461) (lf 1548461)) (lf 131407076245678) (lf 10469408796)) (node (node (lf 103914654638235) (lf 7674593213570546450452) (lf 103914654638235) (lf 103914654638235)) (lf 98530627489893313900199942) (lf 3195139) (lf 14631141466)) (node (node (lf 8338730055520019054755) (lf 1071957876451164182) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 6107619411) (lf 3342661) (lf 16643981384)))) (node (node (node (node (lf 548899) (lf 1117018066544164954) (lf 548899) (lf 548899)) (node (lf 127005875298467) (lf 1044923084815204378) (lf 127005875298467) (lf 127005875298467)) (lf 103367511432038939215151174) (lf 3318163)) (node (node (lf 112711552835717) (lf 127554086502408) (lf 112711552835717) (lf 112711552835717)) (node (lf 1466515) (lf 1044949473765752868) (lf 1466515) (lf 1466515)) (lf 1859683) (lf 981884783385329718)) (node (node (lf 3691241495) (lf 7969669056758351577100) (lf 3691241495) (lf 3691241495)) (node (lf 106115691389089) (lf 999913478834339920) (lf 106115691389089) (lf 106115691389089)) (lf 2023543) (lf 119858310889512)) (node (node (lf 6375596059) (lf 1044949472692011028) (lf 6375596059) (lf 6375596059)) (lf 12175256455500754599946) (lf 3244303) (lf 136347495612468))) (node (node (node (lf 1597603) (lf 675621309442588680) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 828753601639006240) (lf 783720904639398026) (lf 783720904639398026)) (lf 52232909840411) (lf 3424633)) (node (node (lf 1433735) (lf 101166881308680) (lf 1433735) (lf 1433735)) (node (lf 105015642841239) (lf 127555698212902) (lf 105015642841239) (lf 105015642841239)) (lf 65427854647335) (lf 123158993625184)) (node (node (lf 5972959253) (lf 7969885229540465754124) (lf 5972959253) (lf 5972959253)) (node (lf 5033746499) (lf 8191291225207982391364) (lf 5033746499) (lf 5033746499)) (lf 206716307161176) (lf 123151745466408)) (node (node (lf 4362346525) (lf 7969714098252183502870) (lf 4362346525) (lf 4362346525)) (lf 5436465223) (lf 3522845) (lf 119858981978166))) (node (node (node (lf 13221798021) (lf 720658405899026440) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 7969876233336327274528) (lf 7449468967) (lf 7449468967)) (lf 53332690001951) (lf 9060286475)) (node (node (lf 5436219409) (lf 882809985133166600) (lf 5436219409) (lf 5436219409)) (node (lf 12819341467) (lf 127555698294832) (lf 12819341467) (lf 12819341467)) (lf 9076870068535266394278) (lf 136354743771256)) (node (node (lf 8043492070650799079562) (lf 6493974571253223391252) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 125907840311491) (lf 1044953874362466378) (lf 125907840311491) (lf 125907840311491)) (lf 2105533) (lf 1008911881190768704)) (node (node (lf 2885984291) (lf 1044926383081701398) (lf 2885984291) (lf 2885984291)) (lf 1712209) (lf 3522869) (lf 1035953271506518080))) (node (node (node (lf 221195) (lf 891797393312530440) (lf 221195) (lf 221195)) (node (lf 4362477585) (lf 1044957170078826528) (lf 4362477585) (lf 4362477585)) (lf 1585320401054597152) (lf 105564659515403)) (node (node (lf 10403094675) (lf 999913472794427400) (lf 10403094675) (lf 10403094675)) (node (lf 12684992669) (lf 891820490707484740) (lf 12684992669) (lf 12684992669)) (lf 909393) (lf 1026926278626246684)) (node (node (lf 88521223348365) (lf 7674638249566820237332) (lf 88521223348365) (lf 88521223348365)) (lf 113263053914246) (lf 3350935) (lf 15436447846)) (node (node (lf 125905692565667) (lf 7674728322658879438870) (lf 125905692565667) (lf 125905692565667)) (lf 14698569923) (lf 3342663) (lf 1008926176989413466)))) (node (node (node (node (lf 1204357) (lf 126458870415456) (lf 1204357) (lf 1204357)) (node (lf 1035927981061849222) (lf 936849887898239002) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 66526963769431) (lf 3514795)) (node (node (lf 7527046280383705464964) (lf 936838887815544840) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1499191) (lf 828759099599880230) (lf 1499191) (lf 1499191)) (lf 15504007363) (lf 981890277923356683)) (node (node (lf 819742003734659206) (lf 8191048000041778364428) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115557171377) (lf 1071975470918910040) (lf 106115557171377) (lf 106115557171377)) (lf 974951) (lf 119852807651368)) (node (node (lf 10805829787) (lf 5903651740395191353366) (lf 10805829787) (lf 10805829787)) (lf 927853687049044106) (lf 3227927) (lf 15033172020))) (node (node (node (lf 1409359877) (lf 747678904554258440) (lf 1409359877) (lf 1409359877)) (node (lf 846773498580123812) (lf 7969786161343779700768) (lf 846773498580123812) (lf 846773498580123812)) (lf 122610245066907) (lf 3539321)) (node (node (lf 1695919) (lf 972874282441244680) (lf 1695919) (lf 1695919)) (node (lf 9076653869361651925158) (lf 7969885243834116915238) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 128108608643271) (lf 123151745466379)) (node (node (lf 1261056276323024904) (lf 5903633724897170210836) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 13624713411) (lf 8781623064364780814404) (lf 13624713411) (lf 13624713411)) (lf 136905775456473) (lf 1117012562409111592)) (node (node (lf 6510092321) (lf 6125057705276382412822) (lf 6510092321) (lf 6510092321)) (lf 6375989319) (lf 3227941) (lf 1008918479602712640))) (node (node (node (lf 319495) (lf 792716001010696200) (lf 319495) (lf 319495)) (node (lf 12819243183) (lf 7969885240535582031904) (lf 12819243183) (lf 12819243183)) (lf 1008928926708908190) (lf 1008892087498440732)) (node (node (lf 11879587985) (lf 891820483057057800) (lf 11879587985) (lf 11879587985)) (node (lf 12819194011) (lf 7674737344151785357360) (lf 12819194011) (lf 12819194011)) (lf 15638249700) (lf 85767678656540)) (node (node (lf 15944730714125) (lf 7674566191972782178324) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 1044957173300052048) (lf 125907840311429) (lf 125907840311429)) (lf 210014640652350) (lf 119858310889544)) (node (node (lf 11476967587) (lf 7674638250666331865110) (lf 11476967587) (lf 11476967587)) (lf 123709085573325) (lf 3350935) (lf 119852807929928))) (node (node (node (lf 1269899) (lf 127553683800072) (lf 1269899) (lf 1269899)) (node (lf 105564995961004) (lf 7969741127546529169444) (lf 105564995961004) (lf 105564995961004)) (lf 141302345490641) (lf 123156846141536)) (node (node (lf 12013723795) (lf 1071975465952673800) (lf 12013723795) (lf 12013723795)) (node (lf 12953575607) (lf 999906881764573252) (lf 12953575607) (lf 12953575607)) (lf 202317522141232) (lf 13691486236)) (node (node (lf 720662262378037388) (lf 999900282278887444) (lf 720662262378037388) (lf 720662262378037388)) (lf 1035941177349128326) (lf 3178761) (lf 981890277923356724)) (node (node (lf 1026915284114751620) (lf 7674737329858134196246) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14161584277) (lf 3260747) (lf 1035951073288568928)))) (node (node (node (node (lf 1204359) (lf 666609712007053320) (lf 1204359) (lf 1204359)) (node (lf 22542605918217) (lf 1044949473094664218) (lf 22542605918217) (lf 22542605918217)) (lf 8120901719) (lf 3285391)) (node (node (lf 1187975) (lf 101166210138120) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503578662) (lf 1044931881713664038) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 128108474179749) (lf 1116998269764829248)) (node (node (lf 819742003734659206) (lf 1044923083875680268) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 141300197695665) (lf 7969876249829001691198) (lf 141300197695665) (lf 141300197695665)) (lf 7986798647) (lf 981890277923356712)) (node (node (lf 10671579287) (lf 6051252714582900473878) (lf 10671579287) (lf 10671579287)) (lf 112713566560397) (lf 3195163) (lf 8043645207327418089526))) (node (node (node (lf 2483134469) (lf 882786895388639240) (lf 2483134469) (lf 2483134469)) (node (lf 846773498580074636) (lf 891813892027105312) (lf 846773498580074636) (lf 846773498580074636)) (lf 122060489244826) (lf 3359103)) (node (node (lf 2214731789) (lf 107764488110088) (lf 2214731789) (lf 2214731789)) (node (lf 9076653868811560468630) (lf 1044953871946547238) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 131407277777063) (lf 1008926169741606923)) (node (node (lf 85232590831888008332066826) (lf 7231799298206673846292) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 8191291226307494019142) (lf 14161600707) (lf 14161600707)) (lf 141303956185273) (lf 1867816)) (node (node (lf 123705863938193) (lf 7969732112650693017622) (lf 123705863938193) (lf 123705863938193)) (lf 14966989007) (lf 3227943) (lf 12885606464))) (node (node (node (lf 1630343) (lf 909809593067159560) (lf 1630343) (lf 1630343)) (node (lf 16040452267) (lf 7674755349754201849888) (lf 16040452267) (lf 16040452267)) (lf 122610177917086) (lf 11543052299)) (node (node (lf 1204243) (lf 127556502716424) (lf 1204243) (lf 1204243)) (node (lf 104466222497946) (lf 7969930285327948841008) (lf 104466222497946) (lf 104466222497946)) (lf 909391) (lf 864785696924631068)) (node (node (lf 1279039888305635340) (lf 7305649324896429572116) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 56629748359235) (lf 17248821441) (lf 119858310889558)) (node (node (lf 12013854883) (lf 936849887629803542) (lf 12013854883) (lf 12013854883)) (lf 114912791199888) (lf 3506497) (lf 125359358738504))) (node (node (node (lf 9887580933094851559428) (lf 101165807435784) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 105564995944592) (lf 7969786163542802956324) (lf 105564995944592) (lf 105564995944592)) (lf 123709622460577) (lf 9060286516)) (node (node (lf 1220629) (lf 5903624713299868942348) (lf 1220629) (lf 1220629)) (node (lf 1581121) (lf 936857586492899398) (lf 1581121) (lf 1581121)) (lf 1666396739890462770) (lf 8486484144393913319452)) (node (node (lf 846764701413179532) (lf 7453376399873705295892) (lf 846764701413179532) (lf 846764701413179532)) (lf 48933703852103) (lf 3178765) (lf 589876)) (node (node (lf 56628540153895) (lf 7969930271034297679894) (lf 56628540153895) (lf 56628540153895)) (lf 14094467220) (lf 3244369) (lf 16644669560))))) (node (node (node (node (node (lf 548869) (lf 16643981398) (lf 548869) (lf 548869)) (node (lf 88859811120685952352403462) (lf 8781623039076013375510) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 47834326425623) (lf 3391835)) (node (node (lf 112711552868493) (lf 936836688792256520) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388643) (lf 7674737337554715590692) (lf 12282388643) (lf 12282388643)) (lf 1153045214564909216) (lf 1138740)) (node (node (lf 85771907383428) (lf 7231799293808627335180) (lf 85771907383428) (lf 85771907383428)) (node (lf 106115691421881) (lf 936859785516154954) (lf 106115691421881) (lf 106115691421881)) (lf 1859763) (lf 136349911810076)) (node (node (lf 6375612447) (lf 7674755343157132083220) (lf 6375612447) (lf 6375612447)) (lf 48933166948361) (lf 3326221) (lf 119852807929908))) (node (node (node (lf 1597579) (lf 101164465094664) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 7969732118148251156512) (lf 11745468587) (lf 11745468587)) (lf 16711950553) (lf 3252619)) (node (node (lf 1433739) (lf 999890383049900040) (lf 1433739) (lf 1433739)) (node (lf 101717107859607) (lf 936849888703545382) (lf 101717107859607) (lf 101717107859607)) (lf 1892455) (lf 1138760)) (node (node (lf 5972959255) (lf 936849886958714892) (lf 5972959255) (lf 5972959255)) (node (lf 1597507) (lf 1044943978355015748) (lf 1597507) (lf 1597507)) (lf 2039929) (lf 123158993305640)) (node (node (lf 14966841503) (lf 7231844335302459260950) (lf 14966841503) (lf 14966841503)) (lf 112713499443340) (lf 3375389) (lf 13691699254))) (node (node (node (lf 13221601413) (lf 999880487445102600) (lf 13221601413) (lf 13221601413)) (node (lf 3154468903) (lf 1071957877122252832) (lf 3154468903) (lf 3154468903)) (lf 53332690034775) (lf 3539327)) (node (node (lf 5435957257) (lf 122058139484168) (lf 5435957257) (lf 5435957257)) (node (lf 16644513974) (lf 891813893100847152) (lf 16644513974) (lf 16644513974)) (lf 131407143297191) (lf 15033171979)) (node (node (lf 14698127515) (lf 1044917586854330388) (lf 14698127515) (lf 14698127515)) (node (lf 1459205866317692932) (lf 8781650087062056714310) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1153058410315055288) (lf 12215222326)) (node (node (lf 1008911880453079184) (lf 7674593214670058078230) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14966972615) (lf 3375413) (lf 9150566950839874437184))) (node (node (node (lf 79791760605864921497911300) (lf 1071939182068416520) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719401) (lf 8191327234213792120864) (lf 3288719401) (lf 3288719401)) (lf 1585320401457315872) (lf 123154362794024)) (node (node (lf 3422740499) (lf 972888576092618760) (lf 3422740499) (lf 3422740499)) (node (lf 1548445) (lf 891817192172601406) (lf 1548445) (lf 1548445)) (lf 16040706222) (lf 8043600157037493141532)) (node (node (lf 86322065875085) (lf 7969741118750436147220) (lf 86322065875085) (lf 86322065875085)) (lf 98531217785703672605851654) (lf 3227907) (lf 125359359361120)) (node (node (lf 1351717) (lf 7305766419586253045782) (lf 1351717) (lf 1351717)) (lf 1794259) (lf 3162439) (lf 123158993305686)))) (node (node (node (node (lf 77978150488493595035746308) (lf 136354072559706) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 828753601236353050) (lf 127005875364007) (lf 127005875364007)) (lf 103367511432038939215151126) (lf 3408225)) (node (node (lf 112711552966797) (lf 1071944679626637320) (lf 112711552966797) (lf 112711552966797)) (node (lf 169328347856932) (lf 8191327236412815376420) (lf 169328347856932) (lf 169328347856932)) (lf 15504023779) (lf 1008906381149601846)) (node (node (lf 5838921751) (lf 6272586616372495335436) (lf 5838921751) (lf 5838921751)) (node (lf 106115691323553) (lf 127557308973136) (lf 106115691323553) (lf 106115691323553)) (lf 991351) (lf 123156845821992)) (node (node (lf 4228112407) (lf 8191327227616722354196) (lf 4228112407) (lf 4228112407)) (lf 1486230763019452426) (lf 3260687) (lf 1008926169741606964))) (node (node (node (lf 7158066364012550996100) (lf 693635708220506120) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318390292645) (lf 7969741125347505913888) (lf 97318390292645) (lf 97318390292645)) (lf 1558297154224275482) (lf 3449251)) (node (node (lf 1695879) (lf 882802288551657480) (lf 1695879) (lf 1695879)) (node (lf 100617327796375) (lf 1071957877524906022) (lf 100617327796375) (lf 100617327796375)) (lf 13208400242012121219142) (lf 1671179)) (node (node (lf 5972860937) (lf 8191264172823892541452) (lf 5972860937) (lf 5972860937)) (node (lf 5570617411) (lf 1044949475913236548) (lf 5570617411) (lf 5570617411)) (lf 25233924184) (lf 15301525544)) (node (node (lf 6509830173) (lf 8191075027137100775446) (lf 6509830173) (lf 6509830173)) (lf 6376005711) (lf 3178785) (lf 15302311990))) (node (node (node (lf 1105927) (lf 738672804676943880) (lf 1105927) (lf 1105927)) (node (lf 7449600047) (lf 8191237162221244547104) (lf 7449600047) (lf 7449600047)) (lf 6376087639) (lf 9060401163)) (node (node (lf 10805715085) (lf 891817184522125320) (lf 10805715085) (lf 10805715085)) (node (lf 12684976283) (lf 1071957878195994672) (lf 12684976283) (lf 12684976283)) (lf 9076843046387410583718) (lf 15435874315)) (node (node (lf 1286173) (lf 828750302298767380) (lf 1286173) (lf 1286173)) (node (lf 15369543875) (lf 8191327260602071187536) (lf 15369543875) (lf 15369543875)) (lf 2097340) (lf 125357211877440)) (node (node (lf 3422871587) (lf 828759098526138390) (lf 3422871587) (lf 3422871587)) (lf 5436465225) (lf 3359031) (lf 15302393920))) (node (node (node (lf 352267) (lf 909811792090447880) (lf 352267) (lf 352267)) (node (lf 11215908654132681310224) (lf 1071984265401319456) (lf 11215908654132681310224) (lf 11215908654132681310224)) (lf 123710025179345) (lf 11543830600)) (node (node (lf 12013707411) (lf 127557308121096) (lf 12013707411) (lf 12013707411)) (node (lf 1564735) (lf 909834889216999492) (lf 1564735) (lf 1564735)) (lf 909361) (lf 8486367050803601473564)) (node (node (lf 103914654638229) (lf 7969786154746709934100) (lf 103914654638229) (lf 103914654638229)) (lf 1035941177349128326) (lf 3449251) (lf 16644407416)) (node (node (lf 125905692565637) (lf 7969876227838769135638) (lf 125905692565637) (lf 125905692565637)) (lf 14698569875) (lf 3457353) (lf 14631403610)))) (node (node (node (node (lf 1335429) (lf 136354475212896) (lf 1335429) (lf 1335429)) (node (lf 1035927981531652230) (lf 1044942876024799258) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 6510288983) (lf 3539297)) (node (node (lf 7527046286980775231620) (lf 972867685371379720) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 30239992635415) (lf 7305703377987562766374) (lf 30239992635415) (lf 30239992635415)) (lf 15504007331) (lf 981890281211904064)) (node (node (lf 86871553228934) (lf 8781343810401557757964) (lf 86871553228934) (lf 86871553228934)) (node (lf 106115557171361) (lf 1071978769453793374) (lf 106115557171361) (lf 106115557171361)) (lf 974935) (lf 426024)) (node (node (lf 10805829783) (lf 7231817313704694988822) (lf 10805829783) (lf 10805829783)) (lf 981897982089117834) (lf 3408153) (lf 1867828))) (node (node (node (lf 2483101701) (lf 792714901499052040) (lf 2483101701) (lf 2483101701)) (node (lf 792728653582860428) (lf 1044931881311010848) (lf 792728653582860428) (lf 792728653582860428)) (lf 122610245001371) (lf 3187075)) (node (node (lf 7600842271574581133446) (lf 999895880608120840) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 9076653869361651925142) (lf 7969930279830390702118) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 128108608643239) (lf 126452897726550)) (node (node (lf 1261056276323008520) (lf 6124994653782087483412) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 14161584323) (lf 1044957172494745668) (lf 14161584323) (lf 14161584323)) (lf 136905775456441) (lf 125359358738472)) (node (node (lf 87046201075363972919820304) (lf 6493992586751244533782) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 7449731143) (lf 3309861) (lf 125358017347648))) (node (node (node (lf 581639) (lf 101165136265224) (lf 581639) (lf 581639)) (node (lf 16040468655) (lf 8191246169420499304480) (lf 16040468655) (lf 16040468655)) (lf 123160269373598) (lf 10469212171)) (node (node (lf 14027071633) (lf 936856480001851400) (lf 14027071633) (lf 14027071633)) (node (lf 12013887643) (lf 7969885249331675054128) (lf 12013887643) (lf 12013887643)) (lf 16644907238) (lf 981870486713860124)) (node (node (lf 18143888187405) (lf 7969714097152671875092) (lf 18143888187405) (lf 18143888187405)) (node (lf 15369543813) (lf 1044957173836922968) (lf 15369543813) (lf 15369543813)) (lf 210014640521278) (lf 1409096)) (node (node (lf 12013838499) (lf 7969786155846221561878) (lf 12013838499) (lf 12013838499)) (lf 123709085556881) (lf 3375425) (lf 123151745466440))) (node (node (node (lf 1400971) (lf 738678302235164680) (lf 1400971) (lf 1400971)) (node (lf 97318457409680) (lf 1044926384021225508) (lf 97318457409680) (lf 97318457409680)) (lf 123710025113761) (lf 1409035)) (node (node (lf 14161207443) (lf 127558247759880) (lf 14161207443) (lf 14161207443)) (node (lf 12819292335) (lf 127556503666756) (lf 12819292335) (lf 12819292335)) (lf 974899) (lf 981870486714236956)) (node (node (lf 846764701413228692) (lf 7305766418486741418004) (lf 846764701413228692) (lf 846764701413228692)) (lf 44535120453701) (lf 3211529) (lf 12885426228)) (node (node (lf 125355399856260) (lf 7969885235038023893014) (lf 125355399856260) (lf 125355399856260)) (lf 14564237461) (lf 3342667) (lf 15034056800)))) (node (node (node (node (lf 1335431) (lf 675616911396012040) (lf 1335431) (lf 1335431)) (node (lf 26940786663433) (lf 1044953871141240858) (lf 26940786663433) (lf 26940786663433)) (lf 66526963769417) (lf 3375473)) (node (node (lf 1302673) (lf 882796790993436680) (lf 1302673) (lf 1302673)) (node (lf 101717107957927) (lf 855785095410728998) (lf 101717107957927) (lf 101717107957927)) (lf 127558718603460) (lf 9060401224)) (node (node (lf 2214780949) (lf 828753600296828940) (lf 2214780949) (lf 2214780949)) (node (lf 141300197695649) (lf 7969885257028256448574) (lf 141300197695649) (lf 141300197695649)) (lf 16712130791) (lf 1008911876090232872)) (node (node (lf 12819095707) (lf 6125039690877872898070) (lf 12819095707) (lf 12819095707)) (lf 114912724033677) (lf 3244315) (lf 105565330604086))) (node (node (node (lf 4630618117) (lf 891794094777597960) (lf 4630618117) (lf 4630618117)) (node (lf 3288719403) (lf 936849888300892192) (lf 3288719403) (lf 3288719403)) (lf 122060489179290) (lf 3383707)) (node (node (lf 3288473613) (lf 108863999754248) (lf 3288473613) (lf 3288473613)) (node (lf 136902151184567) (lf 1071984265803972646) (lf 136902151184567) (lf 136902151184567)) (lf 135805324288199) (lf 1035947770123173978)) (node (node (lf 10404368998033204142090) (lf 7305586274501646270484) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 15235342531) (lf 1044949476047454278) (lf 15235342531) (lf 15235342531)) (lf 141303956054201) (lf 16643981352)) (node (node (lf 123708011454621) (lf 6494001593950499291158) (lf 123708011454621) (lf 123708011454621)) (lf 16040730831) (lf 3309863) (lf 8265123235300205346880))) (node (node (node (lf 2751537157) (lf 936831191234035720) (lf 2751537157) (lf 2751537157)) (node (lf 12819226791) (lf 1044946174962384928) (lf 12819226791) (lf 12819226791)) (lf 1843297) (lf 100064618266664)) (node (node (lf 1543675923) (lf 936857579513495560) (lf 1543675923) (lf 1543675923)) (node (lf 103366039781530) (lf 1044949474571059248) (lf 103366039781530) (lf 103366039781530)) (lf 909359) (lf 1008900885000749084)) (node (node (lf 1279038238836817932) (lf 7674584206371291693076) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 56630151028807) (lf 141303889002688) (lf 15302230102)) (node (node (lf 15235080355) (lf 972878684648833046) (lf 15235080355) (lf 15235080355)) (lf 123159329751184) (lf 3522881) (lf 15033172040))) (node (node (node (lf 9887580933094851559428) (lf 855771894291628040) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 3691421747) (lf 1044931881579446308) (lf 3691421747) (lf 3691421747)) (lf 141302345441441) (lf 9060401204)) (node (node (lf 3556941843) (lf 7305577262904345001996) (lf 3556941843) (lf 3556941843)) (node (lf 35738356162593) (lf 972886383511928902) (lf 35738356162593) (lf 35738356162593)) (lf 2023651) (lf 119857237147676)) (node (node (lf 1302559) (lf 7674737328758622568468) (lf 1302559) (lf 1302559)) (lf 44535120453641) (lf 3195149) (lf 136347495497780)) (node (node (lf 56628540137507) (lf 8191291199919214952470) (lf 56628540137507) (lf 56628540137507)) (lf 14497120404) (lf 3342673) (lf 125358956036182))))) (node (node (node (node (node (lf 286739) (lf 123159932829786) (lf 286739) (lf 286739)) (node (lf 100617059360931) (lf 1044957169407737878) (lf 100617059360931) (lf 100617059360931)) (lf 52232641372183) (lf 3440987)) (node (node (lf 95118293049477) (lf 972865486348091400) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 7969885242734605287460) (lf 12282388627) (lf 12282388627)) (lf 1153045214564843680) (lf 100064618414134)) (node (node (lf 3691175955) (lf 7305586270103599759372) (lf 3691175955) (lf 3691175955)) (node (lf 106115691421873) (lf 972888582535184458) (lf 106115691421873) (lf 106115691421873)) (lf 1728691) (lf 13691617320)) (node (node (lf 2080595991) (lf 7969930269934786052116) (lf 2080595991) (lf 2080595991)) (lf 48933703852041) (lf 3162383) (lf 123151745466420))) (node (node (node (lf 1335443) (lf 891789696731021320) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 1044925284241145888) (lf 11611234467) (lf 11611234467)) (lf 16644833497) (lf 3375481)) (node (node (lf 1695883) (lf 127554489204744) (lf 1695883) (lf 1695883)) (node (lf 135802102669479) (lf 972878685722574886) (lf 135802102669479) (lf 135802102669479)) (lf 56631493189671) (lf 136348502523976)) (node (node (lf 5972877321) (lf 972878683977744396) (lf 5972877321) (lf 5972877321)) (node (lf 4765294659) (lf 1044946177378304068) (lf 4765294659) (lf 4765294659)) (lf 206716307161176) (lf 15302492200)) (node (node (lf 8191210140627843104918) (lf 7305631311597431685142) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 114362968211596) (lf 3391773) (lf 981884780365398070))) (node (node (node (lf 11074183301) (lf 127553281097736) (lf 11074183301) (lf 11074183301)) (node (lf 4228243499) (lf 7305793446681575456800) (lf 4228243499) (lf 4228243499)) (lf 6510338139) (lf 9060024331)) (node (node (lf 3288604689) (lf 15570763784) (lf 3288604689) (lf 3288604689)) (node (lf 136352328261814) (lf 972878686393663536) (lf 136352328261814) (lf 136352328261814)) (lf 135805189808295) (lf 1117015861950873696)) (node (node (lf 14698143899) (lf 6051252713483388846100) (lf 14698143899) (lf 14698143899)) (node (lf 1459205866317692932) (lf 1071984267951456326) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1121531562716496056) (lf 105564659695680)) (node (node (lf 1008911880453062800) (lf 7969741119849947774998) (lf 1008911880453062800) (lf 1008911880453062800)) (lf 16040714439) (lf 3391797) (lf 1026943873228472384))) (node (node (node (lf 1138699) (lf 720660604922314760) (lf 1138699) (lf 1138699)) (node (lf 4362477615) (lf 1044953871543894048) (lf 4362477615) (lf 4362477615)) (lf 1585320401457250336) (lf 136348502523944)) (node (node (lf 5570224147) (lf 127556905418760) (lf 5570224147) (lf 5570224147)) (node (lf 12953559213) (lf 972881985465417790) (lf 12953559213) (lf 12953559213)) (lf 131407076245678) (lf 100066027552796)) (node (node (lf 103914386186389) (lf 828759098391920660) (lf 103914386186389) (lf 103914386186389)) (lf 98531217821735768226848774) (lf 3293443) (lf 15033794656)) (node (node (lf 10773132748219717271556) (lf 8191210135125922136086) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 1728707) (lf 3227975) (lf 15302492246)))) (node (node (node (node (lf 1106053) (lf 1035953273654001760) (lf 1106053) (lf 1106053)) (node (lf 819750800901554310) (lf 882806692369694746) (lf 819750800901554310) (lf 819750800901554310)) (lf 1777753) (lf 3440993)) (node (node (lf 6346382602072256233604) (lf 101166075904008) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 169328347856916) (lf 1071984265669754916) (lf 169328347856916) (lf 169328347856916)) (lf 15369789635) (lf 105562176553024)) (node (node (lf 84023517546408279781031942) (lf 7010456379322219577356) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 141300197744817) (lf 999917876880851032) (lf 141300197744817) (lf 141300197744817)) (lf 8121147479) (lf 15302230056)) (node (node (lf 6375596055) (lf 1044953870738587668) (lf 6375596055) (lf 6375596055)) (lf 120410282221763) (lf 3293455) (lf 125358956036148))) (node (node (node (lf 1089541) (lf 720657306387382280) (lf 1089541) (lf 1089541)) (node (lf 95119232770189) (lf 1044926383752790048) (lf 95119232770189) (lf 95119232770189)) (lf 1558297154224209946) (lf 3473785)) (node (node (lf 1433759) (lf 891809487940616200) (lf 1433759) (lf 1433759)) (node (lf 135802505322647) (lf 7969876236634862157862) (lf 135802505322647) (lf 135802505322647)) (lf 13208400242012121219110) (lf 119855827861590)) (node (node (lf 5972959241) (lf 8781559983183671934988) (lf 5972959241) (lf 5972959241)) (node (lf 6644359235) (lf 8191327254005001420868) (lf 6644359235) (lf 6644359235)) (lf 141303956300009) (lf 125358956036136)) (node (node (lf 53330676293661) (lf 1044923084546768918) (lf 53330676293661) (lf 53330676293661)) (lf 7449747535) (lf 3178789) (lf 136351656640566))) (node (node (node (lf 73735) (lf 747680004065902600) (lf 73735) (lf 73735)) (node (lf 11879702699) (lf 1044942876427452448) (lf 11879702699) (lf 11879702699)) (lf 6376054863) (lf 136348502523915)) (node (node (lf 11879456909) (lf 972881979022753800) (lf 11879456909) (lf 11879456909)) (node (lf 12819259563) (lf 7305793455477668479024) (lf 12819259563) (lf 12819259563)) (lf 9076870067985174806694) (lf 16643981323)) (node (node (lf 18143888236565) (lf 7231844334202947633172) (lf 18143888236565) (lf 18143888236565)) (node (lf 15369609413) (lf 1044953874765119568) (lf 15369609413) (lf 15369609413)) (lf 7449862207) (lf 1035933478955040832)) (node (node (lf 6644097059) (lf 7231916392896497319958) (lf 6644097059) (lf 6644097059)) (lf 6510223433) (lf 3424567) (lf 136352327729216))) (node (node (node (lf 614411) (lf 972862187813158920) (lf 614411) (lf 614411)) (node (lf 106114751766673) (lf 828753601907441700) (lf 106114751766673) (lf 106114751766673)) (lf 141302345490649) (lf 13691617415)) (node (node (lf 14161191059) (lf 999917870841004040) (lf 14161191059) (lf 14161191059)) (node (lf 4362592311) (lf 936856486981271620) (lf 4362592311) (lf 4362592311)) (lf 7449747505) (lf 10469572636)) (node (node (lf 103914654638221) (lf 891813891221798932) (lf 103914654638221) (lf 103914654638221)) (lf 126457193447558) (lf 3482023) (lf 112162400288820)) (node (node (lf 94569074278532) (lf 8191237156723686408214) (lf 94569074278532) (lf 94569074278532)) (lf 14564352197) (lf 3162443) (lf 1117012568046501978)))) (node (node (node (node (lf 1597573) (lf 16644866168) (lf 1597573) (lf 1597573)) (node (lf 8486322024707295297670) (lf 1044943975536443418) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 66526426882121) (lf 3424615)) (node (node (lf 81605370723245044590002182) (lf 999889283538255880) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 34638307581975) (lf 7674638259462424887334) (lf 34638307581975) (lf 34638307581975)) (lf 128108474425541) (lf 1008911876090232843)) (node (node (lf 100065692762246) (lf 6272613637970259607564) (lf 100065692762246) (lf 100065692762246)) (node (lf 106115557105825) (lf 130857454469230) (lf 106115557105825) (lf 106115557105825)) (lf 974903) (lf 1008906378532012072)) (node (node (lf 12819112095) (lf 7305604289999667413014) (lf 12819112095) (lf 12819112095)) (lf 114912724082885) (lf 3490073) (lf 15435874356))) (node (node (node (lf 4630585349) (lf 101165002031112) (lf 4630585349) (lf 4630585349)) (node (lf 846773498580123788) (lf 855785095008075808) (lf 846773498580123788) (lf 846773498580123788)) (lf 120410684874907) (lf 3219847)) (node (node (lf 1187857) (lf 127555160375304) (lf 1187857) (lf 1187857)) (node (lf 9076626847213796245654) (lf 1044949473899970598) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 135805726957799) (lf 704523)) (node (node (lf 1269787) (lf 6493929535256949604372) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 1044946177512521798) (lf 15235326147) (lf 15235326147)) (lf 136905775325369) (lf 1035951066443415592)) (node (node (lf 123705863954589) (lf 7305649325995941199894) (lf 123705863954589) (lf 123705863954589)) (lf 14027448523) (lf 3162407) (lf 13691781184))) (node (node (node (lf 1237127) (lf 882787994900283400) (lf 1237127) (lf 1237127)) (node (lf 11745452199) (lf 1044943975939096608) (lf 11745452199) (lf 11745452199)) (lf 1008928926708908190) (lf 1116978478555529244)) (node (node (lf 14027202705) (lf 972885277557686280) (lf 14027202705) (lf 14027202705)) (node (lf 104466222563498) (lf 8191246178216592326704) (lf 104466222563498) (lf 104466222563498)) (lf 16644907236) (lf 1008892084880736284)) (node (node (lf 10477894764999764770828) (lf 8191075026037589147668) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026932878448541828) (lf 1071984269562069086) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 17249018081) (lf 13691617366)) (node (node (lf 15235063971) (lf 882806692101259286) (lf 15235063971) (lf 15235063971)) (lf 123159329751244) (lf 3408193) (lf 704584))) (node (node (node (lf 1663115) (lf 747685501624123400) (lf 1663115) (lf 1663115)) (node (lf 864788446912544912) (lf 828759099465662500) (lf 864788446912544912) (lf 864788446912544912)) (lf 141302345490593) (lf 1409163)) (node (node (lf 14161240211) (lf 130857453862920) (lf 14161240211) (lf 14161240211)) (node (lf 12819292319) (lf 1071964475802632260) (lf 12819292319) (lf 12819292319)) (lf 811059) (lf 1008892084881113116)) (node (node (lf 846764701413228684) (lf 7305793440084505690132) (lf 846764701413228684) (lf 846764701413228684)) (lf 48933166964805) (lf 3227913) (lf 13690798132)) (node (node (lf 1026915284114751620) (lf 8191246163922941165590) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14497235140) (lf 3178833) (lf 1867980)))) (node (node (node (node (lf 1597575) (lf 693631310173929480) (lf 1597575) (lf 1597575)) (node (lf 26940786647049) (lf 6125057710773940551712) (lf 26940786647049) (lf 26940786647049)) (lf 6510288969) (lf 3457393)) (node (node (lf 1433745) (lf 891803990382395400) (lf 1433745) (lf 1433745)) (node (lf 101717107957911) (lf 882806693175001126) (lf 101717107957911) (lf 101717107957911)) (lf 127558718603428) (lf 123154362794056)) (node (node (lf 1543675913) (lf 828755799320117260) (lf 1543675913) (lf 1543675913)) (node (lf 141300197630113) (lf 7674737355146901635140) (lf 141300197630113) (lf 141300197630113)) (lf 16712130743) (lf 125357210992680)) (node (node (lf 14966579355) (lf 6493974572352735019030) (lf 14966579355) (lf 14966579355)) (lf 114362968260804) (lf 3277083) (lf 12214403126))) (node (node (node (lf 2483200005) (lf 909808493555515400) (lf 2483200005) (lf 2483200005)) (node (lf 3288719399) (lf 972878685319921696) (lf 3288719399) (lf 3288719399)) (lf 120410617757850) (lf 3408255)) (node (node (lf 5435957261) (lf 111063023042568) (lf 5435957261) (lf 5435957261)) (node (lf 12886417590) (lf 8781559999676346351658) (lf 12886417590) (lf 12886417590)) (lf 135805324288167) (lf 14630838362)) (node (node (lf 10404368998033136959498) (lf 7674521155976508391444) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161633475) (lf 8191327255104513048646) (lf 14161633475) (lf 14161633475)) (lf 136904835801273) (lf 1409076)) (node (node (lf 864779649745649808) (lf 828753600967917590) (lf 864779649745649808) (lf 864779649745649808)) (lf 13893198023) (lf 3457321) (lf 1026940574693539904))) (node (node (node (lf 4899020805) (lf 972859988789870600) (lf 4899020805) (lf 4899020805)) (node (lf 16040452263) (lf 7969930276531855818784) (lf 16040452263) (lf 16040452263)) (lf 53332690018385) (lf 9060286504)) (node (node (lf 1812111379) (lf 972886377069330440) (lf 1812111379) (lf 1812111379)) (node (lf 104465551409306) (lf 8191327243009885143088) (lf 104465551409306) (lf 104465551409306)) (lf 16040902862) (lf 85766739230748)) (node (node (lf 88521223397525) (lf 828753600833699860) (lf 88521223397525) (lf 88521223397525)) (lf 56630687899719) (lf 3162371) (lf 1409110)) (node (node (lf 12013887651) (lf 999900282413105174) (lf 12013887651) (lf 12013887651)) (lf 123159329734800) (lf 3547567) (lf 1867848))) (node (node (node (lf 1206973497100812292) (lf 882793492458504200) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3557187619) (lf 891813892295540772) (lf 3557187619) (lf 3557187619)) (lf 141302345375905) (lf 425991)) (node (node (lf 3557007381) (lf 7674512144379207122956) (lf 3557007381) (lf 3557007381)) (node (lf 175926223028272) (lf 999907981276201030) (lf 175926223028272) (lf 175926223028272)) (lf 2023635) (lf 9150566931048665137180)) (node (node (lf 2214846491) (lf 7969885233938512265236) (lf 2214846491) (lf 2214846491)) (lf 48933166964745) (lf 3244301) (lf 119860458373172)) (node (node (lf 88858040197222780681601030) (lf 1044949472826228758) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 52232775721031) (lf 3359063) (lf 14630469718))))) (node (node (node (node (node (lf 548883) (lf 15302606938) (lf 548883) (lf 548883)) (node (lf 127005338427555) (lf 7674566195271317061658) (lf 127005338427555) (lf 127005338427555)) (lf 65426780905495) (lf 3539291)) (node (node (lf 112710479093893) (lf 999887084514967560) (lf 112710479093893) (lf 112710479093893)) (node (lf 1466531) (lf 7969930278730879074340) (lf 1466531) (lf 1466531)) (lf 1153045214162190496) (lf 100064618528822)) (node (node (lf 5838659603) (lf 7674521151578461880332) (lf 5838659603) (lf 5838659603)) (node (lf 106115691389105) (lf 972891881070067792) (lf 106115691389105) (lf 106115691389105)) (lf 135255098540210) (lf 11543429160)) (node (node (lf 4228112411) (lf 8191291198819703324692) (lf 4228112411) (lf 4228112411)) (lf 12101460473106039078920) (lf 3211535) (lf 704564))) (node (node (node (lf 1597587) (lf 972854491231649800) (lf 1597587) (lf 1597587)) (node (lf 11745452195) (lf 6494001599448057430048) (lf 11745452195) (lf 11745452195)) (lf 1794139) (lf 3408249)) (node (node (lf 1302663) (lf 101166478606344) (lf 1302663) (lf 1302663)) (node (lf 105015642841255) (lf 999900283486847014) (lf 105015642841255) (lf 105015642841255)) (lf 61029808136231) (lf 13691314262)) (node (node (lf 2214764553) (lf 7453340366678639755276) (lf 2214764553) (lf 2214764553)) (node (lf 5033730115) (lf 7969930296323065118788) (lf 5033730115) (lf 5033730115)) (lf 25233924214) (lf 1671208)) (node (node (lf 1318945) (lf 7674566193072293806102) (lf 1318945) (lf 1318945)) (lf 5436465227) (lf 3490077) (lf 1026940574022451254))) (node (node (node (lf 13221666949) (lf 693636807732150280) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 7674728328156437577760) (lf 4228243495) (lf 4228243495)) (lf 6510338135) (lf 105562176487435)) (node (node (lf 5436088337) (lf 130854232637448) (lf 5436088337) (lf 5436088337)) (node (lf 16644571321) (lf 999900284157935664) (lf 16644571321) (lf 16644571321)) (lf 9076870068535266394310) (lf 1867787)) (node (node (lf 14698111123) (lf 6125039689778361270292) (lf 14698111123) (lf 14698111123)) (node (lf 13758931139) (lf 1044949476315889738) (lf 13758931139) (lf 13758931139)) (lf 1153058409375531192) (lf 981890283426496576)) (node (node (lf 2617548835) (lf 8191102048734865047574) (lf 2617548835) (lf 2617548835)) (lf 16040845519) (lf 3424565) (lf 8486511185782886891584))) (node (node (node (lf 106507) (lf 101165404733448) (lf 106507) (lf 106507)) (node (lf 4362477609) (lf 8781623044573571514400) (lf 4362477609) (lf 4362477609)) (lf 12986944728738332016672) (lf 11543150603)) (node (node (lf 10134659219) (lf 972891874627551240) (lf 10134659219) (lf 10134659219)) (node (lf 12953559197) (lf 1071961177267748926) (lf 12953559197) (lf 12953559197)) (lf 131407076245678) (lf 864776896133988380)) (node (node (lf 103914386186381) (lf 7305703368091958116372) (lf 103914386186381) (lf 103914386186381)) (lf 98531217821735768159698950) (lf 3318163) (lf 1867948)) (node (node (lf 1315073083908046852) (lf 7305793441184017317910) (lf 1315073083908046852) (lf 1315073083908046852)) (lf 1728659) (lf 3293511) (lf 1671254)))) (node (node (node (node (lf 1138821) (lf 15302656096) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 891813891624452122) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 53332287348809) (lf 3490145)) (node (node (lf 7526974222789667537028) (lf 891802890870751240) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 169328347742228) (lf 828755801064947750) (lf 169328347742228) (lf 169328347742228)) (lf 15369789603) (lf 105562176667712)) (node (node (lf 100615985488019) (lf 7453178237092054122508) (lf 100615985488019) (lf 100615985488019)) (node (lf 141300197744801) (lf 127557845844056) (lf 141300197744801) (lf 141300197744801)) (lf 8121147447) (lf 126455380754472)) (node (node (lf 6375858207) (lf 1044957169273520148) (lf 6375858207) (lf 6375858207)) (lf 8043708269824413548682) (lf 3326223) (lf 1117012562409111604))) (node (node (node (lf 872488965) (lf 738671705165299720) (lf 872488965) (lf 872488965)) (node (lf 103915460059277) (lf 1044928582776078368) (lf 103915460059277) (lf 103915460059277)) (lf 12765570287405265141786) (lf 3506553)) (node (node (lf 1695903) (lf 936845484885409800) (lf 1695903) (lf 1695903)) (node (lf 7010591510958326464662) (lf 7674737338654227218470) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 131407277777123) (lf 123154362794070)) (node (node (lf 1261056276323024916) (lf 8191327223218675843084) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 13356277955) (lf 1044953873959813188) (lf 13356277955) (lf 13356277955)) (lf 141303956299961) (lf 14630469672)) (node (node (lf 6509830161) (lf 8781370837496880168982) (lf 6509830161) (lf 6509830161)) (lf 5302214727) (lf 3195173) (lf 12885491776))) (node (node (node (lf 188423) (lf 765694402843820040) (lf 188423) (lf 188423)) (node (lf 11879702695) (lf 7674737335355692335136) (lf 11879702695) (lf 11879702695)) (lf 123160269373646) (lf 85770967367708)) (node (node (lf 14026940557) (lf 999903577189629960) (lf 14026940557) (lf 14026940557)) (node (lf 12819259547) (lf 7969876242132420296752) (lf 12819259547) (lf 12819259547)) (lf 136904835916005) (lf 864776894657396764)) (node (node (lf 18143888236557) (lf 7305631310497920057364) (lf 18143888236557) (lf 18143888236557)) (node (lf 13758931077) (lf 8781623070961850581072) (lf 13758931077) (lf 13758931077)) (lf 210014640652382) (lf 13691617352)) (node (node (lf 11208532131) (lf 7305703369191469744150) (lf 11208532131) (lf 11208532131)) (lf 12396644407632502259728) (lf 3309887) (lf 1671240))) (node (node (node (lf 1155211) (lf 999883785980035080) (lf 1155211) (lf 1155211)) (node (lf 864788446912544912) (lf 7305658340891777351716) (lf 864788446912544912) (lf 864788446912544912)) (lf 123710025179297) (lf 11543830614)) (node (node (lf 10403111059) (lf 127557845057544) (lf 10403111059) (lf 10403111059)) (node (lf 11732417495893667069982) (lf 972885284000301124) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 663601) (lf 1008918477186793500)) (node (node (lf 103914386137229) (lf 936849887495585812) (lf 103914386137229) (lf 103914386137229)) (lf 126457663250566) (lf 3514795) (lf 12214255668)) (node (node (lf 125355869642914) (lf 1044942875756363798) (lf 125355869642914) (lf 125355869642914)) (lf 14564352149) (lf 3195211) (lf 125359359623264)))) (node (node (node (node (lf 1138823) (lf 136354877866086) (lf 1138823) (lf 1138823)) (node (lf 26940786663461) (lf 7969930273233320935450) (lf 26940786663461) (lf 26940786663461)) (lf 5973401673) (lf 3457383)) (node (node (lf 1187979) (lf 127554354970632) (lf 1187979) (lf 1187979)) (node (lf 65424633159703) (lf 7969786164642314584102) (lf 65424633159703) (lf 65424633159703)) (lf 128108474425509) (lf 12885426187)) (node (node (lf 100066162565254) (lf 7969714092754625363980) (lf 100066162565254) (lf 100066162565254)) (node (lf 106115288670369) (lf 7305793463174249873470) (lf 106115288670369) (lf 106115288670369)) (lf 7986798679) (lf 12214255656)) (node (node (lf 14966595743) (lf 8191048005539336503318) (lf 14966595743) (lf 14966595743)) (lf 114912724082829) (lf 3162395) (lf 16643981364))) (node (node (node (lf 1409392645) (lf 855765297221763080) (lf 1409392645) (lf 1409392645)) (node (lf 846771849111306380) (lf 882806692772347936) (lf 846771849111306380) (lf 846771849111306380)) (lf 122060489244874) (lf 3416479)) (node (node (lf 1140957193) (lf 104465953177608) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651826838) (lf 8191327237512327004198) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 131407277777095) (lf 136348502523990)) (node (node (lf 10404098780955983101962) (lf 828744804740546580) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624729795) (lf 7969930297422576746566) (lf 13624729795) (lf 13624729795)) (lf 141303956185305) (lf 126459138850856)) (node (node (lf 123708011454623) (lf 7674584207470803320854) (lf 123708011454623) (lf 123708011454623)) (lf 14027448519) (lf 3211559) (lf 981890277923536960))) (node (node (node (lf 1368199) (lf 891795194289242120) (lf 1368199) (lf 1368199)) (node (lf 12819226795) (lf 8781541979780278698016) (lf 12819226795) (lf 12819226795)) (lf 123160269275294) (lf 11543830568)) (node (node (lf 936845490254913676) (lf 999906875724562440) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 104466222563482) (lf 1044943977012838448) (lf 104466222563482) (lf 104466222563482)) (lf 909415) (lf 10469310492)) (node (node (lf 1279039888305635348) (lf 1044923084412551188) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 47833655337027) (lf 17249018049) (lf 1671340)) (node (node (lf 11476983971) (lf 891813891356016662) (lf 11476983971) (lf 11476983971)) (lf 1008921229322190992) (lf 3440961) (lf 1008926169741606984))) (node (node (node (lf 1155085) (lf 792721498568917000) (lf 1155085) (lf 1155085)) (node (lf 105564995960976) (lf 7305703376888051138596) (lf 105564995960976) (lf 105564995960976)) (lf 141302345441489) (lf 105557411659787)) (node (node (lf 7748434236364146507923) (lf 5534689831825006821388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 864796144030826654) (lf 909835988728627270) (lf 864796144030826654) (lf 864796144030826654)) (lf 679987) (lf 1026940572277620764)) (node (node (lf 846763051944411276) (lf 7674728321559367811092) (lf 846763051944411276) (lf 846763051944411276)) (lf 40136939708425) (lf 3326217) (lf 5771952180)) (node (node (lf 125355869642884) (lf 1044943975268007958) (lf 125355869642884) (lf 125355869642884)) (lf 14497235092) (lf 3211601) (lf 15436709990)))) (node (node (node (node (lf 1204363) (lf 720652908340805640) (lf 1204363) (lf 1204363)) (node (lf 1333091880732491784) (lf 6493992592248802672672) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 8120967257) (lf 3482023)) (node (node (lf 1695889) (lf 936839987327189000) (lf 1695889) (lf 1695889)) (node (lf 105015777091751) (lf 891813892429758502) (lf 105015777091751) (lf 105015777091751)) (lf 125909249589412) (lf 15301926984)) (node (node (lf 5972877333) (lf 7453250294686092181516) (lf 5972877333) (lf 5972877333)) (node (lf 9445602264933595545760) (lf 7969885260326791331908) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 16577781943) (lf 589864)) (node (node (lf 12819095703) (lf 828750302432985110) (lf 12819095703) (lf 12819095703)) (lf 936861435992506508) (lf 3293467) (lf 981896881167351862))) (node (node (node (lf 10000375941) (lf 936830091722391560) (lf 10000375941) (lf 10000375941)) (node (lf 4228259887) (lf 999900283084193824) (lf 4228259887) (lf 4228259887)) (lf 999919527894007962) (lf 3441023)) (node (node (lf 2214731785) (lf 114361557975048) (lf 2214731785) (lf 2214731785)) (node (lf 136352328261814) (lf 855785096081817648) (lf 136352328261814) (lf 136352328261814)) (lf 128108608413863) (lf 14630469643)) (node (node (lf 87421711769747) (lf 7969669061156398088212) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235375299) (lf 1044953874094030918) (lf 15235375299) (lf 15235375299)) (lf 1153058410315186392) (lf 112162401255478)) (node (node (lf 1008894837821505680) (lf 7231871356900223533078) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 14966972619) (lf 3309867) (lf 8486484164185122619456))) (node (node (node (lf 4899086345) (lf 999881586956746760) (lf 4899086345) (lf 4899086345)) (node (lf 16040583343) (lf 8191291205416773091360) (lf 16040583343) (lf 16040583343)) (lf 53332689952801) (lf 13691314216)) (node (node (lf 5570207763) (lf 999907975236206600) (lf 5570207763) (lf 5570207763)) (node (lf 1581245) (lf 1044953872617635888) (lf 1581245) (lf 1581245)) (lf 16040902830) (lf 981870486713958428)) (node (node (lf 88521223397517) (lf 7305658332095684329492) (lf 88521223397517) (lf 88521223397517)) (lf 56630687883331) (lf 3187075) (lf 1008926174841929818)) (node (node (lf 15235113123) (lf 127555698081814) (lf 15235113123) (lf 15235113123)) (lf 1728595) (lf 3227973) (lf 15435874376))) (node (node (node (lf 95118293082253) (lf 891800691847462920) (lf 95118293082253) (lf 95118293082253)) (node (lf 3557187603) (lf 972878685588357156) (lf 3557187603) (lf 3557187603)) (lf 1153045214564909264) (lf 1105972)) (node (node (lf 10537312403) (lf 5903633720499123699724) (lf 10537312403) (lf 10537312403)) (node (lf 175926223028256) (lf 127556637884486) (lf 175926223028256) (lf 175926223028256)) (lf 2023603) (lf 1026943870812553244)) (node (node (lf 2214846487) (lf 8191246162823429537812) (lf 2214846487) (lf 2214846487)) (lf 48933703852101) (lf 3260685) (lf 123158993305652)) (node (node (lf 88859811084653856798556166) (lf 8191327228716233981974) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 52232775720983) (lf 3490135) (lf 1867862))))))
set_option maxRecDepth 524288 in
private def p19921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2f6a617c187026d30b614082da86c30c941b04c2b8226009c5c04c2987860dba613c32f18130f0c5c04c078a7a1352600c32f17010afe14882be97ff00a41aa4bfb88d60f6a5fac25f09c907d65be81f4971715d40314b83832a06f231dc49903dd0cd619a83330a0d18de0c485848c6b097c17b4633847a085c135c0bb007209aa15bc0e702250abe15784ff056d09ae033826a8ad3019c2b4462b80a22fd22ddc0b90b75188e1d78c088abf014c2af46218186301a30fc2471801185e0228b8a8c2b0ea45fd461180ce2ffa307c04503d918261c28b8280c70134031413780d204da0fec05103f901f6033807c827301a409c413d80d204f21b1c05306c50e2e036838a86c3014c1b0436780a60d9a1b2c05306c904ee034813a84030144100420380a2080a0ffc05103fd0436027810c871301b41c4407b80ce01ea2f6c62b0c29173631585cc8b4b18dc2d245638c46158a2d8c6230b61161631985848abb18cc2ae45dd8c6617b22edc5dd0bb517262ee85c88b5317742d445fb8c22183a2d3c6110b4d17ae30f86168bc3187c2f544f98c7613e22e8c5d10bf516ce2e885e08b5f18242d945618c6a15822b2c6350b5d13e631084f88017159400545638ac6002a2b0c561001515762ae800a973701cc5cd4b6780b22d9a5bac0d316e90e3e03a838e812701bc049409180de0242106c05704190e4603a83908423015c108420f80ae083a109c057042508a603982288233015408c408f80de023a046c06f0119044e02a811296b701c45ad414980e205221b6c05906d90dbe02c836e96f70cdc5bd421580ae0852088c055022130961cd83d89847064c08b4b878ab22e1a610c09d09c9307e0cb846f037d0dc602c8370983b065c22c4c1b8a7a109260cc46f182f065c22b4c1581a60f622f9c5d10be5165e319859680f3019c05d803900f1304e11b80cd04ed3046074802a8b17026c04f845889cf096427340958b160252607c3b9016515a62b4807c981b094c13b4c0b8bc615c2604c04d00da159c5fc45ef8c6a17ba1c9c0750725301e1c083ce9803061c0348c00980b027c0588272980709742714c0181c20a542f24bff805e01f25fec09f04ed2fe61d3804d06522fe25fdc04d17f30dec1b145898b1202525fbc25909c516262c4857500c5163e2c780948b0b161404a4bf583ee07fa5f9c47907b52fc6022810297df02bc05684e297db02b413b4bbd801602545de856097d7039c5f3411580aa04525f4c0b107b52f9e02a81a102250bbe0c3806905dd17a602a80e70bd1177e31185de97cb074411a4be380aa17a60c981128b9f17442f4459f860e09da177c2ef026e173c304859e8ad315a404a45878b0e02522ccc0950b3204da5f0cbd906012f7e2ba857c88870f84221842a844301ac1104bdd8a7a0b1a5edc0d104ed16fe2fd85d10b050da602c83b7065e0da22c0c5bf0c1216025ecc6290bad2f5e1a6849e8b7b187c2de4bd580aa039c08a4bd384a62f2a1eec3dd08c52f4628585268c0718dc3014bcf899e1272314c62b0c5116362c680948bff17fc3088640979b144c22385528c33032c30c4bcb8776138a31cc63b0c722eba5e4c3c709c52f0e12f84e2977301540cf8bb88b73188c2dc45e7833e0a8408b45758c4615d208bc055022d17960278095178604322bdc6350af50c860dd83208b7705f40a785b5812a01ec2b4c5850c6615e22b3c5e9012a15a42c7455f8b6a16ec2af85670ae2179c2f24bb78b1202522f2cbb700c5170631185e484d701e4135857b0c6a17025e3c075178b0ed405945918c4616425e1c5910c4616225dbc00306c518660378169176d167630c859c978318cc2da45e38c66178a5dfc0950b3316645dec6350b0d17c62ce86190be1044607381109777159c2dd4bb9854204420fbc5bb012a159c2c641ef83de004c0fb4bb7807e023230ec05704b6073c107456d8ada18725dac50b0aa22d7e5af852497670164197836c972b005401481ec96c3142c5b041db88360f345ca41d983b2076c2834bb18356118a5d7c50b0aa52eb631385c58c6e17122b5c6290ad6175c17e45178a2e0d742044bab87c60fda5d4c51d0aae0aec2a14ba796fa00aa0f8c1d1008207c25d2c5150aa52e8e0d882fe8b9718ec2e545c78162115a2e1c5c705fe15ac2eb45958c7218ec2e1456f8ade1652300c63b0c0117f631d85fc97430b5c16c828704512e7e31585c6973b042c2054b9b84aa08a25ccc34d07392e5e21185550a7d186e31c863b0c352e56292860d88c20f76314862b0c190f561ea809f07b92e4e0e981d105b52e4616b82db00e6074412b8228971f01d41de833707252e3607381028a8f15542a34b8b820600940f94b8985c20b6a5c3c2e50a952e1604f80af037d2e0e1bc88e0970301641b444bb896212ec2834b7f814a02ac0154b7d83a607542834b7b80b20ef41b44b7993162504200897e96ef065c22841c58a3615120e0c1c5013607025bac47316e70ee41ed4b7188fa152a5b7c4710a952db61dc83db013611525b4c5590a95114e03a833116d10dae02c832f06d5113e22980af089d2dae0cb8473077211525b4c395076a0e3a5b3c3b706d12d96174854a96c70b9c2a54b618a4e15445afc62516bb18ec31c45298a1a10642944b5b81ea05225acc50f0a512d5e1f283e7005508560eb82550429) (ReplayFast.packedGroup 6 0x16441d837310711b0602a8d0a8cb701545d4865b0a7a015c36082f1055d1b065d4865b0a7a271c66286c106f60e0402c805513ae2ba408e83f312d91b065d4865b0a7a271c342869b021633c4360869e99e3015c02a89bc998b196c662868519e21a6a662cba90cb614f44e383cd198933c60858ba90a7a01544294cc58d161abc02a810b10a504160848105177927261bd838115d11b066798d290cc5196e32d851d0576331232dcba9138e01544e48d0719f20dec430865b00aa33e41bd886106e6236402b88a50a6a003400d86c119e207cc44b83f3042e211445a811b062e2222360ccf900ae0dec36088a499f30164470805900aa018467c89f69a2b016455a8b409a0f271c68a8d07156b0dec47949c98d0a015455a8057139219740fc86a10a3633c434f4ba980aa34746968d3117521a1468a869b021627fa698c0a70132070c6968d1d19fa34545314d2d9a3a271c68a8d2c9a5f099c4584d2d80b223b41bd8b3c9a5704845284d29879a1972693c267060133ce2678cf30d830f3436049b1880226c2549c05900ae2274537ca6f043a2a4a692c05900ae0de41c2889c9a470f8c2284cf3899e33ca690c217043222c268fc325068528ae02b8055114227140908a2a9a3b3474357841d0d35347620984170d391b0634581f90d81271e68a89c6940b30ec56e49c7940a271c68c8ac695ab30ec56a4ac780b20154476885f0802237a4e3ca05158e1abc4e38d1d11da233c34780a7013206c40e18886919f015442f82bb0d0e048c4678309110d347633080610d35271e02a8057156e228c09289c69a37099c3474ac7940a34545634d1980aa0164055809907b62d2c4fd8b3906fa345e200869a958f015402c8057161a2c2457e89dd154e1004563851b0a3a1acc34381f90cc12b1e586805915fa01544ee84010152150c2ab868f187619841338ac69a2b02ac05384569a2723040918852940b02ac05384571409342e6748d0b106a0154688c11b10a5342e02a887919d333a40908127126d33a64a5811d133d2a2608e89d8940b029c04c805519d214f429a8a0503860aec67389fb1512196a502cce90a7a281467388e8940b342c5024d0f824228fa686c0a70132070c17381be9a1704845344955823a04844aa4d0980aa217c6848886940b01545024d098236210a467c05510be0a5446749719186277408e89709a0f016457e4d0585020ad2681c4d70a9d2e961768ba50c870bf42ed86429a03085c45a4cff85d60a0415c4c8785d2321a67ec69d03621a3267dc121024e24f267cc2bb0cb52ad6085869a9513003400d8a8903e633c4475805700c21a1435081f9156933de054809904ed2a2602b88eb156a08645444cf580b201544eb88bb024228e232dc6610216196a53ac21b043229d2679c68503f21a82678c05900ae33be24584ca99db086c5614ceb801a006c0f94ce99612339e055809907b518ae11e862a8abf157c0ff4ce58a0214140f04ce38502338617082d699bf06640894b8b879e2e2c2fc4cdd878a0dc266dca33145b086c5164cd9815e027c0e14c21813e308266bc39906620e3a66ac1d904190616171854a81c30614070810c99a7013c0c6858c99a30cfc2834ccf81d6004c0814ccd8132025c19880470055332e08982b899130b7c6444cc98a3a134429f4c8f832a323a11ac2e9011608d257acaf5118e0ddc5804cc791322a741bb8a9e998b155c2a04cc38846150a660c10b13b9172614685c90c62149265fc06f00e608d265ec27b01fa0a3265dc27b051932e6037807102ed310603a8071188132de037807102e932d6007802103d912be2578506996708d4051809704ed32be2e48cae99630f6c1d04caf8c62149a656c25503ae083a0efc043012107760ee81df0a0d32ae0e7820e98ef31dc174808e8abb01440e3855c9953129c1b24ca7848e063c5db4ca58176031440f4ca38432071c0f24ca18a22154264fc0d1032a02ca64ec31704e1326e0688197016532665778381160d325e1e2836e992b09341394c93876e0f621afc0e1030a013c2c38bb70bca15842dc835f040518e631c8624992300bc03d4c8f80e6095c0594c8d809200aa645c49118f7147c28343bd833203bc08c4279877a31ea138c279013a09c25cfcb9f0bad3226178828105a9321e04581788c8317ec3204c858aae152a641c501093532061f183f498ff108c5d54c7d878e139263dc33706e131e61ca83d498ef033c048442f889610ba63ac3e3069a0fe2639c1bb063d31c617582d698df050c21c442d888a10b2634cc69051931b608083f898d7123c246802a98d313cc2924c6787c610da632c14318c70f8c21c4c6185c2152a62fc2df0a9531760e882288c0b01a403381ad02b1110e22186050c52149262dc06f019602ca62cc01103d9315e021808e981701140f9436386c6302c0314c0f832e034c6074b5b86ee0df456744e187761382218c43116b5315604f809d09c5314e05e803b00f9314613980b107b1313e0c9830b0385313623d854a9897067c0894c4981aa09ca623c42708a131161dc84569887109c22c4c4187c610f25f6cbed0379166619d83390a0d0c7603582450b310c5618e83150a9530fe1db8370987b16e40fe4c3b81aa09da61cc025020530de188854a985b0bdc1718c2c986b02b40de4c3381aa0f62618c30b04a2)) (q (ReplayFast.packedGroup 6 0xdf4323821b0c9a2cb45a589ff16a634c423e83d91516298c1cd803302fe0d6c497464d80aa11d42388d2914b9191e55b8471156516363238059024a04842c6464780b201544f989f5070a11c44f8458d967a11d452841f7865a0734003805900aa006c2c6865f0c8e237414b88db10ae23841bf88d11a62223c0e388370ab2155423a8cf710fe22b406382170c9a0f2c0fb464d80b233dc456866509da2d82323c58d0036210c47388ef06e60ea446a8d31112620dc02b88a1038e015442e80a9014e012c2ac855508ea33dc44288b102fe031c11e821703ee233417b829103fa16e45db864d09da2ed20fbc23d02fe012c14a82fb03fa191c0fb48438b1a01541bc885b106e11d40918882907b18e45e84837890e20be2a5882b8032003440cc16b02051b2602c88bb11820de445f46c5824621e2338c8e106ea23621adc23d038e0d6a0b7c099001a05ba1adc56900fa0d6c2be85b903fd198e1888c3a8cbf001c0e6832d0b1a11645b7458d815602a404c8059003623b446188df158e0de41ba88e911e6235c698858d0a92156461d83d90b3f0e6c11c866e8b1b23b456380571146029c04c848308421adc46781bd094b05ac2a5432d839a001c19684a508d611dc46188f30953006400684a8894b0cb400384a50b1a23a41b983f311ad163600381cd08da152c22cc019001a116227cc0a9013209ca254c53d1a0112961968059000e22ec0e688df11c214f423682c700320034699432d839a016402a832d07020ddc2528b3913e211bc0908a4e894b016402a846b08f227d40908a52865b001c19681cc88cf152c22cc2e302050cb61f9805900aa0cb41bd8b2113ce11bc654432d865a2ca44f4846f0242291a196c46b08f227b40908a4a839b197c0e680ab014e0cb41bd84571a310cb605580a7065a115c476432b85d219c20e6c65f039a02ac0538059065a2cf469183f4839b119c0038059003607341e483f3052e0cb41954407814e026402c81bf0386052c0b482f90c6624a20e6c467000e02ac04c83db03990cb62338009065a1b12201c5c51975073602c805700362abc46d83f303990cb620a86ae865723740e6c0e51a620734149429780b2015c5588d25155d0a4e54283851505039659d8385167d001e072800700b220ec233829281cb001c02c883b01ca25ec1c2897d12fe015449d846f040704844a740e580b2001c41d897f00aa24ec673846b024a25f2003c0ab0132001c1bd837d01ca26344c48bfb131d0396003846701ca339c1bb837b040625da149c0610cc5080e10184f312b5080e02b8961039b086433140e5800e0df41bd805501ca07344c2846f19f625420e6c0ab014e11ac0e5cbab08b1039602a898b130e250423c895481c702ac04c83d8800f210c00380091a3a1094420400780ae20c402a8829106a02ac0258d3b105a05fc091884108d620fc66288450752031c29e800706ba100c20380e303960394033806d00d2206441e882b0866335a0e5c057106202a404c8247047a20dc2cf883281cb05fc2c68bbb01c9038e42088350a7a015c41881c701c620bc31284990a4a1b22072c10b0405038e0e681cb09f1001e02b883100aa20a4025864b0d6e09245b08247052a2edc2f285c1000e038c07283670952129469e4249894e09245db85c106ce001c196832b0bca0a5c1498d3d8a4a13e43124d3b88de11cc69cc84106f220fa69bc3db107d119e22d84669a67152c51ac2e70205119e0048a3508cd3406699854a88cf00241e68467015602641ed842511cd229668088a49a6b1354269848b093d041611e804b0b1a2eec08281fc9a67040c696c2e7058d119e233865f80121092233c3cd1a5a0df432f852b0c5e17ec23380ab013201541ed8d29824227e232fcd2d06fa0ddc694865f079a0024055809900ae006c1ed8ab3164e34c454382190cc934c624c8c0a9a5b002451a83cd0156026402c8d309a5334a46964d3187b62cda696c009146a01640048425167d34a6004837706fa34a42128b2e9a530df432f83cd015602641f983db1699197e1e680ab0132197c1ed89889a2b1714147465f879a02ac04c80590cbe0f6c4bd465f879a0ddc67389770cbe002426a4d0b814e02640e1465f80ae25841a6849912b6086432f4cfd99ce33f24eac9d5024228da682c9db024228f267ecaf919e70ddc576416f82de0232279c49919d5102627b84f3081132a60908a449753016402a89a5023a253a51ac41b081e1ada516c08b0749271e18481c2860702a4053830305ed1a2e31385c505151926324881f02a22192324c153029a20721b1c0a70132070c3604009814e02644e38ba90cb6002429e8363038619241bd837311720fcc36046498a7a33d231ac9c91175159e1e6868a86c72ea400485310a7a015c02a8d05014e196c04c81c31752002429e89c700b2015c02a804b0c9233f43428a39145221e44cf83a9052a030c084810b146a18d452182490ace32a2004c0a70cb602640e18ba900ae342c68a800902420474346867912ae0fcc32e8cf3051e17142ea8a2d0601002668580a70cb602640e18cfd0156029c02a845713550006004800106c53456053865b0132070c0558d1508ae221a68acd0b0cb633f2685c0a7138e02ac22b8d149a0f01544304cf383c6128434f4cf18702279a662c059198a0dec1c08974998b) (q (ReplayFast.packedGroup 6 0xd04206853d000a0e1c2f0862d087714ac35b400582fe09240038203052e04140fd8405031a0ec402b847d087611741cd839912c225a44c1806d0652001222ec8fd08f2048447c443b876207ec0c6853d08fa10ec23c80b7005e063402b804b09aa126422e80610242251c1ad894488bb04844a4443b88e225a20fdc3b10152015449e839b08f211dc47b89310a96060c0fd8663126907ee02a8829016e00bc02b845d1265041614b8203000e0154082840519ce24f2082c297000e080c1d8824900ae015421d8ce7127a25840c684ab11fa0e644c1832908fa25a40368005847a086c060804b176e01742e0810506ce00140fd85e48957339c238896908fb33dc18cc319186d11c605b802f00ae258422ec04b047a15a221dc0ab013234da14bc34d04060dec1248845180e05fa101c24902fe001c02c8297087625ec02c883b130211c429e8055127606341d580c300ae257c025820308ba2edc2dc84d50932256410c81c7024207f44a78291052a0b0418489728407016441d80551276080c02c89810a7a11040538099084a0fb423d84390a960c4c0b081bc88e3015c02c895f047a091c4b38973060e33da22ec0ab00b2019c03688fb19ae25e221dc3f302fd101e26b84aa852f05fc67383f300b211e402a883b040624ea149c0a700320b8c0a44275887610a43564249849205fc055809907e609d45f9894a84eb015449b8121106909260bf805907e620d44b6837b12dd05fe003844100ae015400d8275049211c423e8293080e0ec419682971162239c42e88a1019208f41b9840511aa192c6988cd311262eec0e3821703fa0a4414a88cd02fe206423f417f814e02644e3817e852f101c196844107fa0a5c68e440780b2110402a88db11ba215c470845d07fe1abc14bc47f0a72108435b429380b201542cf829705260e144f88ad107fe1b12149c05901ca0a5c220805500362cdc56989f30702030c1d5823d031a2c7c69882930066233c2038d2a919f029c04c8059009611fc2408559037a052c0b4892900ce16d22cfc05700aa006c1d880e306ee0df41bd8b27156627e456c8d31031a1014060821b150e192c02e81c70c560d64082424984ea001c22080ab01320154025801b0492339c497837706fa25042cf893f13a627ac50088cf0182086c6988b7113720f644d480330736060c1ad89088b3f001c1248ce7125e0df4220859f131a233c5b8812114c9167e003892f080a09d41248ce706ee0df44a0859f0d8a25aa2cfc405088202ac04c88cf07b2167c3628b5a92831104055809900ae01544b189c5155a2ae44678405128124be003824919ce110402c8055125e27cc49d88cf16e204b44d249418b3e0f62497c0070492339c2208059024a04844be8a51119e2dc2419c527175a0a3240cc0a9014e156417b46c584361982124c0551066092442988c119ce1b1400c800d10322dc2124cce7106609d4003844100b20154467892f1162237442e83b1031a10144a0864b00ae228402a885d00b22374025854b10862dc429c868f110a1adc13482fb04922ed24a0c8ef125f001c220883304ea250445a895107fa210c497495180b223824a0c441119e016402a8951115a215c1ff894092a3026405583d90882233c1fe83750b3e22ac4a0c54b0ab224ba2cfc01b1a62167a467c5491056120a419c275000e110402c8055106620ec41a8829080a233c497cd1b0cc1233e055809907b6210e2ac854b0626120a139c3db170e09ca23ec05908fa210c4be838512f5210e1be837b130911f602c8d39107509d6003827508fa11c441bc31119ed1b26202866088fb152422080ab015202641ed8483062a30ea13ac0ab0132015413a847108fa214c46083db16e21b1223ec4710156026402c805507b611f457d812513ad11f6238805506fa2dc4682447180b21b24238837d06f62c1a238cafb070a2be2196c0e311de0de447542758a960c6467b41f796460e0c59f41cd86ee0df459740e386fa038a0bfc055110a239c42e845f080a1aba071c37b1699001e00381cd065a07dc071817f0152026400c800d0a9620bc51a827481c707dc00381cd065a05fc23e80e31056121a071c007039a0cb40fb847108fa0df41bb80551056038c524812113d5038e00381cd065a07dc238837d08fa20ac02a80e314ca195e0908a0081c7001c0e6832d03ee11c41be847d00ae015407189d3138a086c32b882f80320034174810281c7001c19681f708e20df441580e3024228c2071c007065a07dc238837d105628ac0fb8471065a001c071839b06fa20bc0908916905f08f410d80c106fa012c00d802f00fa15f42dc81211a62288c0e3835b021207f223ec17f0a9511c600381cd065a07dc0bf883703ee0cb402a805908fa27cc0e6800708e211cc695447d83ee0734003832d08e211cc02c805508fa295409089f688fb07dc1c181cd000e0cb4238847300b211f4522864d80b2015409089e688fb0734003832d03ee05fc00d8d310a9611f42c6864d0cbf0ba432b464d800e191e00c800d02051636130821b152511f62a58019001a28d402c805519ee04944e7447182fe20bc241417f815201642ac817f08fa16342388ad48b1b016467b8ad1070a2b4a23ec55901520dec1be847d08e233dc56c447d940a2d2a0bfc0ab0132015c02a804b003603042c6837b06ee) (ReplayFast.packedGroup 6 0x1ec160857d05221644070810d031a21ba23ac3cd0d510f2e034806700d60f2c40e82cb10410f2e034806d013200340b38c77072e21aa196c0a9063230ea184c21b0cc9072e002811d000a047c0e542758bf617620e5c005039603e41fd41cb800a046c442805711420d8c00380f9014e026413a88e70396070c18488cd052a015c02a83f70ace13f428282b88397001c00280f906c6046c44282750156029c196831b039611fa196c007000a03e41b1811b110a09d40538099037a0b8c00388e707520cb402b88a1000a036c1b1854b08fa14e423a88b111da08f4064818d080a192c35b84ed0bca0a545b04275814e02641e588e319ce11cc5b888ed108610140de816104ea21b21b1c00506c616e408e811f118116e61b1800700aa214c1be89da86c7001407c86c1000e01541b1885306f611c45444363800a03e43608007014e026408e8363080a230c23781c30cb610921b1c00501f21b0405380990b720d8c0de847b030916e6002811d01f21b0423888bf0b72001407c86c10376193c07e867a8b73015c002811d113203e436080551a1a152c18782af116e0a542b3458d815602646124273815602a404c8273187513e61ca83d884d70c3c62f4007800e001402a805904d60afe08e89d684d709ac0028007023a0afa1e5cbab08a50afe02c8055025627ca135c64d000a001c2c686470062016402a84710cc614f427984f9023a017c4f889cf136a19b44f1826b120a1b141e5815f01ba2652135c05500b2015c08e89c100620264025806703fa052c07e8c1f194627d42d883ab194d07f60e3823d04d601ec17c857d0b720afc0fe43cb80aa016402b89c1047a11c44f8804b0d8a057c35789950b3a01a40c383cb01291b160538099001a06f40df8b8701191abe02a80590296057c61789948cdb015402c8057138213cc4da81c7047a14f40538099061219b40de8291029607f42db857b00f6187c482466d86120b02331c11d00b201544fb464d800e00142c6864d023a016402a8cf113e1193607c847107f5191e18b8cf68c3f029c04c8d0b037a173e23d859f82da152a2c6c005000e163407c8ba88b1b0014093800688bb0f343284167813200340b3845c89f3163402c8a930487086453b400780b2001402a88bb10ae001c27c82428b1f054c05c807a89f3016427c88dd00aa215c06d859f0b1e339c46d458f9a16016402a88570612232c0c58057113a0c5c456823d052a163c06483cb0bca187c033886902be20922cfc05909f2237402a88570846036c2c781bb058d163e02b8059113a015442b80a70132307c0de81bf11be0c5c1848479031a22b446588db047a032414a83ab0c96179227cc05900aa047c42b4007800a016402a8857000e23741ff88df01f202ac05381ca800f0164003800500aa215c45d811b10fe119e23d84230a960c4c163445d85c202321b3c4fd07ed090e08d887e83f7126c0b7c50107f1001e02c80051176016402a8857014e026468e88dd084a14f408d887f19f2070a002c0ab0132001c1ed81fb000a01640b788bb11720dcc45f416f800a07ec0b78242852f016443e888306e621fa121c05911c205fe46c837311d505be0bf8c1b000f07ec002817f000e01640b7824310fe117441d4243848620e422e887c849311f443b424380aa090c23c8849080a11dc233854a84870dcc2cf845d110505be14b81fb000a05fc00380590306092441a88bb11720ec41b98325117e0d9c121882302de1162121c5830096019c05c803b0b1e091c12188b7114e01ec0a782d110cd0d9e02c88bb00aa214c20283b1015602a42e783670946129c27288c6849307ec002817f00b2092441d84f911c1183e11c866c88b311dc2a5416f905e05ba124c00702fe00140fd82490a9611dc2dd840508b116ee02a885506e6216a22cc00503f605fc00382490a9611dc2ac84590d4d167e662883e88b31a3c0d4864f145a19ba124c055049220a443086470a7a34b2124c2490b3e1164422459f801a006c29e81ed09532e1c1634249880a167c124884488cf0b84337429783f600140bf805900ae0064006889d1062226c1b9889f08ee119a0fdc1fb02fe0a5c2dd847908ee183c254805500b204844eb44a988ee016400c800d095226042a58103084634b2254c47700b2015425481211275183e02c8019001a119c4a745bb99ce0a5e14b838103f600140bf805915f225ec59d84f989f2167e29e8d3489f314f400d82c70957183c5c3842488e311e4673429783f600140bf805915d225d414b864d148a11764158c4c852f016460d8b228407122c24d41fb80c20dec1bb8007000a01540fd86c913d107ee0fd8377000a05fc02a8479040624e4090894c840705fc0fd847708f201741bb8005000e080c202854b049320bc3374203876201544d1805500ae26fc0258019001a152c417810302de13e40b28903139a264c033823d0b7507ee1bd8377000a05fc02a820303f609240908c1b13dd0926053809919ce291c41581c30636152a101c05919f907ee6738976800b05fc00283f3000e080c055809900aa09241bd83d903f624f2124c17f000a0fcc101800700aa20a40fdc4050d4d00160bf83f30009041602a8183031a2122002c007040609240bf8297020a07ec0028845131211e40908956800b001c101817f04920a5c08281fb080a)))) (q (q (ReplayFast.packedGroup 6 0x61e0c3831c8637144420343138186188a181c0d1189d07de01c807c839b07340fb42cb84a2327a164c3e1085d05b61d3816c820b06740824297806e163a149c0ef19bd09ce0608ca4849302dc3084243833a10c2000c4a7000107fe04e809f045200a41c841fd878e096405941bb837612120f3c1cf0419079614082b08397009400881f28303140c265417f8a0a0ad2000c0010abd039628f848b098d038e07188eb0c1223ba071c0e301c905f6283833502e3124c01540e18a1603820b6c3270711059e17b82df05b5058625b8cdc829b075c5cd413794de086c1214105877e10cc22a40db81de2ee203bc4dd0162137a025c4d70aa218fc2e685ed053213d42564007837e2e1c0de400580aa001400380770096036c1be837b13f2339c02a804b00ee001c002836301b60df41bd89f9020a27fc2398128820b015406d837d020a04a609389a8820b036c1be805506f627e4220884300ae271413989d30436029c04c8b710cbe06f206dc05500ae2174426837906ea216c42a886104e6214467380db10be0ff4279884b042e198206dc05510ba11cc064c1291091012e02a807706c6001c02580c901b604140b08848820b02ac04c83db06f601540b089a681b70014093807700aa012c1b18ce710b611f427788508193012c03b800701560264064834106ee0f6c2dd40c98096343402a8077000e001405580990192212442a80db10b60f5c2c683951036216401b8153075e0ca42c785790b2e17741c484270526211c06e817d026d036e03b805500ae21341b18007000a0ea468383cd018e13cc425803d038e20dc428823d020a206c0b380db108e0ba40a68650820b0f34002815306561172064cd0d00aa03e41bd8ce702e1012e03b8363000e0014064810508b211ac23c8055009605b40be81810306265c16489e482db01544d58189031e264416489a080970ddc018846b08f2015402b804b024e268c4cd89ad1356163419683b111fe267403380b7043608f42c3857b0aca13cc4cc81c700f603f40f24105819211ac23c805500ee001c002884910be041422c817f079605b440d417f8762015404c800d0b1a31dc0b38855072e211c192885901ba053421483890be204e20b6c05500ee0324003836308f211ac42f81050762212400280370172054c02a8057109a012c1968851047a16d2084c57b00f5037e2be85b103cd036e06d809900aa012c006816701220234423839902da037442c8849065205f45de40db80aa01ac034884f0596211a064c07702120154683800701b60324279884a8193015403b810910b60d8c0038d070a7a001423e885101920ea402b884d081a012c01e81c7042e19943228661047a0d741ab850d0c5607fc29285b70c4a18bc2b085fd0ade037c098818308150426003807701b601541b1800501f200c41bd89fd021205c667d89a6821314f402a84f308f626dc32389d10182015402b89c30432029c04c854b062606f430f814b03fa241a06dc0550b760ddc1bd89e880ef001408e80770396001406d8363000e03e408d810907f20f8c0b8829708de09241b9817f11ad092623788e902ff1014353847b0a960e94189861e82e302ac00e847908ee11ac443832d080a21dc356854b052621942148881071e0e5c40f8ca506050426212853d049205fa03bc0050236072c1b18005000e01dc18d8005023a0d8c08481cb08e214f403b8341081a001c1c385e10c5a05c423788e9080a10ea18dc0db01f202ac04c80570096047443a88830b1a0cb440f8877006e329418183d7069a159a181c05710ea08f4033845908d634240c683b1080a17941488295060621ea084c07703960014084811d06350d6621c8392863723ac124c4711111042608d800481c32d7c2a74077800a046c003837b03960d8c03b81711836222203bc077000e072c1b1800501c211ec05380990a960c4c17181bc81c30ea41bd809900ae007400688751112207c23e8877019208f407083550122023c24c82e910e6152c01e81c7042e11b40f388870b5e10143258cd281c30dec40f8399111214f41e4824880ef001c1bd83c90396001406d8363006e02f407080770846119c444810904932e6426a410980ae21d4025801d001a0d5424c88730212092203bc07702e334340b0c1710a9501de1bd801d001a222429e831b06aa058403b431b87922e641ac40e18396001c1b1837b01c20c6c1a6835b1a1a222429e835886b7152c29d817106b30dec26a88888637038423a41718636342a03bc00d003a0d5403b8889093211f4307416180ce0dec02b8d0d10ea222424c835b10e621dc0e3823d042e079c2d68bc10aba0d640ff40e1800a001c1b181cb017a00dc1bd80db08460584444846f156a10140704161839600140038363084602f401b837b01b6015c025816109e611bc070835b080a22cc4518109112905860e58005000e0d8c211801d015601dc1bd800d0b720d541c7849910e605c42a4846d08fa05844434171800e0dec02b8875038e02f4002803700ee019c1d483c906c603e4242835b088210cc43b864902e2219411e86550c660d7c176883c8b730dec02b8875084602f401b804b069a0d6c43b856799d60424439435b86320b1a084c1c7047a085c03e835b0afa042461e41618472101433740e1814e026423d846f0a960c4c0de814b02c2) (ReplayFast.packedGroup 6 0x64c07b48d7871a0e72467cae5161a153458848b38d4e10f2453c0ff0282207a32ec00510be1972446c51f1102141a42fc85f111a29d453648a3856a226e079850691030a0c44d485f9102217a44dc28500550f5e1dc83d6912b218420288e0910f001432e425d84ba083a440c21d042e226243ec8c5159221ee10d8aa890df0f84225851690db2904462812113bd21ae5ab802b01fe0fda434c08b074121965728ac505f628f242fca9114ea22a242dc51d0b29216607580ed0a0d215615e8540909f133c28d84ca8b2b0a1415845618b2a1582424c26717491a36002868d04ce1972423c2c702091d463ac84170ea120f6220883c8cd700143354843958a2c1c2768b1090772e0441cc3e5068e0fd241bc09d01360bda32ac44b0ca9094612882f69063147c26442fd85da0bf232ac3e1173912462f785f687a70f4c1e880b282e312440b8442b889610aa301c34707f110ae31386250c062d7432a842a885f142c21744438822110a0fac04903e916fe2df83ce905f0bfc5ec85289057021c0bc48258216105c1ae89f2803b00743b345958b2a0a2a3b4c4450ed10a3613d828c890b06c4242428d97462e7c14645938b8a164a228c3bf08a1110e2868442904703cc08a481b80c2239a40cc2670e110246048804302ed1e260a6877b853e0b52362c6c508791dde3a482670e151a9e1df83908b7306c4180409182e605dc06580908a2b122c63d4351802a021c1a8855e80971454025429984f6143c14c44f580de01d404b80a51961005e03880170fb1089e33a82d4820b044c157401d803a0d34171877707aa13d41a9834b020a113c3bf80810eea00242dc8b4b07da0fcc65c86a7044e14d45844777803a1ddc27ac3e318ca050c21e83bf09e91dde082801d069a1e5c3bf80810eee18343bac3cd0ee91dde3bb841b081e1e223bbc77b08221dda27bc0ff07f1007617184f700391b161df84568b7310742098776803b041440c801d0f01020622384450f0500760c2801d0d8a2e641d18101103602041fa83db0a6e02ac2dc849a903320643ab4821883e10643c2481f85c616dc16b819502e5206640c881b103b10941fa481b85c6140428283e517ae2e440b1855e903310941fd47d985ae0b6403986748ecb01c403982d88d7b025c05081c3196d1a9e17186750056050412b4675850e0a24015460f891e07822dcc48d0b7201bc2af45b782e605dc06581c28abf16dc1d14553819e0f6a2a2c24d04510416171810509ef0f8c6208c65028610f41df86a708ad13d61a6846786620e42113c287091e141a082c4f50eca0414113876b0ec20b8c2a586c5020219d422280090b72127c0f68b9302c60e8c3ab43df899e1512113c765020a0b8c291854b0ab60f7c3ab83a3010e01bc35e82270b72183c3d443df85c6111428585270c4e18942e2860316ba154c17583df085604d416b85050a06119a1efc3df09ee157a3b4c4470f6d1d7627e83ed0a7d154632185508d930bc41408cca8b731404247848d0b720fe2203c3bb07b5089e037862b1912058c20383f9044e2d5a362c3fb07f214dc641435f81f20d7a22ac209078b132c264833f878a2e02082c2e300ea0cfc1df810508aa1a9e05681a317410076171834d003a152c24d85370bca0fd41fd83a502c61a9a357c447082203822afc55f07f10076280801c8d530d3410146a78a0214145c8849e8d4b00ac143817c867f0cfc3b3464599120bc4322433f867e13d61a68756867f0cfc3b2876b04061d4c03b876904f21d7426b84f48cdb111c5d8433f8eca142c3a981db088e1d7200ec34d07f20074281848f067e095c1c980e9015e0ed4336814888cf0fe41fa849f01f210340f184668c1f09ec5eb81e30c1d119e233852a8d172f343fe415781fa06ac0ab447d81fa06a423e46798a3e124c28346658a0213f4332466f869e0e92336c0750b5a00ac19883a502c60fe212bc2db05ae095c1144665841213321eec3dd0a49198e1988661808e0d522c0c58100f9197e1f1865b809201141fc4655975e04d46384651850214742834407880e08a22b5c56b0a4d1836306852a8c9b0a0416e463f84c218fa203c48f080d192e065808c8c930a04323c51f056917c62f88b588c8b05340f2463f834e0c02145c27b051518e619e8cd08c670b7c642462b85be0a0417882d68c470014342447d85da11f230fc3eb028e10e2308c2811915183e3458bd08c1302c417b45f184f61a2a2f6c33d01ea2dfc1c945e5872a0ed41fa83e507c60e4a2eec3b507b5173628d84cc8b8714dc21245bb88ce14922dcc0ff005516de1c983b5074916d60d586e88b63107c21087d88b5f01d41fa83f7066230422d6c34f18d9165e1728c848b1f03a4081458d800a1a922c3c0050d1915e669a84a084eb09d4180455f81f20a3200ec01d0abd159e2aa854a8acb2f8429245618a2a0bb42a8455f81560e4a2aec33f072513d61ae8447168513ce15984df833203bc0a444dd85da1dba256c0d307b512162fd846888fb170c65d4203899e080a23ac53d10f111c62888d0288d7146c26344679a2a189a22ecc99118110ee00a81f2886302b40e1442f8c721492203c1d1093d0f2e5c084cc876301241d2439786a20e3e0f5849e86c7135c650435f83c60a3a1adc0050cf10cb612682768657111c0ed432983a207ca18ec0c31715)) (q (ReplayFast.packedGroup 6 0x263614982b2839f015c0e746bb8d7626324d3c27b127910ae1f0842a934b109447f45f38346115a2d0c0cf011915fe043834f07450e2628184fb0561000e1d580bd085204e42d0859d0be615fc1c4800300f5073e0e789909347128c1b24035806a0e0403144f9876a13e24d0c37b00c507660ec820e82c30cbc0b04655878e306225ec4bd0ca9266e21383929333338411444c58982131428342dd99c2053416e46658506199433c4997815e0dba1b0c37306c10cde19b8160932b0ce41fc499381860a521c5c19f02310c9e1d383270715226e078889a93230cd464640638186018a25ac2e302f112be25a84ae91ab264446a837b164d26461b9837711cd263651e8879024a267a498c125025604b4498498b93aa22e24c1ca811552086446246d599b62222367c6d5036206ac36746d58e3606a436a4463841e0ae213ac1b104ea118a49dc34d127526062a486bc92ff01bc0398549046d2416140890492fb01cc03882811711060627f818092f30294050845692eb01cc038897485b301cc03882e105b125d616f82d882cf028c050807300e20a7c0b3423384ee08ca4b9c0a50146138a0b7c34d02de2f5a304c55b08ae1474304466f81060b8411b8239044a0354337802a8fb30b843ec8225044d1f6601581470fb10e3e1a9838e8b8708dc066808e891f123c0f48bd688ef31841a6808b145a24fc2f2847712e6157c2e1893692e70d34516893f076a022c1708c65028630640ba4201838e086410049678a1e32bc14549638736315a4afc51f0571228e15882b5033e228c089495583b225524adc225171125660098bfe92ab096c153820c92a7122c4a8c34d093523fe1a683f484a70f1c12948a5833a23fa44bc951114a225a4a8c9510436086453d495194e6087454c4857809a013c02988568367117c0d9494f8052008400d801305c6089a423c1cf181520a602383f48e030f1c5e143b381d203b421c400187660002375c0b700c507de1db836e81bf11fc0698482807300e406f81f68dcf086c4e246bb9a2604b409089da8d6f1adc096812113a51ade35d8850851b1adc096828c8d77048c45846b79126048c42546b380460d52356c85902051a765be8c0a8d3317441e7468f824620a2344c98f080a2602343c427029119ee0238102854b0a6c15286558966141a327c355004e040a321c09b015e0f6231ec55918bd16ce00885b28b6f068408b45b3804e0d522c4c5b30b0514a638081b10dd514862aa84868887122c5e7425583ae0954106442f8b6e064c0b9436386c6099c321441f836206ac373440b889a0252201c04911f10f762538afe8613088c00e42c1832201c40698bc4852b01342c4428d824226e2125caa5052a2b92004c24b084a1a744a8800884970b0412580ab014e115c146805513fe23b408e898a8583259c34e83090826092c1604309849602ac053845706120b0616086b686131a7402c8055088e2b1c4ff811d16f10b06004828d97561ab2125c0ab014e115c125869d051a1ab400482c10cf61adc184868707ba03e45d784030c790f761848687083e258a184c05700aa33fc20f842e85830a3435680ab014e115c16080ab014e115c56380090d3a026402b805507ba104c55b89ff0242298c0e1831706122b721eec05900aa2774586840115f90b0634e841100aa27fc56381210d3a104428983dc851b02ac053845707c600640068c6f0205092e34e824b0582103429085230012147422186ad129e2eac07c84130cf6102c14645218582259c2c642c184960b044ac80ab014e115c00484430d3a02640e181b1058e28fa221c69d0d32148400442c18496110c160869d0a43111c347444385821ab416084430d3a06b434e8441088e13f4637864e8887142434e85250c62176c180862f0bf613bc234440b8d1e0bb434342c18496026405381c30a4602ac02a845708160b044ee8d0f1185102e053824b0a46015c00c842f05d6211a177c2e305ad092e68e895b0156029c22b89590d3a254c291824b084a1aca125c52305f21424294842f01c2189412585fd0816147c221865505dd110e02a895f0d11102e21780e10496148c17c85090a420a4417784d70d750bbe294862f0bf62ec431285fd07c2110c205810705dd1ace02c8057156e2cf44aa86b30a3e1a1c4b1842e92cf107c34e496380ae015455b829513fd257e1618cc092b702ac053845709fa254c2918019001a31bc081842507ed25664a8869c92ab129c07046ad8d3a111c22286ac92a300144a849538d3a00142c6800912a3111c34d494f888e1a1a4a6c11d023622224a4c05700aa140c27d82b4928f226425388ba928b140c15c484f8916016402b884e928305bc24f469d800a1a7249fc08b074506ee2ac81ba83ef02ec0fb493d81fa1722129c253193524ee0378075074524e60e688ee802f0b8c03880730142028c6168016926f12341a5849a8997147c26548a78cea229c0154935891e07a424e493381da05da218c09d086124be01581410fb120d667488791a2220d2494c2c715fd241e1a583e507f12416038807305b5240e2a4817891fb23f458c48f980ea23e247fc1a305ad23f6596854d166123ee0128c5891f30cc401541298252254c4208121127d04a647b812910b923de08d811d1109238e15a8c4b056104fe4608ac504362a9207bc13f02e6) (q (ReplayFast.packedGroup 6 0x19ba113c001044d0b0600082c084a700041294679800219e234fc001114d1a6e00088f88d1b000443543d380020f4a344c001110119d600086748d0b000435245af800216ba0bec00102f919ae0008c8e8cbb000464d42cb80020b2a311c00118b517260008c0e81670004059402b800200aa2c6c00116ad161e0d68d268a1b099c1b3c1a906010cf63448942866700040458c87145a24fc1608176865b022c11b432196662c942148a12851b00fc1fc426f89a61272132c4950a0d07b6112808b03da0ccc19e83a283db0004171867900560b4449940a7832205740de409981a20cb202cc2091061015e44d811280ab03e441940098ab20b9c190400180020022025c55916c5000631e8000801b227c4488217115d00160fc804a800300040068bdd0009006643986b7025a048c1468217109900160048cf7110e00142c3805900aa006402b826710a2345c4564057910e00646978586803319ac44380010032029c02b811d0d1a02644b58bf102fe0b1a02bc05700aa1b9c4e940a78cd6221c2c38267024a04b40008055133a029c16340a990ee26740928a308133221c02b8099024a29e410c8a968133015c02a89b3003708644dd400d80360034132888700ae0264054826f03da225a1adcb9708460d9a132c057110e02a404c82770002161c02a8267058e029c36a82650d6d029e0538099038605fc0de426984f61c4a125c2e9011608e20bfc2e90acd02ae12589da80030d6c05580010b1a1b0407c800500ae015435d89e319ea103434d850d0b9209ec34282af0c920bac35084a7176902ae000858d000a161c0d380ab0d0a0d6c4ea8b590c62176c2f8830103c6098413440ab80aa015c15782eb000a20bc34d400180ae0154000817f12921942000c001000a1a7a000c6230152029c17b858701560264427827709ca0bb4002800084d3015c32e426588460022000c05900ae2afc5738ae3116e2a6c133826504d20002364c21d114103be07783bd03321b220fdc34d03f5020604087810f15234e5978b3f06e62d32468c06700da243a44ac2e105a9206e5ab83f887d7141c1f583e900551f5e58884ed15891f4656484ed16291e5e61d80b10ef11e56243819708fd04e604f81388f2722d427688ea8f2322544794787824a299a0fec07303f918de03486368f0b026c05783da8f03112c3c2477981aa0f6a3b9c08b0abd1dbe2cc84cc8e7b23fc2808bd68e27143c41946b3801e1aca375c01f02051b8624181930c53037c0de84828baf0bfc2ea85d70b8a18a4634424792ae25344d64245848e0914547438b81e20e2a354c3cd0fd11a0e3b28ba0850b0a144e2468181aa101a1b0c3a906c107c611681f0878300bc375402387822fda00bc023002d023e0b4808e8cff05744e6467d819e258a33cc2e3125d18d628d83ca823f047c47b4017801e005a2f6c2830cf110d621a85ec8c370cbc4ca460d8fa2111c3eb436996f60da41d044f1808a2e9a186c103008e3202182c305061a152a12cc25918b905fe27e817e89df13bc46a837d06f20dd446944ef89de13c41c1837f11b513c658e838511a113be4d58b1e89d318d457c44db8846155423f422b820203fc0b8410784b6084a070c78704561e4408387970822143408387970a4a18bc2fd822b0f2203843b984db036211a226dc22b0f220f343bc41078f261e04070877304561e44354879500ee135c2888787088e041c2788b54863f2d9400e427584ce09d2070c22b0f221e1c209822b0f221e1c22386330f2e03840edc4e90c1906be27683008273026c22b41078ef21e1c1158791020e076c3cb41078ef208ac3c883cd020e04e422b83b90ef21c4c03088bf0a7a23aa09cc77904561e441e6809b032e06840d18b73035e04e4277876e835f298429e8a3a827308ac3c881b103561dcc370855705760b9c18f41078ef208ac3c883cd0826113c213867d0d02186c22b809b02f6065c0d0819d17de2dcc52e89f9142e2d3c0d781ab020e04e426c84db177d186e3bc822b0f220f3420983b910361c4a278c22b0f22133c38987790f2a099c1e6847109ae186c278456d84120782277c10b13b214f44fe44dd88460fda1cbc4230226039c07983f685fb122c5eb422b8f020bf427483c90e7a1e4c4f785550f2e15643b985490cfe1a0c3898b6105d613741408ce105aa0894115848b0a2a0e5c07a802b06660cf41ce422b89d201dc65684d309de08ac4e342fd93de15543cb873d0f26142c2ac87730cfe1a0c247871304ce149c31686310ada176c27882fd09ae1dbc3ca8281091614541cb8b5693e301841c349ef98c21cf24d5c9ab166d27b606f83d908fd27ae26b881693d3290c4f08121118d279e06881c28b27042c2c949e585660ad412d81d893c728a44de8121113127762118546868700ec1a1858900f504c6027804d0261275620c869a904f048409188268b3316645c049d1813a30d2273c4e717ea0b524e7c0e90291273607481910291023e065803f011d164e07e812f0b2632ea43ac59906d921ce439887510ee08645134875843a085c43a4873943e21cc10d8a1c938f2aec546821911e927163158c8905e203bc65682b893870d3c1fc49c185d205ca4dfc027002a040a4dcc9d912de047445f44ef89d213bc57049b789fa141415949b58ab20b9c63949ab91aa0e0446e49a98a3a) (ReplayFast.packedGroup 6 0x315c172823700e6122c24f838f063103be00480ef029b08640048523029a0b94136857909a6315c1a9849d046e13ec03982850d410536004828305020b7c1788c89029a1f2a141c5230012134c10c8311062e0a0431582d50526004c0128103048d08c626f82ae8433002410c848b05060b941188239093e32fc0218319869608944404283801203bc10c426f850615b2077c51f05020bc4644862b029a03bc4af42198a4608641738757046208e4042807303760d2c17384d3126a152c34685590849086600485230eae0b9411c826f04310c162ca8be7055d09be27d826e84333224112828505be24141788281049e15141f580430af1002610c811b0012089e173822680130864004801c844f2d944bf81bb06960d4c03f822504620c14113407f8cea1a3401583f300fd0a2e1c7849a8377127c07f89408013086408d8523058626d400482eb0dae20f40dd4219843219b420d42198f460cac08d82e50a4615e41a985c304aa19b423487270b161f3c29586270b8a0a2c31685e10a4615e41a083d5079a0e1c10e821915460c6454a458b8cda1fca234c76d0cda208428785270c5a178433687270a4615e41a084690dba162c4f844698e7e143c293862f0bf61dd40d584688e7f19b43bf432b8cda1fcc39f87550e9e143c195477b94fe230410e8ac48cdb18f408d441b8f9e106c3f94205995a08143b745458fb23382183ccad0ef50b562a2830705a9104e209866c87d71a841f5423380e601bc04b80a30465227609b889d042e22b2000cc750001221613385648dff2bfc37f8af28ddf221423f458b879a1bba1ecc8db0b160f6446a40338066268246dc9ed015e18a23e5c7cb05ad22162c588d48db706c40d486da908b02b4114819a85b70b5417b819b85aa066c16d4247848e221442248d58f2a06f424348d3874a17762ee83a291a3336460c48b791a622dc5958379164522de1bf83751675170e2e18230916715542a146c58d8a10e21ecc3b907b122be21488e4848f091c0938121128507360e68938910f221c457838306fe23aa457c8d9070a2caa449c3cd0e45209e4848827122d221e5978b4d070223ba442c94d10c107f60f081fd09991f2e14982ae8e871d0c44c47ab87ea24ec2c647938b2e135214acaa5024a26f205bc993052a02dc49143dd93d20f744f14743953e0dec551465794ca195c47746c98d923484449821b14f11b2654b86c914e11c5e5618ac106ee22a2338c09d015a06fa0e6c1cd0ce11b961dc84828daf035462844e98f2623d20b9c4e902e633cc45f455f880a2c0223ac8c516160dec57f417393920dcc45c40cf8412228a046c88908ea2212020c93b069a05ca000c16f12760d34483855f00820004247808d013e033c1c98b988d4b0b14198843c8c7f322c0b886a48b9701cc0378cb283d705bc1a6848f03d60002244c489093d106629184d286cf134c49a42c587c622cc631411b82360a6621084190fa9046e08d874302361c5c3cd852b0c62176c317856f0c4e171414c86e503520d9c3a480e08533046c14c84770f450a663d5811b8f96046c28785250c4a172c31385c501c232f414c86d68237143c29286270b8a038414581e3058a32ec07c816f02361d5a162c76702370384291850f0a4a1f2c31385c50c62176c162811b0a1e14943e586270b8a18c42ed863f0e4d0a6617682988f97143c29286270b8a1f2c0708cbb051603e40f1816f0f691d2607e828f043a04ca2b5c1ab0e910a66287828b0ad6085c14c485384960264196411b84ce32ec69380f90236049c0d3885304e222a2429c8531381215623b801c90a70ef442940ff820203fc350476582de2f5c08080ff12761a82389ca2d0d3621a237fc37711891ba64e886228b6b16341128ce481ef045408b80f101ed123637481a90b6a1f120d9c33907e9031e06381b280b3124c02c4349891a0d221c5c06911a10aa6154838a8c070f9430142bb857626a2337c0970cdd1b062aa88548c13143c4d340038312000a0d1c1a30c1106ce0c181b285b30b6436042278eca089a374c6e903621bfa33cc4fd0e25005600a8089008e157a335c3f10a0d13de0b88886861f051421e41738a0213dc350407f85d2050433c8177171205cc03f847b061e3364335449b86961a32240c78b09010d261a4849a849f32b412748a7891633bc19783c491430d2c450424f841e093c11848a189160d4c440420b8416138a44fc34d07a9101e62a8406913706a4294489186a61a8206bc34d190623fa049c09301ad22364db81d8910f0f8c28348818b1a1a92179c03f047102ce17982f5016516be41485ae833b115c0ce843c90ef140411583f690e7276409088be83cb0a040f2898d05b920a641483f690d70edc2cc484f834602ca279c28105e213cc315483385260ae2418c20909950ad607382b4905f02141aa47d385862c3a306c60d088a112c3e9481b85d2022c0ba47d989be0ae22c9c1ab0826164a1d9c58d07ed0c361d9830c8f17027c05781bc8f0313b4463463f851632ec0f180f9190e18fc125426184c2092a196c2e906591dbe6098230885f0a4c21747138a0214143b740018002206a0fec00103f90fae00083ea89e30004278422b800208aa0b8c00102e11b9e0008bc68dab00044c844038002100a360c0010fb11a96000888c8d430004635466f8002))))) (q (q (q (ReplayFast.packedGroup 6 0x162a01ac9cf141500ce019809f006a30645144035834e28a434788988067027c01a8033153e2aa409b836f0cf212ea019caa70136027404f864f1546117c514862312362264017804d01a22a441d586a5016a09242be85c10aea16141e0803304c615a4224836106ca2a74251849909a100d65538035123622643278aa307561a9405a83cf0bee15ec1244035809e2a7c553864f154603345488035010613b45554083954e2a840658a290306033454888990c9e2a8c08f8a8f0476020c189411f9542033444c864f1546027408f8033045a3172019c89910be00cc536411f8c9e2a8c2b885e301062fe201ac64f15460eac35280b5006a1a642bb40358c9e2a8c1d586a5016a00d41e740838946308201ac0cb00a6193c55183ab016a17e42fa85c1066e033454888990c9e2a8c04f824104762aac5478035072207fc191822f0c2a128c2734035819a2a4411d8a8f04822aac44c864f1546020c1cc8259153a217c01a404f954e013c44c811f1542063454880d10c8d047e3278aa30756026c08f85f70bde15ec1938a91019a034448d8a29052e1832193c241064d161643d83c0864f2aa4555864f154605841938a9c823f1a943278aa3016a0f3a027c64f15462a9c027891b019a032c44c8a910b0a13b40c68aab15522a840b0811f1539161644c804d0c9e2a8c1d580b50bea0cde31b86e513c506363278aa309da2aac19b8aa8809f193c5518aa707561a9405a80670dba26f4027818d0b0a1b5a36ec64f15462a9c1d580b51132013436e86ef8c6e1b961498a0a8dbb1a943278aa3016a1b5e2fa83ce8d4b1a9404f86d718022a7236bc64f15461abe1c088988d4b193c3a1468f93c6049c5f5895c8cdb026c44c86411451193e44c80d30c8f28a404d8641824e18364f1858b856e25722afc3f312b90446514889913c6049c088895c8a33146417684d70aa1145e29e8ad284c3078c130421f824e087a27cc51b0a7d0f7e1ca845309f20f544ac85b3199a31fa1e8cb130abe2782180cab315b2086c473401b80361b2216ec4170a2d076e22381da84bf0ee4427425b802630e2113c427089d0406080858c83fb146c1ef41e18a36162a0dac28f043e049c180416784b6097a04cc16707c613f404c81c113a21e2c2aa84230a860fec0da8c1516d60f4c1a786e1032a163415e850509fa089a0dac4230aaa0f8c37740998c82193c1f383e301320fec2118be30a7a336412b8b7702e618344b8409982ce14140da860304e202641658894836b0fb416e816707ca1414323858d06aa1a3c0fe8257036a0f4c1e8820703c107f616e81fd0cd91a3e0e8823503dd19b6429801c83fb193c282850109fa15540da81b909b6150c5b282bd03de08240fe464f87ca141427e886b17020f0c26d8cd88c8f0b74024876705d208e2320c4fd172e33641f285050a020f142cc8c03098d0b760b382dd07da080a16ec3e509fa140426783c507ce14141fd81cf0885059e05280a300e2141427e86410aaa108c2a184e30cf2059c16e46418142025c0e14529857a147416341ed8ec606c43a541ab8a5207b40d587c68bd701bc03a83a0892322f4461842910cd10060918125111107364438c3f0399085e04381f282db047c248816c826f12dc64b412997ae002208fc3a70c41006e00d811f0252085c44e8401109904a644784011095047e09b821d043626c2064c129126217ac08f80c88bd724c4347882c803717ac20089b30036214200cc0190d91186e38382670e890786014849303c22fdc31a460381622ff2240cc2906de07dc240455982f215640bb45ff93ce02b45ed45fb8e2a042c394425799b212b20a4c8450292095a2f5c89d14ed178628e88b28bbb0fac1b645c398022bea15ac9bf02061a2415a41bb837612861a684a0870f13f41c3458b899e15022b6ca6114d613b45194233844a08ca208c237013208e21c7c501071e16320edc6af0822076a2acc19113cd11c62ff84708a5709e40fb8bb3073911a628e846889e70d7452b43e9871a0fa224fc34d0af1118622384610c8211c224ec89101fd126e24a80fe891306a437a43e987d2235c62284368657147c195421985e2086428f84f288d31554661443b91c6187465582b3015a044a20dc5dd07a9105628e888d055d0fae4df861a87970adc21742bb85020bc415d862a876326fc301410590b604121d1c2930d890e1e280850511450da62d6869e86cf20e4346834f02020fea1a0cb7b06d20e8a199c3e30d890cae32380e711c50c6e112894e863308244714317814a2e0212fc0b104be0f2a043c08707610c461da84ac861b040441542d7805210ea16ac3f71052193c1fa4285869a1eaa137c2e9066508ce249826e83db0be444d407380e607b2077c30d1755033e3fa80098a46002407781bb0eae122c24f8233071e0d2c344851f09160b1c06788a084db17a45f384828377148c13680ef0eae005c63081bb06a60d2c1b3807e849f0a0441982d6840b081412742838dca121a136c26d0fce10543e7426d8a5618942fe862d0bd61fdc3ab87e70f9e09b41ae831b09120f8c170835306961a942e182d105b109b63e787f70fd621bc3f34231826e2274447422784120ae207fc50101fe0fe210ccc890c5632b4118414d87ee20a42c740ef81de089c077801d009603be10c8009029a122c077826d093e) (ReplayFast.packedGroup 6 0x16dc24141a796f62d9c1cf419d813a2fa20cac861025a26b2071c0e31766221a0c7c85d11da101446e418d87d62e020c4c529172d061e10e8a7c82db1b3c2b6416383f21e820b0c88b0f0e26ba0a9c6db0ad61b6208fc40f023d05461a482d6829f08ec0e48220817702ec0af878a81470d3400080a30e79001e00383fa8207011c4df81030cc2125442c413b87c2112c23882dc823f0f3423040f18822240a05dc1910175020e07880828067034c0194111892620c2084c93b03d50416073826c81ef0a6c18340f388ee1f7206ec2e30acd03663c4824e819b11e412b40c78c0630ca061c96f0a7a261205ec8a90a7a22d205dc15f0dd102e652a8a4d06ee222205bc5c50baa349c39840b585c6159c00e40b3899e13e2051c045000d023e27e850507ce10ea041c29d022901f6140854480f7084c656864c80f302cc326406397aa208c07b404f92a20d3449d80fe809b02e405d8a32807700fc0748163020500de463821b159500d64a388c6806711cc1eb4031833a113a017c42708a5000e01b8a29113201ec01b8a290066000c5518479005e1e140df402f806e28a40018aa308f2095c1ea8aa9003a11dc3c94007820603b41fa4003806600c401b8a29000e000c0de4007805e2a7c01b8a29032626f40cb8aa7080a0f243a187d4800700d40188003006e28a40db8899000e1864325895d0022047408989bc800f00cc01b8a29006200d40db8006806b00bc54f8037145200cc01881bf032626f40cb8aa7080a06445058069032a2a6c0bd8b85038219c41d48053079222643a180c3062a2a44276823f15562edc27285c1134500c60178a9f0752014c00183c9006e28a4019814b02d2057c4ae8a0b01ba22643a1811d006226f40c980350386013401d8117070e0fe2026c0371452064c0c48aa717ce03cc1d1844e80772264061806904d60c5454d8a91030e08fc547899310fa217c24c81f0806b000c01b8a2902d2257444c812b0b9e2a92017c003079200dc5148899005e00d44ae8b7b073a023a01ac899005e2a7401b8a29023a26f40c9829314160e045bd8c2b0faa2a841e18aa70852111c0b6402f800600dc5148033005e257408e89bd03260132017c1690c32001c0c983f30529000e00189bd00762a740c68898800700bc48d80bd079200dc5148033032617a408b81130526257401280f1141605440018a9f00a622643a1812b0faa2a94027842508de2a9c0c48063055a2a6c01a824d1331018e2ca830b037a0b8c0bb404f8326045c08283970605000e01b8a290bd2257448d8293141605440c9811301b200ec54e8c2716f62a9c0018aa0805f00dc514889900f600ec54e83c9006e28a403e89bd032600bc3a1804d95520cbc066836d022e0e1c25d402f809e052c48d8899005e2a440268a6d10be01e45ef8062809b013c0a5891b00762a7444c802f152202f40268aa10662020c2c281090ae5020e024849903de0d541948234809b00dc514807d137a064c027814b123600cc01d8a9d11322a4405e83a7192201342be84ed10fa1704555849902c2134454f84a317f101f601d80831539013e01d8a9d11322aa403e80a3009e26f2051c037145200cc0c981bf072e045c5f184d509a6009400f88a080fb2264552829502562574073867a80f72a9414a812b0bd22572026c02f00c615cc2bd80bd00f60c740a5845b037d00ee357891b006e28a401d804d014630c44ba8bda809b00dc514804d1132314c2c185d10c42116c2ff8037062a28a201dc899123601f42ef8899123600ec03ec57d049100ee5488899007615d42c28d1f153e13b409b8aaa809b0eb41d58aab04a62a9a01bc899034e049c4f1895d01ce00dc026811502260cac4cb404d806e069c0968aa5024e25744f180e7017e2a7c0268a0b00fa02d41f98a9d198e0c94081803f1236053c1a140b5833e0bba03ec1a70c8101360d3829313c500d61228034806f069c093895d13c60a045ea4035889601a409d859d081500ce04b809b006613fc03e8a29006a246c44c80370296049c088895d007e0ad201bc035018e246a01ac11f154e01f4514864f1546117c1d586a5016a0f3c2fb857b006a01ec0178898806b00dc4ae807d1452013404d814b029e00d201bc64f1546047c553807d1452117c1d586a5016a00dc0a985bf00f501f603e895d113200cc08e80cd137901f604d809d013e188c48d8899005e0344026811f154e00cc27f85050d4a193c551809701d619fc5058189031e01f40e984f1064602dc43e81f309322a746298589068902de019809b013a027c311891b00ce226401780d11522193c551811f154e0eac35280b7047e08ec54d82cd151d01f604d809d013e188c48d8899005e034435280b510be0f042b9857b00f9063e068809b013a027c311891b11321a943278aa3008a011c42f8a9d07822f7c629404d823e318c019809b0502013448d80cb0221013601982d3059e2a6c122811f154e063c44c864f1546047c55383ab016a01340ffc02f0ad103360788be2818f193c551811f154e0eac01980b5019a032c44c8a91145201340ff82a915360bec11f80c70dde16aa0ffc0cb13c5047e08f866c831b013c14a411f8136027404f864f1546226404b865d152200cc28184ff00ae0a5427686551555020e44c804f823a157a019c89900662a9404d82950256)) (q (ReplayFast.packedGroup 6 0x11dc00481e30f8203843978267036900564038015000e012c00e8006802b001c23b87ea800f001400a8007101201f40038055002a1f0c0d4808101fa00e40f180b7051d00e60038015093e1fb200ac07d010203f4285842101ea06a42dd85d70aca1494304893d047e189c312862f04fa09fc2d285c50bfa15bc3a48131026604bc01c805d00be062c0aa813d0b3616742c880dd002a04341ab844d08110206003878f084201f402a87710352142c02a8771110a1c4203ec081000e1bf403e80950ded020600380550df21774379835d09a624a203ec6df041607aa003c00701021be402a80f700fa1bcc20b848106ba2bec369806100d9020600380f700fa155405986f6800f03dc03e855500aa001c26e835b07f60f9c0848149019202044e8878b0132188c33e879482932f9c3704109893206b2040c00700fa13441ad400781ee01f42aa8105000e015408481a901020524030808d0f16063460e818f0ff5052607b872d0103096c03e855500aa06b41ec80450509001e0848081082e001c23e87a4800f105c02a807d02b603dc0a48007008a1fec0d6c07d0aaa015439e83d882930fc43fd84950ca1042602a81090292105c3db414984b60154349807d01ee056c38c8061118214a40a483f50f7a0e3c3a3414980aa040c1a687bc8213020407e80f700aa1edc0df871881ef108c03e40818e2201843c1841700aa1dc436f81a9011a27445ed826700d1019e20e806680fb1bec03e8055010211f43e0408180aa1dc43888081109101f63d486fb00fa03d602a87c080fb01f4402402381b2008a03ec109100e1d840a482eb10160a0444a822519c2137c4be82e10a3a01f415980f70886145410180f50da905260d682ff0ba62d74345410980aa148c2ad8c610ebe076c3ac40cf83a223ec0a440558ec22e1c40280551016076c3fe4055857618cc405805503d6033c08480f901c209a43d440cf819e078c3be89670f3d01560f5874100aa0382105c0550dc507ae3d3878d0dee03f413440f386fe0012068c0d117d9001607980050fbd03ce3ee81eb099e254c3e7400583d600142cb8752800b1c7c00280f30ea607ac07086ed0f5e0b842b387db0e3e0d8c2c382eb0baa338c2d2813502ad03ce3a980f30f9d00163ce800505da1eba0f5c7e103d61d4c3ee87cf170e2f4431885db0f5e11dc376850d0e3d07ae3a987dd0d461f3c247838f134906ee269804e835f224c38f41a396922d4c2148a1a831326fc4834177877630520bac5230fa505be15e81e082b706244ee41598376126c094405584f6143c4b381e3001201540b740f18a7214ec47740db899e146c36040c597de015a04ac48b0a3e0a04283809512fa03641c740958eae122c28f8951012a148c1638523018a036a04ac0950c8903660f48232812b0a0417882df01b1005600a80948017005400540dd802a158a06dc51f09160a0445140c58a3e191414084bf04e21d4c06e80db0189037626a876b096604a206dc4b9097e147c14088fb196a073c2758af4818b32d447d81cf0e2d02fe28f84cb0416131a05ec34f0b1902a660080af0225022635b80a880e7145c56b406d91ba14f4470406b90321d1a034c0bd1161019e1e685b9090a1762020c00906a20104094406582c2048c0968862809b02fc0268918802b005403285270a160052032c6c70ce6189c2d2806900ce0194329815b01f20424355406588ee1aaa011c38f0a2900561168015004619a200ac0230cce0054011806900ce06a407e81550b4e17646938658804701ac032806900da01cc35c80230b46180416486b0804701ac0398015045a1a540348067004501ce366855518c1005600a865280d70054329806500d201b403586050b46180421686be80d70194116806900da19dc348842d0c0e16a40ab40658d5608b434b83e30112019436682e10ace0a240a388a50d89019604486cd18c20b842b3822d00ca01b403580dd00e6031416c843305a21c040d18abd01b6135c36540dd871a0d1c18783e881131b3400a82e10ace022406e86530d8606b430285a30b52169c5ae86130bb2153c0d7846481bb0b8436685670c3e10dc1c680650a12144436580db80e619d427b40898d9a0b842b386c3088e1ad2039c0890cbe0d3c33788d2804706a40ac40158d9a08b406e801d02ea08bc355823b0046114400a40238476026c0578393066207c200ac22f02ea1aac174823b00d2019c03580db1216244440d81770446008c00a891300e603c417b854d121903c63288cd90ab9036e355831f045e019c03580f105a208d448e89e701b614ec48a890102462482078c31b028208bc0ba86ab047603c404e8309065a100c0f840f1828208bc0ba86ab05d20c7c0f58a2d0e26021c02380f083d7050411d831f072a0ed4160826f03d6092c11a804500460b4c5c787730aba10d431c86510232146c296852f0d9608541ee423b80da019c03583a1123e0e2c11182d11796249c4968b6d0a9a24aa0bac22f02860ba40ba8c63032e0cca117c08b0d5508b631986cc844312e412e421d92ca272c08e88a8801f003c375405b80ba016c38f41f9865e19820f8c08b083628b20f5c0d50835074e5f28238818b00ac33a895a817f02fc06288b48393196c0f941958cae10040ca41c3902a1fe423b876a829b090c0a641bf80c2105c42041b79846) (q (ReplayFast.packedGroup 6 0x159c2e585390a6e059c1fb81b300561a3407381b6836700940ee8b7d02fa0cb466741678a9614dc29c85970b96159c1a7851b0a0a0f9c05e81b30b6a172c1a38505017a018c1f385010a3606d404e80b102ce0f6c4cd82b110d204540dbc1c10d7506d60e883e70a0a146c18c82da8367172c0e781d7040e1dba0d6cb7b00da0e720d4c157092204d457e8a0f08522bda036c06d07a9052e0a588c482db07040b6417982f2038a0cdc66107e9065e50c8b5108522d1a092c9d9160e049445f418b80ba1d8a0c4c11b1175060652f8a590852281a0bfcaed117e04ec57c41798d4e001a03ac07501c505d624182831885055e0ab8b0282e703a4343407f89ea01fc174847702e607cc10b830d062215fa0b9cb650aae13d403f808b05d20a1c11281d303aa253c0cd86030ef209441658a2d0ca20fc4643416f91e622bc438416194c2295409a888882b318cc0004157961210a4508412180c60fda032c06502c2280c09088f082ab18cc0ad414b826a2c2a0a3c197188d05161dc8c468287018c08f400586ae00120a0c373000904f61bc800482770ddc002413586f60012099c37d000904c61c1800480c30184002412f879a0012094c3750009046e1c280048217105c00240ef86ba0012003c439000d038e21e800681bb10fc00340d9828a001a037c143000d019e0378066819f0364085404f8916147c02740b9947214f452840b78172001204ac8b700090216071800480472df40e44001816e021406e83e3019e04c404a8c610ab60624000846d11fe053416240018262033c06e80e118c200146338b7b010a04bc04a812901de06a423e847b0236008c000813300ee13ca06ec007016e001406e813b000103760038095019e02dc2258131025203744248023023500060008816826700044f5413180022052097c0010e0504a600087cc823700043d640b78002200a04ac00103861c0c00080e1019e0b945b48813016e00043d6809501c102de00080cf05ca2da4409862b026a00040a581570b4a02dc40141078702001206ec0010e75033e000876a812b164c40140858002070a031c3e3000d013e1408506809702140bc404184aa0844083894e8073099c3a64001826600e404a8133009e010402582e7007200042918c890c56241400e81d102820e3c24e8062809f00e402581330a46033c644862b028e013c620865f03a204c401540cf800e00e402580010266148c64482df120a033c112838f134a0372067c039009604cc1408c8905be18ac17882190f12137c15c84fb019e04a206ec28117a210ac3f3404b8a4600042ad8c610eae046c097813280130734002400180021d5c099863d025e046a000c133000204f400481e317a2189c2e280e1051e03f437840018266000406e804b053200240f180e10f6a2f4431885db0c5a16f428582671a4e087c2dd40dd81ba04ca09ec039170e04ba099c7670002148c099800509aa018425488c48267203c0ed87fe8083010400482fd18820562097c523069a001404a852b09a60b1c37f40018e7204bc3938bd10c4e1714291834d000203841af8578825f1ce409784770e4d04c62698936825f1c1406ec0390a46037206ac475000901fe1258c6105c20cb4112836700fe28b422c80d503e101fe1a3807e823f10dc003410d98c6001a043c1d30472021c0e5871280ff0d3c03f410b85c20a040f482250c1e3224102402392fa0a04011410995e22bac2148a0c81ef13bc00240f5866a1982078c00f02060f4c24340dd812a06ea06dc2bd038902de30584130e0501f614d818080cf1414146868880bf0adc08983e707f101561db818c8073046c31e805500be148c1618039000a0f5403382990932109422e406787aa00144628b0b070a019a02fc05f00aa00e4291811b0002028c12d84aa80db0d041db855280cf01540f180e10be21e8a031c4250516207202fc05f00aa00e429180050236018c5c3829907aa0b0c212845d09322c3a031c75700bf00e408d804b10a9015601c804f80120bf420c84a08073046c31e85230b6213542128174802b14742a04007802a015400387bf00fa019c3dd4007800a015400a807d0f76107401c806d000e02cc0fe871900c203c2003c06d0072133c002801500aa01f43dd83cd00be1e6400387b70216013c1ea80b70a9214ec03189d8816f0054036803900be05ba03ec039084601f401c855500aa0054036805f0f32001423f80b30f7e1edc61480da80fb02dc00a805500fa1efc01c855500be1e6400287b703ee036e0db8824816f108c01c407d80720054036805f01b501b600a80550f7901ae0b9800480bf00e415d800500aa01f43dd841d00d6017c02a8719000a01843df80390f6e0d7405b853d00da015438c800500c2325c0fb836f0c0613a205bc8dd01030db45d981b280fb015438c800500c2017c3df803908461edc20b835d11ba30a40fb84da80d7015401c806b08d21eea035c0550e320014030845b0ed2113c4614067800a047c3db405f80aa00e43de80050e32133c28e8953172e0f54354806111d5017620e800480ab0be402a805d00d609c401c80050e12018421187511161017601c805502fe001a02ac80700aa001c23b87e9000e11dc002872104ce019a02ac0050ebe0be4035806680730054405800717a2189c31686310b8a16f42ed8761100e) (ReplayFast.packedGroup 6 0x84012801302e209f404f8bc281db04a409888ac81b722ac5668133159d032e0d9811b026a02e2061c0c3004a094400d809b0232032c09681d4819709ac35d40c3813e00a406d80b39702044200dc029013e2e04069801b0166021200dc0d301ee027c04d80c309321cf406582bd0372006a065c0d301ee027c60b80eb019608b2075c1d101d6237c09e88ec81d7046c09a8b3c8197112c22287e281871344059c0d301ee032c04f809d004a0084009825102e201d42f68cd509c609ea03ac3f10131003600682190d91006e621801984b60482000c0c300220b9400082fd003604b403a826d01da011c1f885ed016612bc075869b00320f1c018400d860208c4099800c80330044061807505ca000417e826d016604dc096801b01da0fc425780f5036a011c2f680eb0d36050c14e82a506063154159801903e2112c09140f5800202cc14682f109c502ce00880c3003604b4172800105fa01d413680ed07e20a942f68047016603d441c81f9039e09ec0c081c083f312c460080a51101073e03a801101860b9400d812d00020bf405980ed01ea06d413d82c3030317ac11540f581ea07e4281829b04f503b600882e504da02cc07b83f5060e12dc25f8b7b01da018c33c80af051a061434382c3030101d6008812d01860b9400d821b07e60fbc102828116f6322c2cc8507181202940578143045605cc0cb401b80360bfc061801105ca000417e801b04da01d426841b5910606d452e407584da0fc4096849504fd006e00880c300360db419d833904fe04b200dc0110436081c1f98b2a8003088c061801b000209a40598738803700441348081039e0a5407b82e509a2011c24a807502d61ab2000c26900220944059826d057a041414a812d060e0fc46138303050212f415c80f51862006c000875a860f03dc1fa83c30a0a1662181c4990d390bfe04080f685fb0bf4008826b00c223aa17ec01104d605fc5a6805d02161ca20f8c7290362049a091cb4b024627ea0acc15903e1052e0ac814a836f05643bb4001836e00020b3c167000102e605c8000836706cc000416d82b205b203fc07f000100e60ac8038802b005400041ed82b207b20a4c159029105560aa8000816b02d400041ab82b206aa034c06900010bee221800085f305645c142f782b2186a039c07300010bc60ac843085db05642ac40b381660002066c159019902ee0ac80ba818f0564063415382b2054a173c3df00010266000815901310b960ac852884af056412b42df82b217fa16ec1590c050b6e234800083fb07f400042d982b21e5a169c5e1000107860f0800085a305641b442cd82b20f2a165c41500010b260ac85ca858f056421742c582b22352161c15909190b060ac878a814f056405342bf82b218a215ec4db00010aee26e8000856b05644e842b382b23032158c1590d9d0ab60ac874a855305644c04299972e000214bc159083d0a562908000802f056400b428f82b220da146c15919b10a2e0ac879a850f056440f428582b21af2141c75d000109fe328800084fb18d4000427b8b9a000213bc46b0001080e101800084e33324000426f8a8e00020e2c1c5000109b629f800084d714e400042698aaa0002131c53500010976299800084b314c400042558a5e0002129c51d0001094628d8000849f056438e424d82b21ec2124c1590f6509160ac87c48487056413b41bd82b206f20e0c159038109060ac87c88477133c000423782b209c211ac1590e35086e29e800083ab150c000419b8a6e00020bfc53b000104b60ac82bc818700044c480c3025a25ec099883e825b04b45d9800102b22624096883f002214e429e84bf12c204846008c270c06261c23f89690436112c0abc4450e5104b60008989018625dc098883e81a30564068412b82b22342093c1590f7104960ac81d4823f018c0cd812081cf001c07183bf0be5004600889b9024a039c5bd83f302fd039e0008011024a108c0ac80e7147600444dc8125038233641f7811f02ba051c071401182b200040738a3b032622fc2f4811312de009400f8011004e04ac58384230d3e0702073c8bf025a049c4398b0712de0fcc073806b17ce2dec1498157021908ce03088c481b7056406d8000845f00a4112c675044a2252108c0af013e02c41dc8210845b119c0a1408d8002103405b853d0172023409d8a3682b7056400082bd0a52096c1f9834d020622840ad83d501090776031802303ba05643b78237038600ec00342238846000210fc00108461554220844b08fe17940a14219827a08c210bc5110a26200210ac3f3048d084637381428417065c0a14141828208161038b2a8283081446c814111c1081e59d813b11d5065e0b78321020e065a102c107026a2c8a0f9c06109d107c617082e302a507ae000851b099e229c10141e983d207ac4658131163507ae094813b119907a658c88c902662c5a0f1c0611175076e4fb813513f9052e57f887d0f2e052a0eac15d0381074e52a8a6907fa29920e8cb39169604cc47441cf800214fc28d8084839b0b8403a41cb8002018c07188ff07be0fd203ac567000101c6038807483932304577813b15f5070e05685c6823f0fbc0ae8157023d06fe09a82bf12d906ee4aa84bc821304240838490836f0b840b341b58266293a0d9c08d110604f443f4167868e0d3c2cb851b0a96)))) (q (q (ReplayFast.packedGroup 6 0x33400882df00360abc02284bf00d60fcc10e81bf0f01011600380cd0089017e00d82af000e20d41f9886d000e066c11d84bf011a2d940f64049880e006c020825300920e2406282ae809300d425c804880970e2402b404989860352022c2df0fa20042020c0350036001c02083d5063e066c154804504120124280804b00da09da025c4070081012600d861105a1011601a831f0a92012c00d4041803600d4020801501aa15240228049009719240cf82cc80930a9c26240458036010400a82a90a92035401a8253000e14042828039067208242cc83ef11020a34025801c808300d40038041007212fc1f6806a808300d4020801b04a606ec00d82e3058e1922020c0350036001c1f9806b097e12c413f8039870e006a01bc127052e122201ac007006a00dc01c812f002207dc06683d50f0a0674270889f00be31141e88041008a135c0d540459276006c12980ff0eca11dc6558b95011e228c2d68688808328e451f8405133d00e601b807700e6010401c82348083085c020826700a61cd429580ef1601010600d82530aa20bac0f24037900200dc26b80770e5200e603088c6806f200409381b1000e04bc26b8011019a06742708a42806b00d401b824f024e091403080ef088e230c61488ba806f006c1298037044e070c03181d9060a039c167829313c900de01a803700721cac03084d1118900e6077844b088e050c399827903c500de01b8a3f03621ccc03088c2806f0a34461836f00c22bf4077872a806b001c400880d048206c4223873700c221e409588c2805305bc09a8027966a2d042148a148037006c08b8007004e088c3c24027803604540138117015e2e0441185b7077a0d640d480dc803700a401c80350036001c2fd804513bd00d601a8041006e0782020c01b008208dc17480370a95010602080290072006c3b1804900c202ac454404985d2022c0434041805200e401a801b07aa0b640ce804100fe1d8a020c23b05f6079c43e4037800e066c1194035803600a401b83d5002200d40208002806f00a400d8039006e038438a8735046a135c28c856104c21c2a01cc0290036001c0978011007201160cd831e8073001c066886c806f006c0148007063e01040cd8983029621f40a882dd06e100d6029812f02c61fc200dc01b000e00a40e08035013a027c109836f006e0fcc024806b011a0b64158885f10fa011424b82590d5900de01481c1106900d600d8029038220d400381c1137e0fcc01b836d00d6023416c83db077600d4158401b800e00a40e0803903d620d44df83f30c2e01244c582dd10be0ac4046801b10f1012600381c1137e0fcc30b8b8100d6023416c885f056100e601481c1106a00de003825b07e6083404e80b1031a0f6c03540298446001a00dcb67020e0042003c029000e006a014c029046d001e024800708e601a42db86ba800f00a411b8093000e00dc05a80ef00721c3a05ac02905ed00de01b8ac4800f00a40248237012607dc00382f71585001e024809303ee2bf457d826903aa13f403483ff0896275c1de8006809300a4024825103aa08dc060407389ae2042034c2d300e6006a01ac035035500a604980c3016a004401484d104d2075427e806911fe031a034c093016a00440fb8069005209a406184d116ca19f424c82e10471030e1378028812709440ea8269018601ce16e82d9002201cc0498c01023101a603481c8818709440ea80c184d2006a01bc133115100d60018037006a129c67640ab8e46099c126401b803600a60148049816a0042014c02903ee0f54034834d09a22bfc09988c4803707140148049096e01b4008801b02361e02024c25103aa15240e281fd005201a4024811900221e1462280ab07aa0e6c11c80c11176061c56140c18266230c45483fd05ed02ae014811900221e1462280690a92014c1cd8239015604cc46180db115102ae56180db15f9014e0d783d50021012616b804906aa059c0f74029805209440e281d50a92014c0558ac50fae00443c283d500da31140e48b0d02ce036a055c2dd05b20044039c0730b86024a029c029038a12dc57d805317a601cc00840538052071425b8afb00a612e400181fd158a08f446081c900e6030400883bb0f0a0f5425682e7188a0e6c51e8b05161a24940c183af03fd00a60148b0d0272070c0618243108604e40e1824312f2311412f85c903422194165821301560a2a014c0cf05ba0b640148010819f01dc067880101be1104076877b0c3a233a076c13f01bf111c39a40cf80ee033a06dc2f7088e06da067c4d71621030e0e18c7c816b024c0398bb303122bea049c09301e6046c45c409395de041c4604073827a04d4460406980d222ec0988ae880d304a409988b8805300a44608107026a2bbc1b58afa805303cc08d813d11720dac45d4021815e1a1a00dc011023622a200cc0db01da01cc03440138052008400980cf044a02d400980210186033c01482250246006c04d809304d205d400c40c38186134407a40cf81ea030c268828f019e004c01080250d42048c04f801b013609fc0318c430126028e13480de8127007405183d50125048e06180f50042004c2688237019e0a3c1174119823604f445d40f58036026c0128113032901ce09d80728187030c104801300520084344809b004a03d4089895e81eb030c1048029013e) (q (ReplayFast.packedGroup 6 0x1e464a83f707ce0484004801f00a205243c2803300360034158401f801e001c057807905ea0a0401980410012069415c822703ae0b1405e8642802f00cc1fb83e7022600e2007c033003e025c05080170226003c01cc1bd019100d601980410012027404d809f0146310c03183f500220614078403183f60f52017c227016e00dc2258b41166604ec479402b80c600cc41483f500e2094c19883950d12099408f401d80c62dec00e81428053018c019882902420024086858f02ca152a011cb5111e604d45a0401d87862dec01840198016020400880048013001c0228269003a0024005825701090026004801900c20114134801d032a2224017804905260bbc01b4019808a09a400e872903e20174532400980760064022801d01ae09a4014802307ea06b400481ed016d008e01d8269003213d400e8839008a035c01a834f07e21a24011850700b218fc11580e900d600ac0e1822702722f2412181cb02da099c025402b87e200e4015406b808a09a4600833f00da131416e8069912e05b201cc019008a007406b803905ce009a02cc035008a007400c80d700760fc4011854904d22ecc04282d90f0a0e6c62281d3047207b201dc269003213d400e8839008a035c09083fb07ee089c05e850107ce00ec5d980850f0a0b9c1cd84b50d0e009a01dc045006a1152014c019008a007406b8029055900ae134801909ea007441c88290d120fd402280d7006a04340a180e905ce05f40424029808a007402c8009008a007400c80d70a9209a401a806904d2006400e8839001220a41fa8035008a035c011844b00520b7416c883b007100a607c8549008a00741258239171a0e6401d839b0052000419f8014801309a400c84f5003a20e402280d70a9200d428083e707e200240d683c5098e044407b88470d020bcc0154069821a050c0ee85ae80b32fac0ca4019803201643f24019808a09a400e893707aa006419f8085022203dc4b988a080b3042c12482690fde111c13a872480330114134801d126e0f54042805901ca080c18b88a0800700640014067854a000a02fc15b0005016e041800280a7179c00140518546000a024c29d0005011613580028087098c001404184ba000a01ac255000500ce10d8002805f0a84001401d82fe000a008c047003a00441a6804102d60d2c1f8800b02f200d40428033005e009a020c00300160b0460a808504ba040a00ec15d0b1d0046005801d002100e622580ea803b00741f8800b01a60e545ba80a70072038a00ec3f10016198c16a815d01c60074019803989a2009e0d1816f0266009a00ec00b00231344042400b80060944005826b003a004401c84a5020500e6001800b0476007400889590d66086c1fb804107650046001800b043600441fa80f707ca000c008800b04d6086c6048b8108fe0a3201ac00304d6152a00ec0030016086c135801d00860044003823b0c3207bc11b83a506820fc4152800d0e190076001800b04d63182008c003025a000c005821b002220e45b38b7504d6095c00e83fb0bd200d45b28c9d00320bdc085821f031e2cf409d8b2c806b000c0058257043600741fd85e907ea1414008883916ce034c5ba825105f2034415c8019039a12e417b810b043e063c47e813b16790076001800b04ae0044069826b04a20e6c1a7803900ea152c2f482a502d60be44a286ac8023000c005821b01a62dd41358c9307aa30540bb8643014a04b415f866510ee09ec152810101320fec01a81de80170114066800b02aa00740e0400b800605540e082e9051a0bc4128812d050a002c0928ce309c60a7c11584c88017000c0aa81c1051a04b4140828700de002c17884e300a20ba41768251058e16640f980110092055a028c16901760a1a008c01111e604744c7404980221e4408e833c805300a45a84045800604b4128826d04d20a340e0804504a209b42a482c910ee01441fb804907e9014612885050b3202fa022c045000d012e56f8adb023622d2022c25304da09a40e082a9051a01141b3883901650116129826d04d20a3460b81c1055221dc12b8549008a04940868049012a2dec0cb40498006094c3358c0100f901161fd83f70122057c04c404387f60fdc1a780990b3e192a020c043013100e604c82ba806b0ba411d82bb07f60f940b3882f0131006e06581b4802b022427680648023076c430400b851a051a003c12d0005001600180f704360502001c01b05b6010400d803504a6000c002850100ae02bc3c2806a800b010400d8003055600d425e80448007005400881c10006018416188788007001c01c8045003600d42f6800300a2005400881c10946094c148840d0562038402988790762016c0118a21038e08045dd804907f2270c4a581f901f603f405c800b000a1b42024c3b10036001c1f9832b011a019c0d340458022070411982b11481005601a823b0916010400a805e808300d400d8649002200d4020823b097e0704003883507e60b0c0464041802207044364015815e00443c2818d01a90046020801b006a012402280110f0a012c02f84b3002a152416640118036094c0088069015e043c0cc81a1021a01ac1c484cd16f602a4084406b800e006c12982ab0b32035403583ed097901a6025805f0966130406a405f8036094c02b404b8036094c0254045806a001c020804900be) (ReplayFast.packedGroup 5 0x16040a74005801a0024000800f04a209b414c800b07e6004c002800d137e2dec5c08c09028602bc0b9400580120004007825104da00341f98299001600140c68012800b00340048001001e094413683f3137e0a64005800516ce00bc10840058012003c006800104a209b44df83f3053200145bd8c09032e0072007c00f00020552007c0010012003c0088043002a21d40fb8b7b176630a41b78289032e02bc18f8686802b0044007800b00020054002816107e6089c011844b048e00dc029805b05260bba00ac78500120c7c008800f0016000400b801507e600ba00ac00f0f0a0514004831f0016000c000803107f20b9c1618014802f002418f800b00020a4c0b982468023003c001800910520fdc1138011063e163a00aca6914b610a450440118102003c001800107ea021463c8026801f003c0a18279001a002c0008009002231e4009c0b718c2054a008c001010a003c0a182790016043414982150009003e006800b0002003c1e18211078e058401b81ab01de135c5a2400f8006003c00880e308ae09e400580010f0a05640b0400f801e004606c8456801f00240e185f318c21a0a006c0090309002e00680090016088c18f400b8016000c007400d8016000c006800f87ea0fdc5d98010801b088c0e040038002002427e829900060c7c0e040038012000427e829900c60a0c001800d00aa00ba006c00300c6000427e8299044e00241f382830a0a00145bd85990042082a001c00109fa0a64004826d07de0b8c1638246800300cc0048007001e000400680130006002c069800500320ecc1a98270800700cc000800d0012005401a81390052005c00283f5063e0b641f38bf100060f54630873d05ee062c22581ed14c5005e00a83f1005500560198001001a026c02083f70a02015c0644001800e0a040198041010212ec2cc800b07ce02bc08980c900660204003828109760f9c0208599015e044c16e800b10d604dc07c8015000100360048185000e0a04020800d04b6005c00582f9037a0ad40c98462802f00340198009002e041415b8b8d008e1e140024017801a003c0198017003e00b4002801b00be0b0a016c017003e003412d800f00560fc42c6803f083500ae0048c610066001c1fa827f092a1d9a00fc0070066002416282bf02ea0534031802b01c5005e42b800d04b6003c0038281008200cc056817b05ea0ae4107822100ce090c1f8858d000a000c0f4802d007e1e14139823f039a0bdc032810b104e13642b4400d8066005c006819105260322006c007002e0bd4056828100820034005819300f60ae2006c03307f6001c140801705ea338431d800f015e))) (q (ReplayFast.packedGroup 2 0x44a9800918c207d44e1800d0762004414c8c01067e02946028675098a01a2009c013001e000c02780068027000c00283f90002002c2d98113048d00460008005001e094414c8031001a0024005800307aa067463083b113860fe40fa8c490b42013427a8685004a08a40a989571466289448c8a2f007a) (q (ReplayFast.packedGroup 1 0x2463080010016003c1288299000a1e140b0800d02a500160028013001e094400089530022003414c800b05860582002c003000a004c1fc800f04a2) (ReplayFast.packedGroup 0 0xa003c05780011702000c30880068003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19921 : (runProg 6 (evenMask 217) (s19921,get4 s19921 0) p19921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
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
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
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
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h54 h56 h63 h64 h68 h76 h84 h90 h93 h100 h106 h107 h110 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u46 := (R u62 (R u54 Z3191 54) 62)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s19921 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z5807 u53 53) u107 107) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z941,(R Z7288 u52 52),Z941,Z941⟩,Z2198,Z3733⟩,⟨⟨Z288,(R Z6787 u68 68),Z288,Z288⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z7529 u28 28) u52 52),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R Z2502 u110 110),(R (R (R Z4299 u53 53) u90 90) u117 117)⟩,⟨⟨(R u106 Z484 106),Z6905,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z7753 u28 28),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u121 Z2961 121),Z5037⟩,⟨⟨(R u7 Z713 7),(R Z7156 u52 52),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1831,Z3378,(R (R (R (R Z5369 u38 38) u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z6719 u68 68),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1044 u22 22) u29 29),(R Z7401 u28 28),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,(R u12 Z2262 12),Z3833⟩,⟨⟨(R u71 Z324 71),(R Z6814 u68 68),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1373,(R Z7591 u28 28),Z1373,Z1373⟩,(R (R Z2612 u118 118) u122 122),(R Z4494 u100 100)⟩,⟨⟨(R u12 Z551 12),Z6978,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1658,Z7800,Z1658,Z1658⟩,(R (R Z3069 u107 107) u127 127),(R (R Z5140 u38 38) u84 84)⟩,⟨⟨(R u71 Z749 71),Z7193,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1974 u110 110) u118 118),Z3449,(R Z5457 u38 38)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z6744 u68 68),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1139 7),(R (R Z7451 u28 28) u52 52),(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2401,Z3885⟩,⟨⟨(R u7 Z340 7),(R (R Z6844 u28 28) u68 68),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z7689 u28 28),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,Z2655,Z4654⟩,⟨⟨(R u93 Z631 93),Z7050,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1712,(R Z7830 u52 52),Z1712,Z1712⟩,(R Z3119 u122 122),(R Z5214 u22 22)⟩,⟨⟨(R Z807 u76 76),Z7220,(R Z807 u76 76),(R Z807 u76 76)⟩,(R u71 Z2019 71),Z3546,(R (R Z5628 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z6762 u52 52) u68 68),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1182,(R Z7481 u52 52),Z1182,Z1182⟩,(R (R Z2475 u46 46) u64 64),(R (R Z4154 u84 84) u107 107)⟩,⟨⟨(R u1 Z398 1),(R (R Z6867 u52 52) u68 68),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z7732 u52 52),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R (R Z2874 u117 117) u120 120),(R (R (R Z4948 u53 53) u90 90) u117 117)⟩,⟨⟨Z681,Z7102,Z681,Z681⟩,Z1787,Z3319,(R (R (R Z5288 u22 22) u53 53) u117 117)⟩,⟨⟨Z859,(R Z7256 u28 28),Z859,Z859⟩,(R u57 Z2095 57),Z3641,(R (R (R Z5703 u53 53) u100 100) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5826 u50 50),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z958,(R Z7305 u52 52),Z958,Z958⟩,Z2210,Z3756⟩,⟨⟨Z292,(R (R Z6791 u52 52) u68 68),Z292,Z292⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z7559 u52 52),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,Z2507,Z4338⟩,⟨⟨(R u12 Z499 12),Z6913,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1638,(R Z7760 u28 28),Z1638,Z1638⟩,Z3018,(R (R Z5065 u22 22) u84 84)⟩,⟨⟨(R u7 Z720 7),(R Z7165 u52 52),(R u7 Z720 7),(R u7 Z720 7)⟩,(R Z1893 u38 38),Z3385,(R (R Z5388 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z6731 u68 68),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R Z7413 u28 28),(R Z1072 u117 117),(R Z1072 u117 117)⟩,Z2310,Z3860⟩,⟨⟨(R u71 Z328 71),(R (R Z6829 u28 28) u68 68),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1379,(R (R Z7595 u28 28) u52 52),Z1379,Z1379⟩,Z2633,(R Z4526 u38 38)⟩,⟨⟨(R u12 Z559 12),Z7018,(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u1 Z1672 1),Z7809,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5158 u84 84) u107 107)⟩,⟨⟨(R u12 Z770 12),Z7198,(R u12 Z770 12),(R u12 Z770 12)⟩,(R u7 Z1984 7),Z3458,(R (R Z5484 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6749 u68 68),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),Z7464,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2408,(R Z3927 u100 100)⟩,⟨⟨(R u7 Z344 7),(R Z6848 u68 68),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1476 93),(R (R Z7695 u28 28) u52 52),(R u93 Z1476 93),(R u93 Z1476 93)⟩,Z2661,(R Z4686 u50 50)⟩,⟨⟨Z647,Z7071,Z647,Z647⟩,⟨Z1744,(R Z7838 u52 52),Z1744,Z1744⟩,(R u126 Z3203 126),(R Z5240 u22 22)⟩,⟨⟨(R u1 Z817 1),(R Z7225 u52 52),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2030,Z3570,(R Z5638 u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z6772 u68 68),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u56 Z1202 56),(R Z7486 u52 52),(R u56 Z1202 56),(R u56 Z1202 56)⟩,(R (R Z2480 u46 46) u64 64),(R Z4203 u22 22)⟩,⟨⟨(R u65 Z418 65),(R Z6875 u68 68),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1546 126),(R Z7741 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u56 (R u54 Z2881 54) 56),(R Z4985 u50 50)⟩,⟨⟨Z689,Z7123,Z689,Z689⟩,(R (R Z1813 u100 100) u107 107),Z3328,(R (R (R Z5303 u22 22) u53 53) u117 117)⟩,⟨⟨Z897,Z7267,Z897,Z897⟩,(R u121 Z2126 121),Z3651,(R Z5725 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5843 u53 53) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z967 u84 84),(R Z7357 u28 28),(R Z967 u84 84),(R Z967 u84 84)⟩,Z2248,Z3763⟩,⟨⟨Z296,(R Z6801 u68 68),Z296,Z296⟩,⟨Z1341,(R Z7578 u28 28),Z1341,Z1341⟩,(R u121 Z2547 121),Z4439⟩,⟨⟨(R Z540 u76 76),Z6929,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1643,(R Z7765 u28 28),Z1643,Z1643⟩,(R u63 (R u57 Z3029 57) 63),(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R u71 Z733 71),Z7173,(R u71 Z733 71),(R u71 Z733 71)⟩,(R Z1920 u117 117),Z3425,(R (R (R Z5399 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z6735 u68 68),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1124 u118 118),Z7440,(R Z1124 u118 118),(R Z1124 u118 118)⟩,Z2334,Z3864⟩,⟨⟨(R u71 Z332 71),(R Z6835 u68 68),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1389,Z7614,Z1389,Z1389⟩,Z2642,(R Z4595 u107 107)⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z7038,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R u65 Z1692 65),Z7814,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z3105,(R Z5170 u84 84)⟩,⟨⟨(R u12 Z777 12),Z7202,(R u12 Z777 12),(R u12 Z777 12)⟩,(R u7 Z1995 7),Z3491,(R Z5601 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z6753 u68 68),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u71 Z1163 71),Z7470,(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R Z2449 u107 107),Z4094⟩,⟨⟨(R u71 Z368 71),(R Z6856 u68 68),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1487 93),Z7713,(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z4912 u84 84) u107 107)⟩,⟨⟨Z657,Z7077,Z657,Z657⟩,⟨Z1757,(R Z7846 u52 52),Z1757,Z1757⟩,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5250 u22 22) u100 100)⟩,⟨⟨(R u65 Z843 65),Z7243,(R u65 Z843 65),(R u65 Z843 65)⟩,Z2058,Z3613,(R (R Z5672 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z6777 u52 52) u68 68),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z1230 u84 84) u120 120),Z7497,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,Z2488,(R Z4226 u22 22)⟩,⟨⟨(R u65 Z427 65),(R Z6880 u68 68),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u93 Z1580 93),(R Z7745 u28 28),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R (R Z5008 u38 38) u53 53) u117 117)⟩,⟨⟨(R Z700 u110 110),(R Z7134 u28 28),(R Z700 u110 110),(R Z700 u110 110)⟩,(R Z1817 u107 107),Z3351,(R Z5344 u90 90)⟩,⟨⟨(R Z913 u84 84),Z7273,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u106 Z2171 106),Z3666,(R Z5733 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z6713 u68 68),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z973,(R Z7390 u52 52),Z973,Z973⟩,(R u12 Z2252 12),Z3823⟩,⟨⟨(R u71 Z319 71),(R (R Z6808 u28 28) u68 68),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1363 u28 28),(R Z7586 u52 52),(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2602,Z4462⟩,⟨⟨(R Z545 u107 107),(R Z6944 u52 52),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1650,Z7772,Z1650,Z1650⟩,(R u57 Z3033 57),(R Z5119 u84 84)⟩,⟨⟨(R u71 Z742 71),Z7188,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1957,Z3443,Z5435⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6740 u68 68),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1128 u118 118),(R Z7446 u28 28),(R Z1128 u118 118),(R Z1128 u118 118)⟩,(R (R Z2344 u110 110) u125 125),Z3880⟩,⟨⟨(R u7 Z336 7),(R (R Z6840 u28 28) u68 68),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1393,(R Z7628 u52 52),Z1393,Z1393⟩,Z2646,Z4623⟩,⟨⟨Z621,Z7045,Z621,Z621⟩,⟨(R u65 Z1700 65),Z7824,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z3115,(R (R (R (R Z5179 u50 50) u53 53) u84 84) u117 117)⟩,⟨⟨Z799,Z7211,Z799,Z799⟩,(R u71 Z2012 71),Z3501,(R (R (R Z5621 u53 53) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6758 u68 68),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1171 71),Z7474,(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R Z2453 u107 107) u127 127),(R (R Z4123 u22 22) u84 84)⟩,⟨⟨Z387,(R (R Z6861 u52 52) u68 68),Z387,Z387⟩,⟨(R (R u93 Z1497 93) u125 125),Z7723,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u63 (R u56 Z2833 56) 63),(R Z4924 u22 22)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z7088,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1768,(R u126 Z3306 126),(R (R Z5277 u22 22) u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z7252 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2079 u100 100) u120 120),Z3618,(R (R Z5687 u50 50) u100 100)⟩⟩,⟨⟨⟨(R Z268 u22 22),(R (R Z6783 u28 28) u68 68),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R (R Z1234 u84 84) u120 120),Z7518,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,Z2498,(R (R Z4266 u90 90) u100 100)⟩,⟨⟨Z440,Z6886,Z440,Z440⟩,⟨Z1606,(R Z7749 u28 28),Z1606,Z1606⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),Z5031⟩,⟨⟨(R Z704 u110 110),Z7152,(R Z704 u110 110),(R Z704 u110 110)⟩,Z1823,Z3372,(R (R (R (R Z5359 u53 53) u90 90) u100 100) u117 117)⟩,⟨⟨Z926,Z7283,Z926,Z926⟩,(R (R (R u106 Z2187 106) u110 110) u122 122),Z3691,(R (R (R Z5748 u38 38) u53 53) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5812 u53 53) u107 107) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z943,Z7289,Z943,Z943⟩,Z2204,Z3735⟩,⟨⟨Z289,(R Z6788 u68 68),Z289,Z289⟩,⟨(R u121 Z1276 121),Z7547,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R Z2503 u110 110),(R (R (R Z4300 u53 53) u90 90) u117 117)⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z6909,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1633,(R Z7754 u28 28),Z1633,Z1633⟩,(R u121 Z2962 121),(R (R Z5052 u53 53) u117 117)⟩,⟨⟨(R u7 Z714 7),Z7158,(R u7 Z714 7),(R u7 Z714 7)⟩,Z1833,Z3380,(R (R Z5382 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z6721 u28 28) u68 68),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u93 Z1051 93),Z7407,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u106 Z2280 106),Z3854⟩,⟨⟨(R u71 Z325 71),(R Z6815 u68 68),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1375,(R Z7592 u28 28),Z1375,Z1375⟩,Z2613,(R (R (R Z4500 u53 53) u100 100) u117 117)⟩,⟨⟨(R u12 Z553 12),(R Z6996 u28 28),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1659,(R Z7801 u52 52),Z1659,Z1659⟩,Z3071,(R (R Z5141 u38 38) u84 84)⟩,⟨⟨(R u71 Z751 71),Z7194,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R Z1975 u110 110) u118 118),Z3451,(R (R (R Z5460 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6745 u68 68),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1141 7),(R Z7452 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2402,Z3886⟩,⟨⟨(R u7 Z341 7),(R (R Z6845 u28 28) u68 68),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z7690 u28 28),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,Z2658,(R (R Z4659 u53 53) u117 117)⟩,⟨⟨(R u93 Z635 93),(R Z7051 u52 52),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R Z1734 u38 38) u42 42),Z7831,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,(R Z3120 u122 122),(R (R (R Z5218 u22 22) u53 53) u117 117)⟩,⟨⟨(R Z809 u76 76),Z7222,(R Z809 u76 76),(R Z809 u76 76)⟩,(R u71 Z2021 71),Z3563,Z5630⟩⟩,⟨⟨⟨Z164,(R Z6763 u68 68),Z164,Z164⟩,⟨(R u56 Z1189 56),Z7483,(R u56 Z1189 56),(R u56 Z1189 56)⟩,(R (R Z2477 u46 46) u64 64),(R Z4162 u84 84)⟩,⟨⟨(R u1 Z401 1),(R Z6870 u68 68),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z7734 u28 28),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R (R (R Z2875 u117 117) u120 120) u127 127),Z4958⟩,⟨⟨Z683,Z7103,Z683,Z683⟩,Z1788,Z3321,(R (R Z5292 u22 22) u50 50)⟩,⟨⟨Z864,Z7258,Z864,Z864⟩,(R u121 (R u106 Z2115 106) 121),Z3642,(R (R Z5718 u38 38) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5833 u53 53) u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z961,(R Z7322 u28 28),Z961,Z961⟩,Z2212,Z3759⟩,⟨⟨Z293,(R Z6792 u68 68),Z293,Z293⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z7561,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u121 Z2535 121),Z4342⟩,⟨⟨(R u12 Z503 12),Z6920,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1640,(R (R Z7761 u28 28) u52 52),Z1640,Z1640⟩,(R u63 (R u57 Z3019 57) 63),(R (R Z5066 u22 22) u84 84)⟩,⟨⟨(R u7 Z722 7),Z7167,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1894 u38 38) u53 53),Z3386,(R Z5390 u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z6732 u68 68),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1103,Z7419,Z1103,Z1103⟩,(R (R Z2318 u46 46) u61 61),Z3861⟩,⟨⟨(R u71 Z329 71),(R Z6831 u68 68),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1381,(R Z7596 u28 28),Z1381,Z1381⟩,(R Z2634 u52 52),(R (R (R Z4539 u38 38) u53 53) u117 117)⟩,⟨⟨(R u12 Z561 12),Z7024,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u1 Z1674 1),(R Z7810 u52 52),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5159 u50 50) u84 84) u107 107)⟩,⟨⟨(R u12 Z771 12),Z7199,(R u12 Z771 12),(R u12 Z771 12)⟩,(R u7 Z1986 7),Z3469,(R (R (R Z5495 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨Z88,(R Z6750 u68 68),Z88,Z88⟩,⟨(R u7 Z1149 7),Z7465,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u63 Z2413 63),(R Z3939 u107 107)⟩,⟨⟨(R u71 Z362 71),(R Z6849 u68 68),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1481 93),(R Z7696 u28 28),(R u93 Z1481 93),(R u93 Z1481 93)⟩,Z2663,(R (R Z4695 u53 53) u117 117)⟩,⟨⟨Z652,(R Z7072 u28 28),Z652,Z652⟩,⟨(R u106 Z1746 106),Z7843,(R u106 Z1746 106),(R u106 Z1746 106)⟩,(R u126 (R (R (R (R Z3210 u110 110) u118 118) u122 122) u125 125) 126),(R (R Z5241 u22 22) u50 50)⟩,⟨⟨(R u1 Z825 1),(R Z7238 u28 28),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u56 Z2036 56),Z3572,(R (R (R Z5639 u50 50) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z6773 u68 68),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1203 u22 22),(R Z7488 u52 52),(R Z1203 u22 22),(R Z1203 u22 22)⟩,Z2485,(R (R Z4206 u22 22) u100 100)⟩,⟨⟨(R u65 Z421 65),(R (R Z6876 u52 52) u68 68),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1553,(R Z7742 u28 28),Z1553,Z1553⟩,(R u56 (R u54 Z2882 54) 56),Z4986⟩,⟨⟨Z690,Z7124,Z690,Z690⟩,(R Z1814 u100 100),Z3333,(R (R (R Z5308 u22 22) u53 53) u117 117)⟩,⟨⟨Z909,Z7268,Z909,Z909⟩,(R u121 Z2128 121),Z3656,(R (R (R Z5728 u38 38) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5848 u53 53) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z968 u84 84),(R Z7375 u52 52),(R Z968 u84 84),(R Z968 u84 84)⟩,(R u12 Z2249 12),Z3764⟩,⟨⟨Z298,(R Z6802 u68 68),Z298,Z298⟩,⟨Z1355,Z7581,Z1355,Z1355⟩,(R u121 Z2548 121),Z4440⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z6931,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1644,(R Z7767 u28 28),Z1644,Z1644⟩,(R u63 (R u57 Z3030 57) 63),(R (R (R (R Z5084 u53 53) u84 84) u90 90) u117 117)⟩,⟨⟨(R u71 Z736 71),Z7180,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1923 u117 117),Z3433,(R (R (R (R Z5404 u50 50) u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6737 u68 68),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1125 u118 118),(R Z7442 u52 52),(R Z1125 u118 118),(R Z1125 u118 118)⟩,Z2336,Z3866⟩,⟨⟨(R u71 Z333 71),(R Z6836 u68 68),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1390,Z7623,Z1390,Z1390⟩,Z2643,(R Z4602 u107 107)⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z7040,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R u65 Z1694 65),(R Z7815 u52 52),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z3106,(R (R Z5172 u50 50) u84 84)⟩,⟨⟨Z782,Z7204,Z782,Z782⟩,(R u7 Z1996 7),Z3495,(R (R Z5602 u38 38) u50 50)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z6754 u28 28) u68 68),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u71 Z1165 71),Z7471,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R (R Z2450 u107 107) u127 127),(R (R Z4107 u53 53) u117 117)⟩,⟨⟨(R u71 Z369 71),(R Z6858 u68 68),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u93 Z1490 93),Z7714,(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R (R (R Z2717 u84 84) u100 100) u120 120),(R Z4913 u84 84)⟩,⟨⟨Z663,Z7078,Z663,Z663⟩,⟨(R u106 Z1758 106),(R Z7849 u52 52),(R u106 Z1758 106),(R u106 Z1758 106)⟩,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R (R (R Z5254 u22 22) u53 53) u100 100) u117 117)⟩,⟨⟨(R u65 Z845 65),Z7244,(R u65 Z845 65),(R u65 Z845 65)⟩,Z2071,Z3614,(R (R Z5673 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z6779 u68 68),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z7499 u52 52),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,Z2489,(R (R (R Z4239 u22 22) u53 53) u117 117)⟩,⟨⟨(R u65 Z428 65),(R (R Z6881 u52 52) u68 68),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1590 93),(R (R Z7746 u28 28) u52 52),(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u57 Z2941 57),(R Z5021 u107 107)⟩,⟨⟨(R Z701 u110 110),Z7138,(R Z701 u110 110),(R Z701 u110 110)⟩,Z1819,Z3352,(R (R (R Z5348 u53 53) u90 90) u117 117)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7274,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u106 Z2177 106),Z3670,(R (R (R Z5734 u38 38) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z6714 u68 68),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z976,(R Z7393 u52 52),Z976,Z976⟩,Z2259,Z3826⟩,⟨⟨(R u71 Z320 71),(R Z6810 u68 68),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1369,(R Z7588 u28 28),Z1369,Z1369⟩,(R (R Z2607 u118 118) u122 122),(R (R Z4478 u100 100) u107 107)⟩,⟨⟨(R u12 Z547 12),(R Z6961 u28 28),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1651,Z7778,Z1651,Z1651⟩,(R u121 Z3046 121),(R Z5120 u84 84)⟩,⟨⟨(R u71 Z745 71),Z7189,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1963,Z3445,(R (R Z5439 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6741 u68 68),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1132 7),(R Z7448 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2345 u110 110) u125 125),Z3881⟩,⟨⟨(R u7 Z337 7),(R (R Z6841 u28 28) u68 68),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1427,(R Z7632 u52 52),Z1427,Z1427⟩,Z2647,Z4630⟩,⟨⟨(R Z623 u29 29),Z7046,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u65 Z1701 65),(R Z7825 u52 52),(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z3116,(R (R (R Z5188 u53 53) u84 84) u117 117)⟩,⟨⟨Z800,Z7216,Z800,Z800⟩,(R u71 Z2013 71),Z3505,Z5625⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z6759 u68 68),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u71 Z1172 71),(R Z7477 u52 52),(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2454,(R Z4130 u84 84)⟩,⟨⟨(R u1 Z389 1),(R Z6864 u68 68),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z7725 u52 52),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u63 (R u56 Z2834 56) 63),(R Z4930 u22 22)⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7090,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1771,(R (R Z3315 u120 120) u127 127),(R (R (R Z5279 u22 22) u50 50) u107 107)⟩,⟨⟨(R u65 Z853 65),(R Z7253 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2081 u100 100) u120 120),Z3619,(R (R (R Z5689 u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R Z6784 u68 68),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u57 Z1239 57),(R Z7520 u52 52),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2499,(R (R Z4278 u90 90) u107 107)⟩,⟨⟨(R u12 Z443 12),Z6894,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1614,(R Z7750 u28 28),Z1614,Z1614⟩,(R u121 Z2955 121),(R (R Z5032 u53 53) u117 117)⟩,⟨⟨Z705,Z7153,Z705,Z705⟩,Z1825,Z3373,(R (R Z5361 u90 90) u100 100)⟩,⟨⟨Z932,Z7284,Z932,Z932⟩,(R (R (R u106 Z2188 106) u110 110) u122 122),Z3696,(R (R Z5790 u50 50) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5819 u53 53) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z954,(R Z7290 u52 52),Z954,Z954⟩,Z2207,Z3737⟩,⟨⟨Z290,(R Z6789 u68 68),Z290,Z290⟩,⟨(R u121 Z1277 121),Z7548,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2504 u110 110),(R Z4322 u100 100)⟩,⟨⟨(R u12 Z496 12),Z6910,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨Z1634,(R Z7755 u28 28),Z1634,Z1634⟩,(R u121 Z2963 121),(R (R (R Z5062 u22 22) u38 38) u84 84)⟩,⟨⟨(R u7 Z716 7),Z7163,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1836,Z3382,(R (R Z5383 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z6724 u68 68),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u93 Z1054 93),(R Z7409 u52 52),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R (R (R Z2293 u76 76) u100 100) u107 107),Z3858⟩,⟨⟨(R u71 Z326 71),(R (R Z6816 u52 52) u68 68),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1376,(R Z7593 u28 28),Z1376,Z1376⟩,Z2629,(R Z4506 u100 100)⟩,⟨⟨(R u12 Z555 12),(R Z6997 u28 28),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u1 Z1663 1),(R Z7806 u52 52),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z5142 u38 38) u50 50) u84 84)⟩,⟨⟨Z754,Z7195,Z754,Z754⟩,(R (R Z1976 u110 110) u118 118),Z3452,(R Z5473 u107 107)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z6746 u52 52) u68 68),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1143 7),Z7461,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u63 Z2404 63),(R Z3903 u84 84)⟩,⟨⟨(R u7 Z342 7),(R (R (R Z6846 u28 28) u52 52) u68 68),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z7693 u28 28),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,Z2659,Z4666⟩,⟨⟨(R u93 Z641 93),Z7068,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z7832 u52 52),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R Z3121 u122 122),(R (R Z5238 u22 22) u107 107)⟩,⟨⟨(R Z810 u76 76),Z7223,(R Z810 u76 76),(R Z810 u76 76)⟩,(R u71 Z2022 71),Z3564,(R Z5632 u50 50)⟩⟩,⟨⟨⟨Z194,(R Z6764 u68 68),Z194,Z194⟩,⟨(R u56 Z1191 56),(R Z7484 u52 52),(R u56 Z1191 56),(R u56 Z1191 56)⟩,(R (R Z2478 u46 46) u64 64),(R Z4182 u84 84)⟩,⟨⟨(R u1 Z402 1),(R (R Z6872 u52 52) u68 68),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u126 Z1541 126),(R Z7737 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R (R Z2876 u120 120) u127 127),(R (R Z4962 u53 53) u117 117)⟩,⟨⟨Z684,(R Z7118 u28 28),Z684,Z684⟩,Z1790,Z3325,(R (R (R Z5294 u22 22) u53 53) u117 117)⟩,⟨⟨(R Z885 u22 22),Z7262,(R Z885 u22 22),(R Z885 u22 22)⟩,(R u121 (R u106 Z2117 106) 121),Z3645,(R (R (R Z5719 u38 38) u50 50) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5838 u50 50),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z964 u84 84),(R Z7354 u28 28),(R Z964 u84 84),(R Z964 u84 84)⟩,Z2242,Z3760⟩,⟨⟨Z294,(R (R Z6796 u28 28) u68 68),Z294,Z294⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z7566 u52 52),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u121 Z2541 121),(R Z4422 u100 100)⟩,⟨⟨Z519,Z6923,Z519,Z519⟩,⟨Z1641,(R Z7763 u28 28),Z1641,Z1641⟩,(R u57 Z3021 57),(R (R (R Z5067 u22 22) u50 50) u84 84)⟩,⟨⟨(R u7 Z723 7),(R Z7168 u52 52),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1902,Z3388,(R (R Z5391 u50 50) u90 90)⟩⟩,⟨⟨⟨Z35,(R Z6733 u68 68),Z35,Z35⟩,⟨Z1108,(R Z7421 u52 52),Z1108,Z1108⟩,(R (R Z2319 u46 46) u61 61),Z3862⟩,⟨⟨(R u71 Z330 71),(R Z6832 u68 68),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1386,Z7608,Z1386,Z1386⟩,(R Z2635 u52 52),(R Z4590 u107 107)⟩,⟨⟨(R u12 Z564 12),Z7026,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u1 Z1675 1),Z7812,(R u1 Z1675 1),(R u1 Z1675 1)⟩,Z3102,(R (R Z5166 u50 50) u84 84)⟩,⟨⟨Z774,(R Z7200 u52 52),Z774,Z774⟩,(R u7 Z1987 7),Z3488,(R (R Z5504 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z6751 u68 68),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u71 Z1158 71),(R Z7466 u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u63 Z2418 63),Z3967⟩,⟨⟨(R u71 Z363 71),(R Z6852 u68 68),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1484 93),Z7705,(R u93 Z1484 93),(R u93 Z1484 93)⟩,Z2665,(R (R Z4715 u53 53) u117 117)⟩,⟨⟨Z653,Z7074,Z653,Z653⟩,⟨(R u106 Z1755 106),(R Z7844 u52 52),(R u106 Z1755 106),(R u106 Z1755 106)⟩,(R u63 Z3231 63),(R Z5242 u22 22)⟩,⟨⟨(R u1 Z827 1),Z7240,(R u1 Z827 1),(R u1 Z827 1)⟩,(R u56 Z2047 56),Z3575,(R (R Z5648 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z6775 u68 68),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1222,(R Z7491 u28 28),Z1222,Z1222⟩,Z2486,(R (R Z4210 u22 22) u38 38)⟩,⟨⟨(R u65 Z422 65),(R Z6878 u68 68),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u63 Z1560 63),(R Z7743 u28 28),(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R u56 Z2888 56),(R (R (R Z4998 u53 53) u100 100) u117 117)⟩,⟨⟨Z692,(R Z7130 u28 28),Z692,Z692⟩,(R (R Z1815 u100 100) u107 107),Z3335,(R (R Z5316 u38 38) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z7269,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u106 Z2164 106),Z3661,(R Z5730 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z969,(R Z7381 u52 52),Z969,Z969⟩,Z2250,Z3787⟩,⟨⟨(R u7 Z317 7),(R Z6803 u68 68),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1358,Z7583,Z1358,Z1358⟩,Z2589,Z4443⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z6934,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1646,(R (R Z7768 u28 28) u52 52),Z1646,Z1646⟩,(R u63 (R u57 Z3031 57) 63),(R Z5095 u84 84)⟩,⟨⟨(R u71 Z739 71),Z7181,(R u71 Z739 71),(R u71 Z739 71)⟩,Z1951,Z3437,(R (R (R Z5408 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z6738 u28 28) u68 68),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1126 u118 118),(R Z7444 u28 28),(R Z1126 u118 118),(R Z1126 u118 118)⟩,Z2339,Z3868⟩,⟨⟨Z334,(R (R Z6837 u52 52) u68 68),Z334,Z334⟩,⟨Z1391,(R Z7625 u52 52),Z1391,Z1391⟩,Z2644,(R (R (R Z4607 u53 53) u107 107) u117 117)⟩,⟨⟨Z599,Z7042,Z599,Z599⟩,⟨(R u65 Z1695 65),(R Z7821 u52 52),(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z3107,(R Z5173 u84 84)⟩,⟨⟨Z788,Z7208,Z788,Z788⟩,(R u71 Z2007 71),Z3498,(R (R (R Z5604 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z6756 u68 68),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R Z7472 u52 52),(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R Z2451 u127 127),Z4114⟩,⟨⟨(R u71 Z370 71),(R Z6859 u68 68),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u93 Z1495 93) u125 125),Z7715,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z4914 u84 84)⟩,⟨⟨(R Z673 u30 30),Z7079,(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1761 u100 100),(R Z7852 u52 52),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R u126 Z3302 126),(R (R (R Z5259 u22 22) u38 38) u107 107)⟩,⟨⟨(R u65 Z847 65),(R Z7249 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2077 u100 100) u120 120),Z3615,(R (R (R (R Z5676 u53 53) u100 100) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z6780 u68 68),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1232 u120 120),(R Z7512 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,Z2490,(R (R (R Z4240 u22 22) u53 53) u117 117)⟩,⟨⟨(R u65 Z431 65),(R (R Z6883 u52 52) u68 68),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1591 93),(R Z7747 u28 28),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u57 Z2946 57),(R Z5022 u107 107)⟩,⟨⟨(R Z702 u110 110),Z7145,(R Z702 u110 110),(R Z702 u110 110)⟩,Z1820,Z3353,(R (R (R Z5352 u38 38) u90 90) u100 100)⟩,⟨⟨(R Z915 u90 90),Z7275,(R Z915 u90 90),(R Z915 u90 90)⟩,(R (R (R u106 Z2183 106) u110 110) u122 122),Z3689,(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z6715 u68 68),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z982,Z7398,Z982,Z982⟩,(R u12 Z2260 12),Z3829⟩,⟨⟨(R u71 Z321 71),(R Z6811 u68 68),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1370,(R Z7589 u28 28),Z1370,Z1370⟩,(R (R Z2608 u118 118) u122 122),(R Z4486 u100 100)⟩,⟨⟨(R u12 Z548 12),(R Z6972 u28 28),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1652,Z7798,Z1652,Z1652⟩,(R u121 Z3048 121),(R (R Z5121 u50 50) u84 84)⟩,⟨⟨(R u71 Z746 71),Z7191,(R u71 Z746 71),(R u71 Z746 71)⟩,(R (R Z1971 u110 110) u118 118),Z3446,(R (R (R Z5450 u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z6742 u68 68),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1135 7),(R Z7449 u28 28),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2346 u110 110) u125 125),Z3882⟩,⟨⟨(R u7 Z338 7),(R (R Z6842 u28 28) u68 68),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7677,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,Z2648,(R (R Z4634 u53 53) u117 117)⟩,⟨⟨(R Z625 u29 29),Z7048,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1703 65),Z7827,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z3117,(R (R (R (R Z5204 u22 22) u53 53) u90 90) u117 117)⟩,⟨⟨(R Z805 u76 76),(R Z7217 u28 28),(R Z805 u76 76),(R Z805 u76 76)⟩,(R u71 Z2016 71),Z3512,(R Z5626 u50 50)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z6760 u68 68),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u71 Z1174 71),Z7479,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2459,(R (R Z4142 u84 84) u100 100)⟩,⟨⟨(R u1 Z392 1),(R Z6865 u68 68),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7727,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z4940 u90 90) u100 100)⟩,⟨⟨Z679,(R Z7097 u28 28),Z679,Z679⟩,Z1773,Z3317,(R (R (R (R Z5281 u22 22) u53 53) u107 107) u117 117)⟩,⟨⟨(R u65 Z854 65),(R Z7254 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2082 u100 100) u120 120),Z3620,(R (R (R (R Z5694 u50 50) u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),(R Z6785 u68 68),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u57 Z1244 57),(R Z7524 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,Z2500,(R (R (R Z4297 u53 53) u90 90) u117 117)⟩,⟨⟨(R u12 Z452 12),Z6896,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z7751 u28 28),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u121 Z2956 121),Z5034⟩,⟨⟨(R u7 Z707 7),Z7154,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1827,Z3375,(R (R Z5365 u38 38) u90 90)⟩,⟨⟨Z938,(R Z7285 u52 52),Z938,Z938⟩,Z2194,Z3716,(R (R (R Z5792 u53 53) u107 107) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5824 u50 50) u53 53) u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z956,Z7302,Z956,Z956⟩,Z2209,Z3741⟩,⟨⟨Z291,(R Z6790 u68 68),Z291,Z291⟩,⟨(R u121 (R u93 Z1279 93) 121),Z7557,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R Z2506 u110 110),(R Z4334 u107 107)⟩,⟨⟨(R u12 Z497 12),Z6912,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1637,(R Z7759 u28 28),Z1637,Z1637⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R Z5064 u22 22) u84 84) u107 107)⟩,⟨⟨(R u7 Z719 7),Z7164,(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1844 u52 52),Z3384,(R (R (R (R Z5386 u53 53) u90 90) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z6727 u68 68),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u93 Z1060 93),Z7412,(R u93 Z1060 93),(R u93 Z1060 93)⟩,Z2295,Z3859⟩,⟨⟨(R u71 Z327 71),(R (R Z6819 u28 28) u68 68),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1378,(R Z7594 u28 28),Z1378,Z1378⟩,Z2632,(R (R Z4518 u38 38) u107 107)⟩,⟨⟨(R u12 Z557 12),Z7003,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1666 1),Z7808,(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z5144 u38 38) u53 53) u84 84) u117 117)⟩,⟨⟨Z758,Z7197,Z758,Z758⟩,(R u7 Z1981 7),Z3456,(R Z5482 u50 50)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6748 u68 68),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),Z7463,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u63 Z2407 63),Z3923⟩,⟨⟨(R u7 Z343 7),(R (R Z6847 u28 28) u68 68),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z7694 u28 28),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,Z2660,(R (R (R Z4679 u50 50) u53 53) u117 117)⟩,⟨⟨(R u93 Z644 93),Z7069,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u106 Z1743 106),(R Z7835 u52 52),(R u106 Z1743 106),(R u106 Z1743 106)⟩,(R Z3123 u122 122),(R Z5239 u22 22)⟩,⟨⟨(R u1 Z814 1),Z7224,(R u1 Z814 1),(R u1 Z814 1)⟩,(R u71 Z2023 71),Z3566,Z5633⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z6769 u28 28) u68 68),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u56 Z1200 56),Z7485,(R u56 Z1200 56),(R u56 Z1200 56)⟩,(R Z2479 u64 64),(R (R Z4191 u22 22) u90 90)⟩,⟨⟨(R u65 Z415 65),(R Z6874 u68 68),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 Z1542 126),(R Z7740 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R (R Z2877 u117 117) u127 127),(R Z4982 u107 107)⟩,⟨⟨Z686,Z7121,Z686,Z686⟩,Z1791,Z3326,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117)⟩,⟨⟨(R (R Z887 u22 22) u50 50),Z7265,(R (R Z887 u22 22) u50 50),(R (R Z887 u22 22) u50 50)⟩,(R u121 (R u106 Z2119 106) 121),Z3649,(R (R (R (R Z5721 u38 38) u53 53) u107 107) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u84 84),(R Z7355 u28 28),(R Z966 u84 84),(R Z966 u84 84)⟩,Z2247,Z3762⟩,⟨⟨Z295,(R Z6799 u68 68),Z295,Z295⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z7568 u28 28),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u121 Z2542 121),(R Z4434 u107 107)⟩,⟨⟨Z531,Z6926,Z531,Z531⟩,⟨Z1642,(R (R Z7764 u28 28) u52 52),Z1642,Z1642⟩,(R u57 Z3022 57),(R (R Z5068 u22 22) u84 84)⟩,⟨⟨(R u7 Z725 7),(R Z7170 u52 52),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1919,Z3390,(R Z5395 u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z6734 u68 68),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1110,(R Z7432 u52 52),Z1110,Z1110⟩,(R Z2321 u61 61),Z3863⟩,⟨⟨(R u71 Z331 71),(R Z6834 u68 68),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1388,Z7613,Z1388,Z1388⟩,Z2640,(R Z4594 u107 107)⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z7031,(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨(R u65 Z1689 65),(R Z7813 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3104,(R (R (R Z5168 u53 53) u84 84) u117 117)⟩,⟨⟨(R u12 Z776 12),Z7201,(R u12 Z776 12),(R u12 Z776 12)⟩,(R u7 Z1990 7),Z3489,(R (R (R Z5594 u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z6752 u68 68),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u71 Z1161 71),Z7469,(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R (R Z2448 u107 107) u127 127),(R Z4086 u107 107)⟩,⟨⟨(R u71 Z364 71),(R Z6853 u68 68),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u93 Z1485 93),Z7708,(R u93 Z1485 93),(R u93 Z1485 93)⟩,Z2694,(R Z4908 u84 84)⟩,⟨⟨Z654,Z7075,Z654,Z654⟩,⟨(R u106 Z1756 106),Z7845,(R u106 Z1756 106),(R u106 Z1756 106)⟩,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R (R Z5247 u22 22) u38 38) u100 100)⟩,⟨⟨(R u65 Z840 65),Z7241,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2052 u38 38),Z3611,(R (R (R (R Z5659 u38 38) u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z6776 u68 68),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1229 u84 84),Z7494,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2487,(R (R Z4218 u22 22) u107 107)⟩,⟨⟨(R u65 Z424 65),(R (R Z6879 u52 52) u68 68),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1574 u29 29),(R Z7744 u28 28),(R Z1574 u29 29),(R Z1574 u29 29)⟩,(R u56 (R u54 Z2894 54) 56),(R Z5005 u38 38)⟩,⟨⟨Z695,(R Z7132 u28 28),Z695,Z695⟩,(R (R Z1816 u100 100) u107 107),Z3337,(R (R (R Z5323 u53 53) u90 90) u117 117)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7270 u52 52),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u106 Z2166 106),Z3663,(R (R Z5732 u38 38) u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5864 u53 53) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z971,Z7388,Z971,Z971⟩,(R u12 Z2251 12),Z3789⟩,⟨⟨(R u71 Z318 71),(R (R Z6804 u52 52) u68 68),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1361,Z7584,Z1361,Z1361⟩,Z2590,(R (R Z4455 u53 53) u117 117)⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z6942,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1649,Z7769,Z1649,Z1649⟩,(R u57 Z3032 57),(R (R (R Z5098 u53 53) u84 84) u117 117)⟩,⟨⟨(R u71 Z740 71),Z7185,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1954,Z3441,(R (R (R Z5413 u53 53) u90 90) u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6739 u68 68),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1127 u118 118),(R Z7445 u28 28),(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R (R Z2342 u110 110) u125 125),Z3875⟩,⟨⟨(R u7 Z335 7),(R (R Z6839 u28 28) u68 68),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1392,Z7627,Z1392,Z1392⟩,Z2645,(R Z4614 u107 107)⟩,⟨⟨(R Z620 u29 29),(R Z7043 u28 28),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1698 65),Z7823,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z3114,(R (R Z5178 u50 50) u84 84)⟩,⟨⟨Z794,Z7210,Z794,Z794⟩,(R u71 Z2010 71),Z3500,(R Z5617 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z6757 u68 68),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),Z7473,(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R Z2452 u107 107) u127 127),(R (R Z4122 u22 22) u84 84)⟩,⟨⟨(R Z386 u68 68),(R Z6860 u68 68),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z7716 u52 52),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u63 (R u56 Z2830 56) 63),(R (R (R Z4917 u53 53) u84 84) u117 117)⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z7080 u52 52),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,Z1767,(R u126 Z3303 126),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117)⟩,⟨⟨(R u65 Z849 65),(R Z7250 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2078 u100 100),Z3616,(R Z5680 u100 100)⟩⟩,⟨⟨⟨Z247,(R Z6782 u68 68),Z247,Z247⟩,⟨(R (R Z1233 u84 84) u120 120),Z7515,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,Z2497,(R Z4263 u90 90)⟩,⟨⟨Z436,Z6884,Z436,Z436⟩,⟨(R Z1604 u127 127),(R Z7748 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u57 Z2947 57),(R Z5030 u50 50)⟩,⟨⟨(R Z703 u110 110),Z7147,(R Z703 u110 110),(R Z703 u110 110)⟩,Z1822,Z3359,(R (R (R Z5354 u90 90) u100 100) u107 107)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7276 u52 52),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R (R (R u106 Z2185 106) u110 110) u122 122),Z3690,(R (R (R Z5743 u38 38) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6716 u68 68),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z7400,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u12 Z2261 12),Z3830⟩,⟨⟨(R u71 Z322 71),(R Z6813 u68 68),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1372,(R Z7590 u28 28),Z1372,Z1372⟩,(R (R Z2611 u118 118) u122 122),(R (R Z4490 u50 50) u100 100)⟩,⟨⟨(R u12 Z550 12),Z6976,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1655,Z7799,Z1655,Z1655⟩,(R u121 Z3059 121),(R (R (R (R Z5134 u53 53) u84 84) u100 100) u117 117)⟩,⟨⟨(R u71 Z748 71),(R Z7192 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R Z1972 u110 110),Z3447,(R Z5456 u38 38)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6743 u68 68),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1137 7),(R Z7450 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2347 u125 125),Z3883⟩,⟨⟨(R u7 Z339 7),(R (R Z6843 u28 28) u68 68),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z7688 u28 28),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,Z2649,(R (R Z4635 u53 53) u117 117)⟩,⟨⟨Z626,Z7049,Z626,Z626⟩,⟨(R u65 Z1704 65),(R Z7828 u52 52),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R Z3118 u122 122),(R (R Z5211 u22 22) u38 38)⟩,⟨⟨(R Z806 u76 76),Z7219,(R Z806 u76 76),(R Z806 u76 76)⟩,(R u71 Z2018 71),Z3524,Z5627⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z6761 u68 68),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u71 Z1175 71),Z7480,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2463,(R (R Z4146 u38 38) u84 84)⟩,⟨⟨(R u1 Z396 1),(R Z6866 u68 68),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z7728 u52 52),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z4944 u90 90)⟩,⟨⟨Z680,Z7100,Z680,Z680⟩,Z1779,Z3318,(R Z5285 u22 22)⟩,⟨⟨(R u65 Z856 65),(R (R Z7255 u28 28) u52 52),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2083,Z3635,(R (R (R Z5698 u53 53) u100 100) u117 117)⟩⟩,⟨⟨⟨Z287,(R Z6786 u68 68),Z287,Z287⟩,⟨(R u57 Z1245 57),(R Z7527 u28 28),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R Z2501 u110 110),(R (R (R Z4298 u53 53) u90 90) u117 117)⟩,⟨⟨(R u106 Z473 106),Z6902,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7752 u28 28) u52 52),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u121 Z2957 121),(R Z5036 u50 50)⟩,⟨⟨(R u7 Z710 7),Z7155,(R u7 Z710 7),(R u7 Z710 7)⟩,Z1829,Z3376,(R (R Z5366 u38 38) u90 90)⟩,⟨⟨Z940,Z7287,Z940,Z940⟩,Z2196,Z3722,(R (R (R (R Z5803 u50 50) u53 53) u107 107) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19921 ok19921)
