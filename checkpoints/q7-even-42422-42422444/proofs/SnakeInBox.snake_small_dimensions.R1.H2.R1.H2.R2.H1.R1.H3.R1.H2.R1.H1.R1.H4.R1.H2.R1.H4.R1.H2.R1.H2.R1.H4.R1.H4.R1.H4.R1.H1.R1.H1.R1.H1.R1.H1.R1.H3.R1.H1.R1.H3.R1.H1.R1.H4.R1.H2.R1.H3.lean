import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1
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
private def s36946 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3441003) (lf 972891875701358672) (lf 90117)) (node (lf 15235063971) (lf 1144024264971190296) (lf 15235063971) (lf 15235063971)) (node (lf 110514274869385) (lf 9150620994035402981440) (lf 110514274869385) (lf 110514274869385)) (node (lf 15906676909) (lf 828753600028393480) (lf 15906676909) (lf 15906676909))) (node (node (lf 110510650499205) (lf 7113736203) (lf 110510650499205) (lf 110510650499205)) (node (lf 97318390292645) (lf 9371810766343270563868) (lf 97318390292645) (lf 97318390292645)) (node (lf 12396576851988690042896) (lf 136347495776332) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 136905775325369) (lf 666609717644263436) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 401425) (lf 981890277923356683) (lf 401425) (lf 401425)) (node (lf 104465954029718) (lf 109956263641128) (lf 104465954029718) (lf 104465954029718)) (node (lf 136354006204616) (lf 738667312957390860) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195157) (lf 936831192845123606) (lf 3195157) (lf 3195157))) (node (node (lf 10671595675) (lf 125351439925259) (lf 10671595675) (lf 10671595675)) (node (lf 1613893) (lf 8412670155297269645356) (lf 1613893) (lf 1613893)) (node (lf 59930162274341) (lf 1103503967247908926) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178821) (lf 999900283486847014) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597573) (lf 3449251) (lf 1597573) (lf 1597573)) (node (lf 125355869642914) (lf 119852807929880) (lf 125355869642914) (lf 125355869642914)) (node (lf 58829040083011) (lf 8486457146985404858440) (lf 58829040083011) (lf 58829040083011)) (node (lf 16040960209) (lf 7305703361494888349704) (lf 16040960209) (lf 16040960209))) (node (node (lf 1155085) (lf 1026906486276390940) (lf 1155085) (lf 1155085)) (node (lf 4228259887) (lf 954848888681562140) (lf 4228259887) (lf 4228259887)) (node (lf 981901281160872082) (lf 9150621005030519259220) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1810621) (lf 7453277316283856453644) (lf 1810621) (lf 1810621))) (node (node (lf 10134659219) (lf 981894679258415176) (lf 10134659219) (lf 10134659219)) (node (lf 1548445) (lf 1026937269984591912) (lf 1548445) (lf 1548445)) (node (lf 122610245066907) (lf 1103496267847827476) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391773) (lf 7453340374375221149722) (lf 3391773) (lf 3391773))) (node (node (lf 121506572230805) (lf 900805692213133336) (lf 121506572230805) (lf 121506572230805)) (node (lf 125907571875973) (lf 8486529189186280128556) (lf 125907571875973) (lf 125907571875973)) (node (lf 57731273252903) (lf 134706147213416) (lf 57731273252903) (lf 57731273252903)) (node (lf 3260747) (lf 101166479114282) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1409392645) (lf 3441023) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663461) (lf 136347495776280) (lf 26940786663461) (lf 26940786663461)) (node (lf 59928551710733) (lf 9150611991234194735176) (lf 59928551710733) (lf 59928551710733)) (node (lf 811091) (lf 882780300735184904) (lf 811091) (lf 811091))) (node (node (lf 647185) (lf 5771689995) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 9371927859933582409756) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 1144040757645852758) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3162371) (lf 675621314945531924) (lf 3162371) (lf 3162371))) (node (node (lf 117108525670533) (lf 116557292945492) (lf 117108525670533) (lf 117108525670533)) (node (lf 17114341567) (lf 1035953265466703912) (lf 17114341567) (lf 17114341567)) (node (lf 6376054815) (lf 1103473179177041956) (lf 6376054815) (lf 6376054815)) (node (lf 3162411) (lf 7453277329477995986980) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 119852807553048) (lf 4228112411) (lf 4228112411)) (node (lf 127007083520195) (lf 9371846814931498893376) (lf 127007083520195) (lf 127007083520195)) (node (lf 1108016365720617126) (lf 8191020976244990836744) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3473749) (lf 108864000032838) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1105927) (lf 105562176487448) (lf 1105927) (lf 1105927)) (node (lf 90068884478223274941366282) (lf 774704902915325980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 126450683002956) (lf 7449731143) (lf 7449731143)) (node (lf 8121147495) (lf 999873891047030792) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695883) (lf 94563771711499) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 981879282806915112) (lf 12953460881) (lf 12953460881)) (node (lf 48934106603545) (lf 1144039658134257764) (lf 48934106603545) (lf 48934106603545)) (node (lf 3260681) (lf 101165002719252) (lf 3260681) (lf 3260681))) (node (node (lf 1677910037) (lf 136348770959446) (lf 1677910037) (lf 1677910037)) (node (lf 106115624304824) (lf 900814489246040108) (lf 106115624304824) (lf 106115624304824)) (node (lf 193520355442768) (lf 134701315325990) (lf 193520355442768) (lf 193520355442768)) (node (lf 3391797) (lf 8191291207615796346916) (lf 3391797) (lf 3391797))) (node (node (lf 237593) (lf 954868679756480536) (lf 237593) (lf 237593)) (node (lf 57730333745223) (lf 981890277923536960) (lf 57730333745223) (lf 57730333745223)) (node (lf 59930564976683) (lf 6272586614173472079880) (lf 59930564976683) (lf 59930564976683)) (node (lf 3514795) (lf 936856481612562500) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155655) (lf 3162479) (lf 155655) (lf 155655)) (node (lf 1017906985415508131) (lf 125351037075480) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 119311039013061) (lf 9372062987713613070400) (lf 119311039013061) (lf 119311039013061)) (node (lf 69826438324303) (lf 7674593206973476683784) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 109960357789828) (lf 136348770959384) (lf 109960357789828) (lf 109960357789828)) (node (lf 103915728511141) (lf 8412616103305648078876) (lf 103915728511141) (lf 103915728511141)) (node (lf 1728595) (lf 1026937269984608340) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 7231817308207136849932) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456909) (lf 1116998268757737479) (lf 11879456909) (lf 11879456909)) (node (lf 135252682260630) (lf 1035937872303685672) (lf 135252682260630) (lf 135252682260630)) (node (lf 16644776136) (lf 1103496267310956556) (lf 16644776136) (lf 16644776136)) (node (lf 3162391) (lf 6272631660065350516762) (lf 3162391) (lf 3162391))) (node (node (lf 10671579283) (lf 1117019160485757030) (lf 10671579283) (lf 10671579283)) (node (lf 55530505183301) (lf 9371900847131911159852) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134568224772871192612) (lf 1103500669115629636) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342661) (lf 7305793449980110340134) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204363) (lf 3187075) (lf 1204363) (lf 1204363)) (node (lf 125355869642884) (lf 136347495612440) (lf 125355869642884) (lf 125355869642884)) (node (lf 99740291233317385788735498) (lf 981894675970048072) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 15973843152) (lf 8781442887394336833544) (lf 15973843152) (lf 15973843152))) (node (node (lf 81000833945388945089052676) (lf 85771235967004) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468971) (lf 954848890023739420) (lf 7449468971) (lf 7449468971)) (node (lf 1531272257522515988) (lf 9372062998708729348180) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 14093884496544902529118) (lf 7674737324360576057356) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161207443) (lf 1144024264971190283) (lf 14161207443) (lf 14161207443)) (node (lf 1564735) (lf 1144030862041055272) (lf 1564735) (lf 1564735)) (node (lf 999920078253867162) (lf 134700107366420) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3178785) (lf 936833391868379162) (lf 3178785) (lf 3178785))) (node (node (lf 846763051944411276) (lf 981870486713761816) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 1026930679425286276) (lf 9371981911925203976236) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108203214782563847118798886) (lf 6493884492663606050824) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391821) (lf 7674755355251759988778) (lf 3391821) (lf 3391821)))) (node (node (node (lf 4630814725) (lf 9060401163) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 864776894657396764) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124497688531386380) (lf 1117002666804592712) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 2023669) (lf 7969885227341442498568) (lf 2023669) (lf 2023669))) (node (node (lf 385031) (lf 126452897726504) (lf 385031) (lf 385031)) (node (lf 35737416622121) (lf 9371972895929856196636) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232775721031) (lf 8486529214475047567450) (lf 52232775721031) (lf 52232775721031)) (node (lf 3252619) (lf 7305604288900155785236) (lf 3252619) (lf 3252619))) (node (node (lf 116558232961156) (lf 116555346771979) (lf 116558232961156) (lf 116558232961156)) (node (lf 1564831) (lf 1117019159478976552) (lf 1564831) (lf 1564831)) (node (lf 140202699612367) (lf 1103486373316771876) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375405) (lf 101166076461092) (lf 3375405) (lf 3375405))) (node (node (lf 6375858207) (lf 136347495235608) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 1026926274868248640) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 57731273498665) (lf 6124994647185017716744) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424599) (lf 972891881070067792) (lf 3424599) (lf 3424599)))) (node (node (node (lf 581639) (lf 9060319256) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 8486276978811053899804) (lf 11611234467) (lf 11611234467)) (node (lf 14966989007) (lf 1026940568519524428) (lf 14966989007) (lf 14966989007)) (node (lf 7986798679) (lf 6051198665889813790732) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433759) (lf 1035922479140667399) (lf 1433759) (lf 1433759)) (node (lf 20669939748) (lf 1116987273641295912) (lf 20669939748) (lf 20669939748)) (node (lf 66526426882121) (lf 1144050653250650218) (lf 66526426882121) (lf 66526426882121)) (node (lf 3195149) (lf 8191246162823429537812) (lf 3195149) (lf 3195149))) (node (node (lf 5972893719) (lf 1026940568519524363) (lf 5972893719) (lf 5972893719)) (node (lf 4765294659) (lf 900814490588217388) (lf 4765294659) (lf 4765294659)) (node (lf 6778806307) (lf 1103489672657010736) (lf 6778806307) (lf 6778806307)) (node (lf 3522869) (lf 828755801064947750) (lf 3522869) (lf 3522869))) (node (node (lf 204817) (lf 1035933474257109016) (lf 204817) (lf 204817)) (node (lf 57729796874309) (lf 1116998268757917760) (lf 57729796874309) (lf 57729796874309)) (node (lf 109412288176133265261412394) (lf 8191047997842755108872) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457381) (lf 909835983359918150) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 3020234789) (lf 139646433067032) (lf 3020234789) (lf 3020234789)) (node (lf 972891882211819716) (lf 1026930672914759752) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 13503584176538181550126) (lf 828755799051681800) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 106507) (lf 900805696709787676) (lf 106507) (lf 106507)) (node (lf 8707709976289488486564) (lf 954848888547278876) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933395) (lf 1144030862041071700) (lf 5704933395) (lf 5704933395)) (node (lf 1007707) (lf 693631315408535564) (lf 1007707) (lf 1007707))) (node (node (lf 14027202705) (lf 1144019867529101376) (lf 14027202705) (lf 14027202705)) (node (lf 12819194011) (lf 116553870311464) (lf 12819194011) (lf 12819194011)) (node (lf 12765696389844703002698) (lf 1103466581033435156) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293463) (lf 6494019610548032061466) (lf 3293463) (lf 3293463))) (node (node (lf 1286173) (lf 136348770959466) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 94565114232876) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1099008066820260036) (lf 1103500669249847366) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260743) (lf 891803992664358950) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1597587) (lf 3416479) (lf 1597587) (lf 1597587)) (node (lf 10846892702916925472774) (lf 1117012562409111576) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 119860593516682) (lf 1117002666804428872) (lf 119860593516682) (lf 119860593516682)) (node (lf 15839396016) (lf 972878683709308936) (lf 15839396016) (lf 15839396016))) (node (node (lf 95118293049477) (lf 94560953106443) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879702699) (lf 1026906483659030556) (lf 11879702699) (lf 11879702699)) (node (lf 119311307530437) (lf 1117012562409111638) (lf 119311307530437) (lf 119311307530437)) (node (lf 140204310388959) (lf 909804097522712588) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 1946329107) (lf 125351037075467) (lf 1946329107) (lf 1946329107)) (node (lf 11732696719620923834398) (lf 7114244136) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 14832853205) (lf 1103500666028621846) (lf 14832853205) (lf 14832853205)) (node (lf 3211559) (lf 7674593222366639472676) (lf 3211559) (lf 3211559))) (node (node (lf 8117414155484147122316) (lf 1116978477548142616) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 900825483691229248) (lf 1630279) (lf 1630279)) (node (lf 135805726941383) (lf 6124985639985762959368) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539277) (lf 7305766433879904206896) (lf 3539277) (lf 3539277)))) (node (node (node (lf 13221568645) (lf 85771235328024) (lf 13221568645) (lf 13221568645)) (node (lf 57727112224777) (lf 981870486713860124) (lf 57727112224777) (lf 57727112224777)) (node (lf 5436465227) (lf 981901273039798348) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 7674755336560062316552) (lf 2023635) (lf 2023635))) (node (node (lf 81605370723245044590002182) (lf 139646432772107) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 1116978477548781596) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 9150621008329054142554) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 8781343814799604269076) (lf 3326211) (lf 3326211))) (node (node (lf 47830433718291) (lf 1144030862041055239) (lf 47830433718291) (lf 47830433718291)) (node (lf 17114325167) (lf 1144050653250650152) (lf 17114325167) (lf 17114325167)) (node (lf 139652943790238) (lf 1103500666968145956) (lf 139652943790238) (lf 139652943790238)) (node (lf 3506477) (lf 8191237164420267802660) (lf 3506477) (lf 3506477))) (node (node (lf 12819095703) (lf 94563100622872) (lf 12819095703) (lf 12819095703)) (node (lf 1646665) (lf 1144019866924712000) (lf 1646665) (lf 1646665)) (node (lf 66527500738633) (lf 7231799291609604079624) (lf 66527500738633) (lf 66527500738633)) (node (lf 3440987) (lf 130854232637544) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1630343) (lf 9060401176) (lf 1630343) (lf 1630343)) (node (lf 26941055131685) (lf 7379562406379015110684) (lf 26941055131685) (lf 26941055131685)) (node (lf 16040714443) (lf 1144034160575987788) (lf 16040714443) (lf 16040714443)) (node (lf 17114783975) (lf 828743704692031500) (lf 17114783975) (lf 17114783975))) (node (node (lf 1187857) (lf 1116987273641295883) (lf 1187857) (lf 1187857)) (node (lf 12819308711) (lf 954868679756480552) (lf 12819308711) (lf 12819308711)) (node (lf 5973385241) (lf 1103489669972656136) (lf 5973385241) (lf 5973385241)) (node (lf 3326221) (lf 8191327227616722354196) (lf 3326221) (lf 3326221))) (node (node (lf 48929945329673) (lf 119853881704459) (lf 48929945329673) (lf 48929945329673)) (node (lf 13624713411) (lf 981879282807177260) (lf 13624713411) (lf 13624713411)) (node (lf 15369789603) (lf 134703329247300) (lf 15369789603) (lf 15369789603)) (node (lf 3309887) (lf 7453277330577507614758) (lf 3309887) (lf 3309887))) (node (node (lf 1335331) (lf 109956263641112) (lf 1335331) (lf 1335331)) (node (lf 57729259970569) (lf 981890278997311552) (lf 57729259970569) (lf 57729259970569)) (node (lf 7315742821) (lf 828752500516749320) (lf 7315742821) (lf 7315742821)) (node (lf 3424615) (lf 8781587036667273412678) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 6778298373) (lf 1035944469373550616) (lf 6778298373) (lf 6778298373)) (node (lf 972891882211803272) (lf 1144024264971223112) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 17114718415) (lf 8191120055436793167880) (lf 17114718415) (lf 17114718415))) (node (node (lf 1155211) (lf 85770967367708) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488437388) (lf 1035913683047907356) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14295916739) (lf 8486529211176512684116) (lf 14295916739) (lf 14295916739)) (node (lf 2007261) (lf 8191093036038052151308) (lf 2007261) (lf 2007261))) (node (node (lf 1812111379) (lf 954873081225707592) (lf 1812111379) (lf 1812111379)) (node (lf 12617859226) (lf 136347495530536) (lf 12617859226) (lf 12617859226)) (node (lf 122610379350227) (lf 134702523645972) (lf 122610379350227) (lf 122610379350227)) (node (lf 3244315) (lf 7674611231267590848538) (lf 3244315) (lf 3244315))) (node (node (lf 1946329101) (lf 1144050654123114616) (lf 1946329101) (lf 1946329101)) (node (lf 125907571876035) (lf 8486484153190006341676) (lf 125907571876035) (lf 125907571876035)) (node (lf 1099008066820014244) (lf 134704133898320) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490121) (lf 8781650069469870669862) (lf 3490121) (lf 3490121)))) (node (node (node (lf 872488965) (lf 3539325) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1117018059967332376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928820162635) (lf 9150566955237920948296) (lf 59928820162635) (lf 59928820162635)) (node (lf 974899) (lf 7453367386077380771848) (lf 974899) (lf 974899))) (node (node (lf 774704907479523466) (lf 109960223064104) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11745452199) (lf 8412697168098940895260) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237781) (lf 1117018059967332438) (lf 121510599237781) (lf 121510599237781)) (node (lf 140204243271870) (lf 828744804740546580) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5704491029) (lf 136347495530503) (lf 5704491029) (lf 5704491029)) (node (lf 12953575583) (lf 1035947767908483112) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 1103489671180615706) (lf 1826911) (lf 1826911)) (node (lf 3326247) (lf 7453250307880231714852) (lf 3326247) (lf 3326247))) (node (node (lf 253975) (lf 109955994943512) (lf 253975) (lf 253975)) (node (lf 98531217785703672605851654) (lf 8412616123096857378880) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108016365720846534) (lf 7305577260705321746440) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342673) (lf 972885284000301124) (lf 3342673) (lf 3342673)))) (node (node (node (lf 11074183301) (lf 9328459800) (lf 11074183301) (lf 11074183301)) (node (lf 10920940892388331913224) (lf 1116978477548240924) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5302214727) (lf 1117009263874179148) (lf 5302214727) (lf 5302214727)) (node (lf 2007269) (lf 8191291192222633558024) (lf 2007269) (lf 2007269))) (node (node (lf 1433745) (lf 94563100622859) (lf 1433745) (lf 1433745)) (node (lf 12953460911) (lf 900814488306286632) (lf 12953460911) (lf 12953460911)) (node (lf 1777753) (lf 9372063002007264231514) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 7305658332095684329492) (lf 3383707) (lf 3383707))) (node (node (lf 10256777031044749778950) (lf 126450683002891) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 175926223028272) (lf 864785693569187884) (lf 175926223028272) (lf 175926223028272)) (node (lf 6376071249) (lf 134702523793446) (lf 6376071249) (lf 6376071249)) (node (lf 3244337) (lf 8191246171619522560036) (lf 3244337) (lf 3244337))) (node (node (lf 253981) (lf 94565113888792) (lf 253981) (lf 253981)) (node (lf 40136939708425) (lf 8486457142587358347328) (lf 40136939708425) (lf 40136939708425)) (node (lf 13282196222757368004680) (lf 7969669054559328321544) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3375457) (lf 7674755369545411149892) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760533807327459983364) (lf 125353654517784) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11068532859376786292772) (lf 8412580074508629049372) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 8781650092566125297862) (lf 1144039658134208588) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1693419988264484952) (lf 7453151215494289850380) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 5435957261) (lf 105562445021248) (lf 5435957261) (lf 5435957261)) (node (lf 16577405095) (lf 1035933474257109032) (lf 16577405095) (lf 16577405095)) (node (lf 5973286937) (lf 1103463281961631756) (lf 5973286937) (lf 5973286937)) (node (lf 3260687) (lf 972878684648833046) (lf 3260687) (lf 3260687))) (node (node (lf 85232590831888008332066826) (lf 1144034161180262490) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 1116987273641558060) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 134705074077790) (lf 1876069) (lf 1876069)) (node (lf 3440961) (lf 891813892429758502) (lf 3440961) (lf 3440961))) (node (node (lf 3422871587) (lf 1026930672914726936) (lf 3422871587) (lf 3422871587)) (node (lf 57730333745161) (lf 1026926275271098432) (lf 57730333745161) (lf 57730333745161)) (node (lf 7315693613) (lf 8191093033839028895752) (lf 7315693613) (lf 7315693613)) (node (lf 3309929) (lf 8781650087062056714310) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 999913473465630800) (lf 155653)) (node (lf 11476983971) (lf 116553870311448) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013063) (lf 9371981922920320254016) (lf 119311039013063) (lf 119311039013063)) (node (lf 1957999) (lf 7231871349203642138632) (lf 1957999) (lf 1957999))) (node (node (lf 79174032212100) (lf 9329000472) (lf 79174032212100) (lf 79174032212100)) (node (lf 97318390292621) (lf 900805692481929244) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448521) (lf 139646433312844) (lf 14027448521) (lf 14027448521)) (node (lf 136905708437720) (lf 8781316788803793485836) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 663569) (lf 1035933476472012864) (lf 663569) (lf 663569)) (node (lf 135252682408102) (lf 954873077803057192) (lf 135252682408102) (lf 135252682408102)) (node (lf 14564360392) (lf 134702523580428) (lf 14564360392) (lf 14564360392)) (node (lf 3227925) (lf 8191327228716233981974) (lf 3227925) (lf 3227925))) (node (node (lf 10537361555) (lf 1117018061242564708) (lf 10537361555) (lf 10537361555)) (node (lf 55530505150531) (lf 8486457131592242069548) (lf 55530505150531) (lf 55530505150531)) (node (lf 13134568226422340206660) (lf 134702925938750) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3195205) (lf 101166210678822) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1204359) (lf 3473785) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 125351037157400) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 954873079279550536) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040960177) (lf 7453277314084833198088) (lf 16040960177) (lf 16040960177))) (node (node (lf 42333143932933) (lf 1035913683047514123) (lf 42333143932933) (lf 42333143932933)) (node (lf 7449485359) (lf 8043735265026314502172) (lf 7449485359) (lf 7449485359)) (node (lf 1744981) (lf 9371981933915436531796) (lf 1744981) (lf 1744981)) (node (lf 134156258083004) (lf 972878683977744396) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 10403094675) (lf 109960223342664) (lf 10403094675) (lf 10403094675)) (node (lf 12953559213) (lf 1035944469373550632) (lf 12953559213) (lf 12953559213)) (node (lf 122610245001371) (lf 1103500665894404116) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440925) (lf 7674728324857902694426) (lf 3440925) (lf 3440925))) (node (node (lf 121506572230797) (lf 85767007469592) (lf 121506572230797) (lf 121506572230797)) (node (lf 125908377182341) (lf 1026915280154820652) (lf 125908377182341) (lf 125908377182341)) (node (lf 61029808365639) (lf 5460866824533992112136) (lf 61029808365639) (lf 61029808365639)) (node (lf 3293515) (lf 882798992432857130) (lf 3293515) (lf 3293515)))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 139646433312792) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928820162629) (lf 9371972920119112007752) (lf 59928820162629) (lf 59928820162629)) (node (lf 811059) (lf 8781532959386884407304) (lf 811059) (lf 811059))) (node (node (lf 253963) (lf 119852807553035) (lf 253963) (lf 253963)) (node (lf 16040583343) (lf 8486529180390187106332) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 136347495776342) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3187075) (lf 6272586620770541846548) (lf 3187075) (lf 3187075))) (node (node (lf 85771907383428) (lf 981901273039798283) (lf 85771907383428) (lf 85771907383428)) (node (lf 140200686117039) (lf 1117018059967332392) (lf 140200686117039) (lf 140200686117039)) (node (lf 8523604047) (lf 1103475378200330276) (lf 8523604047) (lf 8523604047)) (node (lf 3195179) (lf 7674638258362913259556) (lf 3195179) (lf 3195179))) (node (node (lf 6375596059) (lf 125351036780568) (lf 6375596059) (lf 6375596059)) (node (lf 127007486189767) (lf 954868679756578880) (lf 127007486189767) (lf 127007486189767)) (node (lf 9076870067985174806694) (lf 666607518621007880) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 1071965575314260038) (lf 3490133) (lf 3490133)))) (node (node (node (lf 73735) (lf 105557411430411) (lf 73735) (lf 73735)) (node (lf 10994736874783114616842) (lf 7822194192156302082076) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 7449862223) (lf 7114244172) (lf 7449862223) (lf 7449862223)) (node (lf 8121147479) (lf 1071931485487693832) (lf 8121147479) (lf 8121147479))) (node (node (lf 1302663) (lf 981879282806915083) (lf 1302663) (lf 1302663)) (node (lf 864788446912544912) (lf 1026915279751708712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973401673) (lf 9372063007504822370404) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 7453367392674450538516) (lf 3293449) (lf 3293449))) (node (node (lf 13745439023113) (lf 139646433148935) (lf 13745439023113) (lf 13745439023113)) (node (lf 106115624304816) (lf 8043681230626878980140) (lf 106115624304816) (lf 106115624304816)) (node (lf 1859683) (lf 1103512761730449446) (lf 1859683) (lf 1859683)) (node (lf 3424565) (lf 936838889426518052) (lf 3424565) (lf 3424565))) (node (node (lf 4362313745) (lf 105558888153112) (lf 4362313745) (lf 4362313745)) (node (lf 48933166964745) (lf 1026926274868330560) (lf 48933166964745) (lf 48933166964745)) (node (lf 61030076604459) (lf 7231817306008113594376) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375461) (lf 972885278631592004) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 155659) (lf 3244399) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 126450682920984) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 954873077803089992) (lf 114912455598217) (lf 114912455598217)) (node (lf 69826438324271) (lf 8191102041038283653128) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 109960827576454) (lf 139647037456408) (lf 109960827576454) (lf 109960827576454)) (node (lf 97318390243469) (lf 8486403079600620503068) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 1035944469373567060) (lf 5839167571) (lf 5839167571)) (node (lf 136905573990584) (lf 7305604284502109274124) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 14026940557) (lf 1116998269764829248) (lf 14026940557) (lf 14026940557)) (node (lf 16711688377) (lf 109958276907048) (lf 16711688377) (lf 16711688377)) (node (lf 136354006204616) (lf 1103503963892465676) (lf 136354006204616) (lf 136354006204616)) (node (lf 3211543) (lf 7453223280784909303834) (lf 3211543) (lf 3211543))) (node (node (lf 14698143899) (lf 1117019159478976523) (lf 14698143899) (lf 14698143899)) (node (lf 55531042054213) (lf 981879282807259180) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134568226422339960868) (lf 1103503967650562116) (lf 13134568226422339960868) (lf 13134568226422339960868)) (node (lf 3162439) (lf 7674737338654227218470) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335435) (lf 3219847) (lf 1335435) (lf 1335435)) (node (lf 1368103) (lf 139646433148952) (lf 1368103) (lf 1368103)) (node (lf 120410416439491) (lf 1026930672914841672) (lf 120410416439491) (lf 120410416439491)) (node (lf 15973843120) (lf 891813890416492552) (lf 15973843120) (lf 15973843120))) (node (node (lf 81000834017446539126980612) (lf 1116978477548142603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4228243495) (lf 9150539909450900865052) (lf 4228243495) (lf 4228243495)) (node (lf 1531270608053633044) (lf 1026940568519524438) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 14093884496544902529086) (lf 891789699013197836) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14161240211) (lf 116557292929100) (lf 14161240211) (lf 14161240211)) (node (lf 69823350956063) (lf 119852807929896) (lf 69823350956063) (lf 69823350956063)) (node (lf 999920078253801626) (lf 1103478675795738646) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3244321) (lf 6494001601647080685604) (lf 3244321) (lf 3244321))) (node (node (lf 990878240020267148) (lf 1026906483658555416) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8412670170696942895236) (lf 1116987273641803820) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 131407143526599) (lf 7305541231908302716936) (lf 131407143526599) (lf 131407143526599)) (node (lf 3440973) (lf 8191264189316566958122) (lf 3440973) (lf 3440973)))) (node (node (node (lf 9463472261) (lf 85763786211335) (lf 9463472261) (lf 9463472261)) (node (lf 57727112241161) (lf 900805692213231644) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124496039062568972) (lf 1144024264971468872) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2007267) (lf 8191246156226359771144) (lf 2007267) (lf 2007267))) (node (node (lf 385055) (lf 126453166161960) (lf 385055) (lf 385055)) (node (lf 35737416605737) (lf 1035913683316555804) (lf 35737416605737) (lf 35737416605737)) (node (lf 52232775720983) (lf 1026940568922259546) (lf 52232775720983) (lf 52232775720983)) (node (lf 3260675) (lf 7453178241490100633620) (lf 3260675) (lf 3260675))) (node (node (lf 954848892909928580) (lf 116557561544788) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 2089151) (lf 1144040757645852712) (lf 2089151) (lf 2089151)) (node (lf 140202699612319) (lf 1103489671851704356) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391789) (lf 7453340379872779288612) (lf 3391789) (lf 3391789))) (node (node (lf 10671579287) (lf 139646432772120) (lf 10671579287) (lf 10671579287)) (node (lf 1035937878814244998) (lf 1035933474257207360) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500755017) (lf 6272568599774962565128) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490135) (lf 114361558171728) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1122439) (lf 9328754712) (lf 1122439) (lf 1122439)) (node (lf 11745452195) (lf 774704904928591900) (lf 11745452195) (lf 11745452195)) (node (lf 16040730831) (lf 1035947767908483148) (lf 16040730831) (lf 16040730831)) (node (lf 17114800375) (lf 6124985642184786214924) (lf 17114800375) (lf 17114800375))) (node (node (lf 1695903) (lf 1035922481624170540) (lf 1695903) (lf 1695903)) (node (lf 20669939732) (lf 1144008871808172072) (lf 20669939732) (lf 20669939732)) (node (lf 66526426882073) (lf 1103463281693196296) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244301) (lf 891794097059708948) (lf 3244301) (lf 3244301))) (node (node (lf 48929945346057) (lf 1035947770123173978) (lf 48929945346057) (lf 48929945346057)) (node (lf 5033730115) (lf 9150485875051465343020) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 1103500667773452336) (lf 7181492323) (lf 7181492323)) (node (lf 3162431) (lf 765703203097755686) (lf 3162431) (lf 3162431))) (node (node (lf 532505) (lf 105560230330392) (lf 532505) (lf 532505)) (node (lf 44535120437257) (lf 1144019866924793920) (lf 44535120437257) (lf 44535120437257)) (node (lf 109412288167125515646877738) (lf 693629116385280008) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506533) (lf 7969930297422576746566) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 548883) (lf 548883)) (node (lf 55528357437477) (lf 116554004594712) (lf 55528357437477) (lf 55528357437477)) (node (lf 936859236700815496) (lf 1035937872303718472) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 17114718439) (lf 7231889363602151653384) (lf 17114718439) (lf 17114718439))) (node (node (lf 221195) (lf 85771235721244) (lf 221195) (lf 221195)) (node (lf 8707655931444491223180) (lf 85767678951452) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107619411) (lf 981901274113589332) (lf 6107619411) (lf 6107619411)) (node (lf 1007725) (lf 6272631652368769122316) (lf 1007725) (lf 1007725))) (node (node (lf 936845489248239752) (lf 109960223096904) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12752224426) (lf 5771984936) (lf 12752224426) (lf 12752224426)) (node (lf 12765696389844703002650) (lf 1103472078591655956) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326231) (lf 7231889373497756303386) (lf 3326231) (lf 3326231))) (node (node (lf 1946378261) (lf 139646433312779) (lf 1946378261) (lf 1946378261)) (node (lf 97926681079912863791333380) (lf 1116987273641639980) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1099008066820260004) (lf 134703462809670) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3293511) (lf 936839988938145830) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597603) (lf 3441021) (lf 1597603) (lf 1597603)) (node (lf 88859811084653856798556166) (lf 1144034160575987736) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 119860392116362) (lf 1144024264971305032) (lf 119860392116362) (lf 119860392116362)) (node (lf 1007735) (lf 101164197412872) (lf 1007735) (lf 1007735))) (node (node (lf 6346382602072256233604) (lf 94567328481320) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11879702695) (lf 85769021210652) (lf 11879702695) (lf 11879702695)) (node (lf 119311307530389) (lf 1144034160575987798) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310257855) (lf 8781559983183671934988) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1946361877) (lf 126450682920971) (lf 1946361877) (lf 1946361877)) (node (lf 1432213954964602910) (lf 136347495612456) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 14832853149) (lf 134700241584150) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 8191102056431446442020) (lf 3227943) (lf 3227943))) (node (node (lf 990895282651824268) (lf 1144000075715018776) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 47833655337027) (lf 7822320312737077985344) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941351) (lf 6272559592575707807752) (lf 135805726941351) (lf 135805726941351)) (node (lf 3178833) (lf 7674737344151785357360) (lf 3178833) (lf 3178833)))) (node (node (node (lf 10000375941) (lf 2684551175) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128457) (lf 1026906483658653724) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465223) (lf 1026937269984591948) (lf 5436465223) (lf 5436465223)) (node (lf 1859795) (lf 8191264170624869285896) (lf 1859795) (lf 1859795))) (node (node (lf 1187979) (lf 864785695783780396) (lf 1187979) (lf 1187979)) (node (lf 11215908654132681342992) (lf 1144000075715657756) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65426780905495) (lf 9371981937213971415130) (lf 65426780905495) (lf 65426780905495)) (node (lf 3416479) (lf 7453223277486374420500) (lf 3416479) (lf 3416479))) (node (node (lf 47830836387863) (lf 1144030862645379156) (lf 47830836387863) (lf 47830836387863)) (node (lf 17114325151) (lf 864785691555921964) (lf 17114325151) (lf 17114325151)) (node (lf 1144036915530023070) (lf 1103503965503078436) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3522861) (lf 8781532974780047196196) (lf 3522861) (lf 3522861))) (node (node (lf 14966579351) (lf 94563771711512) (lf 14966579351) (lf 14966579351)) (node (lf 44535120453701) (lf 954868679890862144) (lf 44535120453701) (lf 44535120453701)) (node (lf 66527500738601) (lf 7305586267904576503816) (lf 66527500738601) (lf 66527500738601)) (node (lf 3473755) (lf 7674737355146901635140) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1122313) (lf 9328836632) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 864776895462899740) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972615) (lf 1035953265466703948) (lf 14966972615) (lf 14966972615)) (node (lf 2089207) (lf 7010429357724455305228) (lf 2089207) (lf 2089207))) (node (node (lf 1140957193) (lf 1116987274916986924) (lf 1140957193) (lf 1140957193)) (node (lf 12819308695) (lf 105558888153128) (lf 12819308695) (lf 12819308695)) (node (lf 66526426865737) (lf 1103496267042521096) (lf 66526426865737) (lf 66526426865737)) (node (lf 3162383) (lf 6125012669280108625942) (lf 3162383) (lf 3162383))) (node (node (lf 5972893705) (lf 119856096428122) (lf 5972893705) (lf 5972893705)) (node (lf 14161584323) (lf 1026915279751970860) (lf 14161584323) (lf 14161584323)) (node (lf 15504007363) (lf 134703731900490) (lf 15504007363) (lf 15504007363)) (node (lf 3350935) (lf 792724800862027814) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 954873077803057176) (lf 2617548835) (lf 2617548835)) (node (lf 57730333810761) (lf 9150566950839874437184) (lf 57730333810761) (lf 57730333810761)) (node (lf 7315742797) (lf 7305649318299359805448) (lf 7315742797) (lf 7315742797)) (node (lf 3457383) (lf 8191327255104513048646) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 1138821) (lf 1138821)) (node (lf 125905692565667) (lf 116555346771992) (lf 125905692565667) (lf 125905692565667)) (node (lf 1663051) (lf 954873077937373256) (lf 1663051) (lf 1663051)) (node (lf 17114718383) (lf 765686710423339016) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269899) (lf 85771235803164) (lf 1269899) (lf 1269899)) (node (lf 1433647) (lf 85769021128732) (lf 1433647) (lf 1433647)) (node (lf 14295916691) (lf 1026937270387376212) (lf 14295916691) (lf 14295916691)) (node (lf 2007229) (lf 828753600296828940) (lf 2007229) (lf 2007229))) (node (node (lf 3422724115) (lf 109960223178824) (lf 3422724115) (lf 3422724115)) (node (lf 12752076954) (lf 139646433067048) (lf 12752076954) (lf 12752076954)) (node (lf 122610379350171) (lf 1103486372243030036) (lf 122610379350171) (lf 122610379350171)) (node (lf 3277083) (lf 7453277323980437848090) (lf 3277083) (lf 3277083))) (node (node (lf 1279038238836817932) (lf 85764591550488) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182403) (lf 981879283881033772) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 1103503968992739416) (lf 1892455) (lf 1892455)) (node (lf 3162443) (lf 7305703380186586021930) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1409359877) (lf 3359103) (lf 1409359877) (lf 1409359877)) (node (lf 15503515811) (lf 1144039658134208536) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921869) (lf 9371927884122838220872) (lf 44535388921869) (lf 44535388921869)) (node (lf 1007715) (lf 7674728314962298044424) (lf 1007715) (lf 1007715))) (node (node (lf 774704907278172292) (lf 5100601355) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819226795) (lf 8486484144393913319452) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 1144039658134208598) (lf 119311307415701) (lf 119311307415701)) (node (lf 140204243140798) (lf 7674521155976508391444) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 5704425477) (lf 136347495530507) (lf 5704425477) (lf 5704425477)) (node (lf 17114341567) (lf 119853881704488) (lf 17114341567) (lf 17114341567)) (node (lf 6376087639) (lf 1103492969715548186) (lf 6376087639) (lf 6376087639)) (node (lf 3375401) (lf 7674611236765148987428) (lf 3375401) (lf 3375401))) (node (node (lf 516127) (lf 5100601368) (lf 516127) (lf 516127)) (node (lf 98531217821732469624815622) (lf 8486403099391829803072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1108016365720846502) (lf 7453151213295266594824) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3375445) (lf 107764488405060) (lf 3375445) (lf 3375445)))) (node (node (node (lf 13221666949) (lf 94567060045848) (lf 13221666949) (lf 13221666949)) (node (lf 1400875) (lf 1144000075715117084) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 1144030862041055308) (lf 6375989323) (lf 6375989323)) (node (lf 2007253) (lf 936823496263729160) (lf 2007253) (lf 2007253))) (node (node (lf 1695889) (lf 94567328743468) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 94563100622888) (lf 106114751766673) (lf 106114751766673)) (node (lf 5973401685) (lf 9150621013826612281444) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 7453232284685629177876) (lf 3178761) (lf 3178761))) (node (node (lf 10256777031044682629126) (lf 7114244107) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106115691389105) (lf 9150449846254446313516) (lf 106115691389105) (lf 106115691389105)) (node (lf 778329) (lf 101166210834470) (lf 778329) (lf 778329)) (node (lf 3309873) (lf 891802893152731172) (lf 3309873) (lf 3309873))) (node (node (lf 253977) (lf 1116987273641295896) (lf 253977) (lf 253977)) (node (lf 48933703852103) (lf 954868681233039424) (lf 48933703852103) (lf 48933703852103)) (node (lf 13282128667113555558440) (lf 8191029983444245594120) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408225) (lf 909834883848290372) (lf 3408225) (lf 3408225)))) (node (node (node (lf 79791760605864921497911300) (lf 126452897726488) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11068532859376786292748) (lf 8486367050803601473564) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1712209) (lf 126450951569484) (lf 1712209) (lf 1712209)) (node (lf 206716307161192) (lf 7674512144379207122956) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 139273) (lf 105562176667712) (lf 139273) (lf 139273)) (node (lf 12819161239) (lf 105560230330408) (lf 12819161239) (lf 12819161239)) (node (lf 8120901657) (lf 666609718919331852) (lf 8120901657) (lf 8120901657)) (node (lf 3293455) (lf 101165136936982) (lf 3293455) (lf 3293455))) (node (node (lf 10404368998033204142090) (lf 1144034160575987723) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 15235342531) (lf 1144008871808434220) (lf 15235342531) (lf 15235342531)) (node (lf 59930430971973) (lf 16443179112) (lf 59930430971973) (lf 59930430971973)) (node (lf 3473729) (lf 909828290939273254) (lf 3473729) (lf 3473729))) (node (node (lf 6644097059) (lf 1035937872303685656) (lf 6644097059) (lf 6644097059)) (node (lf 99135754527527676485877828) (lf 9150611986836148224064) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7315497005) (lf 738665112659066888) (lf 7315497005) (lf 7315497005)) (node (lf 3342697) (lf 1071965570348154950) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 999917871512141912) (lf 286725)) (node (lf 15235080355) (lf 5771984920) (lf 15235080355) (lf 15235080355)) (node (lf 114912455614601) (lf 1116998268758081600) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826438324327) (lf 7305658325498614562824) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 900799099506311300) (lf 136348502523928) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 95119232770189) (lf 7822320292945868685340) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399313) (lf 1144050653250650188) (lf 14027399313) (lf 14027399313)) (node (lf 136905708437688) (lf 6272586616372495335436) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 5436219409) (lf 1035933474257109003) (lf 5436219409) (lf 5436219409)) (node (lf 135252682408086) (lf 109956934729768) (lf 135252682408086) (lf 135252682408086)) (node (lf 16644776148) (lf 1103489670241091596) (lf 16644776148) (lf 16644776148)) (node (lf 3277077) (lf 972859989864153110) (lf 3277077) (lf 3277077))) (node (node (lf 120407060603027) (lf 1144039658134208523) (lf 120407060603027) (lf 120407060603027)) (node (lf 55531042021443) (lf 954857686116761644) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134568226422340206628) (lf 1103490773510832196) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3227973) (lf 1071957877524906022) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1335431) (lf 3506553) (lf 1335431) (lf 1335431)) (node (lf 125355399856260) (lf 126450683002904) (lf 125355399856260) (lf 125355399856260)) (node (lf 99739700883462732043010058) (lf 9150539933640156676168) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040730801) (lf 8191147077034557440008) (lf 16040730801) (lf 16040730801))) (node (node (lf 42334217805837) (lf 1035913685531148316) (lf 42334217805837) (lf 42334217805837)) (node (lf 3154468903) (lf 8412670146501176623132) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1117009263874359380) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089087) (lf 101164465848332) (lf 2089087) (lf 2089087))) (node (node (lf 14161191059) (lf 109958276907019) (lf 14161191059) (lf 14161191059)) (node (lf 12953559197) (lf 116555346772008) (lf 12953559197) (lf 12953559197)) (node (lf 120410684874907) (lf 972858891627593748) (lf 120410684874907) (lf 120410684874907)) (node (lf 3490077) (lf 882790196339834906) (lf 3490077) (lf 3490077))) (node (node (lf 103914386137229) (lf 954848888546885656) (lf 103914386137229) (lf 103914386137229)) (node (lf 1026937276696404162) (lf 9150611975841031946284) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 61029808136231) (lf 5534653800828964536328) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342667) (lf 7674737340853250474026) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 3539327) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 1144050653250650136) (lf 57727112241189) (lf 57727112241189)) (node (lf 44535388872717) (lf 9150620998433449492552) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 7453376393276635529224) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 125351036780555) (lf 385035) (lf 385035)) (node (lf 1450033) (lf 1026906484061798428) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 139646433312854) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3195139) (lf 828747003763834900) (lf 3195139) (lf 3195139))) (node (node (lf 954848892909928580) (lf 1026937269984591883) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117023) (lf 1144039658134208552) (lf 140200686117023) (lf 140200686117023)) (node (lf 8523603999) (lf 1103478676735262756) (lf 8523603999) (lf 8523603999)) (node (lf 3244331) (lf 792723701350400036) (lf 3244331) (lf 3244331))) (node (node (lf 4228112407) (lf 126450682626072) (lf 4228112407) (lf 4228112407)) (node (lf 127007486173379) (lf 105558888251456) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500755045) (lf 5682272789415183171592) (lf 66527500755045) (lf 66527500755045)) (node (lf 3539285) (lf 972888582535184458) (lf 3539285) (lf 3539285)))) (node (node (node (lf 188423) (lf 109960223064088) (lf 188423) (lf 188423)) (node (lf 10994736874783047434250) (lf 774704903586414620) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 14027448523) (lf 136347495612492) (lf 14027448523) (lf 14027448523)) (node (lf 8523800679) (lf 5534689831825006821388) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433735) (lf 1026915279751708683) (lf 1433735) (lf 1433735)) (node (lf 417827) (lf 1035922479140667432) (lf 417827) (lf 417827)) (node (lf 8120901719) (lf 1144040757645885542) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 7674728321559367811092) (lf 3326217) (lf 3326217))) (node (node (lf 48929945346069) (lf 139647037456470) (lf 48929945346069) (lf 48929945346069)) (node (lf 106115490054320) (lf 8412616112101741101100) (lf 106115490054320) (lf 106115490054320)) (node (lf 6913040483) (lf 134701583761450) (lf 6913040483) (lf 6913040483)) (node (lf 3473717) (lf 999889284209819684) (lf 3473717) (lf 3473717))) (node (node (lf 237585) (lf 981890277923356696) (lf 237585) (lf 237585)) (node (lf 57729259986953) (lf 1035933474257289280) (lf 57729259986953) (lf 57729259986953)) (node (lf 109412288176133265261609034) (lf 7305604282303086018568) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3391845) (lf 999906876395864132) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 3020202019) (lf 7114162200) (lf 3020202019) (lf 3020202019)) (node (lf 119310502109321) (lf 109956934762568) (lf 119310502109321) (lf 119310502109321)) (node (lf 13503516619794991923246) (lf 747672311913824264) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 109960827576452) (lf 85771235426332) (lf 109960827576452) (lf 109960827576452)) (node (lf 130304007577741) (lf 9150485866255372320796) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107603027) (lf 116555346788436) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 7453178237092054122508) (lf 1040507) (lf 1040507))) (node (node (lf 11879456905) (lf 1116998268757737483) (lf 11879456905) (lf 11879456905)) (node (lf 16644571321) (lf 1117002666804314152) (lf 16644571321) (lf 16644571321)) (node (lf 1794139) (lf 1103512759985618956) (lf 1794139) (lf 1794139)) (node (lf 3227927) (lf 828753601236353050) (lf 3227927) (lf 3227927))) (node (node (lf 14698111123) (lf 1144040757645852683) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 1026915279752052780) (lf 55531042086981) (lf 55531042086981)) (node (lf 125909316706469) (lf 134703328591940) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211591) (lf 7969885243834116915238) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597579) (lf 3375485) (lf 1597579) (lf 1597579)) (node (lf 56627600613411) (lf 1026940568519524376) (lf 56627600613411) (lf 56627600613411)) (node (lf 981897982089117834) (lf 1035937872303800392) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 130857723101360) (lf 909828288926007304) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 86321394720901) (lf 1116978478823964700) (lf 86321394720901) (lf 86321394720901)) (node (lf 7449468967) (lf 9371900838335818137628) (lf 7449468967) (lf 7449468967)) (node (lf 1531272257522401300) (lf 1035947767908483158) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 14093884496544902398014) (lf 7674755338759085572108) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 945840594210685075) (lf 116557561364556) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 1432179870104141854) (lf 125351037157416) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 990912328639266970) (lf 134702523662358) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3277089) (lf 828753601907441700) (lf 3277089) (lf 3277089))) (node (node (lf 990895282651873428) (lf 1035913683047514136) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 1026937276495052932) (lf 1144008871808679980) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131407143526567) (lf 5534689829625983565832) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457357) (lf 909820590197129258) (lf 3457357) (lf 3457357)))) (node (node (node (lf 10000343173) (lf 85770966892568) (lf 10000343173) (lf 10000343173)) (node (lf 26940786647049) (lf 954848888546983964) (lf 26940786647049) (lf 26940786647049)) (node (lf 12249124497688531337228) (lf 9372062992111659581512) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 2007251) (lf 891787499989942280) (lf 2007251) (lf 2007251))) (node (node (lf 647199) (lf 136348502523944) (lf 647199) (lf 647199)) (node (lf 35737416605713) (lf 9150620974244193681436) (lf 35737416605713) (lf 35737416605713)) (node (lf 48934106488855) (lf 9150612001129799385178) (lf 48934106488855) (lf 48934106488855)) (node (lf 3293443) (lf 7969687075554907602964) (lf 3293443) (lf 3293443))) (node (node (lf 116558702747780) (lf 1117009263874179083) (lf 116558702747780) (lf 116558702747780)) (node (lf 17114325167) (lf 136347495776296) (lf 17114325167) (lf 17114325167)) (node (lf 139652943790286) (lf 1103490771363348516) (lf 139652943790286) (lf 139652943790286)) (node (lf 3440941) (lf 7305793448880598712356) (lf 3440941) (lf 3440941))) (node (node (lf 12819095707) (lf 864785690750451736) (lf 12819095707) (lf 12819095707)) (node (lf 1035941177416278150) (lf 105560230428736) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 66527500754985) (lf 6493929528659879837704) (lf 66527500754985) (lf 66527500754985)) (node (lf 3359067) (lf 999917876880851032) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1237127) (lf 116557292929048) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 9150359765465805717532) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 13893198023) (lf 119853881704524) (lf 13893198023) (lf 13893198023)) (node (lf 16712130791) (lf 6272559594774731063308) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695919) (lf 94565113888779) (lf 1695919) (lf 1695919)) (node (lf 169328146415636) (lf 900825483422728232) (lf 169328146415636) (lf 169328146415636)) (node (lf 5973385289) (lf 1103472077786349576) (lf 5973385289) (lf 5973385289)) (node (lf 3260685) (lf 7674755343157132083220) (lf 3260685) (lf 3260685))) (node (node (lf 1677893641) (lf 1035947767908483083) (lf 1677893641) (lf 1677893641)) (node (lf 5033746499) (lf 954857684640301100) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 1103503966308384816) (lf 15504023779) (lf 15504023779)) (node (lf 3244351) (lf 828759099599880230) (lf 3244351) (lf 3244351))) (node (node (lf 532497) (lf 1116998268757737496) (lf 532497) (lf 532497)) (node (lf 57730333745221) (lf 8412697187890150195264) (lf 57730333745221) (lf 57730333745221)) (node (lf 109412288176132714901618730) (lf 6125057697579801018376) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3539301) (lf 8191291226307494019142) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 6778331173) (lf 981901273039798296) (lf 6778331173) (lf 6778331173)) (node (lf 972888033719779464) (lf 109958276939848) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040911055) (lf 7305676339897124077576) (lf 16040911055) (lf 16040911055))) (node (node (lf 352267) (lf 954848891969896476) (lf 352267) (lf 352267)) (node (lf 8707709976289488486540) (lf 981870486714155036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839151123) (lf 9150566961834990714964) (lf 5839151123) (lf 5839151123)) (node (lf 25502367852) (lf 6493992581253686394892) (lf 25502367852) (lf 25502367852))) (node (node (lf 1204243) (lf 109960491532360) (lf 1204243) (lf 1204243)) (node (lf 12752224410) (lf 125351037075496) (lf 12752224410) (lf 12752224410)) (node (lf 12765696389844702937114) (lf 738671711003901972) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3162395) (lf 7305676349792728727578) (lf 3162395) (lf 3162395))) (node (node (lf 1946378253) (lf 1144050653854679160) (lf 1946378253) (lf 1946378253)) (node (lf 97926681115941660810297348) (lf 1144008871808516140) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1099004218327990436) (lf 1103512763877933126) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3342663) (lf 8191327237512327004198) (lf 3342663) (lf 3342663)))) (node (node (node (lf 7158066364012550996100) (lf 3473789) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144904496058220550) (lf 1035953265466703896) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 981897982089117834) (lf 8412697192288196706376) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 974947) (lf 1071957875511640072) (lf 974947) (lf 974947))) (node (node (lf 702640716170477700) (lf 105562176487464) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12819243183) (lf 1116978477548617756) (lf 12819243183) (lf 12819243183)) (node (lf 117112149942421) (lf 1035953265466703958) (lf 117112149942421) (lf 117112149942421)) (node (lf 140203773386943) (lf 972854492306014220) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5704458261) (lf 7114162187) (lf 5704458261) (lf 5704458261)) (node (lf 1581247) (lf 139646433148968) (lf 1581247) (lf 1581247)) (node (lf 14832803997) (lf 1103475377529241626) (lf 14832803997) (lf 14832803997)) (node (lf 3260711) (lf 747687705076613156) (lf 3260711) (lf 3260711))) (node (node (lf 1302559) (lf 94560953106456) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 900825484362317888) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143297191) (lf 828743704423596040) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211601) (lf 891809490222497840) (lf 3211601) (lf 3211601)))) (node (node (node (lf 11074117765) (lf 9060024344) (lf 11074117765) (lf 11074117765)) (node (lf 10920688686960707141640) (lf 1035913683047612444) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 6376005711) (lf 1035944469373550668) (lf 6376005711) (lf 6376005711)) (node (lf 135256306630866) (lf 909801898499457032) (lf 135256306630866) (lf 135256306630866))) (node (node (lf 1187975) (lf 900814488306286603) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681310224) (lf 9372062967922403770396) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511432038939215151174) (lf 1117012562409242714) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3449251) (lf 7674584206371291693076) (lf 3449251) (lf 3449251))) (node (node (lf 10256524826167014998022) (lf 1144030862041055243) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1581121) (lf 7822284272944942678060) (lf 1581121) (lf 1581121)) (node (lf 139652943691934) (lf 134701181108260) (lf 139652943691934) (lf 139652943691934)) (node (lf 3178801) (lf 7674737337554715590692) (lf 3178801) (lf 3178801))) (node (node (lf 14966841503) (lf 981879282806915096) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 8043735284817523802176) (lf 48933166964805) (lf 48933166964805)) (node (lf 57731139051561) (lf 7453160220494521352200) (lf 57731139051561) (lf 57731139051561)) (node (lf 3490139) (lf 8191246189211708604484) (lf 3490139) (lf 3490139)))) (node (node (node (lf 40134926082057) (lf 119855827861528) (lf 40134926082057) (lf 40134926082057)) (node (lf 24741897609229) (lf 7822284264148849655836) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040714439) (lf 125351439925324) (lf 16040714439) (lf 16040714439)) (node (lf 2023655) (lf 7231790286609372577804) (lf 2023655) (lf 2023655))) (node (node (lf 139277) (lf 900825487650652224) (lf 139277) (lf 139277)) (node (lf 16577454265) (lf 981890277923356712) (lf 16577454265) (lf 16577454265)) (node (lf 66526426865689) (lf 1103500665089097736) (lf 66526426865689) (lf 66526426865689)) (node (lf 3211535) (lf 828753600967917590) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 1117012562409111563) (lf 1269787) (lf 1269787)) (node (lf 15235326147) (lf 1035922479140929580) (lf 15235326147) (lf 15235326147)) (node (lf 15504007331) (lf 134704134553680) (lf 15504007331) (lf 15504007331)) (node (lf 3375425) (lf 855785095410728998) (lf 3375425) (lf 3375425))) (node (node (lf 2885984291) (lf 109956934729752) (lf 2885984291) (lf 2885984291)) (node (lf 48933703852041) (lf 9371927879724791709760) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742765) (lf 7453223270889304653832) (lf 7315742765) (lf 7315742765)) (node (lf 3178857) (lf 972886378143219782) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 1204357) (lf 1204357)) (node (lf 125905692565637) (lf 1117009263874179096) (lf 125905692565637) (lf 125905692565637)) (node (lf 50033081294923) (lf 8043735289215570313288) (lf 50033081294923) (lf 50033081294923)) (node (lf 140203773452495) (lf 828759097586614280) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 1400971) (lf 981870490002604060) (lf 1400971) (lf 1400971)) (node (lf 3288719403) (lf 1116978477548535836) (lf 3288719403) (lf 3288719403)) (node (lf 14698569923) (lf 9150611997831264501844) (lf 14698569923) (lf 14698569923)) (node (lf 1941725) (lf 7453232280287582666764) (lf 1941725) (lf 1941725))) (node (node (lf 5570207763) (lf 109960491614280) (lf 5570207763) (lf 5570207763)) (node (lf 1581245) (lf 116554004594728) (lf 1581245) (lf 1581245)) (node (lf 121510733373595) (lf 1103489670777962516) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293467) (lf 972878684917268506) (lf 3293467) (lf 3293467))) (node (node (lf 86322065875085) (lf 774704900767711256) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 9150566939844758159404) (lf 125908377215173) (lf 125908377215173)) (node (lf 61029942616135) (lf 134704670769240) (lf 61029942616135) (lf 61029942616135)) (node (lf 3195211) (lf 7453277332776530870314) (lf 3195211) (lf 3195211)))) (node (node (node (lf 2483101701) (lf 3383707) (lf 2483101701) (lf 2483101701)) (node (lf 15503581351) (lf 1117019159478976536) (lf 15503581351) (lf 15503581351)) (node (lf 59928551710789) (lf 8486529204579442917448) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007699) (lf 7969876220142187741192) (lf 1007699) (lf 1007699))) (node (node (lf 139275) (lf 116553870016523) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 981870487788011548) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 126450951569494) (lf 121510330671253) (lf 121510330671253)) (node (lf 140203706269886) (lf 7969669061156398088212) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 83418980732527781374738436) (lf 136348770959436) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953575599) (lf 1117012562409111592) (lf 12953575599) (lf 12953575599)) (node (lf 8523604059) (lf 1103500666297057306) (lf 8523604059) (lf 8523604059)) (node (lf 3408169) (lf 8191120070829955956772) (lf 3408169) (lf 3408169))) (node (node (lf 778271) (lf 116553870016536) (lf 778271) (lf 778271)) (node (lf 98531217821735768226848774) (lf 900825485704495168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071983720075411622) (lf 7674512142180183867400) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3391829) (lf 936857586492899398) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221798021) (lf 94560952975371) (lf 13221798021) (lf 13221798021)) (node (lf 25841543503907) (lf 7084324429206577840156) (lf 25841543503907) (lf 25841543503907)) (node (lf 7449731147) (lf 119852807929932) (lf 7449731147) (lf 7449731147)) (node (lf 2023543) (lf 8191327221019652587528) (lf 2023543) (lf 2023543))) (node (node (lf 1302667) (lf 954857684640038923) (lf 1302667) (lf 1302667)) (node (lf 12953460909) (lf 954857684640038952) (lf 12953460909) (lf 12953460909)) (node (lf 48934106603593) (lf 9371981942711529554020) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211529) (lf 7674611227969055965204) (lf 3211529) (lf 3211529))) (node (node (lf 10671546515) (lf 136348502523990) (lf 10671546515) (lf 10671546515)) (node (lf 106115557171377) (lf 900814488574951468) (lf 106115557171377) (lf 106115557171377)) (node (lf 778321) (lf 1103490771497566246) (lf 778321) (lf 778321)) (node (lf 3326257) (lf 7674755351953225105444) (lf 3326257) (lf 3326257))) (node (node (lf 532511) (lf 900825483422728216) (lf 532511) (lf 532511)) (node (lf 57729796874311) (lf 9150539929242110165056) (lf 57729796874311) (lf 57729796874311)) (node (lf 13282196222757367775272) (lf 675614717875765256) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3440993) (lf 7969930296323065118788) (lf 3440993) (lf 3440993)))) (node (node (node (lf 79791760605869319544422404) (lf 126450682494987) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11068532857727317475340) (lf 864776897476165660) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436465229) (lf 1117019159478976588) (lf 5436465229) (lf 5436465229)) (node (lf 206716307161176) (lf 7969660049559096819724) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 3288473609) (lf 105558888153099) (lf 3288473609) (lf 3288473609)) (node (lf 16577454231) (lf 1116998268757737512) (lf 16577454231) (lf 16577454231)) (node (lf 66526426767385) (lf 1103466580496564236) (lf 66526426767385) (lf 66526426767385)) (node (lf 3326223) (lf 7674737329858134196246) (lf 3326223) (lf 3326223))) (node (node (lf 10404368998033136959498) (lf 1035953265466703883) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161633475) (lf 954857684774584364) (lf 14161633475) (lf 14161633475)) (node (lf 59930430971941) (lf 1103489673596534846) (lf 59930430971941) (lf 59930430971941)) (node (lf 3522881) (lf 936849888703545382) (lf 3522881) (lf 3522881))) (node (node (lf 11208532131) (lf 109958276907032) (lf 11208532131) (lf 11208532131)) (node (lf 114912455614661) (lf 9371972915721065496640) (lf 114912455614661) (lf 114912455614661)) (node (lf 1941733) (lf 8781388844198808289288) (lf 1941733) (lf 1941733)) (node (lf 3359083) (lf 936859780147445834) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 548869) (lf 3539307) (lf 1071978764487688286) (lf 548869)) (node (lf 15235113123) (lf 119852807847960) (lf 15235113123) (lf 15235113123)) (node (lf 119310502125705) (lf 1144019866924957760) (lf 119310502125705) (lf 119310502125705)) (node (lf 61030076833839) (lf 7453232278088559411208) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 900799099506311300) (lf 136347495104523) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125901) (lf 900805693153017884) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912791167120) (lf 981901273039814740) (lf 114912791167120) (lf 114912791167120)) (node (lf 1121531563521802424) (lf 828747003226963980) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9731940489) (lf 105560230330379) (lf 9731940489) (lf 9731940489)) (node (lf 135252279607446) (lf 1026930672914726952) (lf 135252279607446) (lf 135252279607446)) (node (lf 136354006204616) (lf 1103492968776024076) (lf 136354006204616) (lf 136354006204616)) (node (lf 3326229) (lf 999881587628425238) (lf 3326229) (lf 3326229))) (node (node (lf 14698127515) (lf 126450951569419) (lf 14698127515) (lf 14698127515)) (node (lf 46734412161093) (lf 9150539918246993887276) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134550210374361710628) (lf 1103496271069052996) (lf 13134550210374361710628) (lf 13134550210374361710628)) (node (lf 3260741) (lf 7453340380972290916390) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1597575) (lf 3539321) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 7114244120) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291179273090748661770) (lf 9371900862525073948744) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15906513073) (lf 792708308187611144) (lf 15906513073) (lf 15906513073))) (node (node (lf 80999653353768227677749252) (lf 85769020735499) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243499) (lf 8486457122796149047324) (lf 4228243499) (lf 4228243499)) (node (lf 1531272257522516036) (lf 1144030862041235540) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 69826438225983) (lf 7453340366678639755276) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10403111059) (lf 1144024265575612488) (lf 10403111059) (lf 10403111059)) (node (lf 12684992669) (lf 1117009263874179112) (lf 12684992669) (lf 12684992669)) (node (lf 999920078253867210) (lf 1103503964429336596) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3522845) (lf 7674737332057157451802) (lf 3522845) (lf 3522845))) (node (node (lf 121506572181645) (lf 85767678558232) (lf 121506572181645) (lf 121506572181645)) (node (lf 954873085387358340) (lf 9371972904725949218860) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 108203214782563847118798918) (lf 5682227753418909384712) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375437) (lf 891806191687614506) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630683653) (lf 85771235328007) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 774704900767809564) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249124497688531386436) (lf 9371981927318366765128) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13651140118577370775602) (lf 7674737322161552801800) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 647179) (lf 125353654517800) (lf 647179) (lf 647179)) (node (lf 35737416622125) (lf 9150611967044938924060) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834291348) (lf 1144050653250650198) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3227907) (lf 7231817312605183361044) (lf 3227907) (lf 3227907))) (node (node (lf 116558702747794) (lf 1026937272601968724) (lf 116558702747794) (lf 116558702747794)) (node (lf 1564847) (lf 126450951569448) (lf 1564847) (lf 1564847)) (node (lf 69825364451415) (lf 134702523777060) (lf 69825364451415) (lf 69825364451415)) (node (lf 3309867) (lf 8781442902787499622436) (lf 3309867) (lf 3309867))) (node (node (lf 6375596055) (lf 7113867288) (lf 6375596055) (lf 6375596055)) (node (lf 927851487757353094) (lf 981890277923455040) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 57731273498697) (lf 6051207670890045292552) (lf 57731273498697) (lf 57731273498697)) (node (lf 3359063) (lf 111063023288394) (lf 3359063) (lf 3359063)))) (node (node (node (lf 319495) (lf 109960491499544) (lf 319495) (lf 319495)) (node (lf 11745468587) (lf 8412490002516081475612) (lf 11745468587) (lf 11745468587)) (node (lf 14027448519) (lf 139646433149004) (lf 14027448519) (lf 14027448519)) (node (lf 8523800663) (lf 5682263784414951669772) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695879) (lf 1026915282369413164) (lf 1695879) (lf 1695879)) (node (lf 417811) (lf 94565113888808) (lf 417811) (lf 417811)) (node (lf 5973401625) (lf 9372063008604333998182) (lf 5973401625) (lf 5973401625)) (node (lf 3178765) (lf 7674737328758622568468) (lf 3178765) (lf 3178765))) (node (node (lf 1677910025) (lf 139646433148939) (lf 1677910025) (lf 1677910025)) (node (lf 1597507) (lf 8486403088396713525292) (lf 1597507) (lf 1597507)) (node (lf 7181475939) (lf 1103486374122078256) (lf 7181475939) (lf 7181475939)) (node (lf 3506485) (lf 1071946878650482724) (lf 3506485) (lf 3506485))) (node (node (lf 532509) (lf 1026926274868150296) (lf 532509) (lf 532509)) (node (lf 48933703852101) (lf 105560230510656) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176133265261609002) (lf 7674539163777948139528) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424613) (lf 1071964470836527172) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548875) (lf 3309935) (lf 548875) (lf 548875)) (node (lf 6778298403) (lf 136347495530520) (lf 6778298403) (lf 6778298403)) (node (lf 119311039013001) (lf 981894675969966152) (lf 119311039013001) (lf 119311039013001)) (node (lf 13503584176538449985582) (lf 8781397851398063046664) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1138699) (lf 864776894657298443) (lf 1138699) (lf 1138699)) (node (lf 6936768500368374268044) (lf 9371846795140289593372) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 5704933443) (lf 1117009263874195540) (lf 5704933443) (lf 5704933443)) (node (lf 1007723) (lf 7969687071156861091852) (lf 1007723) (lf 1007723))) (node (node (lf 14026940553) (lf 1116998270033264704) (lf 14026940553) (lf 14026940553)) (node (lf 12819341483) (lf 1144024264971190312) (lf 12819341483) (lf 12819341483)) (node (lf 52232909840411) (lf 1103464382010146836) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 7453232287984164061210) (lf 3277079) (lf 3277079))) (node (node (lf 8043492070650799079562) (lf 136347495776267) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 55531042021381) (lf 1035922479141011500) (lf 55531042021381) (lf 55531042021381)) (node (lf 130307497435301) (lf 1103496271203270726) (lf 130307497435301) (lf 130307497435301)) (node (lf 3227975) (lf 8191246172719034187814) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1335443) (lf 3391869) (lf 1335443) (lf 1335443)) (node (lf 56628003282983) (lf 119853881704472) (lf 56628003282983) (lf 56628003282983)) (node (lf 113263322349706) (lf 109958277021768) (lf 113263322349706) (lf 113263322349706)) (node (lf 15973613744) (lf 936849886690279432) (lf 15973613744) (lf 15973613744))) (node (node (lf 95118293082253) (lf 1144000076319801372) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449600047) (lf 981870486714236956) (lf 7449600047) (lf 7449600047)) (node (lf 121510599237843) (lf 119853881704534) (lf 121510599237843) (lf 121510599237843)) (node (lf 14093884496544365527102) (lf 8191264172823892541452) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1220629) (lf 119852807847947) (lf 1220629) (lf 1220629)) (node (lf 11732696719620923834398) (lf 126450683002920) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 999919527894007962) (lf 1103489670912180246) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3162407) (lf 7453232293481722200100) (lf 3162407) (lf 3162407))) (node (node (lf 990895282651873420) (lf 85769020735512) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 1026937276696404100) (lf 9372062976718496792620) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 127008828350631) (lf 5682263782215928414216) (lf 127008828350631) (lf 127008828350631)) (node (lf 3490125) (lf 101166881767472) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11074084997) (lf 85763786211339) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128485) (lf 85767678656540) (lf 57727649128485) (lf 57727649128485)) (node (lf 1695823) (lf 116554004594764) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 8781541966586139164680) (lf 2023651) (lf 2023651))) (node (node (lf 647215) (lf 136348770959400) (lf 647215) (lf 647215)) (node (lf 91880723694654925561987088) (lf 9371981903129110954012) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 47834326425623) (lf 9371972930014716657754) (lf 47834326425623) (lf 47834326425623)) (node (lf 3318163) (lf 693635713455046676) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 1117009265149542484) (lf 1237015) (lf 1237015)) (node (lf 17114325151) (lf 139646433312808) (lf 17114325151) (lf 17114325151)) (node (lf 122610177917086) (lf 1103492970386636836) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457325) (lf 7674728330355460833316) (lf 3457325) (lf 3457325))) (node (node (lf 14966579355) (lf 900814488306286616) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 1116998268757835840) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 57731273269289) (lf 828744803935240200) (lf 57731273269289) (lf 57731273269289)) (node (lf 3391835) (lf 118759604682840) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1368199) (lf 116557561364504) (lf 1368199) (lf 1368199)) (node (lf 1417261) (lf 9371720694350722990108) (lf 1417261) (lf 1417261)) (node (lf 14966972619) (lf 1117012562409111628) (lf 14966972619) (lf 14966972619)) (node (lf 2040055) (lf 6493920523659648335884) (lf 2040055) (lf 2040055))) (node (node (lf 7600842271574581133446) (lf 94567328989228) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 20669825044) (lf 105558217064488) (lf 20669825044) (lf 20669825044)) (node (lf 8120901717) (lf 134702523547656) (lf 8120901717) (lf 8120901717)) (node (lf 3293453) (lf 936830093333495828) (lf 3293453) (lf 3293453))) (node (node (lf 5972893717) (lf 119855827992666) (lf 5972893717) (lf 5972893717)) (node (lf 13356277955) (lf 94563771973676) (lf 13356277955) (lf 13356277955)) (node (lf 15369789635) (lf 134701986414640) (lf 15369789635) (lf 15369789635)) (node (lf 3277119) (lf 7305703377987562766374) (lf 3277119) (lf 3277119))) (node (node (lf 10625612833327407104016) (lf 1144019866924613656) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 48933166948361) (lf 8486484164185122619456) (lf 48933166948361) (lf 48933166948361)) (node (lf 1941613) (lf 6493992579054663139336) (lf 1941613) (lf 1941613)) (node (lf 3408231) (lf 936857581124190278) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506547) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 6778363941) (lf 1026937269984591896) (lf 6778363941) (lf 6778363941)) (node (lf 972891882211819656) (lf 1117002666804346952) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 16040911023) (lf 7453250292487068925960) (lf 16040911023) (lf 16040911023))) (node (node (lf 614411) (lf 954848892238331932) (lf 614411) (lf 614411)) (node (lf 8707709974640019669132) (lf 1026906483658948636) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14698586323) (lf 9371927890719907987540) (lf 14698586323) (lf 14698586323)) (node (lf 2007277) (lf 7453223273088327909388) (lf 2007277) (lf 2007277))) (node (node (lf 1543675923) (lf 954873077803057159) (lf 1543675923) (lf 1543675923)) (node (lf 104466222497946) (lf 126450682921000) (lf 104466222497946) (lf 104466222497946)) (node (lf 12765696388194831515674) (lf 1103473178103300116) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195163) (lf 7453250302382673575962) (lf 3195163) (lf 3195163))) (node (node (lf 15944730714125) (lf 1144050653250650123) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 8412697176895033917484) (lf 117111478853827) (lf 117111478853827)) (node (lf 9003074083391570215076) (lf 1103500669920936016) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457353) (lf 999890383721447462) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1089541) (lf 3506557) (lf 1089541) (lf 1089541)) (node (lf 10847144907794660253702) (lf 125351439925272) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 44535388921925) (lf 981894677043822664) (lf 44535388921925) (lf 44535388921925)) (node (lf 974931) (lf 7305793433487435923464) (lf 974931) (lf 974931))) (node (node (lf 774698310208405636) (lf 105562444922920) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16040468655) (lf 1144000075715493916) (lf 16040468655) (lf 16040468655)) (node (lf 121510599237829) (lf 125351439925334) (lf 121510599237829) (lf 121510599237829)) (node (lf 140204243271902) (lf 6124994653782087483412) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 1946329093) (lf 9329000524) (lf 1946329093) (lf 1946329093)) (node (lf 12953575599) (lf 1026940568519524392) (lf 12953575599) (lf 12953575599)) (node (lf 121510666338460) (lf 134702523695130) (lf 121510666338460) (lf 121510666338460)) (node (lf 3309863) (lf 7231889378995314442276) (lf 3309863) (lf 3309863))) (node (node (lf 253979) (lf 105557411561496) (lf 253979) (lf 253979)) (node (lf 98530627489893313900199942) (lf 8043681241621995257920) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 7010429355525432049672) (lf 135805189808295) (lf 135805189808295)) (node (lf 3244369) (lf 1071953475720249392) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13221601413) (lf 2684551179) (lf 13221601413) (lf 13221601413)) (node (lf 10920940892388331929608) (lf 85769020833820) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 7449747535) (lf 116555346772044) (lf 7449747535) (lf 7449747535)) (node (lf 2040053) (lf 7969930263337716285448) (lf 2040053) (lf 2040053))) (node (node (lf 1302673) (lf 94567060308012) (lf 1302673) (lf 1302673)) (node (lf 11879702701) (lf 864785690750451752) (lf 11879702701) (lf 11879702701)) (node (lf 103367511432038939215151126) (lf 1144034160576118874) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3514795) (lf 828753600833699860) (lf 3514795) (lf 3514795))) (node (node (lf 84023517438318590189256710) (lf 119855827861590) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 4362592305) (lf 8412580083304722071596) (lf 4362592305) (lf 4362592305)) (node (lf 1144036915530023070) (lf 1103512761596231716) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3211569) (lf 7969885242734605287460) (lf 3211569) (lf 3211569))) (node (node (lf 4362330141) (lf 1026915279751708696) (lf 4362330141) (lf 4362330141)) (node (lf 57729259987013) (lf 8412670166292385923136) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500509225) (lf 7674521149379438624776) (lf 66527500509225) (lf 66527500509225)) (node (lf 3318163) (lf 891820485338775620) (lf 3318163) (lf 3318163)))) (node (node (node (lf 79790579942186610048679940) (lf 119856096296984) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941055082509) (lf 864776896133988380) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1117018059967332428) (lf 16040845519) (lf 16040845519)) (node (lf 2039929) (lf 7305577262904345001996) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 105558217064459) (lf 3288473613) (lf 3288473613)) (node (lf 12416508055) (lf 1026926274868150312) (lf 12416508055) (lf 12416508055)) (node (lf 8120901705) (lf 134699302060040) (lf 8120901705) (lf 8120901705)) (node (lf 3244303) (lf 8191102048734865047574) (lf 3244303) (lf 3244303))) (node (node (lf 10404098780955983101962) (lf 1117012563684425818) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 13624729795) (lf 94565114150956) (lf 13624729795) (lf 13624729795)) (node (lf 1035953273856082082) (lf 134704671424600) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3408193) (lf 882806693175001126) (lf 3408193) (lf 3408193))) (node (node (lf 2886000675) (lf 981894675969933336) (lf 2886000675) (lf 2886000675)) (node (lf 57729796874249) (lf 8486529200181396406336) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315693645) (lf 7674584199774221926408) (lf 7315693645) (lf 7315693645)) (node (lf 3228009) (lf 999907975907491910) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 1335429) (lf 1335429)) (node (lf 94569074278532) (lf 1144030862041055256) (lf 94569074278532) (lf 94569074278532)) (node (lf 58829174317131) (lf 8412670170690432434248) (lf 58829174317131) (lf 58829174317131)) (node (lf 1144045712428351662) (lf 7231916385199915925512) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1663115) (lf 1026906483658555403) (lf 1663115) (lf 1663115)) (node (lf 3288719399) (lf 1144000075715411996) (lf 3288719399) (lf 3288719399)) (node (lf 14698569875) (lf 9371972926716181774420) (lf 14698569875) (lf 14698569875)) (node (lf 1941693) (lf 7453250294686092181516) (lf 1941693) (lf 1941693))) (node (node (lf 1812127763) (lf 981894678989979720) (lf 1812127763) (lf 1812127763)) (node (lf 1548461) (lf 981901273039798312) (lf 1548461) (lf 1548461)) (node (lf 122610245066955) (lf 1103490770289606676) (lf 122610245066955) (lf 122610245066955)) (node (lf 3326235) (lf 101165405372442) (lf 3326235) (lf 3326235))) (node (node (lf 103914386186389) (lf 864776894657298456) (lf 103914386186389) (lf 103914386186389)) (node (lf 117111478853765) (lf 9371927868729675431980) (lf 117111478853765) (lf 117111478853765)) (node (lf 61029942616103) (lf 134705073422430) (lf 61029942616103) (lf 61029942616103)) (node (lf 3244363) (lf 792726999885283370) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630585349) (lf 3408255) (lf 4630585349) (lf 4630585349)) (node (lf 1035923583015338118) (lf 1144040757645852696) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 42336231399437) (lf 1026930673317609544) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007667) (lf 8191237149027105013768) (lf 1007667) (lf 1007667))) (node (node (lf 385041) (lf 116557561364520) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 9150566931048665137180) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 1117019159478976598) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1148553160883421374) (lf 8191029990041315360788) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 117108525670547) (lf 139646433067019) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953575583) (lf 1144034160575987752) (lf 12953575583) (lf 12953575583)) (node (lf 8523604055) (lf 134700510019610) (lf 8523604055) (lf 8523604055)) (node (lf 3457321) (lf 828759099465662500) (lf 3457321) (lf 3457321))) (node (node (lf 2080595991) (lf 5771690008) (lf 2080595991) (lf 2080595991)) (node (lf 98531217821735768159698950) (lf 9150485886046581620800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1108012517094375590) (lf 7969660047360073564168) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3424597) (lf 972886383511928902) (lf 3424597) (lf 3424597)))) (node (node (node (lf 7231862348606289805445) (lf 94567328481304) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994466657705893576714) (lf 7379472334386467536924) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 6375989319) (lf 125351037157452) (lf 6375989319) (lf 6375989319)) (node (lf 8523817079) (lf 972852293282758664) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433739) (lf 954857688331354156) (lf 1433739) (lf 1433739)) (node (lf 11879686289) (lf 94563771711528) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882133) (lf 1117018059967381604) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 972878684514615316) (lf 3227913) (lf 3227913))) (node (node (lf 86871553228934) (lf 136347495612427) (lf 86871553228934) (lf 86871553228934)) (node (lf 869299194305118384) (lf 7822320301741961707564) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 729169) (lf 1103500667102363686) (lf 729169) (lf 729169)) (node (lf 3375413) (lf 8191264186018032074788) (lf 3375413) (lf 3375413))) (node (node (lf 4362313753) (lf 105558217064472) (lf 4362313753) (lf 4362313753)) (node (lf 44535120453641) (lf 9371900858127027437632) (lf 44535120453641) (lf 44535120453641)) (node (lf 61030211084363) (lf 8781325793804024987656) (lf 61030211084363) (lf 61030211084363)) (node (lf 3490145) (lf 8191291225207982391364) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605869320014209030) (lf 9060565016) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 11068532859376786243596) (lf 9150449837458353291292) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 5436448841) (lf 1144040757645852748) (lf 5436448841) (lf 5436448841)) (node (lf 206716307046488) (lf 8191020978444014092300) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 5435957257) (lf 105562445103168) (lf 5435957257) (lf 5435957257)) (node (lf 16577257623) (lf 1144019866924613672) (lf 16577257623) (lf 16577257623)) (node (lf 136903762026697) (lf 1103472078054785036) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178773) (lf 8191246163922941165590) (lf 3178773) (lf 3178773))) (node (node (lf 87421711769747) (lf 1035953267949748324) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235375299) (lf 8043735273822407524396) (lf 15235375299) (lf 15235375299)) (node (lf 57731139018789) (lf 1103500668712976446) (lf 57731139018789) (lf 57731139018789)) (node (lf 3547567) (lf 972878685722574886) (lf 3547567) (lf 3547567))) (node (node (lf 11476967587) (lf 1117002666804314136) (lf 11476967587) (lf 11476967587)) (node (lf 119310502125765) (lf 1035933474525855808) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941677) (lf 6494001586253917896712) (lf 1941677) (lf 1941677)) (node (lf 3391851) (lf 972888577166475338) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p36946 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c1db5181821245fa21ac09f086945fe03782b301dd10c62328430a2fb15e4111517b807202aa37dc0d10df645e63eb880f0c2145de36f8744a2c303f422c9160a2e71144031836d22e545d6031917387be0ee28b8c0fd08be16848b0516f81a21bdc36f807aa2db100c24346fd8dfa03428b5c4bb0a0545a625d850aa2cf018c0b38156a2cb0d5417151638bc610a28b0c25307ca43ce03190f2a2bf034437c876f901a1dbc196512582ce44928aec6f301a1456e1148232a2b30ca4184515780b2050a8aac063048600f403b515385ba0d8a8a8c6df0eb1453e07580d7090d45360b380fb048e0a7c864514b80c600fc1f88078a2930d5c16a51478d4e1842864c06321ca1f5c39b82310022001486450e580c61b8c38890e4a19b005c06890cd0d891d1e3eb8746a28b04848a1c06d02be07441815141824244f289fc2b70c3d44f603681d302bd44e60e0809322711e1640c8784a27707fc14a47958ee61e5289cc32d02ee1dc489bc7d70e39435e86b80d0a26b0154142913383fe087a37ac6f501a144c615b8628a20f441c0f7512d80c603cc896512f8cee0c32896c0a700f244ae36f86eaa2530c341825127892614ec289425f812a097a892c06301f606e40f781550e1a1caa832c06b009a4192891c7b90ee61bc21e3c07108ce0dbc1e346ef8e8e1f5c377512182120a2c17150fb8132042414590faa23f447c09981351551447e50d8139135d1b363a380170fae1b3288ec67b22371a5440e8831105d1cfe409873ea23314ec66b45c38c06170a36bc6d70f85445e32f867a8f9f20c43e751158c0616ea889c6030c55207e410881ea2231bec068510f8f961f8442147bd90621ef2356c6670a7e1ab2886c4090c611b4e3698694907720f441d909e8e031c0441586dca21711ac077472f820e1cba3a1c26101a243343a1474190521d02884c1f70b4a08e2399c8190e65441e39586df90321b7a882c06501a2436c0ad5103813e10c284dc2e9213619ea05bc099016d1d5e3a1875705a11ba641586e8a20342dc168502b8c8e1a548158814a1ff1b6435650fd8db2427a87dc05501651b2606886f70d921ccc11b50f990561d0a875c06721d543de0db819501a202a486bc6f310521b9a397c099009602ca367ca69042e2b0a361c72f0e6e1b0c36786db0f26435a87ac6f701a143ce06886f30dee1b0c36486db0f1e435e86b807aa1e303441dc86f721df20643c750ed8e6e1f5c3c950eb83ee08ca874c36d09a20efa873c11f21b9439603b800302a91d5e4158756a1c7013404150e1813e119407750dfa1b6034286ed0d901a11c3640c870ca1b71c3440c86f6a1b31be482881548eb71b3c3ad50d7800e0ee2384c8290e114356032803d01f6059c869c077216b034485a86da8e37203438d50c180ce430406840b5813202d2862d0c50e5d43460df8154a19f20a4397471790561c5a3c5c8290f15433641586f4a183430437d50cb81ae0b8a39ac10701051c3e387880d0e6943260aa8077218f1c24862c8290db5430e4158700a18308c485fc6cf0e6d42f641f87ff90621ffa114c73701a21b3c37d42218442007c11450bb881a022285cc1f7046142de0688755216b20a4379408980d60222859c06f057e07f411f50b18cbe1aac857d0190cf142b6038836f079542ae0108033043d40de0289036a1531994853c6ab0db320ec36c882d905a1a5280dc65f2035429630986b8a147081432a46838cae13fc34150a189521f0c33e86d78dae209284fc65f20954276175909b903a1d8641887608dab207c36a877906b142661628358a12f1b0c3d98480a12b19bc32b830b0d09424e33483b509a942468248034a11f07fc02a8222a0971a34356476385d61a548258762a11b11ec314508b8e461efe41087bea11319ac35c50878f761f3641e87cca10b195c341508389aa1eec3e3c83d0f8d420683d8654a0ff20843b1507d85c20b64077507b805e00c42bb5079840e0af41365077857209b283ac561103e20843ee50738cb2164434e84be89bb1374838c48b094d41be00e8031074d41b60ff8318a0d70c5418c809d03fe0aec136506986760c52833c06b20cb04340415063813e11b41bb8434a0c32c4462c85d318a5417e82f8e5707ba392282fd0571cb60f84723505d863e0c6282dc0d701b6153a82cc1d30a9d0cbe15082d3065e1d543b5c8290ed5415e1f983db1c99415603883c6a0a71e44828c80d0e1d413e07080e70069162e2c5904d8d2a1f9c825c821106541261008654a08f01c423683c6a08b18a431882b7208711dc07750419de23afc2668ee88d1319b4344503f80d6020a042c06b081a0212345c6570d1540f632b866b0d0d40ee035810d010d10b604f837108591546233807107fa0dbc1e4454d8aa203ac2a6503980d6119c20283c8a06f01ac087840b010910b6232842ca06b119c20283c6a0671a541ac882f10621dda369c8330daa1d8c41786d3103a4032818c691084617cc817c511205b1a543e6902b907a20b2814c67b0b0a409e40e87e590621f92812c6910bf6408e13c90218d2a1d3c4098834a03f0734182501d8d22108c28b501b8cf61aac80cc81b202f20f441d50158cc613ac33e50138256063a808c5d709ee19fa807c499093600d2806c67d201718e417450098d2214ec249851087f7138c23f83b507f5) (ReplayFast.packedGroup 6 0x493634f8628a49714d435152498ce61ada923c37b06f21952922d0c50465490e1ba83a6a483119c1e4523f829214d40d7523d8c321ada8e8c1f323a2455291dc407010d48e60ca81eea46f01b40e880eea46b204c0178142a4670d74351523180720fac222922f80f248b689580a8a457014c05b5229803a40fa913c3210631430615281f7012a4302912c405010d488e31386a2a4430aa487a521f81da121a90ec0190169486e02980b4a427042402a9212a4330c9c2ff8296a42f0ce40775215856a07548c95213851602da908c1d52085483e1b483b6a37f074403691bea41b057c0189054a4170bf432a520988e60f3a903c29f0b3e1832821c2c32085481623983cca4071c0c3755201a18604f28ffc36f23fb11cc82a51fb806608928fcc46720a947de3878238a3eb119c24351f3834a1a8a8f8c10b034e02d28f7c36f20a947b601983a8a3d71f8437e86db0f2a01ec00383b6a3d3195c35151e78d3e18c28f2c4d102b5478e252813ca3c30dbc1e746ef8dde029a8efc75b05a947762cd83cea3b71ad42ab51d980aa02d28ebd049044d475636f807aa3a711d41b783c8a3a31b6c8678230a39f013c81f51cd8b42472e1b483b8a393119c1e751c7809602d28d8c2c3052711d4077428f85261a7c14751978d6a15528c4d04d0b11191e3e58646a2f7015408580b4a2eb047c0db86eb0e1a05528b8c10b016d0dd61ba83730ca9434603b90c721a1459e22b84808eaf0a7413881f50eae09828b1c6d90d514586026903ea2bb20cc8adc7df0ac14536090815ea293059c868514787a21422876d0ed077144b62319146a1af024486b510980ce456a364c0670d9143fe34690fea1ef03d487b50fd812e4582874c29f22e11b0e03486c2a1ab06e486a50e385424522858c09722c5415e04b9188a03701a4884483d88b643a241cc68d21f920de048912c906b1a3480d4831837246c2417c071232d20ae0dc9166905306e48a6482188a645d240cc09122f5204e02c821e90231a34858480f87ea415a03dc06300f501de031807680fb018c03e407980c601e203fc06300fd17b634785ec8bd31a3c2f445eb8d1e17aa2f3c68f0bcd179634785e48a2b1a4428a45118d2214420bbc09302ed08c60338230815702440554261812a09820bcc09302f105f6049817c877701a41dd43b980d20ee2053c091014d109e04b8426876f01a41db43bf80d20efa1dec069077905ee049817a846b019c11a423980ce08e2119c067046508de033823682b701940ad415780ca055a0acc06502b105560328154884b025c21240a9812202a2132c09504c910a604b84288d531a3435445178d22145a289c6910a251aae34686aa8d5f1a343574263812a098a406c06d21c51fc641087f08f9320843e447e790421f9a404c831105d1ea641887a88e9720c43a5472190621c82363c8190d8d1fde40c87f68e07206438147e190524572360c8290d811e6e41488088eff20a43cd477d8efe1df23b4c77f0ed11d4e3bf87528e4f1dfc39347df8fc21f7a3eac7e10fa91f2e3f087ca8f871f843e147af8fc21eba3ccc7e10f311c963f087249007204c40147f390261fca3d6c8130f591e5e40987968fd3204c3f446d1907a1b423fec83d0ff91dce3b988108ff71dcc3fd47b98ee61ee23c4c7730f111f5e3eb880e8ff31f5c3fc472d901a1cb2362c82b0d891e0e41587828d2b20e434a4833906e1a52417c82f0d29205e41a8694902b20cc34a4647902e191a368c8150c8d005e36880168d971b2c00b46c78d8e005a362c6c5002d1b063608016a20f03ec0319106a38b0704153832ca173019c85c50d1823e019486851bd836e46f2893c691224d1ab634686aca38719b43415079813a41e283bc09d20ed1a2632b8688a06b01c481a40bb813202ea2c9c6590b2510be04f842e8867027c219423f80de08fa136c09d04d9130632d84c0879301c41e4408b80d6022a059c099016502e604c80b882bf01b40af45918cb216422ccc6590b31165632c85948b2f19642cb44c78cb6131a261c65b098512fe32d84be898b196c262408780d6021a342c6570d091a1e32b8686a027026c809418f8136063a1e5c07107950f3603883cca38319b4842504786ee411a81dc04f207546fe161910aa20f441c03b51bd812604640c981768e9f204c3a741ab86460a420d4c1ab0d4206a28ddc195032639e28dcc24105a146de1ab82d2879f01c41e751b58e1a1db289bd0e50ee31f5c3b84737a26e1cda5c5c53f17151e963b987a48e2b20a438a51b3812203dc13b8043014d46c608b816102a946be01883aca35b026c0e79192a357085481451a980660eb28d3c1fd044946960fe8222a347035c06d8556a1e30f7487851a1857a187a8cfc06b009e021a8cecbf503d628ca8cdc4690c591be60e9830881a31be40684735809601ac39a5199809e419a8cbc11108ce03ba8cac4932061464e088919188d203ba041c025003e020a86bd0d701550236028808ca31f03bc014815e8e0b203438250d980c6034403190d8a31b0d5c0f750978f161b6a379c0d1212e1bca8c5c7170f1910c604f8430a3130db48b150b9854a42e28c3c11123091e76415879ca30b027415880eea307018c06886f310521b6c03d800522b5436e16f80ee8f1f034486d81568def034437986f71052206436d878f00f2)) (q (ReplayFast.packedGroup 6 0x8fc01580eea76b19ac84253b3863a1a8a9d8c613275f19c435b53ad8cc219e29d5c5fb088d472620a91c908314ea60268088a74f159c2c153a58c6e18e49b053a38ce64e861a086baa73f197c33c522b8d3e1a740d7922b03594e762b68590a7371ebc3f553998bf60294226c8170f5a11329cbc53d0a214e561cc83a1006946be00e91aea727015c05d53919c023ddc1ec8f78a71f3da47bd85e31f094e3640a907f05d14916922807aa7171eec3e384d6a14b19c48525389813e026c299852aa70f19ac34253858cda1a129c1d2b512094e068169126a6ff05240d8537d884640229bdc54f0d7924de2fd89369d8b3b140ca8e70a6f323bc46d537785d61da4413867c91df17cc47753758132006c04e802b044a0a5a9a6c099013a0a54147860126991d963f48764a6ab0c8c04c809d05ba4d529b9c12f03611bee22e86faa5d34ba434a53718422085c463536f8ace1612761cec3032a3b0c04c809d032639b295cc4ef106620543e192b8926f17d449b536d884614429b5c4f126d312342545367813e026c298935e90df4d9c099813910dd4d9e4288135112d4d9624584e109514d8e21185eaa6c312a417587c58ed21f1291fc0990052006c04d923f03514d7e24b852ca6bb006c015821ea6b700e403b53598a72144a9abd271052d4d562ff8294a6a7205c3f485829d87026404e809b1d0a066476153519006179a93cc45924f14d3e14b934d803600ac11252a9a552179a9a5c53d0a2544ae01c8079225620629a4c4ef12954b069608814a68f4ad425353458cf220749a1c7e52683202431d8584a67f3b7c78e81971d454cf615c8203047d4cee1f882510afe2c1a99cd14b266f431c0aa533585664cb2999cb2116220e2458150a98d1a17d430290a8a663081c32a532f8caa081c18c532d83fa08fa995d171064e02d2994c09708b61f82993c2531f054c9615581c921e94c8e029932182120a0c05b531f8cca1aaa98ec47507994c6e158826ca2fb09bc8be53199d4a010477047798eee1de43b0881f201920ee41d881aa62f159c2c45315a60203bc04d8318a62710ec21b8e74a4cf499c1db53119cfa05ac73240178f4a005a987c5e30ead4c3601c843b01514c2e2878424a61301640a44177837e047c0bb5307856a0b8a982d12b014d478e02391e2a607178c3075301813a0aec07752ff885a39e2380c3ef094a1c0403c52fd822e047c73347018e0204f297dc5ff016d1e3e032878ea2ef45dc12f52f980ba00d297bc1f504ea097a97ac57325e719d432a52f1853a07d41388260a5df11842ce83b8a5d703b406d823f003e021a94ac46d25d5437e0dc90df02b14a4e2f3928b8652096c189498d8c6a1aa2146c28d1317042405b496d866a0c4a4acc5650b09241624584db0951228e26484a890fb122c26d86ad09521efc420414d8cde1a120a3c14d003a051a3d4c7a9252a228a3d4d28b12da1ea44c59293131a024c04b887d120a0c9496287d510862564356832906160d8243ec1eb10f94bb624b84bea5170c8429987a91316195c94586a2a5d70ddc1e452e98e4e066a973c7e710014b962fe8630a5c717f435152e18cae0c9c2ff86a28f4f1a3440b43af8f4e112a1d2c3a500420eba96fd0850c9e164a96ec68d256b1f0c4194987827212b24bec531092e13023d4c7a9103a4ad23d4c7a912fa1ffc4c392bf8be24a62953c7bd0fca160c32084a69267125c26247a9a56a20743ff87a925ba24cc95383810bfa025c04884490b22158c95f52dd92664ad440e87a9012e0244953844aa5b7082c17452d98bea17a641687fd0bd14ad6949898d0cbe4ad433e52d789de19f296ac817100617aa969c6530b26164402e8373074d4b463fe8748a59f14e484f52cd8c8a0baa850c4df21414b2e1948314a58f14cc96347a78ffa1e9a964c7db0ac14b1e0c38528a0e70e7483952c58a7a1452961c093012e4a1c24687d125831efc25452bf812e025422185eb130d4af632f867ca5770e4c3c187b4a573207c25486370cf94ade2b8856f00694ad62728958a567125c29350db85ae436a958c31f0d454abe30d80eea55b04e40cd52ab8ea609f2954c803102d4a560f0887ca5274a5494952a78be6261a94ac9870be624ca949c9870d1e19cc0498097012a4a54419882d0faa1ff42f485eb0c06190435c8517067625b4482853325254a564c3868f251619cc04b8095105a1ff42f492990c0625f435c865906761a8c94a8904a54b1a54319867ca547446c33c52a18f5a1f4a94fc2dd0c594a2e2f7928b0ffa261c347882ca53b0af494dc1ff04d94a6604b809525114a5e88d867ca52b0c84949c1e711454a46893928f8fa24a3640f867ca517025c04a85fd12fa261c944c5670bd54a1e2468516a50b019c3c990ef217e43d40068232a507025c22e87e0a503007410f527f86de0ffc82a527d80ae02d293dc6e90f1949e61b683e5212f0ee484b807aa4ef0194268883d20a6056a93ac199014d49ce1508357065949c632c8224a4df00fc07e825307e201ea936c2a106ae457a935c0f7087e01140555269807e0f641dc9267a12e01e2932c01d0169498e2909012a4c31674306510786ae06ec883525f838a055292ec0f9008a1114055525b80ae02da92cc40f0115495e31186a2a4ab14342a7525388d21552928c5ab0b621952927c6a50aa9) (q (ReplayFast.packedGroup 6 0x50f6a1e88c8a8ab0c840c754538ed20bbaa28c6630cf92326464944f28a2511c038806b1c8e15647245451a88601c47f5509da13a19eaa27c3d127f551361ef8fc8a8970fd47de544780e201aca21905f288e0f6c72d5449a89236441f78d84a8930f641f283e31fc5511e038806b20be397aa22c1f72211510e1f183e507be4002875c2a521d5474612191d0a88320ec88b53f584824fd2a1fc1870629502e339940aa87b12ec45c50978c720baa7f5cfeb07ea0fdc7fa4feb9fd60fe47f74ed987ee3baa0fdc3df1db107e60fd81f90da123261e880e701aa01ac47a88c9212e50d62438dbca8671e44877905121ea002c0ab5097919223d41e8807100d6425c9fd8e46a8430f5c71d54098ace17c42c251698ada164a713ce271c19425e1e880e701aa232424388f510b601ac8b490971cad45a603588f507a2216c8b48e3b07ae396a1aec6a306ba0c3287bc09321ed500e94186da9ddf1e743984ee985564322464c8c911ea0f4407380d500e23ba477783f907e2500c42d807122d24fec7e95403890e3faa777c3d110b6425ca014ee987a2216c1ec83e507c63ba42848fe29dd30f8c1f288c911ea0f4442d80e701aa45a42439000919323d41e880e701aa232476cc3e5090e3bba466c76105dd232642d80e701c601c40378ed91dd23bac12588cd11923adc2aa48cd8b9623322e0c5c10c9e16f290ec1b91cc93afe06a921c90ff066443f4e8b8332064c74548f591ea0fdc1fa8ebf07a2500e42d80710a123fd29ffc6450c721352971c70902a9480e32c92e2a28f197c35448f590b623d484bc4f709c6257247ac0711d7e01ac47a8e489d7f216c03583dd07be0f6c8a38e5e9d6f19c4a014dc98ca20c226e3c0e7004e10ba6d8c36d0849369e3b082e89207240c6d181951b5d240e0cc81931b4d23d61e8885b0a1121fe054920302792186038806b1b860f746dc485b90c221fc0b3885a912b0054002909690b721fc42d909510c2508c037806d0046006447a816d09fe05247608eb70496502243fc85b01c6425406a88612846039c072806f00da01ac011801910fe37746ed8dc90a9e23d427f8149281236b41248245112a37346e3853305c60a2489081b290ff216c84a8861284601c4037806b0046006447a816109fe19bc0a48dc31b6236e475f85a128064ffa42dc0e3212a218442d80e700e201bc03694332842155443f85c10d6a0c2245ac07100da01ac6ee83dd1ba521fe0f5807100d622d447d890300ea173c1da8e4c90d30b8c318486190b650d4a11909509b2216c23d865700e201ac430886509fe104c438886d0702122c25387bb0f9a079c426807100d611ec209847b01ca0354013801910d20eb42fe863105c60c9c351853310ea4df443f543b8bfa1642a1cc393286f1e0c36e436586460b741b2543588fe21a2a0ec06d00d65072a19c07100d650c47fb83f71c9550c61ef83dd1cc150be30086a2a85b04d4256526986d249a2a15c76505d145468a882d0a85350a427384f9123550a643284e310e1508607380e32841509e3c18390a84b01c4036806b1cba376c2668e4a90b7216ca11c66f210950863358554a82738c40b48dce90b7039c07194130aaa216aa0ed4191b6a01b4035941b82c2373aa0cc16702da3ae29ffc1eb1205401e11c870f02b53e666eb81611b7922e601180190291216e42d8f9900d622e49fd8e58917301bc03681671dee01c40368f071dfe0f9412588b89f33216ca0984ff1d7f038c0738555004600640a48dc180da01ac75f8ddb02c2370275fc06d02ce05b475f4f8f9ff23e5c7c7859d1f313fe68038ff70b3e3fe2803c5a10b4a401a42dc14d2826222c26c8019004a1a0442d822528364ffc43d86651e63456c825485ba826222c340885509b23cc442d941d2831507e302887ea83b0b14445807100de18942e0887b0cca506c422904aa83701bc0369158908b0d643be884490b7216ca0cc30b10c1389e1208e2690b72154037806d22b201c4037885b06b21dd480b904b0d5e199430185c110f5216e165885b0bfe18ac30186af22b7456c42148f590ca07ac47a4ebb82ce05b475d54178d4614d41d3541580e201bc1f2824b1f1537be1248deea82719aca0554118676503e18e8362a81b14cc351540b80de01b41a58308a81307ac45a4f3180de01aca04940b1bef3cc41258df6a81701bc035824504a23822a04c06f00d6396c7c982431ec5501e12382431e7d50163008598a80701c403786130b8150061218e5aa7ff01c403793fd8ada16fa9fdc0e701aa121a9fcc13512094d5e34d9356a7ef1b843c883df076e001c03c5273837649ca9fac29f22111b0e3618232a7e709b49f8c31f06294fbe0e5815ea7db0da41ea83b6a7d7139455853e983e64f9e1568232a3ab47543db53c780964f1a85dc05121754f960108027005a00cc80784c2a7c71e143cf53e188ea0f229efc0db01b21ad430f53dd86e210d29edc119032e05e29ecc6730d714f5e15180f721e94f56213860d0fae1e8a9e9c50f02f94f460df811f02b54f3e03281c722214f361bf8654a797148c83153c9854a08e29e3c107010d4f1639c87730c194f0e23893c186fe10ba9dfc817100617929dec8030fa54eee0af830892db0c744b653b9a77226ac09a8aa4a77304cc09c8a16912b04cc09a8894a31f01b48c753b780de) (ReplayFast.packedGroup 6 0x440c217849706e213122dec5bd015a024404a85ff0bfa08843a48e9291b3007c010874d84da03b421745bd8bfe41dc2de88d901da0af421783770e99236683b826d006610bc238846d0e9b1a3c2f78097012a170447087a8818f169436140ad818e1d3446c810b021203642ff8097012a256c056892501b216f483b826d03fe238a6fac6410a2d256e04b80950176007c13689259f5615747d448d98b7a17fc46c85ef0bfa1a3c04b8091012a24947d5855d2909249605b805300aa012c00f80b920ee09b415d82b10e92064404b8f411bea3b4c7978f4b048e441a440c1870a551d36063888101b6042c2178033004217fc14685fd044e1d32440c5ff016e007c0108055085e03b4232826d0e99217634f8751830e0c623a6c0950bfa1d2479e855d1e751d267118215042223922dec8d90d3a17bc04b8091012a52542fe8981042e09f43a687490ea2207c3e687af08960e041c68389129224942de84bf092e52422dec4ff131e256c80a8880851b036406d826d006610ba063c8d90d3a17bc04980970122025429c80c7292a17f44c0821704fa1d343a4875120fe1f343d78515089625c41c0838d1292125ca4540c78a7217bc04880950d1e031c2de828d04161a54955885c851b025c04a80911d3e17f42ff8f391c0e0a347d6804b1c2e09447114e07812a025c79c80911d3e17f42ff8f9d1d0a041c7034e858122025404b8e9f016e012c703ce17049a388a2dec0c70bfa17fc04b809120ee16f406c826d003e07fc47181091d623a7474b82451c45238e2fe80970122238c74e8f091d2d238e2fe85ef0126025c08380bb1c0e067418888e28b7b17fc83b80c70bfa3a142de82211e1516f60498091012e3a340e790771d3a188c1588eb11d6609b42cf8025040e1ea48c284730b793c2e04880971d2e3a742fe8f099d4209047114edb88ee0af40774e85a0ee17f42f780b9016e007c025805500a609b415d82b111c5381e7878f0b1c0e388a471c191012e024404a88e31c0e231445892d11c47231410b88b09c0f381c6fa82471e81381e12082431c45238e7978f871db63dc4703824d220d031e2fe85ff0d1e1a7c2f780bd001e00040638093012e024404a846f085e440c019802106e20ddc291822711ba3a147848f131e2a02dc8b8828d020e3c647888de107a6093403d86db0f160ee4470c56b25a9237613682bb06292356239927e90bb236434e85ef0126025c04885ff0bfa239494c8801100a207c3d787d5089614541c0838d0712238c46e88d5092e12fc42e84ff11c2405447854958bfe23b2a49c68d0d2225eaa48c09712b640244b8548f89b6129aa46c21704f9522e2629489825e0bbaa43c18728b5521640b87ad089123662fe89310bfe17bc048809511b2085c49a92d184fa4b4494c548386824f62a40c02f003a089237bc6f70002003c933547f862a0c6c18f9078912b225411a547d8cea0c1aa3dc1671dd151e607e86c2a8ef431c03c510782da00ec883547586d20eeaa39c10b01711b0e44a86c2a79307dc9e4547180b2052aa37cfc71fa2178c7d0546d871a4c5a5bfcc510bf62dfaa35c6690cc6199c673546987be23d282fc6750ada16e27f5cfeb20bd519e18c828120d5203e7f58e5b101e397aa21cc1f02722a227f5d4431fd5519609c887ca8c70e341c58b00a60b00e4982504380d6041c8215461881e4f1a8e3c107238d517e5308a67071a298aa2ec1ff0445516e24b8528a89f19541ba94478aea00d2857c65f215e1aa2a0ac36b086e109283bc20320ed4c16079930500ed4fee02483e90afe0e4a9fac46f0a46154a9f3d3e70422085453353e7948e085c52952018bfe0b8a8bbc4db09ca2f728aac2b3047d3c9e045808901b63c060109054916b17dc2c148618b4a4f9a0fdc06d00d607ec43083d101ce035478088b5090e375a45ac1fb11693c0603683df07ca513c7804ea983323aa2464c48d094d07ee79383d10a1207ec0b088611192216a87dc6a9203219f27e9c1f327e91b5636a867e9f67148c0c74fb1843e165a7d2c65b1f37195c2804e9d8122025c74e4f8b89421952747c19903263a3a7aac85b11093c9e43083d127f6511a77ec1c71dcf13440ab4ebfa8ae10b2754c277014d23d677383eb07e23fba430c8f51d52513c43081fb00da01c477e811702da03ec01d83d1004e00647f783f1282a3f4c03b83a70dba128c9004ea9a89e21840fd816d01f60354038806f00da00640c8819903263afc7c58efd1d523c9c0dc80b304de3e6c87d82831eaa3e948aa81f3054a45da7cdc06d00e23bf40378f8b1f663e6c12390c89d7f07ec0c8886107ee06640388ebf1d553e6e038829f05560a947d883111f3523d62ae88f4a8b3066407a80a8a8af25f41d3543d8e061c6243fc04101ea21faa14c653098950862fa929690c301ac03883d128523924284885b27f6157472341fb87a2039c06a848703f62184038806b287a508471b543d9fae39041e98e5aa843391c1f48e4c9faf0f74a1048619fae0fc41f5886107a201c49fd8feea86b09dc0554fd790c207ec038944f1dcf3f4c1fb8fd69db317f49ce48c989a221c2430c3e507be0f640fd83d101ce03542438fe083f723241e880e701aa009c00c8ed9074e12ec0fd806b07a2009c00c83a70976039c06a886128693b66038806b289e50f47738ed91b71)))) (q (q (ReplayFast.packedGroup 6 0x4ae6a4b916b257254dc5698ad109de197c33e881b202e0c7c18983290d5a2acaa9bd497063e55240f38c05180e04e4a9c52b9863e45aca4b9549257254daaa4c2dd05220a5402a80b5021618c2a9bc68f2a6e2a7456a85f3105a405c18f831306521ab455a55378d1e13bca9b92970cbe198c55b553789de17cc54f865f0cfa206c80b831f06260ca43568a92a5731a3c0f392b9179e17cc09c88330f8624145f452b98d1e13bc09c92b92a6e2f42aa3c4db18c95516419951505d61f0caa1c645095555062f985f118ed54fe301908caa7b1a544198809252e1da43e1881d0c6e197c33f900d094e15fc564553b8be617c454b52b98be64ae2a8fc605277d4b468e084d925a115de1bf8576a2d752948b582692a3d54d6217846508e218a2a8fd5352a3e0a042c9837f278610bc2328628aa7313bca9bc65f299954d6a98916900620a04a99d4a1085d535ea6b842e9da33b440ca8e82a99f197ca6755318ada164c2c8821d06e2413c21754a188ca5282a97c49f031a14a2a96c21512b154ae16e831f2a4954a63e18905196d45ae18f916b2a4f0b74a92c33506c5548e232842eaa43171433d551f8c6218ac23291a0aa3311ec318516ba94a45aaa8ac7670ed21f0c34a863d095552961a592d78ce61aea966d2cd095545ae12d9513292e106c96b94a522d64aac9c1c1e7155145ae6298c9f19363224a58868d0cce17cc64c92d50bd2158c30194b722d6327296bc26904ce525c18f841b25ae47a428e93832a231364a1154b18be652c29c1c25b27064aaca88813903ce2f9c6038bcd0d1a5452a88cab315a62a6c245868d2a2d4e0e9c1950f97f2079c56253838d1e543c5f18bc914f217cc09c9382aa1f096c0f3950f15622b2429f883f0cce546482552d784b6525c20d92d7255654442778ce915a23204661868d027254561c685f7091652eaa88d2ab2a2a04e4a888ce919021a341c685f7256b4ad42565511a74a19f440e8761259a5442a8acad115662b4c54d86630d1a545296bd49708364b5aa8ec1392581546e24592c0a5af4b5ca4cccdf196e526456252d784b61a3c96b81392a362f8c5e489050be64ad2a8dc25b03ce4b5aa8cc32927e54b5e54b85f325ad545e1c685f7268d54562fb9296aa270ddc236842eaa231ef425484a70272543c562838d1535543e3ff868f251220242f98a96aa1b181498f550b8822014420b54978a66061ca4b5509831e0c62a83c5f1101154161a48312aa07199c87f5501842a53fe34785670be253f68268584a77f1a3c2b385f1277d422e8458904a9f7175c2e58b40a9f352bc33e54f7813e403c25f84c106e204fc01a54f58cb64ac2a79c6670a8e43fa9fbd3f714f153c629f8caaa9df00841b894eca51b197c94654ed898a53ae0918142924707ec49154e98cc645aa964c7cf2591536e01880210291009e01394daa9cf139464454e58cc632ea944c5f12511538e26d8cb8a9c34aac67154dfa5563332a6ec30d1a8d536e0738434a9b31f0c3f54df5905a4b543e68df4a9af0dfc1b88590a9ab081c0ff8592a9a7197c277928f1fd5521ea438840a9a3072c093818ea99f13bc94b54cd8cfa532e40e87610f7a4b42a64c645095152163479484a98f1a34a3454c589be2acaa61c81d0cf54b5e34792ab10124b54563881d0c6a4b5aa60c81d0cfd52fe4048815103a41fc84b867aa97b15b4a5b54bba56a12aaa5cc2410b5152de33685b8a96b14f429f8c86a96704e409a89b2a5f713c497d54b18ad64b52a57c8cd103952b60f38ad09fd712349cb480f9fd6203a843c48d250e421c253499f827204d44cf54ab80ba0892a54d03f0825529e29e8cd4a357174c8d554a597b64aac5eb549989165262a51c02104495286238862c85b70b6c14c483b907619f2a4fc3b50b4d52762b586050bd9526e0ff8596a93304e485054978a52193495850a18cc64282a4acaa903ce2f6aa45c21d0b2d521e40f9116a90b04e434a92d50ed2190c175546da0fe0baaa34c809103a445a86fc06521bd42be2d090aea8b3136c66152d58d1e4b52a1ac68d101220749cf54158cbe40a29fbc1e113cd4fd609c87c5895a1f1417753d78cc64a329eac4db17694f4e15e862aa6af100c2e0532b8cd61aea992c12302954c5e27684ef09b630c297dc4ed09b627d2974c4e5142547c62af91f0a5571a3c2f892aaa5a34b3425452ab8ace4b5294cc13925d149de34692758cbe4a5a930d11b0cfd48c63319296a3e315746cd45e98d1e17a28b5c4e5252d441e22e93d49d53040475450e38d2e4d5a858c0ff27ed415e04893d6a087041416a501b80ce4c927ebc40922d53eae0e392769f5311849304f9d8be251b27c3c47b28d13dc604c90428087010ca1a4f4b87ca3f5a79ec1c327a53cee08592fa9e73010493a4f2f81f248c278cc2a704bd3c5608090e29e2711748584f1188b2415a787c2a9203520f6034883c906f00e441b48818a662202785c531290d3c2622894149d3b073c9fa4e97839e3eca749c04128b13a162f893169c47049c9f74e0782164caa418c06510612066079881892b70c7483448ef8bf623ba492c1cf24c5238e02991f08e9317fc2de874901b602e405b885d004210ca3a4c5ff0b7a440c217885d004202ea2dec28d11b202da056c0ad0b7a024404b85ff0bfa1d241108e968e9317f42ff874891c3) (ReplayFast.packedGroup 6 0x6641774b839702547c5c154218d1a5082aa9c76505dd54f62e98b28a26344c4318513fa27e18c2a90c53f21fd533e33794b78a064212a4cc0a104fd517e9f382212772517aa10c65f2841517e17787690d2a051c68a53c1a0ee0c0a9cdd4c905d94ae617782eb0c8a18e4255857f0cf545de26c9296895b5294256516b8cd61ada68fcfb12ac13266225939b0b11298e05294988ea31984a90451d8cde1952256c51d0ea245ac2568c99155a1a345548a630bea544c20d881710064b645538d1f154a3ec4217847120bd347e20d8aa90bea1a3440b880325b22a9c40a87e72a26159c10b93bf0b0a180c8bb955b155532668b592b922d612b464c8b8518ae0294653841b1936085c2fd868d0d2a20cc3a987af04fe533c2244c99a2d64ae4256851d22d6106ca8995632a7a25b420d94970d1e205c40192d92aa620cc3d786950ea6326410b93bf0c064f0405284491a3e09fa9e0d51318aa3164a5b937f2781326664e8c990cae4dfca2f5553aa26106c5c08b8717064efc33686030c52554c2dc5563a92e54f432f956320c31a3c41987af0d2a1d4c83080a50896112423d9565042e4efc13f95678c06345aab2c3811012207494b867b09b20fb42088c1ea0c319dc629821720c253faab1d4970d1e202440e8b8115bb197c33d85d315b954f6347949710661ebc34a875318b62e2464f80a5042e4efca62c44904fe4f363018d1f88f6345e162862e895b14743a8916b095a345c54d8ad314d6347c95c8ac49a3f1a342fd8acb842e0e3468f8ad1106620543e187e70b1219042b284a7159613648e04d1f8d1a20cc40a87c30fce162432094c5094d345e8b592b922d614743a884ad0836347c68b896d0d1e54ec40b880308364f343d88ac9158e4b6432b937f1586517e217837d25e94f36347953b102e200ca89841b153a2a5c54f937f277e4b64217860315320dfca5b4d17aa76106c5308a6728be345a68fc751279a1a3ca9d953d0f62347aa9ec68f2a7620543f386950ed22a5c10b95192a7a557e2528e84a79b1d445308a6714de197c9e6881d0cfa137c53253cd8fca55523d8c38d0be620cc40a92ab0f5e1f9c22582751f391d461908750895b45ac95c916b0a3a1ec420d84ad2ab204e4a89841b16ee4f34052949919c21a3441987af0f86112c2248381070e11ec61f8411196e136424584a8a933085c1c6951508960bb43d6863f102d4f36640865712da19bc9bf842f17470df49e64b77aab22ddc5d18bad071a1a3441987c30956122c5c844ad8cee556409c8191095a557c05295630d1a20cc3d7844b071a5262ab1c13919c2085c1c6951505dd557eaac8c751906085ca9ac68d28a7514c34a44adaab204e45bb8ba3175a0e3434688330f8612b426f8b908f6345ac3d892b99f6254d2846c81710064b623d8c51d22d642323d5c13908961eac3d887bf0e4e12ac956848902ea14a2846d539211a1a8495c508da11a1a3ca4b81392abe029494c8175063214a418e837d2ac34dfc217555f8d1e525c40b880310661f0c34a87690836554496c95192abb31dc9688c72aaa31a3ca4b86950ed25542846c1390d1e525c40b880310661f0c34a8769083655748468ba7174a4b649688ba0aabb1a3ca4b88171006544c20d8b7316f62de49df92d90c062dd4aadd4b70c52554e1bf9522aaa331e4a8cc21705dd525e2f895569f6300cc0108fb0a6ff03b406d94a0a5b315ac30285e4a11b0e3468bc68f10664efc3d786031a2d349e052844a9a2f4234223474d82220b8a2f4c74d11b216f49bf45c38642061c294864d0d4514768b5874d292e14742e185e9194e2aa4aac868d0a660c848f48c8d29d232922f4c25b08364aac2de8aa50a660c840c381ae8b8714748b5874d292e096c2f4907704b6544c20d85c28bd32e146538c571936556410b95508b871a3c9558c53170252c496c8c990c06170228ed16b0e9a525c12d95130836554c18e8d171a4e170c2f4851d15a117a66939519255617a2aaad3e71f3917a6a9d8a9725aa17a4a5885630c0652dc5615519953a2b1caaa8a6c8b87554c6938d1722d61d34a4b907704b6544c20d85c32ab22b4c5358a9b158a1a3410b838d0d2a20cc3a987af04f2111ca67c2c52a31349e29981872766193429445c384b6106c2e185332a761a3c9558d1fa99e2b222e1d3b30c9a19243258529030e4aaca9d8a97296217a42e18ac29a2f554c8b5874d11b206440a58d168a3b14748f44d17827216f483b95131a2e147628e8d1b863a0cd418a4d1786aa4ecc3268d1f1a2e349c67c852900d2117c04883111a3606f407a82ab22bd5566aac85f90bee2ddaaaccba30bf631d2aabc5f50be62dca9bfc321030e4dfaaaac5f30ace0e34944821725ce1622aa9d16b051a554c217803327a709b415893d2aaa703b4a50c2e3294155463469549814a408413e474d805e00c43a6549791b2525c0198fb186fe0dc47d85497885e53548275495827253328bbc5d3149945ae18f916b22ee47a495cc51d063145dea5292b9063e525c8b5954922ee5252aa7c4e5191945dea4b92b90d1e45dc5488aad155617cc32f92972a9b13945505177a92e4ae418f916b2a9245dc0f38bdca2ef1a3c0f38bc30be6202440e8bdf0cbe19f48bb8bd2aa971fac3f687690f86550c17652b9a94a4ae2a9cc1392a6f13bca66d3a52999)) (q (ReplayFast.packedGroup 6 0x78452247ab8d9e083c32d8531276617f46e385ff0bde54bc78587ab14de197c5cc856718e646ac5234c738cb614c49d985ff1b8e54bc24b8f0b0bde29bc2fe8b990ace197c3478217102a1f9c2c4838122ee12fa5ccc68f0cb6106c40b880325b214945614a6f892e14c4294818b0cb64ecc24785fd0bfe3c2c5648b990ba6296a3d5c6cf041e1eac32d85312766371c2ff84970a5205d4a97841b0a4a1a3c32d93b30bde205c40192d90d2a1c9c3d685fd0bfe29bc5d4d2ab1743096c4b64a6f98e655e45d047ab892e14c4294818b0cb64ecc24785fd1b8e17fc2f781752a5e1a3c20d8a6f0a4a196c9d985ff0bde1a3c40a881f2a521eac3a88ba88f571a3c40b8567014a085c3d5552998fe54a45bd4a6f98f255dc5d3448f8676123a367c20f0a6229bc36754f5a52e51b640a863928d94fae10594ae9a3f17f468f85fd2ae149d632f866118fd29be2fe8d1f0bfa53d2367c20f1e161b3c537900d94fe07ac4d84a6f8d9e079c0f089ec8d9f083c785957324ea525c34788150fce207c83f8531092e4fac36784d9097e0e042728e85042e2992367c75124ee403410b86cf276229ba9f5d4970d1e4fac93b9297201a2b2433093b10d9d49d6ab9841b041e1a3c24b85310a5205d4a4b81e72af620549df87e70c0649d425f838115ae3a1293ac4d924ea1adc32e9296a4eb205440f84d924ea27bc80a8beaaaf72f245ab95779066029439287af2aed55e605295778896066cabac381025e1312ab9c5ff041e55c629894f4a89f19d4a27556d8a62125caaec05d00b21312aadc53d0fa221049629555a13e4b2e0ba92caaaa317f47d8554588660df41bf851caa6b327c3778b88a98b17f4314451d8cae1472830d06104d9083ea62820f253f440c21980ed08ca11c4019929f04da25b2a94c5c50ddd3a662228e98a53f17fc94f551f8be64e9a651c68f18b6328c61385f30cc213dc94b54c5841e10c488180ed01b611c4a58c62929374804317545fa012323aa10c8330faa402464853cd8926323a9d3d2d9217a2b2a97bc5f910113d4e2ff862895af085c10a8ad69e9f068c14b4f4da09a4e9a79bc2171ea63d347a78f370b160f7415492ef1f524b463eb8792a54f04d425450998bee49da830c5712935402e354953f0ac11b4e66b8bad19d21a442fc821709de1b4a629c76920152e6656486ef14dd2e0e2f985f118f12ddea6984ef2842197c5cc856b0c0a19f440e881b0ffe405c2f6928b0d552b7633092969597181433286a8954b12349a34a63871a4a9a46cc4ef24ed217609a94cc8e9305d418b46ef842e53fa256c6490c9616e2107d4a5041e12b42fe87490bfe17bc20d885d0dde329c62b868d15522e140528c9b042e205c3d684490aba088474c46ef895a17fc42e820f0dde2ab42fe8aa508364efc46c8605154d23662fe8aa5083623649df47ab8e9e1eb4401827f08924f342f246ef8dde1a3c25685ff041e17f434f85ef08361eac565821714c617fc62c8add27822f0a56ec68f1622085c2f782cb2ab61a52565c5fd0bfe106c5c493bf1706236630195648f572e0464e87ab27822f5a3d5c68f18a620b43fe80a5102e1eb4224847b2132084459046ef841e12b434785fd0bfe17bc20d87ab11b2085c3778a63814a205c9df874f0f5a5312377d51308361bbc62d48e9903a04cc46648d98bde17fc2fe87ab0d1e2e24404881d15b91eaea89841b193e2e04377c65f20c1123e6e385ff0d3e027c35e831308e2186c14680ee84f7096c944420fa94a12b42fe85ff0bde106c42e820f04f62b4c5628a6b15361a34565427b8bfa17fc2f7827b0272123c10b86ef2a6a320a377c13914c5123e09c8b7684f7338434681392a5220ca107c41b0d1e083c24787b1095a17f42ff885d04f617bca2f427b891e083c25685ff10ba1d24056869f0d3a17bc13d46cd8ff21e4a13dc0a502721a3ca97841b102e4a643a787ad02ea11242948319036e040c1be825b20ee236421794b104f609f40a5844f1fa639aa247c20f095a17fc42e848f0bfa2a5c10b868f0bde514c09a89a2891f083c25685fd0bde123c366821702721a3ca2946cd82721a3c20d88171066205440187c320fe4b64a9c955c891f17f42ff81392aa1083e25685ff10ba123c10786cd14de12b42f7841b071a1a3c9df88172556182c3f487ad1f3a112c223821925ee03e437746cd891e083c25685ef02720e343479544841f12b42ff885d041e371c34e869714c254bc2928b5303be2742247c4ad0bfe2174107868f0bfa17bc533881520fe20cc3e181392a724b445d2420f8bfa02b42ff85ef083655b4a8f820f14d25554537420f871a17fc34e85ef083604e43d580a32ae20e3434793bf102e4aac419860b0c0a1fa43e188e91f3a12ac10792f7091e124436655718bfe17bcab853c192da0cd4337830b278155c634788170fd23e74ab7c21515d5547e2ff8b752a3e2deaab6c68f0bfa17fc2f78ba7211a2e82aaad2d910021f9caaa556b8d1e1ec2292c675013e346c4b6852511b24cc497a8034aad314fc354485d8d3a17a442e5565aa2617fc2e0956520ee25b2ab2c6752a2617fc2dc85c106fe08f421780db08ca0b8c317556384222c92ab0c4d92769527e2b58605293d556e3a987692ab609fa84cc6950efa1da4174864325aa179412d8603062618bc1949098aab7) (q (ReplayFast.packedGroup 6 0x5d476c89191246247e48f8c209247197c88b94c7103a206c40f8b7f0ec21f3c80b853d2ab6144c35486450bbe0ba4ab18b84923f172c2e68b029233328c6534913864256a476c89190b2215c42b79595124607ec4938913123e108c5bb4919aae656ec2c885710ade56544958923128224642f99530984330842eb8b22ab771a443478c92ab7313ec50f55b7a2660c4aadaccd919aa2e748548cd0ab6715c446e55b182925672ad7c2cb06b14016800855d200956b601784a12af94c5e98b9597143a139c64755aba0aa1702ad4c09b00562372ad3c15f06015696050844cab4711fcabc55a1a20611bc238916aab3f11bc2aa559d864206b2acdc9db09ce2e4aaccc09b013a0c5a9d5c7af2755565e27d84e509ee27d2acac321006a564e0c188dca53f0c84a4481830642522494f818102bd56465ce91271725563e04d80990361145e348882d0f9a449c28b8bc508462f9aac6ca2708462812ac5d01d224e3192ac4c6910d1e3352ac3c53b20614a9641392a4ab0b18fc31c9296a53f0d2c339929f0611560e18990790ca956061b8842eaaff108c5d4557d8cb215c432a557baaf617cc2fa8b7aaaf72eb42fd8c82aaf314ec9649008a1cf019487355778ad61814949931eaaeb55d42f985f516f155d65d585fb19011d2612d8748aae714d4ab2c3212405555e5cd85fb18d9554629f8be0a74f108c9d355318cc613a494b552f8bfa47a2a94c1750629542632884b12109211642286aaa7770cd49dd52dba5b61652a7bc17504b637d2a7ac547228d53c62df85bb08ea4152a77c1d506294e5e1948f5297531a3c41687cd102e200c29e92c5272e05d432086370bd643fc12d8ba8a9db412410f4f538cde0c847a954e18d1a1a4466b5373902a205c83f874f05da09f40509372a9bf04bc0d6548986960c52a15c34b06252a963488aa4a5b315b42ca4f53862a0c4c0c0818320ee4eea2c5c2170b153cde09982ee9d330dc42194d1f89aa32663e487d098eb05d468d4b99a9ea18cc31f93768f57445c2bbd029103a190c6d3448f8c7250aa013c48f220611c42328f53091e10cc01080330aee55441138027294a440c219837d06fe00cc076826d01b6008405b837106ce11c423290630a3a556466a8bab19be32046748691042e3cdc29e8e991ec1009e24784330066440c076826d12da15dc24784332aa2083c3d5955908660dc41be80210066009c29a94f7098a13640978b990d2218cc5cd92d91995123e10785310cb6123c84c93c1041e3c2c2bb85258a4a26be53e81eb135d1c8e5d685f919c114960f381e113d5123e10785771a3e14c424b85290316196c9d9848f0bfe17bc0ba8f0b083614946408ce915a22eac34695768a4b14c424b85290316196c9d9848f0bfa17fc2f78f0b0a4a2b4c5628a6b0d1a197c10b881520fe4a5c26c948912f9149629884970a52062c32d93b3091e17f42ff85ef02ea54bc20d852509b2139425f838118c61c8c34688330f5e157c22345258cb614c49d985fd1b8e17fc2f784970836149493b8723975a338405282170e4604bc2628381089632643d6863b102d1c8e0cd87230e4e41fc34a863f05d9149632d8c75190650d42e2852518f5347ea528d1ea13317fc9584d1f8aee083c7858d1f29be3c2c84c84e51566079c5f35099a9c22b4c5629099153553860f38bf9179a426460354df95a2079c60254a98bfa1194a6b537f919a20fa639cc0703ce2b4a316c4930a2115de2bb95450c592e0e29e94f08aef083c2988f0b092e14a4a77865b085e11c45c19565041e18b4a8985311e16125c29494ef085e1194238857709fe25f420b90650c5d15de107862d1e16125c298852918e653bc217846508e253142bb83a898e714c424b94ef085e119423894c529da15de00f85770a392e0e9d992b126fd201630b85c10d9f0acc315462da94a1b3c2198371004200cc881846501b6009c831820f0c5a14d4a5494f68c5b1b3c8819529063e10cc01880eb1706106ca84825b0c5a4aacaa094df29c231dc639853d100918b6367910308e21194a9480eb086600c418f95090bfe0dc41bf862caa531b3c107952908660dc429a8033004e0084a7b910308ca036c83194a9a9521422a94c6cf0866440c01980ed04da25b43d554a1842e0854574462d8b2e0a04316529fa0ee0c4a46ec8dd063149d615d826c97071b3c94f94a50d9e10cc1b8837d220603ac107841b170649d429a85f10d1e2e6296cc21729f149d62b385f100621a3c5cc86a118e52e0e367820f17064b627d8c47f0ac12e0e219837106fa14d4262812f0066009c01094f709b20dfc018868f08362e642f785f31f622e0c32f92752a6231e25c1c5f30bde19f4a7c881d04161d843e7859705d62e0c6348645272d3ec62f78fb12aad4b66881847108ca3d4c3d551778ba22bb284bc21715c1201e322880698e7542412d92d497530ca418b4b99902a41fc25f84c509b204bc84b9296900b190481847ab886600cc88180ed04da00c407580db2a121a7ca5046cf8f56083c29886cf0cb64ecc2fe8f0b083620145d48ac6900b1eac10784970a6214a40c586cf0cb64ecc247841b148e2ea44024a6f902a201e83f87e705da55d42c44805892e14c4294865b276617f46e385ff0bde05d4a97841b174a31dc40292d90a4a336a402c807100a1c9c3d79578948f) (ReplayFast.packedGroup 6 0xe24337868318652636a4b85172b9a2464a4b8809107e07ac4c64f53905a1f34404883f1ea52636ae38a048a2f2464190898d0a2e0c84abf8809105a2f9c41f87cd1ea71ab496591268a2f14f45e28667092643fc965851697eb097ca4b92db263624645fa9551292e202441f8f5306521ab40f58a20aaa3246466b8b9f18e2085c40b87e91f3a3a1464b83890cde1a0c61d4bf597ea2f84aa893978cce4e5c87f47b188461ec2ae6c1eb1421572e29e831306320ca40ba90ff2b9318dc28955c7a72e1ab24c6cbd117d62fd4ad98c068d5f14f440486af107e2632a64c4f1026a1d2640a87630f7e5322357c53d101220b441f87cd0ffa1abc49185e706521d22ae2c3810b114dce10b9372971714f45c555c38a7a14fc51055518a7a5542acfc5670bcd51b6a3690fea6374b6c98d8c9ea65f4cbc46e420f841e14aa2f4c533030e17a42954c9f8a66061c19092c70a5a53bcacf4c89993e3224a90c6672a413d363478f4ca637125c98d55c18d221a3c6655351902e159c9a855bfa11211dc99555bd88de153a9ded3bd0bc90a4e0388292a6bf14d40c3935eab6f07ac4fa508784222c1a13dc423071a232484387c102ea200c13d8318ab6b085cad455b38926561aa4bd4972ab156c63189199082556b692383ceab531a3c8268f9cab2b014c0a447c5826a1f12ac5c05d043d4e2e245938aa8b3516460d84e713e5406633e90190d554a463319290ab0b180c29c916aaac711dc2a75557a6ca058426b5531901221a63ed883f10d14b269648510a9ef11bc88154d3a1861e32a2fc7cd0a25516627184f91425402e3e887bf119121a6333853f2015097e12f909510d15086348868f18d94c6e0c3853306424c6a0d8c057036121a612f92db04be0c8443485332a5d4eae9ca859090d321a412f52a5a9be12a283ad07718430bc41894869aae60c842fe92a510d2060c605907525a521a619085fd2ae63084a678f53068e187c06d848310d14dae1c09346894300bc01984a0a637127c46e801f2b614b6e1a58f52a54b19bc46e80332b590b3616682c701a141d69ce8399094130862fe94c50c560444171834705620c4a5d4c0db0aa9097e5d4825e983b1a343478ce8975314ccab2494188de10ba26ec13526d509ae30c84830c51097e12f957504d64a4cab98c9509ba136c65844dd99b22e7466a9589064220b43fe8ba919a2302c2449075268d09aeac49575064220cc3ea826b091a1374a2c8941291205d4ac5494184d61374a2c84db2b1255d441987d518ca108c7f58cc68e8b2eac18a8329209618e43a282e889bb4a4c26e474584222d3226ec26b2b1255d441987c3091a12a40978aa507021f54952817509b909aeab995892aea20cc3ea8ca518b2108ca2f425f84d625020fac1f50d8e1d1412f494192820c8461084ef125624649d5892b09de246440a907f268e0e0460e931b0c721984669856d25b54c6e48c9296983b24ac93b4b0383fe4c6a4a0d573125625049498c96928349dc2728c8691b313d442e426b84d6250494984ef091a0c8446c8b030bde55ec29e8c1d02ea248c3e887cf0f7e1f6c25384430ac12c0e246869110662a943e187d5070212a409784dd02ea248c893901d1989236619088d9160617bcabd853d29a6177c60e914702ea20fc3e78922960713bc246869110662a943e187d5070212a409784dd02ea2c0a26ec32109b92c0e491912718cd23662778c830cbe23642f78c1d02ea2c0a489c32112254a4e1908c20a15317f48b44ba9a15218142b59292928353dc5d49573184e1a441909489285605d412d88330faa449c4a08c8c975353dcab98c270d220c84a98842328420c845d455318d22329c32f853d106643fc3ea8329062a05d48938c8ca9ef55cca7b8c5b2ae6309c34888330faa0c84a448175224e313aa7bc691184e20b480b8c570642197c29e90ff15960ca462a8ed90bfa0e84adb9168a9c3123421184ed070e11fc25384470f5a1f029d5c637252d4d2e1c0928f8bfa166283ac3811db141ae83a867c984f309c2fd85f31709309e62b85f516d9244ea4481810306309a26ed5b320d6165c34e81ac84d7244cab9928f2b1255d4190826b291205d441987d50fbe529429c84dd18de30e423f84ed0ac11376246851284d755cc947957506424d2c26e88dd003e00cc13583a70bfa418226ed58910661f543e18175254a31bc61c838709ba32c29a5d5752b1220cc3ea8319062605d419492a518de30e4ada838709da302c2449346a54b248c9438c85084633a2947d5892aea0c8464a8ca518b2108c5d48ca9291253dca154ca3803e00cc1d34c2792da41dc33993ba92270c844898c21a91206041a594a527b22dfe30c854e9283108c6fa49138bfa244c1c08b7f123255cc1908c1d02ea2504abd84ef252e18dc9a34c1dab6641ac2c94c0b8cb230825bfd57312260e0448c832116fe316cabd8c97184e2e24653883308fe108c9d54b7f983a2dfc65184f7181617cc6114ca38a7a197c33e881b104a207c80b87df2ab61aa42b085df0872315a60ed27709ee302c60e957f184530862b692f292331a3ca70491392262464190801f11ba05d4ab9859904162504abd84ef16ef4a943b4958505d1250632f8941125613bc581d28f1245250698b92769257555c2f985f516e1248e246934a923355cc190801f11ba))))) (q (q (q (ReplayFast.packedGroup 6 0x41a40ba81872b7e3332489c1dd0a2e097c5d28951199a0c8434785f5105a1f34aaf89131971254635982069077139427d89d2891f123c2c247b18ae6511a369c7c7202e124c2a384d72096053c8ac420f8a8e1ec20f6d10f09ad077619081ed041e20ec27281dd12a214f45c8865f0d2217e4369495183ba07b441d84e5253e33120eec1ed1076083c19081dd0a7a25442f884e5064255fc5b749518cbe17c434886d3842e43fc40a8833065241fc3ea831505d205d4322851283bb07b441d84fb09ca083c34881dd0a6a274c2f884d9042e205483f87e705de3a1409786d29257124c4914913aa52449a41dc83b041e07b412f89128d5f17e435749138d22564c5c89559246120ee0f689131075248e3d8867c922717c493b483b841e07b42f886910642244c41d948902ea137456f821516ed244e2f8956a907748c45ca4807891a1ec640e881b0f9e405caaa85128e47207440d87bd0f8e555a37dc7bd10d11bbe32f883a8afb05d426e427b8d5a4a34420420f83da1bbc32f820f0d6609ec5cd85f10ace1bea13dc5f9041e1acc37781ed04f649da107c1ed0dde197c346820f0e4615f45cd85f1252d15f62be872389ca13bc643457d8bf24a5a107c1ed0cbe0c840c38533062a0ca410787b124ee17c45c8853f0e4615f4a2047b189ca13bc5be4723a9be53e2107c5f90a66061c32f90ff0a72083a37dd1ab15c11bbe0ee86b3125607b494f891929d232ca357c217102a18e63f3907f05de0ba409786432b8a13120f6c1ed0d22143410385350a2e571c84b8639122625b468d907702ea06049dd86510d5e14f441987d52b22144c10b86410c8a29ba357c6912702331a31cc1ed0d22143410385350a2e571c1908815105a1f34357853d2b96096c31c81752b22144c10b84890c82201a31cc691101220fc1908315065253cc8258b930c724dca357c51703da1abc0ba85170d221434ae3882d0f9a449c9498cc68da70e0426346af8642522460481eb148907b60f682070a2e571c84b86b319aa32c42b386af0a7e346c0c0896d04b641dc9dd867519a2181485e8aca8d5f145c10386b3122633620f6c6af030e07b2357c6d3040e145cae38321062a1abc194952119611b4e1038517253e3364359c1870d5f0c8418a865b092e3c2c64f86b3265d1376272929084f7139427d8a2083db145c5f981eb14610776103937d04be07b436981dd123209ec66b88150f7e1374521427b89de09ec357956f204d09ee27786ef0ba60c8459f827b16351b4e2f8872283db081c9be825f194e54f4a9a41dd8bd2081c9be851703ba24640f686d30be21a5440b87690fd256cca8c8b9e8d5f174c57541ed9712329ca9e86ee83bb081c9be825f03ba13bc0f68bad0e4655aa0f6c20726fa07742778321030e0c6412d85330d1e17c440a92ab0f7e106c29684892549077619081870632096c18a832917be25545c48951194e2e1434786ef255620b481985c50ffa07b40ee82c70df6567a103c2070a2e097c9be8c1d19c6337c5d285f50642202441f86af0e8b33347a98cb88d5f0c840c3831506521ab465c4207a22a4df410386af0a2e2ebc2f48b9d1a3605d449187d10f7e13744ed46af840e445428b95c726fa30742f486af0e8a335441687cd18ea248a3a2c5172b8e1abc60e819112da096cada8217102e1fa4742838f070a20b43fe87cd0d2a1da43a985672556179ca4682790c1203dc05486e70e2a1dfc2128923237a0bba357cc1d19b220543df84dd148917a60c38d1a840f145cae3937d183a0c842f48207175e2e747a98b92840f145cae3937d183a445441687cd0d2a1da4404883f0bd20c841038ce919aa14f449181750e89081e28b937d183a571c88a882d0ffa1f34404883f0bd20c843d895772b6a31bc63e86af1246572c33a860302ea41dc2dd820711b91ec666c87b1190917a628b937d2b8e30741908187062a17a41948baf101220fc3568b928bd3145c9be8c1d2b8e1a543a9818706420c6412d85e9180a55445a645e9830e0c8418c83150652145cae3937d183a445440a87bf0a6657342f481ad0a7204bc43e8c65071a43fc31b84aaab9b085cad48c848eef1d2c3bb55c78bf217c45d550bda17a179a88ac517170a4df46548c1d0642445464a8f53191d445628b937d183a32a41908187194a2e14404882d107e1ff418c88dd2aee096c83b82071942567c33a9114ab7f40b48938cb8aabf2fec2fa868f065240cc1658b42aa3317e410b95192abe2ddaad9c4ef16ee2024552857f2981564e2fc956b842e2dda9e0c613276218ac90a8628a72f1dfc3735027a04e19fa9bed29326df0c8498dc18729112e162fc85f11709409e813936ea5b71f1c40d52cba0fa0d8a950d4d91f39111e95084468f631a3c3d85097864200bcac94bf5a65656fc2a74517a782145a4c6c215212d1e663cc87ea8a2f4c6c12f8517292e4b6c48c898d17ea2e0c9658321101255fc41f95c7196d4b2ea4b939718bd2fd663c8ce12b6632ea4c6cccf19562e0c9cb451784be4b6c98d8bf5292e24641908517131a4b2cabf8695105a1d4c3e6937d2b96096c5988b912aa3085caa8537d901220fcae352cb923220b43e692cb175a4df45ca52cb9232205c3f4882d0f9a1a543a992cb198a085c893817506322d3c12d9551859609e2965c4232ad6402464882171d0a) (ReplayFast.packedGroup 6 0x13ec9bb48998a7219443398957113214fc77b81e1258e22ba44cc67312ae14e43288ef7258e078444c49898ca2262277fc5a5215d321e1ec8fe092af321c29f853d12ad246e0fd891a9def222c29f88709b8f19bc07249898a62249e6e385269237246c29f892681cb3bdc07380e300de01ac07288850ce615544ca81671c15039607380e501c601c433a8673131215544ca861f1ff13bde07380e300e201bc03686750ce626242aa89951dee3bfc2d08f06abd70e74a1d4995932a14fc4ae504da09a22d2af4c5ff05ba18aaaf3c81d0f7a41c2a14c6012852165aaf2c5fd2bc70e749ce5331857a4cc49f9559f8b6a4b22754c0411d51410e1519042a4cf05849334b7d8be22df27b8c5f12b3d03de0ea8f70808703dc0214f3981ea3ce20c2c533030921963008864a5db14c4976512d855e44b286ec06521b949b60dd926ca8670194a1955e18b4a43b44305267837253ca858c3eb007e01e2415c16721620f7c828882b0026000c93355df8ae64152aeec04d010d576e2fe95d9a78242929bbc13326ed4abe30c92ae868b0d141a180eea27f44fc31455d79dbe38c40b18ef8abab25b419a828106c50b6e05782daaba7016c0d455d1813602640d755cf8136027c29655cd85ea195288cd1191989572e328812cab8b026c04e9226ab7f041c05b55b38ade0e6c2c854dfa9be1662ab2c7170db92e5e32f8b96aa9f16cc32a5447891a12aa658c6750b7d262e29a9447006921962b8821b0b25142eab981dd0bfa142c8b4821d1db2196496992f5074d142eab285fd2a9e07744c5821d0112086c2858327247e17f42c8856f28ce56cc0d0886493174a3c285c1dd0a1632c4186898b0bfa56fc10e8089074e553c1b79335262e3dfc7188fcf1f7e092c1f285a1161156fe8379115061a0c9c14b933d20de06a40c083112b4d56d62b89528ab6700d40c19466a8d700d40c18314a04f51ac813500b8a7e45727f5d00b1fd5506e2e68bbaa8335064a0d8db4ab3b175c9305593aa4e18baac8c5fb0bea2f32abfc09b013a0c62ab7cb9f0c5d538604f94e0aad717f4aa7555fa4a614aaaacc04f0111555e06980df05c5425e2eb85cb169506160c29096aaab1554295552781da549aaa8c0510111553e952953d973e18aaa9acb9f25492196285806d03f64c5c43250cb81d2432aa94c5fd0b25549e06d82e2aa4314d49d95281805e4a02658c3252a4e0772570ccb115c2330a432cdbf10c9539602e8590a9c30dc401a491f89de247a75ed4e1195136fea728dbf02ce3af2a8cc00b0fc153ce08b8156a9cf0b7414c54e582c205b46ec54e199d23134642929319b1537e1d3856f0b2509862f18260a287450c183545f8a7a14fc6584b97a8d62e5aa0bc2bf047d262ea0b898b0bfa517c02a821f0ae21642a43c2c30c3d05fe0bf81aca82f02bc4c585fd282e1662a2fc98b251d443e299849f030a443ca2cc9410a59443e299910f0a5210bc0c2904ea88f04fc0c1959ca82f0a2c9525407961a11fc58c537fa6fe1aaa623cc470b9a2c3a120c2411be2501c7965373860e4a4609486549317015c948898b26e54f367fb943120054e061ee83f71c554dce94892e51c3b015c8b84b9f81b2036c30f4b95973e14ec5ca42418482387297dc469090d4a46948828b015e17f4952d2a50c614b26160823ea54b121c235862aa033197c80c50fb8cbe43ea948c05725214a7e23f844ca52717cca704241849a09047005291864e17f432c85930ade505a643c9790a76259227ecc8709f93ebe7198faf048e3e0a946c4930a8e424a918c535201e00d409f84c0a42f4beca2c51ab946614ec5154e1d9eda501c70e46f780d21bda88ac05b0291049609286549ea73d4c7b6824b1c39443e2998526a17b14f496450a1815e06ba84bc49f0a5141a618695a6a04f19846604f538492094c7004cd1a90e451a655c337242d13f627e8bdc990f321c26f8c8709ea278a64dc473082d3226277954e990f2f4c27589e089fb2fa427089ec89e713cc27e8a1298fb12344914bad882e542c81f47ab842e1eaa5cbc665197d2e3613682bd056218ba5c4c30d06012e16186830696fb159c2f246d38cce1b4a570c42318c929be1a590a493a719d42dd49518d1a1a3c6534517871a145a495c321030253ba491d45f105907b633381ed0d511ace190834f03020c5228bc38b182d097e1a6861b0d71081e24693cc83bb077428b825f040e337c35984e5196d1ace12f81dd040e32dc12f851703ba081c66f866312461accae09559252d248e12f851703ba081c66f937d19c2197c64d8321196e122c29f892b1246332a495c20703ba097c64d8cb70916145c66f8321030e14cca6f90a08bcf15ac2f3491389ca2542391c7232029081e9be820703ba097c19089130d66274c2fa8ba7171a2e5c5c5865f09ca24aa4e9c9130d664df4103868f03ba097c19094e9195632ecabf8c5e92a313ec5114913a6fa081c34781dd04be0c843a2891312a217d45c08ba7171a2e5c245865f1716248a4a8d29724ee5392489c25f03ba4df419081870a660c5419489130bea2e045d38b8d29be21f2489c321030e0c54194937d193e1224299825f03ba081c3a2868f106632243e192a48e8b13bca73420783ba145c12f891319c62e942fa82070d1e0c8435987449227097c0ee8517174a17d434783211226)) (q (ReplayFast.packedGroup 6 0x195c514865b09de284a8f6c5f923d958263748e92ac0f1b6c03b560587fa3632b01c56526a542c607f90b09e9b17c47a6560189f62862affc217147157f609a8aaaab1f04bc34c869b0cb6563c43755fb890a18c2afcc6170c55570e34c864d01c2573c2a751abab8646aa80ac105202957de33a8308abeb17f4a6295650c5557ce4929582abe302bc14c55ef8cb60c9c92555ed86a6057aaf3c65b29df0c0c18381d126e6057a8f6c217091d3dce00f91ec9e8b08542474f358c02164a713c1cf29dd37ee79a8e271bf53cd679a824704863d1279acf35049a3dcaaf0c2e505d5572634e869f035d1eae32f85f90f5556fe32d85310d4555968b592152111451e29e9146932b14d44ca53e386d6109c9f18392a9e7012cadf547980b612fa841d0710916420a9b6c49326d951de29a84c4a8db1a6c34c81ac9d0f066474340c788c2031aa1cc03f06d610fca1c9424a8b709d421f88d6a84b03cc03d541f88ce0f32a0ec53d202e1f34ae486a8a8270d1435d540b871222d2744c19303323a22764cec91ced4fee8fc93ed8042021a766ce7d032a3b32763c1951d8d3b260ca8ec8a77739d47358e7708c207cc1b483d52bc13a1e0c98e869d9f3a040ca8ece91bf237c10b8946a6ef228447382751d85464601e9190a68b094c03f52d1807a01e277cd41302e6059c77c52c7847e0be485152bd8072029a92cc11f02f148be725850f1c8947de23793dc9d83059c76051e58a1a063a8c8c24d00ed45be12585a10d85457e1fe83c6a2b30db422c83b8a2a700e403c513988ca5602873c0a513b53fe600e8ff8a16f46144b650698eb63c52820c68d28d93bc602e803507363bc280ac2a3216e410a7fcc03107511bc63c486f09fe7043c92c4f95809e089410f8f558c02164253dc9ad03d629ea785c04d02913c1e2368377079d3c0e2cf93e90e721fec2ed4effa50a0ee472ec00f002a44225b9c53f134f2dcc0f581e7134d2dce4f181e114ed26ce4d989ef03c22a024d9c1eb03ce26ca5b6c5f50c1925ae1b8894091b74b44306457788c6115c2b041ab8bfe06aa247c48f0aee19ea46bcb6f1cba2de446b88db15b617342e985d716ea2dcc5ae8ed90bfa0e041ce95d916da25ac5bd4ef788a21202778c05d044d397684a8b5303d627426e3c56d21523b64855805d29e208ec10f427b89ca09ea6e0d345091f18d42474c758ca614a4296837f1281265680784be93130c8c8a9497980ba53824b7c5ff276525ae26f95e7257925960368315024e00d24aec50f1e19255e14f947892a7337c493c5f71901246e031916e922300ec08c819301f605e4ab28078921710dc9fd48fb838e132ca7948b988be4fb244cc453099a4fb2445c10f00d607548c84885813a0ae4077487b88b20db41db487587fa47fa438c119036e05e2436c3ef087e48ba42dc1271d2d1c0601d8700909b06fc0ab4849838e4792418c53128b51c8e1a0830881cf14cc8f440e581fa01ea030d40b00c20394073867701c601bc01193bb0619052e07d8831007651da073c06f00da0c1a072c0e501ce257442d814b1236008c00c84ff0291052e073887101ce2574a0e830b03d623ea073c7230296039c0718555109226546e0484990b614fc42481eb12212126185941c8e470394011801902921c8c4ca84ff12351c8e0a5806110b6038c0378023277607ac485414b910a3bdc42d40e581ca039c071855500e201bc036814b0d1a1c8c32f8849257a206c80b884d0a7e1ab4a128ff31f2a3c0c82082ab099e3bfc08b81c502c605540fc91f6909b2124072806d00d636fc43848499ff21c8e0a58723109214fc2738f549093018442447238296039407380e30aaa01843918849a10a2572391c07100da14fc42d94251e0641040b18884829703944b2806d00d6222c2738dbe81cb008c00c80e512ca22e40a5888b0286259407380e30aaa01b47858957109250920a5c4e711150396011801902920184072895710b6052c4ae806f00da456478386ee829703944ab80e701c6155439180e701c61554a12885b00da052a424c1671e051c8e272806f1f2a01b4781942502ce03ec0dc887509ca199c37782ab1091039607380e30aaa03920a5c14b1e06059c44240e5892e008c00c92c70285018633780611ff203920a5c4e711090186030814b109a216c39181eb11092136337814b0ce62652391c90b10b619ac488853f11f5052e391814b0ce6255a0a5c67700da01ac011801910f614c4299814b109a14146df484d909a54e4436487b8e46194429c8926909319f441287df10361f1c40e87cf09261374804856109ae024c22890e6892b045c24a84d68e471c8c07180610cee01bc01186ef065241a2391c0610ce624440f5888a83b7061c0a8c321062901866e386730e4601844b2897918ea1372030c9530e4622646e383550cba01840a8884910e219f437790fb104a0abc3ef856103b607a422b915e82a321ec33a86ef21f60abc1aa865d02a225ac302896e82a340540f0881b0f8e124c26e84d702a244e243dc67510f6507c87d49539ff2371a391cdc71ff21c8c07380e30ce615544c4472381ce038c33985551132371c39186750cee01c4037806d00d6008c00c81490a0a3e547818e5d1fe63bc40b18eff10f51c8e32e896512a6122c391888aa15f42640ee4ff989ca3c1e27d8870915f) (q (ReplayFast.packedGroup 6 0x89e014801b09ea4d9c1138191028617843bd81e1044d1dee43b886b0846220a2f0c09f0132026c8dd88ef03323a32113c2270bc2571442884eb1135178627a9367044e026404d85e10ef606a444e88a911261a442f98b7715ba082c85488a48ef7089c014801b025e050c3bd88588bc3026404d85e103521dec097822710b321645cc45e1844e22842e9888c89eb089c04c80290036026c0a481a910de1784428889709ea53322f0c01b005205244758099013606a443782271d8623bc47a887926921a3c2f088091066205440e87c320fe4ae4177897f11bd23d604d8099003600a40a481a910de3b3411386770a0923ae4758227003600a40a48099013606a4437934911ea214427a889691eb23bc76180e101be026404d868f0bc61784768881520fe0bbc10590a91166187a477c09f0132026c8dd8eca91d7026404d801b005205240d4886f044e23ac4a5892d0be62e62475d4cd044d234e0998b9890f321e427a89469197026404e921890bf087c8544859926e23bc46b4227844e21644568889247e0c940f5890e90b3089c0f0888885c7108c2f993bd0a21095607080dd013e026caaa422784aa038401683cf01c200b412a9055212a089c4bf88d303d6217a113c25501c20264014801b0056026c13782e30b56470420184ff24fe05240d4886f2876089c47588cb11f221ac0ef889285c709548e08403249a55fa144c3e511e9095612a828910b219bc84a868512fe027404d82e305e20c6a467c0e101ba22de9b3854e85c7037c069801b00560b8c10f87a18496094c1288f2a85130954467825104a6092c06f80d300360274015809b05120c6c4bf82e3043e3cac1788f3e8a27124c28942558f42095445b85fd1b5f038404e809b063622cca43862a9b4b1684727497f813a026c82e48b781be034c04e809b05124174171477b864e48fa144c09b1a3509563d0801b005642a410f87a12152082c2b68cb112fe0b1445b822b013a026c9aa8289119e243c12a873f0ef60d64194831a851342a4144905f0c4a3b642b68cb10cea166c04f8099011e00a400d809d01361a141788c0b2a1248fc0a4886f1b6e368c6d98db91b7636bc6de81c1054e11641b68e2c92ff42a44bf935c93333a2c764497f81320274300897e930717fc4bfc31f052923ae04c809b0352027c7698ee30afe4ddc73c48cb81324c4c46548e79cd215fc73a48cb8132027476a8edd1cf6516c77247a1916e1e82463d2010c5122de069801b207d22ce04e809b06960c6a3d0c7a1116e037c00d809d0056026c82e8227118e168445988e726e208fc6f648b3916e168400d802b044e1e842e480df005608fc45982171bd9231e00d802b013a026c82e822712da037c069897f11d6085c11f88cb05c621ce6f78dec8f4319d44638dc50f4258b42cd88b701be034c00d809d0056026c4cc90950d0a089491382f120ba0b8c4c18da509a221cc47f81df1135369604f808f0136394c6f48df91c16389422c81bf1fa5266604f8977132225842688e53084624f2463d62d0652231c04f809b26ce369429793890ca2194c2df82f10d0a26644b0894f28ca22b23d0c8c701c203742aa87a09b8b231cb194da5918e37ca3d0d62d013e027404d87a11bc2385c6e58e190a1e37123d0cda50f41371604f809b0cea0bcc17d8cb10ca614bc34289769b5b00b400d83a89b4b0374014815e8f43166c45b809f013200b400d809b1b8a36946ed8dd50a1e117c0e1836d1c6a0aa414e8ddf1b9a375c212879f0f4243bc38d83bf07724f6c26483d107ae36b46ec8dd109760eaa6ebc09f1baa02646d2843b0c4a375a71ac09f1baa0db404d8dc508be143c04c8da50b36023c7eb8429084a10fc71a96351ba13f5e0e1845f1c5a375c3cf87a121de1c6c1df83b927b613241eb8dad1bb23f5c6e84e358cda027c6ea80991b4a00b400d843f1ba20ea434183ac9c5b01a407c90f09c2343bc1dc4df381c203742aa4de5813a026c6d448c7918e42926d5c09d01360c7c18b4da9863a0c5a463c8c7270e264404f809d1c2238b430985e31c6920f641e918b1e79260e04c80f5020236a2463c61305e2170245bc09f013a026c7228e151bca22dc46389831c5637cc35095991322178cb188e4f0d6a48bc4bb93671b56253a6f9d5cf0c2637caae7d62b2c5e573cb19c0e101ba155ab17c6510ca616fc178962d8136027418d562b8136379404f962e9be7027470a809f1c8a393c2f189909b5724f4b1a9632918f026c6f280991b56037c069801b013a00ac84a82251be6231c1479201052e0c9c0ca88a1042a2232463c0991b56027470a82752aae22cc1278e20916f58b4b1b88c70b92216684a88b703d62162463c0df003600acb1588c6ac6f260c2e488ceac6b00b400d893d075a108c9b38976ac63266407080dd0aaa58c2b19c38d1c6d58c6725853f12c158be295922f12ed58b646580df003600acb15c23f1c0a09141128df2a95f174c10a94af222d58a62ff91e8ac4f14d41929202ac4b1a3cb11c5f310113d162e98f44ac430c7cb0f82690625587e01a818d0629522e30083a32915587614b961b821202d2b0cc2e702620baa397c2830e5d369e3f28da70c86161ab0bc5f7091d58568bf85ba846b07cc1218234ac27327410a8b26ac23085452c560f8c860ba2b05c16f2c1558368d48224ac17) (ReplayFast.packedGroup 6 0x48f25bdc5f90bee2dea683ce871d89237e18f88de9a0b2f7409c8a7e99ff52cc50f49b7936e3bb421f8e7a936f111421b8e78935b03fc8ea8b40929710dc9f143ab82ce05620bfc36925dd00664db82dd1a0a05fc4a5806f0032192416f82d70bfe0c144d6801f047e18a430a8349075505fe67f801902fe0b746838a48929733fc00c82df05ba34244d684031295342631289b70032192c32482df05ae0b742dc823f003e26b267fc17f05ba33fc32d8f0b1a11342e23a959f0b6a00cc1e749b780320b7452489b702fe0b7c16e880d1a0e342632b830d233234646bb8d871a8d341e89e8d051fe635e42ae8d749a0b195c1864d03837213340ac4cff80320b745244b2380420f224dbc649060e195c16e830c884f045c86e40198cae0b741868427003205fc32d82dd2b2a34646c3892d9aee23e632b865b0a09109e16e8427125a23e416e826f106e064432d8b2291f326dc07f892d003200f432b82dd04de0c3421388f9014e1bac36f807b04a235ea47cc657032223e2591c147033234624dbc92d003200f432b865b05ba09bc4db830d084e35d40798d7b04a2509436e86e9014e06440a38d191b1e05c46bb49b7925a195c32d82dd04de0c342138837032226dc0a38d18936f340c0cc883690db03cc89544278cae0c346814025886e2d042f187b50f3a109a00cc0fb125a00640bf865b05ba09bc591886d136e3414012883703220664a388d1c936f0a044db86590cb633c602e83ac80330064591c2dd051621b632b94dc80330b7400c803f02fe1a6434d865b10da342467f83eb050200944db80790dca1ee42ae8d0b164611dc5a08d07086a14342918cfd035e06dc488947119f12d0621b8ef69647343422b8941090210dc683486d82fe0b74137892d0cae537401f865b004a01e441b86dd03220664374947124ba3482012c65b02da4c2468c40199ae224b4312817f0c96192416b82dd0bfe09bc00c859b0b7616e4037846707560374aec80250782100c4368d4b1b1244840fe927102e6341402c883703323472436c1b500c600fc43682830516350c6ab8d510552544c0b98d4f280601e2436c657164607f493880592a460c3468c8d771ae6340c0b6803f033221b2591c0dd00de01cc34d865b04de354414b8cff02e6080c41b80350322051c02f402588ce196434d9055208e00cc01082251aae352c6a78025050633fc7138349087e354c6a487438d4e3062012cd570cb2196c6a182a92a26353c1b585e3187e308c1c69106803324b431280630cb2195c16b801900de4cd411f933d1aaa355c01981f11a8600949208d4d0b3a3502012c6251aae0aa404a826f0906548c1d58d4f036a178c22e8742803335c4496862505ae0b745919121050226dc6788b41004a00649384cf1a48233c46c68da11ac235946c9836908c23c3c2d290ec99e3196432b8cf11a83311458485d318792d063128d7116460a0434d848311be0eaa591c6590cb635546ab8d411a96167c1258b4116460e3458b4d71925a189432c864b0c92196c16b83a507fa16e46b8823f295635546ab8d4d1a820ab412580c69ae3196432d801f235134de156824b23050eae32c869b05be17fc86d918501324d3a0bfc65705ba0c346c2817f024234b40b3817f024234b40918d370cb252046a38d8501f60eac36d8d5d8e1245221d5c92d25a105fe01180290c92195c32682df05ae0b741868d99025a05fc80f80ee82ff361416e8657061a346432c94811a8e05fc6bb8d8f0062007432d8d5d075635c499d8d7a9b33366432b82dd061a1964a408d471a32049c69b86590cb651b40c993b9042a266a6cccd8505ba05b468c4d8f85ba195c186892d1af609440b68659138626e42bf84091ae135766c280730062007432c865b0bfe35741d684129abb11d43144d198cae0c3468c417f9b0a1964a40802300521a6434d86570cb60b7c16b82dd1aba363c077817f061a35ec6a38d1904a205c46cac9bd0272266a6c7c6570cb6120c98b4d879ac6582a6aec6592902195c6ae8d6329b9361600e82df05ba26b26b1c6590cae196c26d84e52c253576b05855f1a4133ce23a83ce997f32fc2e98b2e99e333c42cf85a11b2933c66b1859d1ab926b681f8a48928f448c240492d85be0f444a389ad1b6624b46cc8d871b1e0f940468cf2925b26b46d9892d1b1a36141f083e51b123fcc678492d87a224b26d9cdb3135a251c1e886590cb60e946c34db387a20b7c8fa49ad8cae0b7418689ad07e235ea4d6c2dd135a292632b830d19dd26de019802121c526b61e88876929700848fc494787a2251c1f483eb10ee33da4a3c3d10cb2196c1d283d11b1a0fdc43b8cf0925b196432d83a491f3196c0a3830d02da346247ac2a9260523be00983b691d723ac7a48f83048638ca475c8eb049609146f848eb9e5a094470048dfa0ba073418948a9935a04d455348a59ea63eba44dc10b25f521ce43981eb03c22922439c9b703ce266a12ac55304aa03ba3d0cdfb11361e8443948a1821e577244ecad715ed226e6fd824f04a209146ff48978bee2d72449c5f71011223608f816701f600e40ca9175014e09bc8b2912491070f7c1e98e4090f304340464877821a022a437ce5907ca3fb242fc1392a861d8a015c01b0056217a42cc49326b121469eb87dc8ef7026c18d45e188464aaa27ace8f1d99)))) (q (q (ReplayFast.packedGroup 6 0x35c82190c51cfe074c73280e3099a340c81f871300a21e54a3a8e74a18b567c73b84c9137d410e73e81d103aa399473f84cb137d407e0718e64a00f05cc73e43c79d0205cc7388e7d1f5e0f1c73581671b953ebe230845708ba39dc73d8e791ea7100c82343c784960ab40da80fb1a6e0f441f283f107ee39dc73a83c71cf53cfe26883bc8def06d415784610dee134473f81cf1cce4bf404990dc8def50cc86f80950757003c73683bf0b364cf2071cda301f639cc0da80e301ba33e479f8e831ea60eac1288e691ce207f499a8faf05f2166c2d68e770caa0f9437b8e7f039e399c97e914926721c4c8288e750f2a1b846ea8079093e001c41083b91cf6116497f43ab9e7e3a0c6d180fb036a03ac8038e69007a434403b8e670db61b740e787090f0639fc1d5815509a2132c0098e771cfa16d498e927f1e0e100c73a8e79121639ea803cf3f1d06368c07d8e731f5e39dc1f286f700fe39fc36d81cf0e123f5e8a48e669ea7368c07d8e73036a39bc150835704a6477c8724f3f9b4603ec73981b51e7e3d4c73381cf1cfe1a9c7eb8fd31cdd3f5e6d180fb1ea6399c0e78e7f08c63cfc73981b501c603740318cf91fae09447348e7103fa1bdc99a82f91cee16bc32a812b1baa39d48a593392a321b6a7ebce731cfe1a9c231860301f606d487287d7225a166c35e933511a243547344fd381f60d5c129913706613ebe07485b526591bde07d81b507ca134422f86f710560abc1508e7b1d063ea63128e6e9ea73cfc6d18fa91cee11847a94fa9823e3cfc6d18f5308ae117473d8e7906ee06d40758da3267239d41fe90549ea7047c04981b521b13cfe15783491ce53cae03182ad0b3e44243f080052c0d3b16038822701de4c0414d82bf056a39b47358e6f03ee3b1411987390ee6481c781c5e31def544c73c4545855a092c227847308ce11b43088e7f1cf639e41fb80ff0a8a3522776c48322fd3b9681f8da29dbb089c6e28ed59af239ca6e2c2a1055e39bc741811108d645fa44ac3e50496168444a4541821a0acc11f903f1cca3a040108037009e01444738ed51cea3a0473d83e9021a022c76e84071cee114c1b48dc50f1a1e0c1c98541136d3b8e2ae8e7e9dbb37c473d4ed580a239d42cd810d1d023fcc73e83ed02d2022c2028e77099a340c82994749da710149f690389da310148fa4ecda1721ce43ca84cd28e93b2e73488e71e053b261e883f107920dbc73a4ec5844e16842cf8e7723623a0a761c1c500ca003487a91050e66004411c400d801600348034e8f84721c3c9e84e538372394a71ace351cc93a2e14e827105a13a1e8cb8e7e9ca739940dd8e3585f639ca716d0c500f5389673c8f071ced3866162847b0226385e0878dff9cf637ee2038df18abe39f26f7d3e9233e39a26f6c2271d0137a6035810d01dd37860dd82a10fc1377e04a82a721e9376e14f82a51cde461c7364dd988d6465a6ebc377206937561ba92f89ba301bc67c919100ee39a401b81fd007e00d41ba8e749b9b39c46e5c2f71cc937161dc92ef0b3616847418e6b01064b22082c10507a61edc5a04dbd837206dc6ddce651b6f388c7334db387a639d402883d1011136861dc8d998b423a022cac1fd1cd20814041428f9cda39a4737828f04e23682102c205040639b410580db021a39bc14782711b321004740859511ce36861278ae29b3300cc82a488b88be222c73f4d8f81fe01ea366c6cd0771361e13891b89b0b0bdc73846cd8d9a176a6bcc2f11ce135ce8238e769aaf0254a224b6d821e2db41e8919e96db040474082ad08c216946ba8d73101618443ac810f00d60b1477f82d5036a0cac7398d571cfe11a49808b6c9aeb09247404d738b4a11848778733077200544304b6d9cde39b415281f70b4a08cc39987591d022db46b8cf151ce52db62308b6d1cfe359608081bd1aa5222e22c84531cf239ec04f888a96db0a740fb85a1049208cc39c877303aa0b4c2308e7b08d22db2306c3111cda43ac39c87730c1a178c9e58e789aaf0a7c2cf84631aa615143084d538b3e09246a98095012639b41888e669aa70a7c0339109220207c40fb826f24ea39b269bc59f1a9634da6a6c1c9038239fc2918e669a8f39ec2cd829f1a9633e48c1845308ae115473b8e831cfe20a473281d31a8d352e000800d2489352604b84512305351e2d5815f02524bca6a1d0471cf13506732931121912db62d2924f0c2120e61698e808fef4cf473642d387ba0b4c977836706da39e42a0c55d1a810b4e6a18541208639c41248e6b05e239cc0dd810505460b4c137845300d243bc87a80951a8d15062a082491ce239ac17883571ce515066a1859d07ba0a8c082845300d233ec168854107721e4c87787f90fae176c2ee8fa90c222db497b882d107e1ff495f90f50656151484f4541854604146a182d10b3a0f742298069001e15041de879321de1fe43eb90f50bba18445b6832b0a8a20e22a0c00f054604146a182d10b3a114c03487f7101643d43088b6d0a82199c19590fe8fef0da473a8015000e0a8c0828d4305a209bc2ce83dd0dbe1ccc3fb807b0466176c6d18e6b0af201448d28e6904e2351e83b8e6c9a8716741ee82a308a61d643aa90ef0f364bbc1de861106ce0db429f8e791a83250473f4d2188c24f0c7414d1d9d02343612291991cd1342607792af2336) (q (ReplayFast.packedGroup 6 0x20c2358dda8ee7071c0e18dba8e73057c73245458b3e0ab412582330e721dcc2a24def855a13442d28e8e9a07115c230845d1cf639dc73c809f105d208635281b901a639bc041807302ce044c73882f11ce637147e98e80829f0a9c7364013838a1b7c03281031bbe39b436d878b029e002c00987e105560a847358e6f1a06368c99e859b0b6a208473b4d03840615023fbc1c500ca040c0b38d0d1bde1b6c36f878b0e12055400580131a063a0c6858e7708a620846ef859b0fed37be0818db780f2350e1fb8e809a1b071403281030002001c001803d02aa39a4389870d266a1e542cd88211cee16d47418d0388ae0abc87a490b9ce6071473281c11b6d2136041815e81cb091c07247fb9cea39dc1b4845300d2027c1e88103010611bc3fd8e83109a01ac0868de922fe461415a8e6b1cda39cc2d281bb1c22377a426c47b08251fee237847b01060adc366cde90825147e23a8083056e37b46f444cd853e04040f982330e6242fc3c184cd1cfe11549e780971a85133623a904711aa415473c8e7506ce242c74043c7856e442a1ddc0fb02e601e2130c2a904c10cc6087808a836b3a048fe837706de39d40da8e7b136e0fa44f841b5a3fa043c9f640e381060a6c1518de91cdd020e28f8da301060f441dd8e7701d6035c7804083866239ec04183bb1cee114477b4083866239ec26683311cf6040c071851f1b460f1c0418e6b00ce0cc473d81030d9a06d415590f50e660eec73b82390022407c86e86f782d239f2366c3311cf6040c1dd8e77010639ac07580970126031473c8e6706ee072c0e681cf1cca39cc73f8ec3099641542038e7c8a3f0cc473d8103010639ac740824b0d9a3b8a117c24b1d01038e2cd83bb1cee0cc473d80e31b4637ec1dd8e7701d60f32071c59b077639dc1988e7b010639ac03381b501d6038c28f83c9252a0dbc73c809726261bca071c0831cd60aac1178e7321aa3cac071451f8b36020c735851f1cfa401c740824b109a0004773451f877639dc0418e6b036a0ffc7408e75049600fc48d80970a3d0eee1988e7b07760f1e73281d31dc50eee1988e7b08a6020c7358067036a0eec73e8103078e134473f81d5039e39cc73392fd0556024c87a90dd21de059c6d186f70b2b0f442068e81239a39d21e3c3311cf60f1c266ce7303aa3b8a1e3c3311cf6114c08180831cd60aac6cc8ec287770cc42af8e7a8663020c73583311b463a041dd8e6f1a1a0eec73783311b46020c73580d7099a1fec73e85950e2640d473290391a0639dc2028def078d340e0b48d02a0733a041988da3010639ac06b85a1207239dc0109224a06b0eec73783311b46133474080831cd6035c0e891991ce639a481f82ab03e6008481c82328ff70eec73783311b46103c43b44cd877639bc1988da30e721e5426688768b2b1e542668e810662368c0418e6b01ae40dc0438595004240e22cac3311b460eec7378795099a40ec3fd8e811cea239c1f685da899b3a041988da3010639ac1e8840f080a102c73e8e771cea1684a3a84c9099a410c73f43bb9d020cc46d180831cd606d4124829f020240d41e8840f080a102c73e8e771cea16841b48eff0b2a117c39c8e7f0f2a074c1dd84cd1cc940e62cd85a1207239da81ac0831cd63a0412483311b46035c81b8087233e39d44738021251e2c1c1eb90351ced410e0e98e648def035c04543319d0203ec19843c78c4a3a0a198c6f7010639ac12581b5078e39dc2d083e51dfe0aac73990d506623cae863807e878f020c735824b0dee06d48218e79012e434479583c71d06435473982ab0d92166c98e50d583a23f5e0b38e649e57410c73c8097010639ac12586cd1cfe1bdc0da80eb1e563a0c4268e7d1fae452c93f8e749faf020c7358067036a1b6c7eb9328909b020c735824b0d9a39fc1fc884ca1a3410c73c8097010639ac12586cd1cfe1bdc1e884031cfa401c426c07f0db61b7c384901b1ce607440e68e651cce132c97e884ca087020c735824b0dee06d482383d108060ff473a803f1a6e3a0c7738fd7853e3ea2773d007010639ac03381b521a6024c73381cb1a8134de12582ad1a6d1bde0418e6b049603ac06086cd1cfe117c22d8e771cf20ddc21746cd810639ac0da81d303aa3994a3d8e728b2b033c0418e6b0b4208da28fcf071cf10f8634e8630866306d40e881cd03aa399497e8ee71cfd056615182d481c707440e68fd71cc9020e6c2815901c63a0c1f080d71d020cc473b859d0d9a020a198c0e31cca01940748595047e150433a85af1cde39c474182a302020f840da8cf905e239cc32a83571e2a1d543b59283066239e43538e7f0a3e418a041c0e31d06399404185411cde040437b8ed48107035c04140e39cca0f8406b80e9208608fc071959f0b3639dc36690c582ce368a366ce811cca40fc045804f00a20f440b48e7511ce39f47f983691cf6114c366504381ae007c81f815982b2399280fc0eb01ae101c780cf01010d0f866e683e102b3368c0b3815887c30f8406b823b029e3a042a08e6f049e473c73443e181ae03a4041823e82b33a0473882f705e2407a071c0e9047e3a04acf8e770b3606d406b80e307c2368c1f290431cfe117c6c28e6509a23cfc8298158a087074c0ea901e87c33a0481f90bb009e4b6447389c281c7567c73b80e9047e3a0473e83e10b36) (ReplayFast.packedGroup 6 0x63421a414fa50a39741df412d825a05f40a780c902ea572c0028e7703f2116473c8d210b7d07e6049814f1cd6032473281bf025a39bc080817d0b3603146ba86c8825b04b474180c91cca06fc04980051cee031408a80230052020c15b8e2503f203bc6f481111b4639ec0b3845321b907e60968e83019239940df8093000a39dc03280c5089e11c423b846b0dfa39e473f8e7b0f2a0db42688db3076d05f6737817d029e39ac0028e77019239942448e7309a6222c0fc44d39cde12247398101025a3a0c0648e65037e024c0028e77018a04540118029220a134473f93df242112260be8101029e39ac2ab80051cee032473280230052020c227845301de39ec08781f99052368a0bec101025a3a0c0a78e6b019239940df80051cee031408a803101da0b0c15e8e731cda16dc7738556825b04b4737810103f104b609680ed000a39dc0a78e6b019239940df811501060ac473681f71bde3c3c73f87310e2e49540be41f9800a39dc23080c91cca06fc062809300ca1bf43ca9111217e053c73585a5022a437436482391aea00540f98e6f077239a41e880752076368a096c0051cee11840a78e6b0b4a03240ba8e65037e024c03280c5022a008c014808319f604b424482a522221bf486e91050d9242fc3ca84d109a635d411c8e7f1cde00540f981f923260ee439d8e7b00ea0f7412c42a5800a39dc0648e65022a008c014808301e2040c0778e7b08d2119473f8fab1cf1053e01782a5029e04048aa8e6e829f05d43a3814f057e0acc73985571cdd053e152814e8faf11a42a74747800a39dc0648e65004600a4041844f08c2117c2298e831cfe39ec160919301de043c0968da3093e20848d142a59af20a9237bc6b523450a961528e808aaf0324732809300ca49b2152ce7302ea001473b80c91cca008c01480830dee0b047128557089e114c0778e7b054a043c36d8d5d1b45155e064800502ea1bdc1608e250b5a39940df80931cee01940628115010633e488880d10ee241444248e7f08ee0ccc3528557093e4bca37bd5cb0b7208c6329812c836b119c73d40058192399403280c5022a00c4002844f08e611b42338e7f1cf239ec0e3809702061bf488287b9099639f40da83cb07a20ffc5a08e74836b00142398e7f0192399422781c708ce39ec0818115018a11b473c8097220a019488887d708ea3a0c2cd853f0c210016018800520a903060b481b4800b03241e886f720a21b841188da3000a39ac0608e6f0e8e4c441ff871d8e3a39d23a3c101268a3a02388c40307fa4c44740914b1ce9030601780830e8e0acc6b840058462368c37b90510dc21c4485f83d1018a03940028e6f01821d1a118c4051bfd00161e880c5045e001403d40e5848e0394002c00504611bde0648e6503720324732811502aa1bdc8624dd78b6a18ba6dbc24b1a961b2237bc4070ded1d1e0648e6500ca031408a80311b6e0adc15982b505623a0c7358e731cda071404a874721ea040c73d905508063a042cf93c9217e10143888da32622497a387c70f279136de0648e65018a04540118029010603bc4178de901e239ec6d181670372055486e905100021b846db4d719a063a0c2da823e90c33a040b38ec321911d1e39991dd27911cde6d1871da4de3a022dbc71d0ee21d1c38c873303ee3c6411882cb2389032601885b71d061cdc74780c90b6e3a0c1608e6b10c20af4736801d01b20adc7378d37a172091c7724861819216dc74182c11cd6019c0938e67056e39bc080903901da024c062811500621cc439987171dce43d239bc0c90b6e3a0c1608e6b057a39b40fb82b71cde04041618e7301da049c7338129018a33e42cd92511cee3a041248ef70e6e08ca2dbc0c90b6e39bc09382b505620c6a2dbc5b71b0a39aa2dbcd75207203240938e67012603142db8e7f08c63844033810122221d6c6ab8e6d057635c22edcd371d0116de08080c500620074017886108ae118422e85b71cf639dc73c859b23f221d46eb83d11cea368c740926f1d961b8c3ad87f905a245f42ed486180ce040481c80c9024e399c04980c522221d6c85f8d7101da036415d8e6d03ee218481a8e76a073049c0db8e66a06b020c7628e80a03f39e42cd8f06a00f143421a4fd39cd63cf67618e8081930324780ce7305e639c277bc1c1018a04540188d571dcf05f422c850d086a39e2761c0830492092c7378de91b453a3e6798e769c4b008c014808301e2040c077846b1cf538462cf8e808b6f118422e8e248193049c194802f01910bee2d785b70ca90a9673d8111021e39bc6d1816707ca4d120a7c02f047d0316062814f1d060abc76a415b85f6056a0a7c115054a11ac23a847708e239ec73b8e7f1cf236cc0a78e6509a2212417dd05310f5053e0628cf9024e04a417f82fb1ce64cc40a74db387be36cc6d142a5853603140178cf9054a376e11f883d8b5a553a152c031018a0a6c08a802f010604a424f812b1cca10d47338e79054a166c2da8e771b4220f48ed8e7e9b434fc483b831a854b187c1a580c9a7e60c6a062c29b004600a401780831cd60a7c1528e6f1cda031486d826c818b39ac1568e8308e239e423a8e7706da11dc73f80231b7639ec1528e6d053e39bc1558e73019e0324062811506220c3c7338f3d0e3243bca338e6903e61b1c01e8da31b6636826ddc2ad1d06))) (q (ReplayFast.packedGroup 6 0x814734804f03fa4cb401a80d906ce0dbc1bb828f1cea39e41e88024840b3a04060859d1cee167c735859b0c1a0364102823e8c1b3a04060859b0b3a39dc0718e7b0b3e39ac6fd828f810e4bac59140e3821e3b4a060ce810182038c73d90371fe639f41478e6b0c1a39a412293ba8c1b038c73d80c11cee118474090371cea0f5c1b483b90f2642fc306828f1cd6043c035808316da39bc37e8e6d1a3a43aa37ec48323090a3e14787a90c1a030473b84611d02038c73d90371cea0f5c1b483b90f2a043c034822701064cf473682a91ca61bf40808eed1cdd0a3e0608e810c06089c03580050b820a3c02781fd006a15cc33a85b8851f180c06085c10c1a038c73d9037021e01ac04192d9051e120c4424731854643d2147ce8101c639ec81b88e70c1a043c11380831dda0a3a306c0e3066239ea071c0c11cee3a041698e6f10ee157c73e80c11cee3a041698e6f07ba040c2068e750e1e15748778e7f0f6e1fec5a08e78818303042398e7f08ce157473d40c19d02089c03580050182038c7378249049e39ac734804f03fa00d41b7837b1f29038e0608e81044e020c086917f1a3a39aa060ce81044e020c0608e6b01c639bc086917e81c7559c0878ed081833a0411380e3018239fc0de860d1ce61cc473781010eda3c52306c4631d02089c0418d651cde0ad46f440c19d02089c07180c1019a06ec0db8e730c1a399a060ce81044e038c3988e6f02021db478a87471ce639946a984571f5e39ec73e840501811db60338e81044e01ac00287590eaa1ccc941823327d239e40f88e6906ee013c01a47319d02089c071806b010604348c28e6d21d61cc487c81f71e0609923a3cf151e011cee002855d227a39fa387c45307a6472a2dbc4771dc5165673b8e6b053e040c22788391d0611dc73f8db30ee6366477f45579cde040423a846d1d0639e411f81fd040639a4736824f261d0f3e0e381c91c690f1e0168e7f266a39a401e83c708da39e474083f704a226b473a836f0ab239f41ff83ca878f0f1c04193b6805b11cc1e7802d1cfa0fd4081803306ce0dbc1bb8e751cf2114499e92c91cda0094741402d88e623546a18e75079e3c1c01f802d1cf23a042a08e6f04a626b22a0c083078e45fa17fce6f1af239cc3bd84891ca6040400292730eda1dc436f90e51ba20bfc732448982ce37321e3c111075739ec11cce7105ee0bc473287f71ce5039614f86df0e66039211bc47b048e04046a342299cca07146a041f98812121a0bec0fb1b4505a6002884c825b0f9497740c9810601bc4428e6d0dc61d6c36d879b00c6089c077917f05820afc7378e831ce60404129845d2506056419588f4818b06f4994402382220f1a006cda3004600347d440239bda020c01182b723250036037800c8047368c7378023089e020c07788291cd6208422780830aa9008e160800d905239aa002c031000a39dc0968e67001a113c22f8459046e39fa006c1f91cd6003473f80051cee020c011810102d239bc07682b70562153c7418e6d0b4a4f2477785408047032473281b9000a39dc0fc8e6b001a39fc11480231d0605f423b8d99018a07e473580291e7a1b22011c22903f239ac0068e7f025a399c0028e770192399403280c50046169424490f50d9243bc3998d75047239bc00a81f3235a0ee47348e7b07be46646d14229801a39fc0968e67006203b41148097046f0eac73c4229845239bc06c81f91cd603247328065018a007487a8733046e3a0c15e8d371cd908de0028e77018a16946ba8236845307e473580051cee03247328065018a0adc1588e831cda169404a8229279107e60068e7f03f20ae473682c11d06025406282b31cde04040648e6500ca0afc73981c50dfa1e942a080ed0106153a2a0c12d1cce001473b850d0a463c4473c44d3a32e39ca0fcc1f90192399426985571d0615048624557825a399c095802f19f2376a269c1f9001a39fc0b480c91cca031408a84d31b4606e42a08e8302fa43722a0c0051cee03240178e810a820b4c73744d3819239940068e7f02d2031408a848921b2071476a4489801a39fc0968e670062025c73c83bf88de0eae291843483f3003473f8169025a399c0648e65018a04540118029010639ec23480ef0372043c6d181670a9e148c73c809721b105a60118029010603c408180ef08d239ea006c00d1cd605a415f80c91cca071c0028e7709a204b473380c5022a07e48828095054b0c4473641f9805e07e20b4c00d1cd600bc0b481011cde0acc0fcc2a50b3608fa0b4ce7302d2001473b8115019239940e384d1018a44140be8e83060a19cc353896682d3001473b81150192399442487130f2a1c340068e6b038e134403280c502d244146ef83aa82d304b4733812b19f2040473782b3258e166c152400d82d239bc0028e7703f23a0c2d283bf019239940e384d1018a0454152800d22090efe0028e770192399408a82b11cda1c3c42441f982d239bc0648e65038e001473b84d1018a045415b8e25220a05f60968e670062025c0be8e7882d3032473281c7000a39dc2688065018a045400e810103f2368c1df878f0dfa05a43ca8e7d0b2a02221dfc095077e39b20a7c5a51aea053a1dfc12d1cce001473b80c91cca04541888e73109246d493941f98202032473281c7000a39dc26880c5048e36640a7417d88e2) (q (ReplayFast.packedGroup 6 0x1b8a044c00f1b4604041e8809500c6178c73c91391cea00fc03d86db1ce20bdc73281c50fc21184a898e7680d7000c15c8e6d05823a0c0128101001e368c740825300d639a43ab8e8b0bc61d6473c86df227249bc73a406b804a000c740800f1b46094c14d80ed00de040400281fd00d625e473a926f0dc61d6c168826f215610ba035c1fd004a003c6d1825300060ae473682c11d060a6c07680df00de001473c85e3019249bc73a805d006a0dbc73b83e51615000e0378083000639ec8708e79011201ac73b410584a63a02044c0031cf601bc0418467011101ae0018e7b00de020c0358e7f08d202266f680ee80d7000c73d806f1d0200940078da30106089c077846b1d061674151877321f9000e0378025058a003c6d180831d02089c12983f701de02242ab8e7705a63a0c23b84711cfe39e41e78dcd09a2056c43d80030f2a1b9403540899d02009423d82c50112375c73b4089804a0b4c2db8e82804b39bc0128e80806f00fc01b406b87be363a01bc3eb135900960078da3044e00942cd806b006e39ac2a09335011239a401e81051cee16741f28e8300f611c423b86db1cf239fc3c5887b1ce213446e541058566003c6d183c7036900de01282270106167c2d08e831cee0adc1494025801e368c012806f1cd6092c01b406d846a00f4716403780da39940078da302ce2152012c227001e368c002808319f2009401b824b04a201ac7358e691ce245fc0fe82f905e2113c07d8dd51cea0fc40828e77091249a2082ce751ce63a0c239846d08ce0f0c73f86bf136e1d0a01bc0251d06089c0078da3010607cc01b8e6b0b820ab4082918501de39b40be82b5012a43ac7398733219e1b6c0fb807f02d2399498881c51f5e36da0fbc00f1b460fc41fc8e751cfa23547d7901b1cfd00de0f98227010645fc22780371cee07dc73d846508d23b7473c8e7f001e368c04b83e5079e03ec87941f7801e368c1f28227000a33e408181f71cd207f433a8dd51cea1c3c01f87950dca363a01bc00508e60f141e18e7f046600dc11d904e8467003c6d182b3044e020c4178e7b07ee363c37187f90bba19dc2ac85091cf907ce113800f1b46020c0f98e6b0a820acc99a8e69011207dc73b882f078e39ea102d0a3047d07de0078da307ca00f4227927900f639e436d846f0f1639fc79f8dcc83e70094741800f1b46020c1568105230a39b40be90eb219e1b6c0f98e7708c203020f9c00f1b463b240078da300fe01ec01f81691cea4c441b783ff079104161568227001e368c04180ed089e02240608e77105e11cc2368e7b1cfe39e41fb8d490a8a070c0e481f71cce0a9473940c187ca1b0a044c00f02f90096113800f1b46020c01182b71cf603bc081844f08ea11c423b8e771cf239fc8b980970f2643bc85f802500d649e401e8e69266a39ac80d90eb1ce639b4187831128cd01ae0078da30496094473593351cd100960418227004639ec0078da308e239e423a8e7722e61e543728793217e113c1fb8103004a39ac2d9806b1b0a3f5c03c406b801e368c0028cf9007e00f473a8e6900cf07f46ea4025801e22546d1400f810601ac7408227004a3a0c044800f00ce39bc15b861501dd019e00780890b36019c73b80251d063a04113806b000a020c0608e7b08d640dc0778e7505820af41eb8e6b1cda3fcc1248e7d1d9a1ce2060c00f004a3a0c740822700d6020c06082c103e5003e044859b00ce39dc0128e831d02089c035800519f204340878e6f1cf6114c1ee82051cd616cc007824f1cd2013c0fe8035107a37541b3837d1cea0ee473c90ef0209003e0878e7b001e1cec732400f81120094741810f1cf6043473780f101b6166c0338e771d02020c67d855d1cfe003c15084d2801f06e41ee845300d208cc3c587e1001e0ee2119c1b907ba114c3aa87b30fea0b5416884810bba07ac2fd94e928660ef2102c0671cee3a040878e7b07ba114c0868e6f01e2036c06c80890b36089c761829f046502260338e771d02089c0448e6b0b42081406c80db01e204340878ec31cde39ec14f845307ba08ce39d921d1dfd08167408089004a3a0c113806b010603047378023056e39ec0f9c5b701dd03067358067004a3a0c740822700d6020c12480c101de11ac2ca8e7a81833a0412480671cee16840128e83057a0b0c7368e73018243aa044c0251d060b0499e92c9265a394c736801f1cd240fc04a80671cee01a474080f1021a043c7378e7b053a09c412784532201019e04480251d06019c23a8e170799022674080251d06147c7378067021e39ec080822700d600142cd85b51cd60a7c12480890eb21d7439987b9046607c40f98e69009e00d41b783771cea39e41f48b408113022473680251d06147c7378e810b6a39ac124829f0b36019c0878e7b02021d1c1688e6504de38640718e69099a37c2071c04f226502260128e830a3e39bc74085b51cd6092414f859b00ce040487587330eb2361c734804f1c2e0222033c0251d06147c73784751d02089c035808301de0a6c16082bd058639ac7368e73049207dc033859b0466030639987591e29019e0128e83058639cc0dd82bd1cda025428f8e6f1d020b04735824900ce0a6c08080e31cf63c543aa87e108a239e41bb8cf2804b3a04113806b000a03042cd859f0b3a39ac73b933d1cda038c73d810308ae) (ReplayFast.packedGroup 6 0x32e3008596818f124c10740c184163a12044c48b071a129a041c5ff2b7d01c681b91990c6101ae0ea8554805b0c8432d924a804b1a4463e4015a8be1aa2009c64f0605003e711831a801b0404398400b864a0d8a003c04d2475001622a80f90876143c0bc871f0e361e943768425000e02a2001c05729c10006002800d1cd63b5400181111cf60034735800b02d239940078da302ce000406780cb01e20abc6868e8300ee1b6c00992e2801b000c00082ab1ce60ab474180d51b7639ec06d80830aba3a1a005c00301b603640698fd30002000c069800f1b46020c6bc8e73054237141d58e6e800b39bc00082a11ce60a7c6bc8e6a8003000406681691cca000c07880db01b2034c0078da3000a21847354005819a05a4732800301e2003c6d180051cd2002c73d81111cde059c126807121ca0bfc97e875b0006002c73d81111cde3c541888e728017002c73b800f1b46115422b8e7f1d0616d40164005800603640058e771d0200140fe8169001e368c11f85b51d06115c7d78e7b1cfa4c441fc84851371002e0b48e65001e114c230845f1cf601ac741400583fa000c06c800f1b4608fc00281051cdd001600180d9010604446818e7b1d06114c2da8e76800300147358d79000100160b48e65001e368c0b3800502d2399400180f1001e368c0dc90c8800b000c06d80d901a63cf2000c1691cca39cc0e2800301e203540078da3000a00347358025012a025c0058e6d1cf2080c0008e7512f239a400a8e7b022239bc0b38070802b000c007847b002a044a038c155218e4642000c025001600040b48e65038a000c078800f1b4601c473781111cf60fac0b3933700f101c601280971cf20254736800301e2003c6d180710dc61d6c740825305a209bc1464071801e1cda012c1691cca071400180f1001e368c03187e10db601c400a80250e3a39ba038c00301e2003c6d180631cf604449368e6e804b05a473281c5001e368c00180f101aa034c0028cf9002a39bc73882f900ce39a401e824d1a86246a00ac00f0472368a006c1691cca39cc0e2800301e2003c6d1800d045e3ba2006c1691cca003c86240039b7a022473d800d002a39dc01280031cd60a7c0078da3048e04040388e75007e0fac48d8d4b012e407a038c0c71cda027400680151cee01c401280031cd60a7c0078da3048e0404031808306de030487a80971cf211b407782bd1d0603942cd8d4b07a2411a072c0031cd638443d440c1802a39dc06090550182005473b846d1cf2025c1e5859b029d031e0068025000639ac0078da3048e040486040c1801e368c01280031cd60f440724089801a005473b8071004a000c735829f001e368c123810100c6020c23380891d02089c07782bd1cda025406090f51aae1b7c2cd926f0aa239d2060c089002a39dc038846701063a0411380ef0586242a044c0c1002a39dc0ac80891cf23a0c00a8e7708ce020c03880c102fa031c9808e6d0bc6000c735800d004a0a7c0078da3048e4f14875417d811239e404b814f002a39dc06081598b36507a0a7c00d004a000c735829f001e368c12381010d91031e73984670106072473f9205214a1552060ce83002a39dc233800d004a000c735829f001e368c123810101060f4407285db1d021d64405859f1d8a0564308832b1ce5022600180151cee009474180891ce60034735800f1b46040406083d10bb6353483140c1802a35ca044c0151cee119c006800f1b4600940018e6b048e40d2006c0151cee01c401280031cd60a7c0078da3048e0404041844f02d2003411493111ce64c0473680891cf603040638e830aa239d401f80770db63a04867859f21d502260448e7f004a000c735829f0202003c6d1824702d200341148e73002a39dc038845708a23a0c73c809f2421031e04180151cee01c40608e8308ba39e42278025000639ac14f8101001e368c1238169001a08a473993011cda166c8759047219e1b6c38840c1811239fc01280031cd60a7c080800f1b46091c0b4800d045239cc00a8e7700e237b49084089804a000c735829f0202003c6d1824702d200341148e73002a39dc038808308aa118c22d8e7b1d0639e416190e0801b005473b807101063ebc741800d1cfe115422d8e7b1cf2100c8708617252900367d78e8302d2399400a8e77001e235473a8089001a39ea044c00f1b46033400a8e77004a000c735845107d639e411b8f06802b00140418089019a0052044c0031cd636640078da3004a091c14f810101823a0200ac15f002a39ec01280031cd60a7c0078da3048e040473280890b36031c7418e810182117c03540c78112166c0078da3004a000c7358e65002a39ec14f82470202020c0638461029e07ec6ab84d11cda39fc234855526024292044c025000639ac14f800f1b46091c08080891d06169423087a90d91022673280151cf600940018e6b001e368c1238e810b420f943d4895721d201ae0068e7e802b00940018e6b053e003c6d1824702020f7c2298d990d85000e00182c1004a345c0018025001e368c035810505360b0474182b91cda0afc739808901da05f400a87551e29005604a8101001e368c03180830e821dfc3cd87e10c1e07240e086a51cfe399c2a982651d3a143400a8f131cf105f61608e83057e39cc0078da308c239dc1fe8e811cea056e93780c9a0d2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17cc88e4d758d22205266dc5650465321e2fb85652099311625d91148363016c0d84361863a0d825a4cb49190e336c2ea8c44990f173c2e48c4096932c345a185c71691220e4418e5b190e3fba441cf87110639326b9d33d060535c6a8a82eb0c7e1914a5d4d658a6a131a6aec64f0ca213fc8394d578ae207f42c94819887620626a9c457202935360cc8ea49a97157c8014d498122025c746461188ae0a8c3084d47863e0c4a082c17d02090e5625280470729127e32a849d893e127401a4071809e40fc06c932d00e207f46a385ad1f29351e6a3804f207e03646a4932c9a8f013c81f80d9265a01c40fe85af1f2901c66a3858f00e135260fe905f0449351e02791a69a8701541124d41836e06e4779415782d63cac0ab4d378272514a107c20f06353486238842e9a3f027476d4d1d81fa094c8a8926e8b0f159410a85869a1b14f429d8c329a070cec67fc31d062533ee89e830899f3009c41c4cad995a29642e28a54995b17242e98acc99333f9c7d185e31fb531f62ad900480ef00ec07d816d00ed30eeacb84e713fd28ce3008a3310ca4e525cbd597145213e46184b6dab8e2e942fa8cde964707dc4704ac98b8e1594a0545878b92161a552c323064e4032547c19903263a4253ac6610b9a19ea539ca8b0b9a292a531c8290b6528ce519859094b752cc67f81331559291e2fb8544947f28fc2e985d7177128fe8bb8af694674adc10e8598943321949d54a1781e64d6a4dbc9b7026657f24dbca1d027226c24d6ca170be2286a4bcc5f11905255e5ec860517b524465e1949514e5242e15582a71ed10afe18682be91f707ac53844d58926151c26a48f58cc6124c29d867925b61352473c4931a3e4db2037c53b08fe01ba45cd45f19b122d62fb8a628c1b199430642b98a6a0ae21e3c1b7078d22a60ea8dd89143199cab4488387ba220a44ac0fd26891f4601787d085b70c9416d47938f264292445c247264d192e22c8db08657192c1954885850a423a438c09923012186079915283570b740d5485581ba570a0b2c16511f5214626488b8909b064c43848498d4a2e5a3c7c6770f1d1dee2ff877a907314c4959482b881e2282414c10b24f920863488df490170c84a3547fb8bee56a23fbc66d0b751f4600e910e8f670c8caea47998bf252323c9ceb727811e3e32f90268ef70c8ca7345c38a66170a3b9c5d129f51db61b7837909891d96614853f18751d761fe91f482b3148c0ac475980b242423abc143028e016c976474784e64af20e2c065038a44423a1c05706e20ea20bfc3d702fd1cee30a83c320bd0cae327832a8e73050409f87b086bf20cc55287d506be144239bc79907f51cce29f8f308e6314cc857471d8bfe57ba388c8510ac11c0611f93350ae2164a37ec2e10de317f4afd46c98c26520a21ac5ff05ba10d4a7346c38832478420b42098476082235fc659285d18eeab691d68c1f17c42fc8b588c1b15ac30285a88bcf0294810827e8bb719cc18195ed060d16de19080e68b670c7c14c44f38bf62022274c4e909e51656190818711b91616aa98958857f0c1418382bf0409160e77a81671c01155e85192c886c30cec1b04545842a134a240c4530901150602283910de202a2269c8170d2a1fa43b484d28a3f17e410b934289a7583c2c244cd8c0a179a244c0130b7511b6272945088ab136c04444478a6a0c840d9443da0fa002a21ac221044a17fc89d43cf88a620aa1e4c16f23c50f1e0b68910878b04cc09a8a7486ff0dfc1d58b14877b491c82a43aba6660dfc1c38b0686ff518c999437d915204e40998a1881c70a04071407d84a215fc03e943707290dde232843486bf10dc21e915c861f046438042ff88b64c2a17cc8150c76160a16ad1a1290e0c4a168c5f70be63382041c32301050ae616882b903c228aa168c2b905a20b5415c82f9148e13fc0f08a0085f30be415c853105fe0784187432ba48e0f2a187c4d9146646ac51f849326da326484942ff85f20ae425b85310d3a078423f939d146646ac51d838900dd0be617c82b885ab0ae416a82f983c2290a16ac53105720b5416891ab1466465451542d585a217cc26c88d285a72c3c2e98c4285a3078450842b98a62246456982b91592159c54f85311582108c34e84d9156e124c29d95792a7e0b8a15cc2d115aa2a7c2988ac108461a741698a8f2bc62adc56784930a7615ac15c82e285a70b4456a8a9f0be61364ace8a5a85a32a7c2988ac10846136427f8a8f2b462ada119c21504660bba15cc4e50cc6124c804853b0fa2207c3e486790b3a1352156c5ff24550a962a681d521490a4e1bf8432851f17dc2f88c6c851b17c49a84245851a0914147855d1bed0a3e799824b1bf1091612882451c161574704428d851a3d942ae8f62851b0a3414782430aba3e5a147c55d1cc10a36a008f9284e3346c4b68335024e4cf418442658bfe0b743184239871a22d211bc63b205108d619381ac84671d942c3422f9c4608a683b95f6841f515418941fb8bfe18c20fbc0310042050a0f9c13502662a8a0bec4fb02f907062779600836b1a7c1af417d89ce13c464741698a7e32b2082c105143a136c5144159839e56f20a7d5d7029e3ae40b88dce829f05ac0b28db4820b13bc97440e5940613bc50740d59c460c12037c5f30846111c9b6406780de019a067c5fb2a91) (ReplayFast.packedGroup 6 0x19d41138483090a3b2c852855503a60c1202fc2d300be03b406d84832961017e33b82d3170a4ec41bf830d0cea382c1948ed11da618bc162805f0b723b2426c867d104e1df42e886ef0a7e0d6459a405f8cee089c31782d3170a0c34768823b047a196c2d782fb1d9a231c1cf82271bd237d44388419044212cc02f4ed39c160b4c11384851b6d3b4633a82270b7617043298575060e388c0e8815f02423b44926862f1bea2372768d35707fa130a766c65b1bae4bca747c53f20d5382e33b830d091219d406a44898cea1222463c0d7118d35de241848501dd2e262728b1c8ba30d642e84b8585a619d433b8b85090618541e18e8f0b7214147644b858cee14140828b851c160b4c5c48ec9061a35dc766834b00d53b3633a8c34971319dc5c2823d1c160b4c33a8227090a3b2c07781d322512e1670586750cee089c5c4806b03aa184c3c9854f0b761a7463a8e2317092e26852855503a62e22765c06b03aa0d4407745b39bea16ca705c2d30cea19dc2828e0b090618541e18e8f0b723b262d785ad082e542c833862e9c1719dc282830d1c1604147e4855d1f993b1634f862a9b6f0d1c6db4e0b8cee0c341698db3890a089c6d94c97a96a325a6d9c6751b6608f406a8db7869203ba6d9c303060e0d1c91b4d8f8d2e18c21bfc65f06fd2cd657985d317c5174657f85d317f90dfe3318cbb0ba62cd2169c37f0c260b4c30185d10a72565c87d48d99822202239cc555039e14b21bfc37f0cea19dc2e885090cb6089c46c87391b6e16e239cc5350ca61ce426045d1a7620dfc32d8677044e14246c788d90ba214d40c2849725da3ae47054d8f8cee0c3428495971f9930d6186830503a6363a2e8c2d3186a17445c140d581aa368251fc5c10b7611ccaef437f8cee4c5c283837e91b328fc43985d30bae36ca169c2d30bae2362761c019219523662e88b4486ff0e9433b830d1f720dfc2e985d713f2236460f4eb9a8f2130275bd49710113a4632f853d20d51d663ac84c49d1f18541e185c09d1b139427d8a2a9d17388ca3f463b892e18ea743c1d501dd3a0e9d1847729053a0609f87588bcf17ec2f34e7f9c460c2273ec23b196118ee32d863a8ef31de41ac4e7b8d1a1a3c6704e798a7e139487d4e778d3a18aa61ac53d0ec92c8e5918940922b4e8448a81cf12b50eae61a866b0756097c1a594a5214a39d41a5866b0cb62fd424b851d20f6057c18492c7060939d60e981cf1b420c22708d4d10611233e9d888cf0f2530d61d5865b186a3844739c1dd1ce3256c737c33b063a19cc9d195f32905384661a8dcf868226226e6c65b2a4130d661a8dcd13fd36de23983bc982336dc6e78c109bcb30dca748c2c9b9b30d44fc8dcd0bee27c26e6cf45137136ee2e68c3c986b078461a4db18a72529261acdb111f5225e44b8c3516c936c61d58d1f8e3a077261ac5fb18212ece3f187fd1ee12ec6190834b0d6650fc5fa4b7f8702359256cc21715b129c62728c2c92570cec6f2831d125638421d5c3ab14bf0cec852833b0ce625b49d18271267a33ea005c33b0015245619d8b7f27411b5e9fc86d708d92246331911c87570eac5d981eb13e502e608480b887570eac9ea8db107562ee45d88c370bee0e344488a7102724ad2448c6570e622ec45db851117790eae6d89561186e245461a8891112e205434a87e70f7e1df41d589871b7642941948a5e912330d461b85ff1b6e20543f387bf0756261c6dd879303ce22424c3c5c92a590eae5258b010756261a61acc3718563044a21848b1b9e4b0248acdb10cae1cc46d88657186a077461b85ff1b6e37342459517102a245458087bf0f2615142e48dba986b30ac608848b187e1cc4ac38c3494bf56bc0f38a5e80c3018468f449f80c2127a24ec06109391d660308758946701845194a1980c2286239cc0610e711ec603087b0887b018421e4e6d80c24382001c061000537560308dd4804701840114d0980c23422735c0612c4139a6030961e9ccf018495b425580c20952732c061216d397603094129ca70184aed4e3580c25592716c0612be938960308ef0932b01844ca434580c20d1270cc061255d202e030880a931701844c54cab80c232aa70bc0612461384603092ca9c170184a274e0980c24e526ffc061230937ee03093009bef018498a4df580c2436a6f8c061242137be03092149bdb01848c94ddb80c241f26ecc061208903be03080ee806b018401a4dd780c2403a6d8d3171b6a375c60685f7071a36c26ebcc370916375c60b8db729d1375e98b8c372a2d3746339834b294a076c5bfcb7f0d71373e2f98c3e9b9717e46e54dcd981a30bc2888c289b97085c69b4dc58a0647026dec38d150536c661b8815268e1efc31b92971b6136ee6098455185936de2fb85f1182936d661b8c41182230fc2f994e9185536ce0f589f89b63305c22a8c30912f17e444b4b098ba6171458448c980c219cc9ec92150d6d1446211838d091a4ed426c88c90f821eec40187cd16fa561428848b5916a53026d1c661223930ee7f28fdb0a1e3c9261bc68d0d1e30dc6254517984a145c6204c37986e1a3c5de81eb13f908e611c94d9011130de3488da30d1e30da5cbcc3b172d368e03094a50a96152419d8de5063a4b2a6ccc691205d274e11d89d29b1f4a440af4d878bee35d2499c5311265361630095ee9af3)) (q (ReplayFast.packedGroup 6 0x10f2138c33f036a017c2fe8677044e09c41ce95eb251e194c327857106c62e1426184c509b20ae436784f5061a004c19481d12032057c30192810c5239dc16b8d7689eb09c40da805f073a57ac3298677067e4a3c32783631c46346a1b1c659186a0afa138c33f0cee017c0da82270a0a234c37e827123b216ac27a95e904ca0b7419191bf06c513d671186770a0a16bc0a384f50dae17343b99277159d1b5e5278a4d0dae266a2d5c33f0cee141446981b5044e2a642d5826495330cfc33b850511a609c402f81b5186a193ca1d83a11531234e2d7867711a509c602f85fd0b26193c0da8c47067e09c2367c23f25921b3a623c5fd044e1664ada8e08986b089c2fe898b107a0b4c1ad92e48b5f13bc27285ae975315c411f8012960f324c2f98c508b5f322c2e68b1c867f017c0da85fd273a19d48548a71074215b4af282270cb219dc19f830d181653bc28281050476019c24f8125025215340a791ab1f990cfe2fe939d07421cec85486fd0b5e0cfc4c48a99a26625b211ec6750c2e08f42dd4a71880201c49fe4a698be634da525ccf30c5121c60f38a7a8ee729a42fd8a98856312c432a41b58ee619dc02f850b10e206d45388b070562292c2e681e71515292e0f38a4a966b2cd45c2c121028601645a54a7189ee2e142e68a70970b13945824b078cbe175c2e58b171d1e2cba529c941004d0f868ec829486cb20a431742b1a8362bb20dac77310e219dc02f850b0bfa0f8458381b506ca0bcc4c48ba90ae20ac44b6436580be17f4584865906ca194c32785712b2e2e14529436580be17f4596943b0b260e8cacb8b851b7e262491a41b580be1dcc58483e1186a0d945d4864f0ae20cd40da4ba98bfa164c9408ba902bd30d62fe8b2d1df12c1e1f0805f0bfa2cb43b98b0910e219dc2859317160e2e140a38dbf13122ea40af801d2502537a5d4c0eb229e44fa158c26d056203649524b0786ca2c1c651958b160e41bc651805f0cee142c3b98b0907c22ea42fe85930c9e06d419f815e960f017c33b850b0ee62c241f08ba90bfa1644947864f0ae206d419f8365160d2ea62fe8b2d028e053a58bc5d70b9611fc58b498b931650ec02e8ae50611262e2fe898a970b0ca41ad911320312d1e2eb85cb168e2cbc59c806f162d2d2e11385990b262cde1d18e66966b38c40b68ede965b5564aa8859896132c242e685d713f52c264dc85cb138906d6181823f25920b640da4b07a502057a572c5fd1aae4b24af4821e94a70c2496392c905b218aa4c5c57106124b2499a862a91a70c340a38edf06fa1734439483d860e20f418248c785664b1a438d097188d20f66ab94168ee7017c2fe82270cea3b64854856d00ba20f43b9805e907b56cc413d4f104763b323b9c5fd25a6302a377d07b024917462f98423211913ae234862886ff096c067433d872e385a12fc49d0a5d017e02f867d067a089c1bf834b0ce652949ec825f08ee39d46bb81fb03ba13ac46381eb0ba10dfe02f86ef06fe1dcc2e68827064232d413d846d0652076c0638cc8904f017c19e837f0ba21dcc2e681e715851dce02f837f0dde1dcc190887104f611b4063832903b62cda3b9c05f06fe0cf42e881e714a50dfe02f86ef0d1a0dfc57245d197ee173457b42238066008411144eb8cee17142e98cad03ce2be21bfc5c50ba617dc58b433d866a0c7419e837f04ca0774275833d063a0cd402f837f0c06174430c898a8ba309944b682bd1a36089c6ed8d8f1cde187a275c33d0c06017c18e8e272746262a19ec05f29061bbc346865f067a18a42f785d0867b017c33e83351a36089c241833d030210f219ec31d066a017c33e8483090a0cf47328362867b017ca41847b0dde197caf48d1b031613ac19e8b8320d513ae41e84ea8ddf1dcc41344eb8b8a174c37788d309d62712469c6770b8a174c65688d313892b96a7486ee9317262c3b98e790ddd262e4138e7910e1231e4e185cd146921c659685cd196920f62e285d30bf22b92413cb450b9a33723b9c5c50ba62d2a377c6770b8a32fa33ec77316121dcc6dd8b06836b06d4315405f8b5a017a2e8c33d252d16be1138ddb2bf203ba2d6d52b045d16ae1698988845f0cd468d822f12d908a619a81dd045115ce06b8ba8886b0c8c21a4489866a08a21f0c6770a1108a668d896d29a208a21bfc62506c50cf627d84e51446174c4df42d3867e0cf46bb40d586a60d446bb40818cb60dfa02fc2d3170a017c30986170c2a180c32d8675044e035419484890b560f8411d85ad0102073441e8dd7073e542c20984d909661cd480c81a91365020632d822701de19546eb839f0102104a1f0c5ab044e0b4c5c2867700be185430b848901aa0ca43098603061a32c4a3e86530aea15cc0e8923702be0074090898b0b5e105c260810d07c116ae33a8b850cee017c1868d0b0b56579a2d7c4d9203226ca244c67705a6017c30a830d1b650dfe24b865485f7008421741fb844e37d40fd40d58cea19dc18680d50cee0c3433a830280bf19dc18682d3170a19d402f837f0912075417d85c10b72194c76484d906960ca429c86ef0a9a327c4d942fb8cb619d41e083c30a9e125c298842f05f614b47118306891319dc5c2830d00be19d485284890b720c143298e2303a615342aa853108de14b2244c677061a12245c2805f0cb619d42d78c3486ff) (q (ReplayFast.packedGroup 6 0x31ae72b83f12001304e0b08ddc97532ea463a4b9798d638022d0cb972b2e304a2cfcc8b0b3e16847e14c8b9ef216747c24c47988e38142ce8e0e98eb3efca268e3098d73de41ef8f7c98a33f8c7ee83f71c790b6616c835b04da33fa623c59f1b4930d61f88c3484eb3cb474d82751ed1310e6218c99186b0f6461a4b0385022c0a3b2cd0d0ec9220e6218c5107ae311a05dc0bb110531467098e430bc638e2623ce451c9e178c70a4c439caa386c2f18e62986b3fec7f485e31f4d2e2665c8ccd0a8e338a040c0811711304e27c84e314512ea65d48e2f07b638aa5d4c3e328952e267198fcb07be3f0239eca2903c22ad2183d417060d096639e82588d7f14cc35f4b85981e527c6354b7d892e2b941b8852c8f631ec49794b698cc2198c5f242f98cf6207440f87e505f12d4e32084aa969714cc0c38c7496934f1c7004b478bea498259ac5ff26e907d621181f49197232c6fa95f101dd07d695f8b7d25120aa40fa4b178be64982531c68f14c52c26347950695cb125ca2c883095bb14fc7d849d18bea17cc4e84acf8be217cc5044a9980b251724cfd3c7275206ca1e2c99f078a278253cc141027e399a539c5f316a5298e2fa880894c317cc530436580520d92527c3491ce922d627788b494330c8c850467d8cfa2d2226ac66709a923d627288f48e8f03cc3a342378c6608da1e7c0fb079d274e2ba89d28fa300c43e8498b8756310a4b2c0931a91247e03491ea91cf0c44af947018d1e4aa203ec06321a500f601e807c861f0f948b742b385661c02146c68f051908de349823682e305c4187424382023782036c24300d9235eb168e6891a756644b248c99b5639aa41ec83d03ce4fda41eca7903d626aa413c4ef2a991de67f28ff707b239823b9c5051f9d1d661a7834d1bed1c8e12d905c8e2314ec47346f1825e24ca36cccab06c9176e1ce928e865f0d5c19745cb8316389c29543e19bea0a0446f4365863e0c4c18a8267031203ba1b1c0270a550b4e1a78189063505a629e8168857f544c89c8414852713bcadc428b8786153a144c38d17a1002e16e800a84e30f8414841fb83f62d742f98b6883f717d42fd8c1482bb0a2c1b240bb85123d2c71b83e91c8d02069c08e2f07ca3ef202fc1cf1bb50016149800500be02041ce82270bfa394c2e5928f2b6633ccad880d506c5020614980050ce6017c32c8677044e02ec040860110ca0874ad981c3006a375c32a871d0d9e163415f8121126605720e1c56d044e56cc2c894f104760ae2040c0bb000a017c2fe82930ce619dc940808102ba17f43398659044e589c29a830d04e2019c2ed415d844e001402f8e5316120a4c2fe95590ce619dc284959702ba0c3459a883c82bb17f42e58619044e394c3398341274641644c540bb8526001402f86590cee089c16985fd2a52172c5a586530ae2186496480bb0e3a0afc0ae81fb1bea070a05dc05f05260b4c2fe8b4b0cee196400295290ca615c42e592c9057e05740908e230c324a3c1d183812b66089c284959712fa385c5a3854f017629cc9d1830d267d020629880810b1a09c236bcd7725c91b3667992090d6d10f699e843c8b67082c5bb45af8ce633ec9d145ab8ada4ff41b794f086c7089c72986730cb217f42e586192b5a0d4435d85d70dae074c8c78d770d9a1bc2149c00500be17f42e5861906a2089c729829304160d8c02e85af0b661b5c194835301aa18c40fd82c51bd21b0c26c87790b562dda36bc6590ce61634113865506a2394c35d85d7025244f22ebd32d061116ce11385fd0b9618647298ae50b6516be149836300ba017c00286730cb2490a1b1c00500be17f42e5861906a2089c72986730cb219dca1d85712b5a1b3c1b185b30b5e0d4c06a86cd0c6116be2d7943a8b97089c31488c90c550d8e002829300be0d8c1a58227000a017c729943b06a219dc2d74363844e394c2fe86730cb20d049d192d320921b3c67d898925010a4e002867700be089c72983512a5217f42b886cf052609ac2d985af01aa18c41a980ef021a017c2fe800504d6089c729867706c516ce1a886730dfa0d049d186f901dd16be1868ba88527017c00282271ca64a3c48f85fd0cee537c83780570b5e57b4113800500be394c2fe867327b21aec30c853903a6172c14986d70bf617cc2d98b688b97175c2e58b170e222cba36bcc3715ba37922d7c5fd044e394ca9485710d9e194c32c82be8b57564446b85f316b10afe3398723057d0d461a8861b27b113d636c88a08987180450c443d847e0acc14843638a0a1b0a19fc4ef17110b4e2b68675044e4b641d1839b104d0ae62b683a31d990a4e58085cd182509c6ad98659044e1644329864f0eb1070e5318598836b089c7048e670b2100160da805f0bfa19641138271052600141ce95eb2b66194c3278e8128ed001619f85af052609c40c8867700be06d4113850505720c340ee8a3310ca087401881150fa2060c4058a530a9a417478e82bb06923f147e69135038635dc75180051f910ae613881b500be089c68d81dd030628ca149c271067e19dc02f81b50bfa19642cc8593073a0e64329864f188e1f4414985af0a9a0ae415f830d0a0a04840938edf1e3a3f347e291ab0a1e04d464b42b98bfa16641ce8c470b2615c432786fd0d9e141415c84830c5211d45d642b9844e44fc169830902ba) (ReplayFast.packedGroup 6 0x2adc4b18cc5196604c40fa48e7800a17dca638f4505f20e345944635800a239a17cc2f90c6a18cc9a94aeb814a108c7584ae5a98e296c571d4bf0c6618fc84e49278af2249a56fc53116f92b6e2988ae4841315d41044ab39aba1a0a2e8c68f0ba1070eaf181c2953f11bc59145af868216ba399c6670e6529f629c8c7c807b0fc401e492ba6de327a473c33f24c11e5e3cb800511ce3a0c49593a291cf239c6e7879691cf239c005949714e73d148f68adf15ce1a3c44848e78f2e002c9d194830ce619dc18e896d1a36239c32d8745028e4ee42828d2289f713645bf40e589f603923cbd52b0f2d276627284fb144d23d671385548f2f002c3cb88f516f600148f68f4515d523d63cb800b000a2c54a4b8f448f2f002c3cb8b7b168a2e9c1088b7709ca32ea42ec005298d1e5e0058005292e531a27bc4f71f611dee56d8ae28ee70c94a0646bf864e1afa0d5c49725e5002e85481ab0ef61e5c193800b073a48fc71d400b8cee041400580050cee0c343b9479783ba06aa3c7d05b00c11deeacb867700160c340028e4687f739fc18a41ab83561dec1fd800b000a1e3a3bdc5db2b2d0fee1fd800b0cee1dec56e85f50f2e0c342774811a0b638623cbca6503ce29823c7c67f1c3614923bdc5f30a4910f629892b087f706ac2ed95970356176c00580050cee1e3c21e89d907f60e043cb911d0ef631fc60c83b511ea29f4638479794fa24623bdc5f318e50fee3c7867913b2208c3cb83fb17a2079c54f43fb9af233941fd8c4a887b2d642b8864f0ef6002c002878f0cf2206c3e381ab0bb617f433b831f087a2acc53e94351c1621741948a7310225104302816895671dec18f897f16b215bc2b8800b000a1e3c33c81ab0bb60e8c01a8ab316dd2d663bd878f035617f42cb948b16b22dba56ecadd17992dbe0d5839b000a19e440d87c7202e208c3f985db0bfa25fc18f8ca304d200d453c8a7316de031c5c24b6f98ba38f46304b598bfa165c0d5839b0ef6522c00580050f1e19e42ed897f063e328c1348035156729e4a1a885d90361f1c2f9885d15a6031c0f38ab295a7079c55e4a798a622b4a539ca791829217642e8bff177a4a345f8477b801600143c78679104a1f7c41187f30356176c5398e110ef650d253ec50925d91dee3bd8a7d15bb079c54d477b95ba1dea569c18d16f929f62fa8b6f293e2dd253ccc7b18da4a346314a73a98e2996ac88a7316b127665f5891183ce2ada3bdc5fb03ce2992277c673063e0d2c6b9942a8383313c2f98c8c835719640e081ab2b6a0d4411f8673063e0d2ca4494a52132146c70541ab8f1e001433d881d035613bc27289d883571e3c002800b122206ac3bd93830be629ae0f38a9093b3313cb128c8c92231e3c002867b0356244440e87bd269641c2488c9110be654e4549491194d62aca42ecbe70be62f123bdc9110be629f45358bda8383001433b8505020a1dec0e081470d1e447c692477b984e1dec42e8a6b13451dee2f985fb10ba27620d5d2a3286a1a3c4a88a6b15a5004e3298a7928ed002e009877b001606aa3bdc1dd00270cd4009422f8cee0412009c0130ada3cd411740139c8a38bcada80130ef60b6472140138bfa54a4ada86cf00253916acb8e449cab0e8c01a4e459c860b740028e431c8a19dc723c5091f9d39162fe896d29aa0b62708c1fb1c21390e18e95249c8355440894e3d8c0a451a71bc68f167506ae8548e37035538ee29a80cb14f250a271bd5e904ca38c623591a09af31a3c6bc4e2f8dfa49f49474a6b82724e94a65867894c329845354e2b89ee07ea70dc81d1c2b1a3c4044e138d420a62708cc3724c1383e0e780ee9c1738449f84c21a67a308256dc5f70bf22b6a58ac65f0d1a445c88e881d15c64bdc2fb8ada95c72b8c2fd8b149bef02ec20983aa838307049304de59cce127a0e0cda3038120ee41d959a8517184c1454de18e6a466414a4ddd9462108c5074bad8a0a2eb26dfc46b08d21af26a4cd491392139c5994dbd98ee33342118cde8eef09e43bb95ae97672ecca044dab91ba09b48094c51979e30142118bf2802f0db400b864a919717fc465467198a2386a145c671275e1ae42dc81d505152c7e58e8b2516224db458f4953aa82254a551d54718b12a866d58aa109262a8a6ddc21329f936cea718c9c9b5712342458aae990f0e346434da59986136c6524d4989f613944df4b27867e2ccc26d8b269a6f04442434d0d9556136c55a4d0b8a76366264dc48d1b311b0e64d86c28a2f326428b482188462082671cebb1f3121b672f8f051d6a059c4364cd386ea3e2a5bdcb7b19a533762fb8694999f07ac6674927aa82249a669cc790bf62e9a667c9ed03c229fa136c0e904da541264bcc49182e108c61c4c13992e26c21fac3f51826370a660d31d283e18a265fc83923552a165428dbd151132866528ca10c0a32a2656c68d22c521be43783f72862392a651d61d0521326664c8ca3193924de49b937899470e1c1c58c7699330e241c58c58992f079c4f649e983ce2772438c87113d1322e29d8cce82d305a4669853b198122e6a2f88b90a76331a407d1d3101d31d62878e5498a33e7c1238f6a87eb05b476043f387ea31441fc83ed07e638ea635c99912060f647448ec700010fd662883f507de0f9c72d43f59c820fd47f04c5198a231ac1f483eb1cbd)))) (q (q (ReplayFast.packedGroup 6 0x42c74d8039012203c412082430fc23dd40dc8ef5015610fc7bd885b03221d1c16740ab815609cc167c3111ed10906230845d1ef24f2c7bd407d8dc61d6c36e86e90dbe3db41518e0100c609047968ea9008646cc13b8ed7087e06440ca82cf1ef63c340eb812320ae3a5c2318f8080ef457c7bc846102223db4151810f1c02018c0858e9b0072024407880d71862415c36f888b00fa01dc2c18c33a29a3b5a618c1b7037230be7868e231de930b67498ed6934b079c4d24c2b9a521a8a614c67319f64caa3bbc321030e076c18c832904b61dda600c00523d92b3600294408363086c10e8de4819706c40654a4d82da4742438ca4d026626f211dc23b10e1005e0348097002d28f65668c0103d628f2610ca330a15306e133829485db0bb4aa587670b122d4e3e18b5296f31a3c38086430ec52b3651e83351142078456648a193120772407c1fb22350fce40783f28ddb2c641088b78888314fc8ad88a0859b28340448a3684bb41c43de848b0d1a21a42f79346832f065c08c809300d2118415180d10e36401c0bc420d8dda110422d809701ea3ce406881ef041a09741669022981b0dac21f82ff272e02a25dac4691d0d0b8e24982e2974b02549104b618a1a15325a1c43b1d4927d6a5089f4960b1424af58504950f146c2a649f5968608445d2491d8416002a3d5c25b2049173634a8c53223910f63b087bd0f550d86adb8bb50b9a0d842e695b7176a10f41a08673063a174a2e6cb052b6e2ed4543891d16c230cc21e8c2d0b9a531c2fd8c0c923b56dca958bb48f570bac32292a68ba730841fd45b98bfa0c7c432866f0d9e0fea21ec5d3123a0eac6198c2b0b72180c617843d1862197c00288350cf60ca440e87ff1ee2096c6a3443d923a30ac2dc8c2f0ba617fc3018657181a4efc2118c29160a08543fd843d1835174e5828b61123a30ac1d58c3313ea2ed42e987ab150d174e2e98a87a12a30c24fac9f503ba077c543491d8ada32ec5b086011e6a21942c8821d123a0ae633a86590572490a65dc26f16e92b9e94590228b732c142dc8c2b185e159c2f88215075630cc6398ae7186131ce002941495cf42544fa81eb176916e633a856d1db216e48af94c4919308744644ad7843a086c01a4ab19d3a009a413c8271a1929ee2fe94a90c524f0c23895812875091e53d82471c9a0924702424784a6091c7c84a7b9f6a38841258f6e853f117c14f489d81f601fa3d8c4e3166513eea89943b0ade548c20944b5886e2d041b592ba893301a404b845921e9123e0d981af02463c2a17ccad7113a08445ab423b83c229ea0a0c005027f1c742bc9497027e050411d868f05f213ec930423b9e8a2b9a0a0c579292e123a09fc13f064e0c9433b830d0af208847a48ad703d62c8a09fc13f0282196c11d84b50f6108ee2bc867718e608ec3cb871d044108ee29a84bf0932050432d830d156208ecae88e1698e7196c0a0813f09661ec6abf87b095b3085456c4b8398e62e0c65d4a4b9496104a645c48d217931fe002946898fb4f84920862898f7061c82e485f871a217a0f6c4db0a7e122c45081ed107e1ef40b09364861f0844a29405580aa381c8bd8f3b28190a7e07e829f061d12061e9848091df1c243c584d108be23bc77e44a189424122639cb8319151dde165877698bb189471a4ba39746548a52ac5c714a9313e82d92fa989709b40c788dc9833036490f48fb83c223ea60ac76d07952ffeaff89da956319445584beb9ef2117c7c04ba7813a51bc4c844ed977e2f746008be909da30225c2c2cb0bcd0826134820896ff0e74009859096fb4cf4a0b8312895714f42554b7b8ca6522c6eb42e38a760b8a5bbc56b0e012dd633a8dc690df21bc9e64b6f892e196cab694ec86570cac8568590966f2cdc0094b5987024622539c67514e52d1618f948896632d442e48ce689df29bc2774a6d970e04e45364b2b95fe21f45794305a28642cc996830501d2057a573c21715cd2c964dd838d13792c8e10b821513691db60fb876c962b28740f08aaa96272e8c2194add83c22b42424c84920952b26741854f27452ac632994ee8e6f0e2439b8ac8955f122ca8e4a978d1a402a276c4ed0cca0ed429f9082932b19cc4ca43659b6e0d92539d14528f9162e2fc858a94af03a4075861e932b0d2c181433d867a26524b1c4091f9d239e0919114915f00cca5140e58cee0392448c5f91b751c960f08a2e8c6f085452b4635931a123a2c0c725033512ae29f8aae84331e5c005821909562f240f38a96895712ac10c800b000a1604331911d0c7e1a3c56288af146d16060058797043212ac2c081e7156116060028be311221a3c5fc44ab8be6002c3cb82192a1d0e0e1c684aa8433086409883831e8a001417c8ae3070204bc4999421000a44743318b12870704c43cb85f115b90866098800504321a3c2f88f4d24c23d1457184a51621086654d953918ad07d609c82ef0b024b32098c1f502620d2c2fb800505f20e047a28ae3025e24cc10c93f102ea0e0ca7484dd1c6d0e0e2fb800505f20e04571812f12660e0c348868f195d0e0e2fb800505f20e04571812f12663d1488e882d0c6e1f34598901d165508662fb800514e507d600285f71e8a0be41c68b250d1e18d2098c8e7000a17dca6391ed091e2b8c17c8219025e0e041c189331232447441686630ffa) (q (ReplayFast.packedGroup 6 0xfc858843706d605ea02ac4bb1eee12e401e8f7d07a601520bdd4270db90156039803713e214242228e9b00a6486c97080b6807b00dc0bd8f77032e00f48fa848725f611ac7c0883900aa20ac9c8876522d6142202acf811ef23dfc1ea84c906c100f60bd81971ef600f49768f7f1eee01cc120903d00aa0b1c74d843f09ca283a163c03700a6486c38e917080ab5634510403d82f63ddc0cb8f7b06d6128c039882b09fe38047c1803d1e5a3dec0398d59000a283c520843f08463a6c02a8a30832f548c0cb8f7f1056380403984a302f63ddc01b8465090e3e0c2018f7906d200f4796805909f647ea120c0730a9a46ac7c0419782f61364976843082f700dc3ae8197081612ec7c1800500e61a2c0bd8625114a27220cbc0370eba12ec243846b02f73e0c34585c10b3e001451e416f8c4a3db20a8d15f1ef1044e21d807c82130fdc7c140f18242311203ec0f9128e02a2039c03700e6380403e8ef502c2458476b407d80e6380401b807d1dae05bc0788f7e820f00dc078d229227a3e04078840f00ed03c601b808a80fb01cc7008037101901ce039816d02e6160c76b8f7f0242044c7c0807d02be29cc07583cd080601da03ec07302e63dfc0898f8102da3b5c2c1812101f63de403e8f0d01e2041c0a384a3097620c47bb9391007e0da40a181f700a63a6c0ca8c0d0a8211147bd83771ef9041e0e8815081e301cc120407d80e6388c2c140778aba3df2022c55f1efd010e1e38f0c806f00dc7bf80770073157c7be4037911601dc7be80f1006e3de40348453020e3a6c01c80431eee1114022807d1eea3e0c24087b70f6a43bc3ce86e90e1e04242cf850d0ded01f60868f6d012201f403b8f7d01e20a840dd86f2808700e40868f6d020e3a6c03b8f7d006e3de444580f101b60144206804308763dec1b883bf074e3c3425d81b71dae065c3d18f84808700e40868f6d020e3a6c03b8f7d006e3de4229807d01e205ec7968947008505ee01c840d021a222c03e80770ae60eac2c786308073041c01b8f7911163a6c7008039059e1bac38c879f00ee3df482d850d021210ec7bd85231e1a06540db817a821303c406b8e930152192c1634107911601f408381091c023db40898461112a3e0a230c0771efa222c01b810702123db406d86db0dc61e6c3ad8f83114a3c547ba806b0d4a1ad47c2859f0c21044e2308e00806f222c03e80771efa23547bb8f8302263a6c08381091c0222947b6926f0dc600dc3fc8f7b1e0e0b262cd80050bb9044e44588d51eee01f403b8f7d01e211140898f6d021a380416491671f0a16c47838b411ef516c644585b10ae61ad418142c98f6e1ed436f86e9059230b2089c88b00ee02846ac80db058a22a42038112915348141de85b10c5d222e03b885b9efa1f5e2ae8f808f4711147bb83711a410b3e039807d01ae1b7c1674747850a4a6a164c07300fa035c430914d0b0501f603b8f7d01b60f4403e8f7f07ce0f6c7bb91ef1ef10b1e76b82c91ef501f603b8f7d01b601f47c183e924fe3dda03ec0771efa3de41ee8f8280ef0444085810f1eda3a6c700807d00ee222c50b4077821e380403b874722be0b1a3a3ce011ef21a1e1f28f82858f3ddc15fc3f11f0507be1fc8f8280ef30c4370872d0dba1ba436d871500fa043c700810b1d3604447b680f100ee3b5c0cc81ef0e8e0d5c7b48f75062202ae8de8f0c80ef02ac0878077057e0b1a164c191032a3c340918fb2858f044408788a500fa26e203bc6dd0dd2043c700810b1d3604447b68f7b00ee3de416383fd114a3ddc21f926b2872010c13782730af23cb454c8f68858f3dec03b82c71ef101de0558f7f0db61e2c03b8f85021e3804031810b1d3602440888f6d08b221ec8ac82430992166c7ba93df1f010b1e055810f1c0204447b6888b1efe01dc7c2931d06c216c434384e5161902ae03b8f85021e38040858e9b02223db423187a31dae02ac20182c91ef60b1c7c088d51eee10fc4528b00859304447b6810b1d36043c70080771f0a118c3d18ed71ea602aa163c0771f0a118c07881111eda042c74d810f1c0201f4370872d0db6018c06282a1053a3dd47b482c703de06541888f0c858f04447b6807d021e38040858e9b05920b1c0f393048f471b7437481991d523ce43a38f2d04de4a747b44463837a06ec7c088a91ee902ae7bc86e10e5a01f403b8f85021e3804031810b1d3604447b680f101ae02ac22c8beb1ef622a40ac8f751e1a0d5c91c40ab8db602441218f7511523e04477914d1de901f60878e0101ae090203bc10f1c02042c74d803901e201dc2318f8100fa4e44055807908c3160c0b691411dad02ae03e8f7908c2118c7c081111eda0a8c0878e0100c6042c74d809101e21b6c05587e1036e3c3203ec07d1efe118c7c080771eee04447b682a302163a6c06d80d70806481482a87d7208e15cc2cd83670a1a3dec352845d087e10948bc87a288c706f40858e9b021e380423181111eda01dc7bb806320ae1b7c9378f82859f2184120c58302da30ca03ec0771eee04447b682a3021e3804031810b1d3600e404880f107de0eec36d807d1f02118c0de87e080fb03c4088810f02163a6c03b8f771c0200e41f783bb00fa1b743748f6d01b202ac78681950e8e029c7b4826f253502ae36e86e90db601dc7bb81111eda0a8c0878e0100c6) (ReplayFast.packedGroup 6 0x104234840f1c023e0c07d92692296089c2cf86db08c61f8414d80ef039e074c7868ef503260152020c0211eee000c7bd8f7d086e040c1e88f791f06010478681cf09021edc3da90ef0f3a1c3c784859f0a1a558a020c0031ef63df408180071dae356c0208193036e046421b804706da01a404b87b70f6a43bc3c286c70e2e21ec387839305ca15a40bc84930cd215ec815404180063dec21b84808043000c7bd8073006e23547bb80411efa040c01083d1080e380485886e50f722d02010d205270a008201ec7390a990086239905506f2008401b800700822354280893328ee153c05a81cf1d36341c01e404188e645b2001c0071dae01040018e9b0332042401e40ab80e6212a001c1211efa000c23787d68007000c70094f3238e05140038159046a14cc881400382423df40018f77028a001c76b807321621b6c38a815901550516090885a820f041c77a4121808204267a9819c808b3bf426887130f2a483a001c0071dae000c74d8045010b066401e404583f20102001c3710082001c76b8073006e015c05a8191008a380401d808507a210247be80ff00f21b748618003075a128c09e8117023230ba001c03724b62194001958100ae00dc05a846f030a3a62042c057006e02d492d8371074e36143a1404580ae00dc0428041800e09cc74d8109009601140908f7708020102090c14504e63a6c084804b006e02d2022c2731d3604240258037016a0a947c08f7f1ef204240038ed7008a3c3408c807303220b3c7bb83bf024104261528f810836380407d8108854b0a940108940854b25ac7bb82731d3600dc05a81458322001c76b8f7f008a3c3408c807323c61c0c216404584e63a6c01b81451f0201140c892651d2d01160228f7d1efe05147c0846f0a464f747bb80071dae01cc1528ef5022e478c37f878b11320f52152c1451f02073c237809f006e049c6db95a6828b0514022c045025a3e02139c0071dae0664096803d1f0209cc0228f0c84e7001c76b8199007a10b43818376825b156c7bf41099efe3dec08481208087001c76b81cb008504260038ed71c0200ec039803708ca121c1e880790db61e2c89c8f7f1eee2144a898f7880fb00f40cb803d00e6218441b86db0f1601f47b686251f0a44e47bd81091ef20ff41b784672b561542084c36d025901f6137805d04e644cc7b4404186e2515c831403d807200f47be80f9000e3b5c020807d1ef2101c8238f7b087602a4373877f021223543eb4109880e411c7bd8f7d00e63ddc784850d02123e0429d8a048213481423982a50a9d01f67be80071dae010422981091eee11141e9807c821300f401b840d011900f67be80071dae01040398e011e5e3ddc0848861007a1b6c21d87151ef615747c0815923ee3c34286884c82133df40848e00841b06e40038ed7022e01940cc8041012e01cc01b8d5b24ce1c2c38690510dd2430c3958e93027a10fc2518f7700a2102c1d392fb06ce3e0410686ca833b119401b819d086238020cec4431ef211940038ed7006e118436d86e10f161cb40ce819103323a6c17d80b4833b01cc01b81f91eee3e0c0bf8f850c4a118c1e78f6d1cda0da40ce41f988ca00dc0fc446181f6001c76b803b1ef201cc34380788887110c70080fb000e3b5c01d8f0d08ca01cc01b848707a201e436f842c8887119401b8431881e121a1bbc0071dae064c08c80731efe0ddc8f18e01077e3dda216c0071dae1c648de43d5a0c63de21e7c073056e0b0c7b683691ee90efe1b8805108163afa1bbc0071dae157c7be80fb0ab605c47c08f7710ea10b47bc850d07c60f1a1b4c10123190b3e42894d323c50b1e972903b2a510ab6203920c834f0fb47c141a5807e0eea0cec1cd1ee9065e81b8e00832b10048ff417ba06e3dda079c6df00a7452c7c140458a4610c201ec86101e648b2003c04500a63a6c0cb8191007a0f4403980071efe20ac700883704de0772029c19700a601120bbcbe50b922f8a029c0531e76238c6ac91f280ab11a4113806500e600dc07d81b922961b6c38a87e1053603bc0e781771e19001e26c80070d160412022cf7d00aa01120a2cf7f024315647be400d806e00341508f851be23dd2078ce0100e61b7c15640559efa00dc02a819700e603c47bb8007006e06447978e9b034a06740d3817b0a0903c6090814501e23bd20a2c03d07fe3de42068e0102060f440038073079e13442828f81270e0b1c2a6850d03720644003871b24b2239c7864121807a0ffc7bc840d1c02016c08183d1000e00dc0a29325022a04847868d411dea0f3c26885051f024e1c2a6850d059e1c6c0bc819524fa3a6a167ce0100e60b1e37082ad90c201fc74d88a5242623aa120c9e91341065e003814682f70ab48f440b7a3ea4e4201ec03d000e485c7bf403d8a06001e003803d007300e47bf4055a2c23802003c00709763ddc01e8f7d00e600dc50284451d36014c90d871d016d001e25d8f77007a3df42518073000e0f4402a8f7906d2065c1208e01007e05ec8584241806e45820cbc4bb1eee01547bc8037088a10dc2218e9b00a6486c0c8819d1e1a065c81f8e00832f06dc03990b10db61c542ae8f8122823bd42678d9924b1015627f84bb1eee3e0c02a84372a263dea02ac073000a283a003c4bb1eee00f47be84a300e600dc02a8f79000e411c7008f7b07d6))) (q (ReplayFast.packedGroup 6 0x1060118ef500723db40208f69055218947c2404180463bd401c8f6d053600347bb800900063dec0038ed700e602743128f85055e3dd40e8882f1ef201041678f7f28c23a6c21f8f831d2649ec0bf4041800e3b5c0c881990e5e3a6a01cc03705420a741518f751ed23e1404e91be8047000c7bd800d1eee001c76b800924ce0044700820d1d364f1c0038ed7022e000c7bd845b00e60f4420280451ef1004682886e1017e00347bb807300a5003600690371c023e0c1f28150801b0034786809b0022072c0cb802180063dec004845b000e3b5c039803700c600ec07d80790db61e2c3bf80c5053603bc23584671f0a3de41b6887b22b214ec3038428802300240038ed700e63bd481b8e01007603ec03c86db11de0542006c00900063dec0038ed70a1e0f1c0cb400980063dec7c0800908b211447bc8f7d001a21d47bb400d9f0200340018f7b001211647bc84511efa11747c280111efe001c76b80211c0200ec1dd86e10e5a1b743c186db0e8203342278037094a0dac1c8843f083e107474d83c701323c340e7806101de008c7b483cf1eda064497891d91e5900867c0800d00063dec00484591ef211447be80111efe001c76b840523fe3ddc252920523f21a249f28f83000a3092008cf7f07a247fc0d38f76801300347c08009002200847be4011801a3dfc00481ef1c0205ec0068f7f034e00260088f8500823dd40dd800d1efe3e040018f7b012e001c76b80370012380401d80fb0776015437082a112161cb47b6806100fa073c74d855f1e1a0a0c7be819302e238747bb400980223e140208f75001a3dfc7c080031ef6001c76b8037010a002402582a112163db403080e3039e3cb47868119032600e481b8f831eee15fc1b583c9072a1e243834009801a3dfc7c080031ef6001c76b8065001201a477a8f7901663df40ca8f77094a10dc08d40b380d23de47bf80071dae21d420291f91eee4f942528916810b040c080808480973e040088f8508ee01047ba81bb001a3dfc0018f7b012e001c76b803722221f843ad872900fa3a6c04c804b01e206440c980b31e1a09bc0e780ef056e46dc7b640f18376000c7bd80970fc21ca403983690abe02167b686251ef901f60dd80071dae01cc0cc808506d205ba02ac06300a900460068f81006e00441e8802101e100460208f75055e06ec0068f7f00063dec04b80071dae00447008063007603ec02ad0b5077500460088f77001a3dfc7c080370abe3df4234840b090d00460208f75055e06ec0068f7f00063dec04b80071dae01cc1c084a500aa38040088065001201a477a8f7901ee3a6c03e811b086e471c7be8d65080a245a08dc0031ef60dac0038ed7008e01cc1c887810f0e1dfc3828425027a14340c8819329a23c3207bc43f10fd00460018f7b012e00347bf80411eea06ec15780551c02001c76b801100fa3a6c07a843f014f582437a407d87a24f1a008c0031ef6025c0068f7f00823dd40dd82af00aa38047c08011020603d40808f7d1d363db47c1807d0f021e2c0bf8f79080a226a03ec0031ef60dac0038ed7072a15fc9098f2c8023000c7bd809703760abc02a8e0106d6001c76b84a5008e01cc87a86f525061c0c3c290f90e520e4421f8e9b0096471ca79819104de0da48f18f6d00224c841308f6880ab018c1f780fb216a0692020c00d1efe3e040018f7b000e3b5c01b803908d201047bb8047094a0dac02a8e0107de069436e8783072210fc74d80991b6d01560038ed7001a3dfc0208f77094a3e040018f7b00e600dc02a8f8501ee37c474d809b087e21fc08c8f0c80ab001c76b80411eee011c7c081d5006e00e42348dfb1ed200340018f7b055201546f7809b01323c340d48d071d36211c21f90f680ab3da415480031ef6178c30180071dae3dfc7bb84a51f060fb402a8f79080a39dc2638c2280ab05fc2ce88da808300e40cb8039001a3dfc02083e302a1010607d80071dae00ec7c081d5006e00e42348dfb001a3dfc1dd86dd0dd2010474d8199014e09d403e8f8280831b6c3a081d5006e11a46fd8f690006026470e8df1176a09bc9c7829b04c500e6006803880433dfc1e883e707b63ddc8ff8f78801b3e040108041001a01540428109172d023678a82430ea901567c08041006e4bea006cf81008200dc97d8073000e3b5c7c0808d1c0200ec07d80790db61c240068ef5022e06e40aa400d9f0201540428e9b00ae0264020836100423de40018f7b08b20db403980071dae0234700803b01f601e436d878b077219a436f806909b2025c01b8d591ab6074c00681b703763c347ba81271be20bf47c283750b4600d40f886c1023604743238494801b02640018f7b08b201a404b80370fc20a6c00680ef1eda11dc7c28ba526423da2046c055008200dc0464085800e021476b412181ea03ec5a48e9a80ab00dc02a84690082121a02ac0031ef600847bc836d00823ddc02a87b51efa040c5a04109a78e3a6a02ac0071dae011c0018f7b006e0154078d2fb1ef901563c1879d086e3c241c9850d0af20eac2a6404180820f440018f7b00423de41b6845900d2001c76b8073006e10242068f7d1c023e0c081803b00f2089c07886db0f161c241dc859f1be23dd40dd8ddf1ed201840e781d31e1a3bd408c81548083000c7bd80211ef211640348097000e3b5c03980371eee) (q (ReplayFast.packedGroup 6 0x15b4336865707fe094424f8b1e84c742542fe84d90cde098ca6788690f7a09cc1c0907115e207ac4de42738bfa16642c880610ae211ec367873308820ca430183090c56388c581831a84c714fc35290950bfa13fc118832b165a098c2c880bb229e02ec9298779044e004c43942638bfa13fc596832b046256cc337853f0d4a136432b84b1096e098c23d914f1832494c1029139107211042b086030fb23e3c3698b3884c717f4314886f128211dc01e414b82c6052a07cc0f9261909862e3873684b317ec69342518aea39f2126c6591bc9070e33a81c284871a3427a41ab8cb606aa11ac327119503960728aa2846326e4118909503d62bb2118c23104162c0458585f3161a001461b85cc84632c045868c3700160eac0f88b0f041a224c40e420faa6a39da0fcca8d03ce2efa0f8c1f1186e225c40a907f03f227e2106c005222d07e60f88b6503f2307c09a908705dd07e60fc8bb913f2077c68f8a8883f307c444b898b186e425463f8c4083e30c7c4c581f1187a19946088c3f0c0a15ac0fc83290626096c38041f9931630dc85341f19b6a30442ff8c371012470426c898b10d20d820f7d3c9204506f66a381b9850218ac7188630836f12dc1d241a78be64d8a0d2ca4f0a9d06762fe8b7f0a15065e1a5958324c652220cac31f05ae306a0c2d07507f505fe4fc8213139d05ee337868282f30854165851f04b105c6186830682df085459e41659a3e13fc02281651b9e333a0b2c4ff008a333c32d8e7082a3037456440bfa94a293c40886b8808b13fc0228a29017e29040a88a310a76124c8188a0e82a317fcab840bf808a13fc05f8a4081e31a34a9840bf89fe011405f8bff1472054468f8a290d1e159c5ac89b101e20564499812f03ee0bbc56d876702ea16020acca310212124c68540bf89fe011468f89b1111217f4af585db2bca0e742b8806127a6120c24281e7017e27b20a8c04509fe0516520813d8be6283a066c21513910116002813d0bfa57acaf2864f0ae2051468f8151019a0c7c5be804507f60ca44d9827b134d0336af585710c9e0e74af285db0bfa018436793d3090612146db8e7f019905466d7897f2aad051609e95eb0ae2193caf2831d066a2df41fd413d89b219fc40e813d1412589451b413d89b2347c33f881d0fca08641059409046e224c506412d8cd60d2c09690891d160c22096c51d069637240948c2882430c7cabb411d970e29b46b8411b892e4b4a08cc1611ba5045e4fb89fd084627c2084cddd1481041ea72859282071d343144101844e23cc4568991127a2bac4bb40f78cca2112079c56f0b2d03c650790e71361038e19c940e81b328f459983b51619008e0118afc819b36dc18d40c583fe4f4a01bcb23006d02fe6558cfe816f30240f38ad481674e2c9fc40ab8cce14fc24584db0d1a546c54b8833195a43fc0dd81030f96115c157842709ad029e4e49387139502169e3848e80fb0c741338337062d01de0ba807386524fc2032c34b041d018697291990bfa50ecad8837b1495015655a83b51519014ea9390cb1bfd012e329858d0989011e6448da4808b0d2c1fd40438c061c02020cd771bea4b9201cc9590fda1da4174863f09a500de4eb82111385008e0ee802183ce2962008c7a10aae00440108e63049a3d9a010c253049e37f2008cfb71c5209447a3400d94fa352c802400981ba073c1188034800f036415b96148007002403b8009037a000c7bd80071dae01cc0068f77008e004401c802107a2103c2018e011ef203ec03c86df0931008601c8011001a3ddc00480031ef6001c76b8023004200dc74d80f5087e3a4c37586e70dd214ec38680c50086499c0318f791dea380423381cb055900de01c800d006e3de402094612721010600880071dae00347bb8047001206f40018f7b00e6048424c90ef0dbe0102010c0210022000c7bd800d1eee0dac0038ed7008e002422d81bd00e600dc7bc81210932010c87786df0f3a10941c3804180f221ec0208e00806f00dc8fa40438022000c7bd800908b606f404b806902421bd2011c02100063dec0068f7706d600240038ed71e1a143c426871f0f4a0bfc21f83871d360f1c5a44021800e3b5c0068f77008e00240018f7b00e6008478681190326143c011813c8043453c008800d1eee000c7bd800908b606f404b80730042010c74d80450096380403180f321e9012e0218108808b03ec5a44043802200347bb80031ef6002422d81bd012e001c76b80f5033210fc05580a68043026c0108d1f0085008600680371c0202dc0104043801a3ddc0018f7b00e64f1c74d843f140500e67bf855b0011008ea1e884c8023002401b80230022380401c804127f63de2020c009099213440838f7e807310142078f7909923dfa008c0bf0536001c76b800d1eee011c0018f7b0012116c039801100860f4403c86db008200e47bc404187a2001c76b80370806119c7bf8f8302ca089c77a804101dd010e0068f77057e00347bb8009006e010c8fa8f78808701cc0038ed7008e02fc03c86db00063dec22d83b1007349a44778ef500723db4312859f1f0501060018f7b039625740214023817e00347bb80231c02010415f83608083001c76b800d1eee011c0018f7b0012116c03983d100f21b6c3c5920f1ef2100c096402380463bd40038ed70082045408c93ef1e19) (ReplayFast.packedGroup 6 0xe4c498892f258a1f4c40192bf12690e4e1c985f30bee26021c9c3950725090638e85ff0162024c04b809504823c5c142828325be537c8869404872b025c048839512860e3422587ad0f4d0e56049809701224b143e987ad1006112c95f838d12910e4e0498969128a14f40124391a926024c04b897b127e255494387cd105a17cc4c9425583aa09520d1c1a325c101f684a888700fa42544ba8391129a078468f88aa872304d427892c280fb425403e42598be624fa03ec259115614cc19283910126025c0ee818700fa28644b783631a76389c237825484b30e444cb868d012602441c988f1072a1a5441992990e4e1ebc4a6819b04b21bc21cac8f10bf624ea1c9c391132e1a341c9808312990e4e0498091253224ec2f9898e872342541c842598702025c12c893a87230c744af83911156061c4ad43918126024405695bf129a04e484592ac870f14cc970437b8766441a19bc337281d0dde77c837686f32a740f38bce86ef2ea40034371946e0784562436f9ffe3ad421d900086d72f3c6028c0918a2547a010c02115f90da66678c12851715b414543678aca172444841fd83fa350a195cff51f1a092c72442cf8a7e0b3a18bc03703c24f9a183c9251d7253ac26042ff8b921612176c2150bee0e3417642fb99e24722172c735009e10d2117c76d20a902fe34785cc80c3276434780bf045e0014489800b04161734acb839d09b2002c33b85ef0bea578c41d95eb043a15bc03091c9090a40fa05fc9d90be20b9400294c71d1a19cc1a588b3017d073e339831f29120d2ca1594a5039e1e3c35c42e5845e136416bd2ed12fa2b7c09181870ead0afe00282d7273e0afc40e42d7923200145ca8b4722310b3e29d8ac0857f14fc29e8b8b14c632ba11cc56504710ade15b899d03ce273215bc1eb03c22972158c9a513c10ab62ff82d70c3618aa154c38b0f890a9634a918905371da4b07427389c62a5a120d2e1004e14cca7b417f864e1a747a74131808a142208bc131022e17cc2f8800513a20864504886b1346086c88b95391036280c80b8b7b1816282c3028acb228e14e467c8a068263045c2f985f1000a19dc35281dd06422824435819d0d7e280c88b8a070a7a201a08bce150cbe0014a61405f842a0bbc1198b530ecd001e4fe813100be180c0bf80070bfe09041d58a010c0a27ec8e095e90c5213644ee847b03ce268407395ef13ee045c64589f28483017c301813110ce38b4a628a010c0a27ec76c915f2979001e02f86030262219c12081f10bfa001a120c131212a273c046821303ba09ca0bfc05f0c0604c432b869f0d4205fc12083ab140218144fd866d270a18ac31492330e9a549c1de8804848305fc34f805f0c0604c443380079c5a53143158a010c0a0a6c4fd874d2196549c336856d000d05fe19383230481017e0bf8131063e017c1d58a01053627742ff81f10be230dc146882d04b60c640f381751342507407389f682ff0a6c046805f02fe273c0f885f113ba09cc3bb8117277d09ce04689dd059630dc4d085e713e1017e1b08273139e017c50085f5186e13d214dd095026109ce09890950262017c2fe827323824e7426c83810482280435f89f7022e57bc7f589f280bf04c44338e5300be273c84a827393f615ac61b89f10be620b43fe82410bca1afc08b405f826219ac4338e2d0c3209cc4ee94112742017c4ad427386aa09bc0ee824084c3085404641418be231fa098c9ff000a219c0a08a010756394c4fd8661026219ea0a0c005222e04c640e962513e1029e09a8870811b023409889bd014e272426f89be826309d44e189bb014e27240988141138a171438e80372c2d04c64e48275138604c44dd40a7811a13644dd91c1138a26fc9da827504e6270a046c29b0cee0a944dd8275138626fc04689cb014e271c13089bd1b2a022428887c113821fa42998f9d25c200da130c66b137e09d413089c2811b26fc13a89c3137617dc42b88530d1a02344cd82430a7e21cc0f381d90c064574af48d53136a00dc2f3408d937e199c34682a5025e09d44e189bb0bee215c429853f0f4e43fc449915d0e9e21a423e869d0d3e17fc04681b3136a00dca4c42a5854a26fc15482ad13920c3433180050f2e4fac33c42ad855209d44e189bb055a272c3358261a76a01141188261138a184c85293b105e228fa156c275138626ec2fb8a9708fe05ec11842a984ea270c4dd85f7137e0aa433b80a70d162a5c022847f04610aa613a89c3137617dc5cc89c8854b09d44e189bb0bee26f45928d708547136c37d4275937e0a944e582a30a7e0aa433689c504ea271a154c2a300de4212152c2a3137e01bc9da42a39a920a6e4e4829d103a0a6c4dd429d800a19fa14dd625138d09d62fe806f276a42144e5864f1596164441f884307021ef43ef82752bd608c44dd84e31f6109d64de848b291d09ce4e385f71396098e302824280df4254131806f10e617f41398bb11652272c5a78b1b0be65322139c6910d1e16dc59d406f8bfa425403785990b22194c2b888730e3a204ca3b406f84c6425403789cb035707ac57f406f84c613fc03785fd035615c4367812c835712c428e406f846217f476c856d119e0e0458d8b4f035601bc59f42638cae098c76c866d0ada0ac41318ed9070214fc2fe84d910d21ef43e79071299e22fc76c90a900ba))))) (q (q (q (ReplayFast.packedGroup 6 0x6ce3358915036505963358683210a136484a868f01122f845ea8259178d003666685ff173a085c6378cd5048233542ff8b9d0bde059433982170ace5624006861909061adc2398b59082100362f78165042617fc5ce821719aa159cac4869d0a9e003435b865116b212fa006d3b1147a188459e85c900190966950845484831fec64a41fd830202fc0d083ab04d6038c4bb8ccd0f2607f4318862b090a084c70c41fd947a56240fe82138ce6293ca5241fd92ee37d45ce8367167906960f58a2c811320540f587bf144228b45038089142906860d081a5176e07ac4fb41b397e207ac51741a1834206cc0fe420d83c202520fec5fd0cb24ecc0ee8537122a193caf541a1a12a30e205fc1a1017e373c0d6800b035a248472986591ce2589c0fe40bf834206b414580bf2c4e002c0d981fd8cb219cca4184a12592083205fc1a1035a001410c820b036607f44b98937017d083694085ae83fb0684a4181a1035a1bf42fe826b06820864145861b1c3219cc72e81d30bad06ce2fe826b0dfa4d541a28988834708641058c69199657040d141ad8f2e373c11041a1834206b461b8b63181e17eca748360835b06b40d2c34b0ce617f496b826b034906b6002834b214a525c0d695c11b4633220d6c0050c69068633b830d09dd06060d0818119b1068e2f985cc834332cc236881d18e2589466b4181a12a46720acc135087905162ea9500827b4124ac54131800a26da084ce0d1c9a169473140e38cde0d2ca528a4f17e903362348e0e812f0c9419c818101c606b40d793231b51025604b8a0f148217cc04a80cd13da589c084808302b228a2084c9b113b603344f68ba1141e29043478131019d025604a89b7143a29043478a0f0be620543df81a0812b077404a813d0d7e042209eca39028a283c50e8a410d1e20543df8455145102560d9825b03462874520808d027a07f451c9289042a20043f380951d0907f606689ed1482222435f8a31141e4a4c4ff86fd1466099424186d8827b06cc12d8a1d148226c409e9484836703344b689ec8347276c0988a4113b617d434781dd136e514a0d0c9051451033650780cd1462290434885f3084620cc3ea9009145103360d080cd26de29120d0c1e7136104c610889c8819b0d5406681dd06d1033604b86a5111203343e88c20819b0d541b440ad8d1a2e1204bca0f147229040568097143902b651c8a410be228a409882d702b1025e06687fa812b0e345074093842617e4165877d0ea60d6494582788123305c61c82e31891023e2fa84cc80fb023c049893500fa02b400288b50122252433f881d0f9e079ca4888a7092e24aa049c08f00fa001404a92be8123018403e408f80fa02b404880930342264c106881d0f9e260432c8005011e025c00592c503ce25c4453818703b61f440ee8f1f05ea06c2048c07d000a024404ac801103e0a72048c07d0342068c3d4868f01222614498820d0be6446a048c07d0cea001404b8091012a19642b690a9047a06cc5898fad0e8e3ac20d9c5fd0ada041c76c90a90cb201f433a8005011e025c04a8375093e294c0ff8fac8347025c04a856b293a09642f541a1869629bc3d4832f103a1ffc056867325ae4f6452786031ba2068404b809506ad02b60d1807d000a07f405681b30482083413e899283fb07f40d1427d8d920b6a0d1c07d015a083400281a3036609f44c241fd842a085c03e80ad041a06cc4688dcf1161068e056807d011e0b740d181fd015a01f4106807d012625ec26e896685bb07f403e80931186137446042db8ea21ea20fec0ad00fa07f410682db1252404446842db80fa001405681b304fb1b2403093ad0f5107f60d9807d03fa001416d88c504fa002a16dc07d000a300445d88b1116a020c45e41fd836601f43cb800504fa088416e88af00fa001404a95e905ca0b6c0fe88850ce10b6e04b80911a423ac213ec0970122196437e85fd0ee6476453d8eb08347394c53a87a8815b06cc40e838707221d2c0488095015a020c16d88e5292e068c13e42db8ffe1d2c0488095257e0e4a056c7ff0e4202b495f8093012217a445392ad129102b60478093012e024404a8945255a227c2998187015a4ecc67e85c31a7634d423781db0b7a36dc14282da872320743e787ff0722024c04a8969130224c480e8641034d0e4603e800507221ffc95f851f0f6623b21c9c79911d90e463cb807c870f01f419bd52b001625b4581833725350d5e2b585ec865f01f4156c005053b018433f4241a8124b9c95f41b380fa06cc40e824109ca23f2120c29d00f906ce47b9625120d068e10888c4817b522428d94a480fb02f403e81a303d6213a0d1c1e700fb02f403e888f03c2218a0d0c1e7114d039e26d8868817b02f403e890d03d6221a05ec07d017a0772061c66f0ba502f61c39545017a02440618387064e025c04a8e9f12ca0c440c08ea717ea039c0d98535072206845438eae8343025c04886a71d6611ac2ae8eac81cf02f4048809712ca025474f83111d4e06041c3808f0aa63abc38e8df507223a841ab853d1201030e05e80e701862592073c387017a0c9c21980c3035e14d4a6d40c383424b8205ec1a301ce19ac35280af064e09bc05e80c3011e024c04b8095263617fc15695a11e2e0a0c78d8d09069e0cbc79040e783460c9c04980970bfe1c7407383910482) (ReplayFast.packedGroup 6 0x14dc6ea81b90256489a06cc1750e450106020821d2151010660581bf0ada19d43ff876112fe180432c849f1db2334c8b4812b0416583c0e28c0b0ada25fc30093f120ba0d241a3825b018a4b4c00182f10fee185402040c598b232940d38c9481032bc40628bd7010200ac0408af1018a06cc5eb40c5842a0312040cbdf01e602045ec8bdb17be255c33280d9195903ce29f8bd2818b02045ec80c50b922bc2062d4ff17b502065378bdb17be03640798bd70ace0204062810081030204578410198e62f72079caf1010205f45ee40d98be62f0a062c21515e102065ef868d01022d540ee82110bea0f14a2940818bfe2f7c8e084d917a621a4b128bc280570204015812c81230d4c37c92d68103196401581dd1ce20c344ca406f820618aa015c5fd1aae00ac367406780de2c72015c02b1ca500461cd80f2801317f433980810022176c315861b2bc602440049281265a0c348a14011810202442fe95b32a66004429884972b7e14b428484970a624bb475c84c114f2067c0a14011810217f431892a5021e18ac3098603012219cc32c80c52a52002c3298a3d00ce00443d88a3d002203643348b32818b17f40628081254a035c9408064810319cc2fe95b3027a0204af1839d0bb61b34ad8862502221ae435b81d5056a22dc5da40818bfa56cc339813d085e0244ab980810a62125c29688390a120c1a040d573010217f4339813d1a6e18a430986030122040428483f3021a5772080c361186e07eca7480671479020604885fd2b6619cc09e842f0202020424b893314f20e8cabe824c810317f4339813d1a6e18a430980912b6610bc82a81510172044c51e81010c06019c2fe95b30ce604f469b86292262020481d82c71bd216642b8907905a63952089c00b000a40ec0408fc11f963b8475293191f8e114c6a68112820302649b38937020207be00581b580c216ca0a8c00901220c3209ec61909d648f2080c09b03520402048c5fd012256fc071411b91f6001a048c6730bfa233c34193870cb20244a84811b027a231c096413daa520e8c2fe92a501a6399c53c80e28237196409e40918ce61a842fe86590b22166432981ef0095019e1b08c490ad60242004c6730bfa19641048341036a0e7408d8e53215a17f4033839b0746196435c86bb0c32416c627854f254a074c43c94ed2a5215c400484bd097648cc1bb411ba6ce0542033c39d0bfa1964329811b0936164c0a880670b5d06d62fe8659036a082629893b283df0164a7641b5836a17f48308d0283a32ed46ec40d9967a2d345998b1901b21c420dac0e901da0d0c30d937a82fb19642b686750caa05f40da897f037e2dea0bec17d16ea071632c856d0cea19540be860125a506fe10d8208836b2dd40bec1b502fa002c10580030cea0ab440e8761037e0ba431f82ad103a299440441bf866a0c740c241b592fe15b4001865925e6130c09586771a360c320bec355225e000a0b1d5592aa2165a0aac30d0005053e156881d000a2024a638691030104a6110821881571734319863f213501f603e80aa824b01f40e2411d80fa247a08ac07d219903fe03e891a81f301f436240d180fa0342038c07d0fc101b60b3889c800715b4001943a8047506404a40038cea1a1403683a10cea19642b6800304a200148548a711816163c0da8125073a1412001c3c300da089c33a86590ada00141ff8689215229c41cc8c0b024a38244e9806706060b0ca3e81d101de000c1ce8cd315ae163c1c0820b07a215e42cd94d72aea184c37e85d90aaa30743fa88810046433c08e824903dd01b62b695290ada01b46588fc1025205541e8859b00e238cc07c846b1db20e7420489632b021a247e391590f2a1b9407f809912c2253c75284e110c103fe0368fc107a2166c09480f908d63b64ac08fc722b21e44828856d196201c471982510cb219d4704811525e503e62b6806d196201c47e082510252105c07c841280db15b403683ff287501b60aa81292a263f1c0a78fcb0cea15b432c85b526e61a2403684c301322d0c49e406d9db2166c2008e3307a204a42da8003029e3f2c07f806d1e920e747e786890ada08f40be8b27253622947d0921327923a9486786db10c1053e2b6814e825305542b6867520be274c094814f87fa50ea094cfcb0ada16eca89814f07fe1004094414f9f8e15b47aa8fbb20ee10dca379385190104a62b686590d1210645d392f31c1204960948125029e02520aac279048215b4005825119623f040308fcf287603e60388e330812163c7e580f91f8e11c4a6b40f988a60f442cd915906da1e343c8879d0dd241441ce856d0cb219d460581151c12334c04c850d1d4a109440c80a501f1045608a81290256049477d8f1f1dc206fc0b1815484830f0c1e082411f9601841e885791f9e0ffc2038fbb1c6610bc01f80ff096a3f1a13cc56d00160f442bc86751fa216ec82f807107860f041208e331f96115c0308fcf07fe3d547dd9077085e00fca37894b1f8d0906201824084cb3be404a8005048301847e741fd871a08542fb82ed0c8619142c494d9070506ce18f9203017a073a0d0cbfd05122f7a0b2c3cd283e4c7466080ed01b6526a05fc1e103ce2792044cfb510ee3932006c181017e06841d581fd0bde17fc006866b210a1a0c26c81b30d1e0594044909517d905960d9898d02c9)) (q (ReplayFast.packedGroup 6 0x2dd49ce90a90742087a011c0030bfa008c5ba939d0ada011a011c66f000617f400a90cb0056008c940815f06120ad49838b9f00dd008e3379085002a000ca93802b0bfa008c69b913e804717f42cc8409227d005e16784ab156d0056a118003005617f4318862b08d6005420485991db21644940864f0402521c52b815f0d9e0c2200ac00316ea000c015956a800706cc0018015063e219447a847308ee417c5be4015800606cc18f88650c0215cc2a680151be628cc00e80310fa202d446b8e27032a074200ac31f0366000c00a80550c02005c070802280ab170423b88f48047000c0d9857325f6180400b80eb1bb1005e2b992fb227d005618f847311e9000e02a8f550006005400b86750b55005e00180551eaa18040d98659002e008cad9837306ea147490582f50a02058c132402392fe18047aa8593063e196456b80b120ba060c095812702461474ae680c5004600140308b051f9d031616f8b9f02ba0a52058c6010372164a00bc60100aa164c0d981bc802b0c7c4328b7d0c02041c7aa886512fe0ae2001c31f10ca00540019599062a0c4c519812b18164cf2001d41705e2000a00ac0551eaa005400b80478e7619b48e0927f0b7d005ea958154802b0154300859303660c7c00a95c51466060c0dc8318802b0154af58601020e009c432897f1466005c0968014802f063412f401592fe06cc02a80c5068e0d246bb8a330c02164c18f8659002a4dcc32a812b28ce02c431740158c0201542c9820b2bd654ac0d980171232011c29b897f068e0d246bb832907a23d541c08107004e0c7c32c826f05fa005408182c507c2586c92b80f308f200141ff840106de21b2081d56f04e1005632e820b050218bc30193f5002903167aa83990c02041c2c9831f10ca566418a83131192234c5198267050206246bb862f060202c65cf80c480ab193c05881030cb215b43298d4704ce015410293f1063e55fc519818d1c1501560d9856d0162040c327856f0cb2194c6a38267040a04442dc80548223382c464800a80ab54ac1e588650c0228f4088821d0b320e0402883a309da140498b81e714b201541954111863e234c184410381624fc418f957f0c9e06cc0c18a33166e52dc28540b1863e55fc0d981111a3e040c00e80b0820754ac0d981030222347c2b6801701d603b4194831f2afe18047338183063206e4a6f8d770c620acc8338283035204bc122827503d62caa088c027036654ac081811101b6196484c80ed0ada193c329831f10ca18041028113061a05c48a194d1003a0c6481f81b911d621ca089c56d0c9e1804842811b299e12dc947821d0372044a08dcab30a6d044e06d903f0c9e421432c856d0ca603b4102952b0ade1804a678c7d096e046c43980bb08d614944418c43186a092c1f28f8882230c7cabf856d0c9e194c432952b0c0256fc297818d1c4628cca67817081e7246451e88b906d640cc1ac80f30eea405c42441038ada06cc18f82d52afe180431582df1b6d040634785f30e9103ce64285f319d1024633980908047467c01140cb83ce2a32023c061104e011c5349546802b2a8425387bb0f86405c41282ad002a2b52062c60101964b9423580f3299e031413840f38c022acc95240cbaa560c32062c2bd0cb21a8c29b95e30c3d02ae38e800880cf289403381eb17c9019e84a8a3d015632d4033952b171d02ae51e82ad103a1f940028b2f042a502465e406798c2002c2fd81b48083001405540178082005c41f897f0366019c0c180b19466533c2854067810202c41948d4704b6079c5548a91155a2a9c30285f316ed010600b883f01022d149f883290082019c058c1e715522ab4a868aa680830104033cc0b27e20d1c1a4831f12fe180485492d328ce1b5a020d05d04d24fc41a3834906522d1400b881d055a20fc18f897f0c02020402080c50cde02c40dc8283280a574c03340c5947a328498f40b18c0258a436b820e808307ac50f4017863e25fc05880c504d2005c5a280410fa22d2c64f85330cb2194424e81b1019501064a8808127060204b118a6a802f005c00580c5062209a40208101063e19bc0618b7d0605005e0588187031a031412d804112fe1964040820b043a06c4733865d0ce603cc4a882ad000a018441187f3270614343ff8761162e2c4462a8c5b152253e42b5860d045a1814a4e9619026e005c2d340c581620c7c4bf86010cb202046a3905d28560ca40c3818d018a08740d894711cce0bd417e80f3000a018436a82c5052a471ca0c8a03143617cc57240c5863e180414b8ca300ae1662058c31f0c02040c00e821d018a237c82e82970162063a062c0c50ac6040c10e9528818b096c081821d001600743ff897f018a19bc51994b68207010418f897f0222193c733810328564cf40894103820625fc0888e670ade15c4327856300821ffc09e880b03060d241a3905d04b60314033c31f0c022df484281b9251e08d4a6f90bb0812036c6ec824500cd04f6080812d863e14dcb14410392fe044473385710c9e010418f82ad16fa040c089c31f29120d2c0c18e0a82230c7c07982ad0366040eadd88090206070458385f3018e316a081cca7191a031c64940f381e619bc3398c59194a2544b1140f3808203cc080cc592c4a3292079c97f0cb2219424f88650cb2195418f897f0c0258a40d995292876) (q (ReplayFast.packedGroup 6 0x1ad416182548033017400c8fa519e9006600b801900763e948ff8d888077196c32c8657000e32640208017003211cc34c864d0053411c01e4019800e196432d83a51f36512200bc8f90032034c32c865b074a001c01480168033195c32d8505007e00ec06984150002195c32d8019164e02d46a282531aa900ee02a803f07a2037c06980630002196432d8d9b1ad635fc6c880fd0542072422f80710db610546ce91af04a60a7c03d811d1abe00ec268911505ee343a036c0010d2e18aa02ac0551b3a156c6cf4055807e006c24283d101a6000434b82270c5646fc02e8d311b3635ac6c8825302ce01b447786da807f0f44069801b00021a5c1fe862b00fe00fc16180551a5e58146c58d691b12071c11384cb01fa094c6bb8157039a047c69c40558652000434b862b0c06196432b865b00aa36746cf8d3301960394265838d191e010441a829280ab000434b862b0586089c6bb81cd00aa35b42ad8d6a80ab094c93786db0e12015469891491a79015632d8657164d00fe06980010cae196c01f8d671afe03246c1403f8002006c1fe80d30cae196c01f96051ad203246c4403f81a601fc07d81c90c921aec1e880630002196432b865b007e01546ce8d331ade132c0b580cb01ca03f4150838d00f2324436d854300e10156069807f01f6000432c86570cb601546958d6b0996032c072838d000a323a02ac0d3007e03ec0e486490d7619341e886990cb2196c07e8253054249bc68e80ff0dc609bc22d87f9059201547838d4f0a4e15fc5c140fb8cb6000432b8d6d1b36367c064c253164d01fe000801b07fa037c06982f300fe35b46c58d9f1b02094c0ad407f8036034c24280010d2e18ac1fe83d1000203ec08196051ad23624113825302e646fc03f80c91af9040e000855b1ad63674129822724de46fc37190691afd038632d814681bf017449640d38cae196c02e850519e9017632b865b0209006e0008d8e8033017432c865b2c19000600d80010cb2195c43b8cf7000a006411089f519d9006e32d80010cb20e9400d402987f20fbc6c6401b8002001c32b865b262e141c00bcd8907e23672000c01701be037406980990052006c04d865b2b1e419c0af814919d6343c000888d1a21032e3a28db2816b196432b865b164e358c10a87451971025e39a848e802f0384083801701c202d432b86490d360c341ad8005012e0c248bf81030ba5025e32b830d06b6360c34c86590d361a5c17b815f229a358400e948118560aac8338d5519ee03ec52640178cb6038402083d10d321a6c34b864d1d86041c1ad8005055a208c39f8097028e30ac06581cb03a634fc2948d9f0326005a065c2c50c9234cc18480cb029608ac12b808c812f3b0c34c8096820f00146bd40e18cae1964070801913e9040e05a86570cb60f0c256846b1759038600c86570cb2196c11081050a0a354205ac2e1021a035c32b830d1af602d40028094816b195c1868a4902da02d48a68d18816b02d469640cb8d321a6c34b816702c233dc8328c2a816b059c67740ad93ea344a003c0e1015a04245dd8107000e02d46e681e1151502b60848113015a42545e080cb03e2040c1b04113820e02d40568657075615b49ce950925e5044624b8c9e821307ac0034107820e37140564107815a041c003830b01c207ac5dd4107829a02b2081c0b5015a470426c8bbd0be203c2070c0ad002a07c411885c9186e30442a240cb802a02b205ac69f0d3a02b405a80cb01c22d7410b85ef186e077454194530266001a065c23101c22b642bc822101961a7c34e85ef015a195c61b8817102a1514a29874f20fe172409782e90c8646241c0838d020e040c313952724ae042413f85e7088a10fc7ae842f22062384019859515090426070869f0d3a17bc5af8b6713a618e449981dd1b55041e1c6838101c22b6406582310af208841d5869d0bde02b432b8253021218e449981070ca215343b2843716263d7a084cb5f05960202083c0e115b215e411083ab0d3a131c499854d0eca3d847f98df8820702b40818f43020e3d0421f8e9503ba51ca083c6570cde2e8a081c69d0bde11ec21b84450c5e3d0413f847111c22d7a070c69f015a1a74b1440cba12a02b205ad52f03e102b605680b5186e203c15640b5816a000c0f840b5815a0ab440e8579186e2362056c0ad066a228454681e1000d02b65df80cb03ba02b461c8c371892000c1d581f1189a17c429e88330faa325c0568c390c5a0d82056c0b503ba2a3405a8b6b046208440568bbf016a2dac61b896d06fe305a056c0b516d6038401582310422313454680ad182d038654680b516d607c461b8dcb184a125c29886ae816b03840c38533016a0d8a070cc49000607c460b85f3186e2a3440a87bf10be309467c80b5aa5602d400183aa816b02d464f81f8816b153428c85ff0c9a1a8c193832303f1010600282ad103a1d843de80b501c2010409c81f515c501069be80b502061a3c31b804082074df405a82ad103a20242f885f71535038605a82ad103a4df40708b09155102d605a80f3800600aa05ac2ad103a4df405a953901c3011c062c1e7010102d6562868f2a762022020c693008102c6193931b039d01be2b2856b19bd015611182fa808f54ac01581ac80631aec23b86b8802b425400a4023988e042200ac015000617f401182b31aae) (ReplayFast.packedGroup 6 0x10400c800d1aea0024a4b401980822dbc10c400580320ab440f8097000a125c00d4005800a0864156881f003224ac00dcd870019001600c85f7000a0ab440e87e504164d0200cc0190036086400282ad041620743f29409179a025c07f801b000a086410582ad103a1f94a0480831a3600342be8c628037025c38e80fe8033025c00c80ff0af2005e38e80168033006400280970af2319c27286630cf620743f2881f007e003408882190416006c6e0403f92f235d200cc005222e206c80b881d0ffe1a9404b857901fe04240338acd01fa14e401f8839003204fc0b44067812e03fc08491171036405c40e87ff0f9e1f9419493f11a8e05d412d8113281200fc7b8820b0d4e086409f818700ce144c006411398c6449c00681e726be2a6a084c0ff0d4a04241948ab127e104265668539004d03f613d8c62812f042404b82ad103e003407e8d870be203fc10c8327055a0104641853d100e315a04bc0ff04320c9c04b4109855a207410580050fca50240848c57046e224a084c20b000a0ab440e8da7071a1f94a0488cd026a2832083c527001903fe0ee80fe8207206c3e39017103a1f3ca7a854702060abc84f410389261354849837b0c5903fe2bc812881fb01040a740fb87ae0f9470182491c3d03e614a83110351038e07e8cdf001a038c65c8b8901fd038e0718095158e297c0ef8bfa81c7254c0ee80e3001a064407d8dbd1b6203e207fc493206231da07ec0e3041a2b1a071c1dd0322038a07dc71d158d03e664d8c9c81cb12341af40e3954a025e2ff809681c3378c2878e38814f029c6ca40bb8176001a06fc0f90f19034e34e8e1281972f9c0658be3178a1a3c0648af302ee291a064c5670d1e17dc031866d01a603248c440d3871a0e240408683000d032e00a806397d2278c03180cb17c5018e069806311fe19dc055c0ab033903560ed800c81a705f45b48677010213f409a891d29f1032e0028be7055a20743f2940901930854579406394ee086410580628003000437740bf8002065a05ac00106b902ce0009080815b0004102409780025032049c0011ce102460008730811f00041de408980024cba042c00125e901fe00093b280e30004911405d80020dd202ac0010ca9013e233822e808f0b84a9e403b800255748eb400d80764254038800d000e00ec57a89e509f2011c02a8080808f013c023853500e22bd4006800713ca01d45f785cf17c20ed402e80891c9a0b1419891e7133d01760068164809f01c401d804f001a01c4003803b008e470457a84d913ca017468f8080801b01c401d800d212a2792006c3d1001a01fc29f8071010a00ea03fc071007601fc042d09517c101fe1e8800d00e200ec03f808502f60202042c4e70cce07b49fc80b3026a1ef40a9887d0fb60abc2bb832d03d21dc4092407985461152038c1eb00760214038807913aa281c2fd868d008e023419080930d2901e6137800113aa011c51780790a6a426203cc079140d0216071818080f31a3c50a85f3102a1f9c03882611f3901c603881a480db08441658ae7206500ee023803b26fa060201dc07900da00ec2fa808e807701b403c80850075023e352814e810b01b403c868d028101b60368003199601e4156881d0d1a224c636407faa5601b203cc071199a05bc03c407b8bee1a348c4829b19b901e666a8071199a31bc02387fb1a3e3252038c00300db0774023406b8716001a031c8e905590186000909880ab0174027c01517d9011e0278015008e2ae4528821500c20604346805528a617c455e4055808e26a40278a51002a2ae403081810d1a07cc0bd8055000d011e02380be80c3038c027c047009e2fcc0238bf1055a2074b128bc6809f013c03080030056060448c82ad103a018c5cd84f318d9018e2bc82ad103a298c01d4061802e2464156881d101201842f88ad280c3079c55c404f83ce2afa023d52b212a018c156881b202e011c0c08061057e08a402781171596078455d4063aa56000455f8b9d091228f44b68e7319aa096c0c08b3d011e0844400809520fe3cda02ec2150551015654a85d5148d013e3928abc807f17c4090403b800a531c2f98b71000631a200cc017029e04a418f80170432082c156881b202e20743f2881f000a0064030801b018e556c8a38e910bbe10e4631401b85a231e4a048c828033001414781a2802f01041a592d727b219cc52786190432153c0008531213218ea000c06d002e196434d86970002013c110927103fe3782000c01b002e000434b8019081e18c200cc05d0032005c00086590d36195c34b8d5113ea1cd414c401b8032005c00086990cb21a6c32b865b0d2e55649e38085053226dc07080ac8033196c0208603003214e401d800519a2006c52d403b800a006c07086990d361a5c61540198032006e32d80170d321a6c04b4019802e0064070801b081e101401d803f1b3e36746c984c92c1500fe32d8657026100ee32d80410cb2195c691833f019652bc14940198cb6001c27480191f4a47c46cb4019802e043c2358486802f0064324803b002e006c2428855007e015435c80911c31015601f801b002e00ec32486f924a500fe00b80190036215423480d500d500ee00086970c56006400d8485002e11a434c82c1007600fc04e8203019a4fca01fc699002e006c2348019090a00ec34d83128077)))) (q (q (ReplayFast.packedGroup 6 0xc6c4ad805280030d4453788b31aee001c04e80770bfe06cc03080c1254a18ac085810f0c06260c069825b04160d2c00081810016038c2e38bb28003082c0038a6f0cd642149959205012206dc03180010a3602ca048c09117e9018e4d7953b00c62ddc561406380c62eca000c0070322031c1d28c6b0002455a063c4b9096e31aa060cded0c4a317402186bc813b0ceca088dbf1bb501de03b88b3013a317400a81dd04421e8443940b3831e404c059409d916635dc0038a6f0302002c01580e30b8e05f4a7f4077916635dc0878e1925f64922033c1b3063e2cd2031ca5501f6091a021c34b00860ca4a95800300360014033811b2a06018a021c00b00061a3c00d952b063e17fc021809d05220a5c05082c500ee0c7c0218319013a05fc030409d86960272057c47f000d0276a95820b0016000c04e804318f602ba04ec0e303061fec04e40af801a000c00d815100860c7c18c817502d2054c491407786520c6434a903302ea1c9c081815d0335010e0218283062201dc001831f035e14d4a9583290016038c00d82c50d1e40cc06c40778006006c02182df058a002c18f83292a5617fc0c18077000e02bc060826b0eb10306a95868f0306038c01088092066172441f811b03021ab406440afaa56000c071800b0d1e044203bc00b0006038c1c48f4d01c654ac2ea80208087002c188825b063e01dc352800301c6010c006828d2556180c20d8e770c5e172caaf40438006038ca958043000e002c134825b063e17fc06380e30016096c0928299014202bc06040c78bc2060a04ec08103ce024a03bc31f2a5601dc04e81172636060a04ec043000e000c0718389001617c4347831f013a028494f409d8bfe0a6410585670be21a3c8c440778016010c00180e30ace001c12d831f2a5617fc006809d0306069c1c480af100202843f38076815f159c2f88423034e0e241d7409d801a002c021800301c6159c15d825b063e17fc04e834f0e3a031c0b680db015e08d407c820b025e3a143f187eb0ffa1f0c0d394470281027602081548087002c00180e30ace17c415d809d04b60d246bb80430c5d0496142822500b203e2063c34f018d04462a2802081b302f404081370196085412c40c7864e4d342ff834d0ce63422060c14501f9020e1398006800b000c005868f01c617c4020835500ce001400380c109c6020a033c53919f205a2002c00b0006038c2f880410d1e205c3f480c7000a019a063c1eb0089001600592ed07023a140f3800480cf05a403380c180c602560f3809680cf0034033800a810720cc3ef8fb1030501de060829880e707ac04a40418006002c07185f10ace0104088800d02d2019e249868f105a40c480b87cd022e1ab403b91268083002c347813f02261e9c41688030f9a0444006816902b6069c06c85148017002c020812b0a6a018403940418106079c094400b8016053c033800b0082003435f801a8017049c00580c702a2532403e81248083049c0c9804100e707740334041810604a40c4800b018e14340ab802502ea01cc00580c702ae0544820813d025e01040d4855f094a56920c9c01b0006053a0c4c1e702550016002961081c70014071406f800a01ba04ac005012900860028020830700141bc40b7800a02da0c0c005147905f600289f482ef00143764173800a501a0b8c005166105be0028b1482db001428b416b800a249a0b4c0051171059e002873c82cb00145b64163800a26da0b0c005154905760028d0482b700145704157800a529a0aac0051d79054e002820682a3001460e414f800a55d20a5c00512110526002890e8283001462c413f800a319209ec005190104de0028bce8267001449c4131800a2962096c005153904ae0028ad0825300146024127800a3292092c005198504860028b50823f00145ad411d800a2eba08dc0051811045e0028c84822700146634109800a32a2081c00514fd03fe0028ad481fb001458c40f3800a2e4a072c0051665033e0028ae8818f001467440bd800a2bf204bc0051569024e0028aaa810754ac01f4067800a2b7404a4041800a002c6748c1d001a529c072403f800a2eac0ee8ad112da096c5a680050016307410880cf190100662e380068017001400c8c0500160cec4c48092803700144a94019800a002ca5640178ce60d2c96b8a4f214a0c7c9f881b300c2249405e80b3031d002e00b800512a606cc0054017800a4dbcac4800d064252240ba834b0ce620b43e680050d762164661400b800a00ac5b64009892e0032002c005066e00fc00d800500060024a9b813914c217d42fd8a9a80130014001803f00360ab433b80090016299461392810082001c71580192af620943ef82bf001a13dc0f380171525012e940864f0ae2012c5b786a1189501062fe95e32bd6193c1868304807f001400181dc803707bc0024019800a000c002800b2ada44cc4b690ab00122b6c0c584970a62294c67c803d24a611dcac940179036405c40e87cf007e040a002c0090036005c002801906e100fe2a3862d0bbe53d200cc01903c2045a00cc0172a76217200bc009002e0ab440d90170036006400681db0a66061c19492cf06c5006e00282ad103a39ec670962318f1006640f8327000a031caad8c5f084632da00bc2ad103a00240028e7b1d6d00260798041002e0774156881f0ce6) (q (ReplayFast.packedGroup 6 0x6c0188065001200cc02980028067026c02d401b829e00ca005c0110306006c005403380ae025402b801b002200cc0c1800b8002042c0c093a7001500ce24980010216017408b401b8006006c018400380e6000a009c5f7002500be823802080070044000800300ae004407181370002046c0088103023e17dc34680cb0486180c017847b042e345c2f3402f8022040c08f80110bee032c29f868d03b2052c0f282430cce43fc15780a510661ebc224845d0ede034200fc0af010500462d68010803757945ba40138036580a008d52b003e00c4009801126ba4a0402c80530285004600f80310bb617f400883cb002604bc00080a1030200bc01a80f3006604fa01ac0b10b4200d40bb85091ead00d601a811d008202bc2b087db0fba1d843e493ff05d500d601780338bf60c3a017c0cf0242039407e81730bf6020a009c01326ba00ba009c01f000200c42fe80a100260e041ce803300f60e8ca948571008e1b3c04392a505b223aa017c01f006217f4009839d00664a04712831d00fe00bc032401380624a3ca1d935d0026012a010c0090041007e00081512a560594005818101c6007c0c085c902e2098c0724005806a01dc00240418a7e03ca018c057028e058c0c98505020a34940b7951b02cd00960dd88170e9e514c811827f02760a9c07a80a906661dac373400daa5600040014005815625040064003800605440028043004a038c00585f10062024ca64807d012d00c6005803103ce032a018c0e30be200c40f384fc8063079c5578080800b010c020800301c6002c2f88151004a002403280050306040c065803103c204bc26084d9008a02bc54b4043823600940f380fe8083010c6a3825b008205d400180e3001617c40a8802504de042408b81370d2a205414687270f7e18243058005026604b40838141288e066ca29804903ae078c86b41098be22082083c141027204b205ec26d23c90286348806500fd027e79490030a1e3ff203dc173024900be017906d03fe54148f240719ca2143c72c4063800255ba02ed0310015016e04f80aa80af00940ee4055850e5722012c00100ae0094020c04327e100960ba80550006038c02d853d02d60104012814080b70154005800301c617dc346902d08464b1202ac05500af01bc190804306290156005811700820424246810b2061014609191e4802f005c1fa401d9cc231d46f54017819a03e408c400f802e005400b800f0cda1a0c00b800f0cda007402e83a8803b005c007866d070200741cf805100b6015c8a78001210a457c9299509096e44e401090951a3e479401f80550ac60184348949727ce462441e403f920603244cc402180ca041a00bc381001e005c01f8409073e0e5c1fe8021090a120c071800100e220a403d806302ca0884152868d1a02045c07f80a50239018e113825100c600d203dc21501c501c6007803f08120e7c1fe822700e10086000847b044e048407e868d004254ac067939900e204c2010c227017a0084038c251067900fe00b80e3018200fc07180fd0bee000405e81210d1a11ec1c0802100f611340c88535041605f405081610bfe01c414c403f802e54ac0be80e301820e04a9580cf0bf20004090868d2312159c01f4017801e17f40e1400f802e06040078001024205c4063839d01c5003e00b81810222003c06381150cfa00cc0c080c70d1a11ec1c0812581fa033c9cc8130801f1a3400b818107020e740718565024a05940074125873a044400b818101c6172408ad52b0179044600b81810d1a11ec1c081110cfa031c07e803302624e6400180ce8223005c352818107020e7407185c901fa01ec010804102f900861aa8020802f044400a909502f600640638016822342540888af9022707ac0464111a84613fc84a80c1002a28d40f58bf6821b11a492a410b8a7a14ec08940fb87a20eda003c3d3000d03e61ee800681d30f6400340dd87be001a06cc3eb000d03361fb800681930f94003407580ea001a063c5cf000d03062ea8006817f0fa400340b587ae001a059c3f1000d02c61da8006801b14a400640ad8a560032055c52d0019028e0c5800c813b10ac00640918a92003203bc18d001901be0c3800c80cf14cc00640658a620032031c97f06c9014e00a80aa8067000428540318086000434a87690e4e1d8cb0c95e10c864fc46a381e702ea096c005814b0236066c5bc92d503b203d405186090c16108408a402b898a1a74952401f81c615940be94fc80370e240034017938607ac57b400f82fa4622000c001001e17fc03386290c6218641098df4801f00040ee8a6f0ce60d44015834b294a4f6452780bf0d3e1a848f3800f005e005c83b8da1015a14840324017800222cc1a88673069600c4a528a4f01de00cc00f810d27b229bc4ca8cf31bee3dcc1d686830169003e339834b00020d44537823f171a003c184400194de000400b867306a200ac1a594a51b42077452780b30a4202b200bc0b1002d000600086b300a60c7c000834f00c6453c00d86251c4e1af200dc31f0bfe0d3c00180d714de18ac138860304b601bc995801a80df180c53786b10d06006e0c0800b00de006c380406380020d3c02980610ce61aec2a5853680a700040298063294a1ac45274063869e035c07480dd0d7a3b14066831480a700041a786250d7a037406b80e9019a) (ReplayFast.packedGroup 6 0x7400280190012017c00384c500c23fe47b98dad002e004431786150c2e390407740118d3e002402f8d1f0c46040c2e08011005d005e004800f00be00140038019098a3fe40af80011a3e18c431488770c2a08bc2aa9581002e32fc019401d9a3e0024059805b003a12dc0309392803b002402f93c70132003c00c8d1f000e131405d869d0c6218a405c84751be9003e00480b300b6017c002800f036e007400c800900be001c087887700550076004805f000e007404291f8803b002402f80b3001e016c0008005036e494c01380211a3e008a007c00901660004929805f004e00843488019000a347c02d8007098a013c0308381206e003c4148ff923ca057c01f80871356162c4ce40199a3e0024059805b097212ec00c94eb009a007405d801f004a0144000925300c60082012cd1f0012017c059805b003253ac02684bb003a453c05d401f9a3e0024059805b003253ac02684bb003a02ec07580510069007600c800900be347c0fb904720aa47f401080eb00a10066004805f275200240598d1f00b612ec00e869f273a017c25c8019045e03b400f8217019e001c18f803b03ee00045298053007a00842a380a680330024059805b0976007434f939d00be347c0fb80db01d6577400c401d801202cc02d84b9001202cc00380610111006600c91f9006a010401140198012017c68f80b300b607dc25d80bb208e00948fe801d00510026023800910ee00240239559278e00c41e6802d019e030c00c80b11eb63aac7da827701fa034c0304019803200140764031808e02d4004402d808e00241908535133d00260238d1f0012330434e8c14801300240008b611a3e001402380cf018603b429d80b100323fda004c02d00423c1c00480af082a0e5ca918416801300b4010800900ca00c4024806380c6001c89c84c48093000401680211e0e002402980d1006500c60168021013a294a016c009005a11cc01a809108ee00c40678053018602c40098ffb1fe203347274031815e1b0a016c02d014600042aa402d80ca00240038a9f01550026016804903b9001e328805b095e02bc00480c50002001c68f8031009e0014011c02300fd00c668f8007001219440008b6100b612bc057849b018a02ec823808f006202b2003c65100b602bc198865100b602bc9e384b3088e0314004800116c201d400340b581b6022a020c10d0081029e7a88df901d23d62043c4bb002e003c1fa407f96c2033c29d8ff71fca03a47304023804603b2014c00900ca411c0148020806700cc0538fed019a392a019d0031cc203747fb4007800e400c7ef8033016a3c9c7f64007800e02fc01980f91e4e3f52003cfe501b2001c7308f271fed01d629d853d1222015a014c4730051018e0fb842e802f005c0648ce2802f005c67140238182038a009c07f022602dc02d84d9000a01fc302868d010e031c0118075146e004c50640238c06181403f859b016e016c26c808700c6031c00280cb1c9a008c05880e5267a32dc0bc8d471721018e04588770662018a043c005008e021c2e481eb146d021e0f58a371436283411c8a2680ff021c302807e810f1814043810500ae02c4063859b0c0601d400680cb1c9a3fcc43b862e8197507c1e68cc10c5e17fc06541058c0a02dc002804700b6020402b84d9020a4fe43e087bd0fd221a42f7898701490416002868d012602542e48a4680ab061402a400380060152081d07500a903961788054817b02f402a40bb882602ea064c0c901f203346dc40c99b86037477540a781f2032472c40258c3a11cc924401b8036051c002826f062e09bc1108d1501da17e4a29401b81e6029c16580e5223e1a3c2fa821120664e3440b880900da19143f4874f0d3e09fc00d819902064ee47ce802501ce033a081c00b273a13649b540e586fa029c000800514b64ee43468366808311ac924403f807e0102056c01d0159019e03380e4806303ac8f2401f8062007a00dc0310035030e018823a8007030c00140ff8062068207ec031056d03d6018860e81e700c41e240ed806220f2072d2e10005038e018887281c300c417c40d180622dca067c031134d032e0189526818b542400140bd8d02000a05bc66f000502ce3368002815f13fc00140a980622f42052c03117f102860188a80810300c4040409f80622bba04dc0311795025e0188bc8812b00c44ef40938062279a043c03113d5020e01889ee80ff00c457d407b80622fda03bc03116ad01ce0188bfc80e300c4603406f8062300a02fd1c30005017626c805ba10a000a02cd5110005015e01880ca80ab0534001403581d6036c0768469006900be8ff802e80a700c44d9404b811a00c40d5404980de0154913404782f6000a00ac003002a2c82022c0310189010e035805e80832a3c76740359cda008200ec01d006600d402080b300e2379a020cfd90a1e3c8a01ac0cd017e0382019c033019a02fc71f40339cb202cc7ef401d803a30ec06c809e80634254001401f863e0c8415b401b810207ac1584011817a2372006d4230005002e8e08002800b0054001c00d0022006c09b80110036047c01880cb0292000c2fd80010236014c0058005003d006e01a8001002202dc00d8035000a00cc0a78083012900ce0088035003600140578182800b00c403280090066000caf585db0ae215bcaae8004806b))) (q (ReplayFast.packedGroup 5 0x24003853f0cce03c487f869f0bfe0ca402a4007800e26b2005c007143d00260038a128007001c00780010102000c02b8015002603d4004809b071a0042004c0070102002c26c80f30011004e00a8057000217fc0098011001613640038057010241c43de8869014207840414015800e015c00780010102000c0ee85ff00ce004c00a809b00f201ba00ac00700ae020400584d920e21eec3de87cd10d24024054842300e1004e0038057001e0004040838d01fe136c43487bd27f20252008c0070102000c03784db04b9003e0498007000601ec05280810166017409a8101012d000e0038003010200440078005016e000404980730bfe01740ac80070102039c02b400383d6001400080030022003c4d58a3b146e019c2e88a088007000c0008005001e07ac51d4003800e011409c80030ec21ef417586450039000e0098665107e1aac008859b0652000a008c011001e001400a8a67000a079c03b4015800e006c008c00f002200040028a3b03d601ca008c011002a02dc046805d026a00143bd8008802b001400a800f0022005c1948019001e00dc4eb82cb0642035418987ab141100660f58014802f004c33280f70d560b2c41f884113ae1d843f8813505d60bbc321824f2971005600880130cca003c00a8329000a0384049813526fd0056002800f01c20044049813505de1d9c3e180b700ba4da406a40118022001c00780148023003c0088007184d004600380810d1a00145c0832100d9003e003800f002217c42fb8c568023004400b85c90d1a151200bc007001e004458880070bee004c1218b1c8023003c008800700022ca2008c0070b920854000801718b5003e0078001026a00645088011042a172400b4019801e04d400882150b921a3464394ff1419005e2fb8038801f004400b8001042a0bfc2e48215119a15943498cdb001e0bbc1c2838f0ebe1d9c3e18019120a28aa00ec0590951006641f87ef0cca004c35485a70032007424588a280330b9c24886d0802f004405b800100ba005c2e48215119a07f42b280190b0e0e141c793a505de1d9c3e193f909521244633801d907e1fbc00986a90b4e16a422f8069045a037c07d40198fd61fb43e187692735005e2e4856500d608ca008c08d016e0174000804b00220e342fb92dd2859004604681eb013d000e18f8002801f030402140098e9218f431f9360800f003c004805f01d6004482a800701090046008800f01d6347c00480b300b6017c0038001229e02ec25b9581019e00f4010853b0065004600780d70012017c045400f801e0024059805b00be0014008869d036e18c431488770c2a023c05d4011801e) (q (ReplayFast.packedGroup 1 0x7ac002800d0002001c51d8a2b0016098452182591421001e0038009000a01f42f780e7159e1ef41664009800a288c51382610ff62812003c005017a) (ReplayFast.packedGroup 0 0x2c80050006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36946 : (runProg 6 (evenMask 217) (s36946,get4 s36946 0) p36946).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3973 := (m.poolC true [11, 13] [2] 0 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3977 := (m.poolC true [11, 19] [2] 0 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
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
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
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
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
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
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h26 h28 h30 h46 h48 h64 h76 h84 h90 h91 h93 h102 h107 h112 h116 h117 h120 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s36946 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R Z7844 u116 116),(R u1 Z4 1)⟩,⟨(R u65 Z847 65),(R Z4848 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1848,Z5645,Z1848,Z1848⟩,⟨(R u126 Z2816 126),(R Z6808 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z180,(R (R Z4035 u76 76) u117 117),Z180,Z180⟩,⟨Z1103,Z4990,Z1103,Z1103⟩,⟨(R Z2053 u56 56),(R (R Z5748 u102 102) u117 117),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3107,(R Z6899 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4439,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z5127 u84 84) u102 102),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R (R Z2289 u107 107) u112 112),Z6047,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3413,(R Z7285 u116 116),Z3413,Z3413⟩⟩,⟨⟨(R u93 Z628 93),(R Z4679 u117 117),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1712,Z5271,Z1712,Z1712⟩,⟨Z2579,Z6590,Z2579,Z2579⟩,⟨Z3632,(R Z7594 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4868 u76 76) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1877,Z5667,Z1877,Z1877⟩,⟨(R u120 Z2907 120),Z6832,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z247,Z4100,Z247,Z247⟩,⟨(R u7 Z1137 7),(R Z5012 u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2131 u107 107),Z5781,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u126 Z3209 126),Z6986,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4484,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5151 u84 84),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2334,Z6150,Z2334,Z2334⟩,⟨Z3452,Z7364,Z3452,Z3452⟩⟩,⟨⟨Z685,(R Z4739 u76 76),Z685,Z685⟩,⟨Z1754,Z5298,Z1754,Z1754⟩,⟨Z2623,(R Z6710 u116 116),Z2623,Z2623⟩,⟨Z3666,(R (R Z7650 u28 28) u116 116),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3883,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z971,(R (R Z4899 u76 76) u117 117),Z971,Z971⟩,⟨Z1934,Z5696,Z1934,Z1934⟩,⟨(R u57 Z2945 57),(R Z6861 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4155 u84 84) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z5035,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,(R Z5810 u107 107),Z2185,Z2185⟩,⟨Z3317,(R Z7051 u116 116),Z3317,Z3317⟩⟩,⟨⟨Z484,(R Z4554 u107 107),Z484,Z484⟩,⟨(R u91 Z1586 91),(R Z5178 u84 84),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u48 Z2408 48),Z6350,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3517,Z7516,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4760 u76 76) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1794,Z5597,Z1794,Z1794⟩,⟨(R Z2664 u116 116),Z6745,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3712,(R (R Z7752 u28 28) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨Z88,(R Z3998 u76 76),Z88,Z88⟩,⟨Z1046,(R Z4926 u102 102),Z1046,Z1046⟩,⟨(R u7 Z1996 7),(R (R Z5720 u102 102) u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3020 57),(R Z6881 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4219 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1228 120),(R Z5065 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2246,(R Z5859 u117 117),Z2246,Z2246⟩,⟨Z3355,(R (R Z7135 u28 28) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u16 Z547 16),(R Z4616 u107 107),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5249 u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),(R Z6442 u116 116),(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3564,Z7558,Z3564,Z3564⟩⟩,⟨⟨(R u48 (R u16 Z771 16) 48),(R Z4828 u76 76),(R u48 (R u16 Z771 16) 48),(R u48 (R u16 Z771 16) 48)⟩,⟨Z1826,(R Z5617 u107 107),Z1826,Z1826⟩,⟨Z2729,Z6767,Z2729,Z2729⟩,⟨Z3763,(R Z7810 u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3818,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z859 u89 89),(R (R Z4853 u76 76) u102 102),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨Z1855,Z5652,Z1855,Z1855⟩,⟨Z2839,Z6813,Z2839,Z2839⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),(R Z4044 u76 76),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1113,Z4996,Z1113,Z1113⟩,⟨Z2083,(R Z5755 u107 107),Z2083,Z2083⟩,⟨(R Z3121 u116 116),Z6924,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4461,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u91 (R Z1393 u89 89) 91),(R Z5133 u84 84),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z6082,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3422,Z7308,Z3422,Z3422⟩⟩,⟨⟨(R u93 Z637 93),Z4702,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1724,Z5276,Z1724,Z1724⟩,⟨(R Z2585 u58 58),Z6614,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3641,Z7605,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3866,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4874 u76 76) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1897,(R Z5672 u107 107),Z1897,Z1897⟩,⟨(R (R u120 (R Z2925 u116 116) 120) u128 128),Z6838,(R (R u120 (R Z2925 u116 116) 120) u128 128),(R (R u120 (R Z2925 u116 116) 120) u128 128)⟩⟩,⟨⟨Z269,(R Z4108 u117 117),Z269,Z269⟩,⟨(R u7 Z1145 7),(R Z5017 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5788,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R Z3232 u64 64),Z7017,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z428 65),Z4511,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1553,(R Z5156 u84 84),Z1553,Z1553⟩,⟨(R Z2344 u125 125),(R Z6162 u116 116),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3469,(R Z7390 u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z699 u80 80),(R Z4743 u76 76),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R Z1761 u102 102),Z5306,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2635,Z6720,Z2635,Z2635⟩,⟨Z3672,Z7673,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3939 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z977,(R Z4908 u84 84),Z977,Z977⟩,⟨(R Z1948 u46 46),(R Z5703 u117 117),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2949 121),Z6865,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4170 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1187,Z5046,Z1187,Z1187⟩,⟨Z2194,Z5823,Z2194,Z2194⟩,⟨Z3322,Z7061,Z3322,Z3322⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4575 u117 117),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 (R u91 Z1591 91) 93),(R Z5185 u84 84),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨Z2441,Z6366,Z2441,Z2441⟩,⟨Z3527,(R (R Z7529 u28 28) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4766 u76 76) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,(R Z5602 u102 102),Z1814,Z1814⟩,⟨Z2670,Z6751,Z2670,Z2670⟩,⟨Z3719,(R Z7759 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4006 u76 76) u102 102),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1054 93),Z4932,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u71 Z2012 71),(R Z5726 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3032 57),Z6887,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4233,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5071 u84 84),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2250,(R Z5871 u117 117),Z2250,Z2250⟩,⟨Z3373,Z7155,Z3373,Z3373⟩⟩,⟨⟨(R u16 Z553 16),Z4627,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u1 Z1663 1),(R Z5254 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2516 57),Z6502,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3570,(R Z7568 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u48 (R u16 Z776 16) 48),(R Z4833 u76 76),(R u48 (R u16 Z776 16) 48),(R u48 (R u16 Z776 16) 48)⟩,⟨Z1830,(R Z5623 u107 107),Z1830,Z1830⟩,⟨Z2743,Z6776,Z2743,Z2743⟩,⟨Z3780,(R Z7821 u116 116),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u26 Z875 26),(R (R Z4858 u76 76) u102 102),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R Z1865 u116 116),(R Z5657 u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R Z2850 u56 56),(R Z6819 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4076,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R Z5002 u102 102),Z1124,Z1124⟩,⟨(R u57 Z2093 57),(R Z5760 u107 107),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6930 u116 116),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),Z4466,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u93 Z1487 93),(R (R Z5138 u84 84) u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2316 u46 46),Z6106,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3428,Z7332,Z3428,Z3428⟩⟩,⟨⟨Z652,(R Z4716 u117 117),Z652,Z652⟩,⟨Z1734,(R (R Z5281 u107 107) u117 117),Z1734,Z1734⟩,⟨(R Z2607 u116 116),Z6638,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3647,(R Z7616 u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3875,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z938 u27 27),(R Z4881 u76 76),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5678 u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨(R (R u120 (R Z2930 u116 116) 120) u128 128),(R Z6844 u28 28),(R (R u120 (R Z2930 u116 116) 120) u128 128),(R (R u120 (R Z2930 u116 116) 120) u128 128)⟩⟩,⟨⟨Z290,(R Z4123 u84 84),Z290,Z290⟩,⟨(R u71 Z1158 71),(R Z5023 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2164,(R Z5794 u107 107),Z2164,Z2164⟩,⟨Z3254,(R Z7025 u116 116),Z3254,Z3254⟩⟩,⟨⟨(R u26 Z446 26),(R Z4531 u102 102),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1578 u27 27),(R (R (R Z5161 u84 84) u107 107) u117 117),(R Z1578 u27 27),(R Z1578 u27 27)⟩,⟨(R u126 Z2380 126),Z6218,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3500,Z7496,Z3500,Z3500⟩⟩,⟨⟨Z703,(R Z4749 u76 76),Z703,Z703⟩,⟨Z1765,(R Z5587 u102 102),Z1765,Z1765⟩,⟨Z2656,Z6735,Z2656,Z2656⟩,⟨Z3679,Z7698,Z3679,Z3679⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3976 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z986,(R Z4913 u84 84),Z986,Z986⟩,⟨(R u7 Z1981 7),(R Z5709 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6869,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4187 u84 84),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1205 u56 56),(R Z5052 u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2207,Z5830,Z2207,Z2207⟩,⟨Z3327,Z7067,Z3327,Z3327⟩⟩,⟨⟨Z497,Z4585,Z497,Z497⟩,⟨(R u91 Z1597 91),(R Z5192 u84 84),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2450 u107 107) u112 112),Z6386,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,⟨Z3533,Z7543,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4773 u76 76) u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1818,(R Z5607 u102 102),Z1818,Z1818⟩,⟨Z2680,Z6756,Z2680,Z2680⟩,⟨Z3737,(R (R Z7768 u28 28) u116 116),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4014 u76 76) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1077,Z4979,Z1077,Z1077⟩,⟨(R u71 Z2019 71),(R Z5731 u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3055 121),(R Z6891 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z334,Z4247,Z334,Z334⟩,⟨(R u91 Z1372 91),(R Z5117 u84 84),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u48 Z2255 48),Z5998,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3380,Z7167,Z3380,Z3380⟩⟩,⟨⟨Z561,(R Z4635 u117 117),Z561,Z561⟩,⟨(R u65 Z1692 65),(R Z5260 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2542 121),(R Z6538 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3611,Z7582,Z3611,Z3611⟩⟩,⟨⟨Z811,(R (R Z4838 u76 76) u102 102),Z811,Z811⟩,⟨Z1834,(R Z5628 u117 117),Z1834,Z1834⟩,⟨(R u62 Z2777 62),(R Z6796 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3787,Z7826,Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u26 Z884 26),(R Z4863 u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1870 u116 116),(R Z5662 u102 102),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u120 Z2859 120),Z6826,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R Z5007 u102 102),Z1128,Z1128⟩,⟨(R u121 Z2117 121),Z5774,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3205 126),Z6956,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4474,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R Z5146 u84 84) u102 102),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨Z2322,(R Z6130 u28 28),Z2322,Z2322⟩,⟨Z3445,Z7338,Z3445,Z3445⟩⟩,⟨⟨(R u16 Z663 16),Z4732,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1741,Z5287,Z1741,Z1741⟩,⟨(R Z2612 u116 116),(R Z6682 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3658,Z7631,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3879,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z943 u27 27),(R Z4892 u76 76),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1927,Z5685,Z1927,Z1927⟩,⟨(R u57 Z2941 57),Z6857,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4142 u84 84),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1167 71),Z5030,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2175,(R Z5805 u107 107),Z2175,Z2175⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7043 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z459 26),(R Z4545 u102 102),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R u93 Z1582 93),(R Z5167 u84 84),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2401,Z6262,Z2401,Z2401⟩,⟨Z3506,Z7506,Z3506,Z3506⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R (R Z4756 u76 76) u84 84),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1788,Z5592,Z1788,Z1788⟩,⟨(R Z2660 u116 116),Z6741,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3696,(R Z7744 u28 28),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z3980 u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z996 u28 28),(R Z4919 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u7 Z1990 7),(R Z5715 u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6875,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4211 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1217 120),(R Z5061 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2242,Z5837,Z2242,Z2242⟩,⟨Z3341,Z7100,Z3341,Z3341⟩⟩,⟨⟨(R Z518 u27 27),(R Z4603 u107 107),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5243 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u48 Z2459 48),(R Z6410 u28 28),(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3547,Z7549,Z3547,Z3547⟩⟩,⟨⟨(R u48 (R u16 Z762 16) 48),(R (R Z4780 u76 76) u117 117),(R u48 (R u16 Z762 16) 48),(R u48 (R u16 Z762 16) 48)⟩,⟨Z1822,Z5612,Z1822,Z1822⟩,⟨(R Z2687 u56 56),Z6760,(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3758,Z7803,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z163,(R Z4028 u76 76),Z163,Z163⟩,⟨(R Z1098 u30 30),Z4985,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2024,(R Z5742 u102 102),Z2024,Z2024⟩,⟨(R (R Z3092 u58 58) u64 64),Z6895,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4428 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 Z1376 91),(R Z5122 u84 84),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u48 Z2260 48),Z6030,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3386,(R Z7253 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z621,Z4646,Z621,Z621⟩,⟨(R u65 Z1700 65),(R Z5266 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,(R Z6558 u28 28),Z2560,Z2560⟩,⟨Z3616,(R Z7590 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u1 Z825 1),(R Z4843 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1838,(R Z5639 u117 117),Z1838,Z1838⟩,⟨(R u62 Z2790 62),Z6803,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3799,Z7831,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R Z7846 u116 116),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R (R Z4849 u76 76) u102 102),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1849,Z5646,Z1849,Z1849⟩,⟨Z2825,Z6810,Z2825,Z2825⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4036 u76 76) u117 117),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1105,(R Z4991 u102 102),Z1105,Z1105⟩,⟨(R u120 Z2062 120),(R (R Z5749 u102 102) u117 117),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6900,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4450,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R Z5128 u84 84),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z6062 u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3415,Z7287,Z3415,Z3415⟩⟩,⟨⟨(R u93 Z631 93),Z4688,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1718,Z5272,Z1718,Z1718⟩,⟨(R Z2581 u58 58),(R Z6594 u116 116),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3633,(R (R Z7595 u28 28) u116 116),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3862,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z913 u84 84),(R (R Z4870 u76 76) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,(R Z5668 u117 117),Z1879,Z1879⟩,⟨(R u120 Z2908 120),Z6833,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z265,Z4103,Z265,Z265⟩,⟨(R u7 Z1139 7),Z5013,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2136,Z5782,Z2136,Z2136⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z6997 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4498 u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u126 Z1541 126),(R Z5152 u84 84),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2336,Z6154,Z2336,Z2336⟩,⟨Z3454,Z7372,Z3454,Z3454⟩⟩,⟨⟨Z687,(R (R Z4740 u76 76) u102 102),Z687,Z687⟩,⟨Z1758,(R Z5299 u117 117),Z1758,Z1758⟩,⟨Z2625,Z6713,Z2625,Z2625⟩,⟨Z3668,(R Z7665 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z973,(R (R Z4900 u76 76) u117 117),Z973,Z973⟩,⟨Z1936,Z5697,Z1936,Z1936⟩,⟨(R u57 Z2946 57),Z6862,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4159 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1175 71),Z5042,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,(R (R Z5812 u107 107) u117 117),Z2186,Z2186⟩,⟨Z3318,Z7056,Z3318,Z3318⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4559,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1588,(R Z5181 u84 84),Z1588,Z1588⟩,⟨(R u48 Z2409 48),Z6354,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3519,Z7517,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4762 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1797,(R Z5598 u102 102),Z1797,Z1797⟩,⟨Z2665,(R Z6746 u116 116),Z2665,Z2665⟩,⟨Z3713,(R Z7753 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3999 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1047 u29 29),Z4927,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1997 7),(R (R (R Z5721 u102 102) u107 107) u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3021 57),(R Z6883 u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4223,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1229 u84 84),(R Z5067 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u48 Z2247 48),Z5862,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3357,Z7146,Z3357,Z3357⟩⟩,⟨⟨Z548,(R Z4617 u107 107),Z548,Z548⟩,⟨(R (R Z1656 u80 80) u128 128),Z5250,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2507,Z6446,Z2507,Z2507⟩,⟨Z3566,(R Z7559 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R u16 Z772 16),(R (R Z4829 u76 76) u107 107),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1827,(R Z5619 u107 107),Z1827,Z1827⟩,⟨Z2735,Z6771,Z2735,Z2735⟩,⟨Z3775,(R Z7813 u116 116),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3821,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z864,(R (R Z4854 u76 76) u102 102),Z864,Z864⟩,⟨Z1857,(R Z5653 u102 102),Z1857,Z1857⟩,⟨Z2840,Z6815,Z2840,Z2840⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4046 u76 76),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨Z1114,Z4997,Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R Z5756 u107 107),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6925,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z364 71),Z4462,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u91 Z1427 91),(R (R Z5134 u84 84) u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6090,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3424,Z7314,Z3424,Z3424⟩⟩,⟨⟨(R u93 Z641 93),Z4703,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1726,(R Z5277 u107 107),Z1726,Z1726⟩,⟨(R Z2586 u58 58),Z6618,(R Z2586 u58 58),(R Z2586 u58 58)⟩,⟨Z3642,Z7613,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3868,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z917,(R (R Z4875 u76 76) u107 107),Z917,Z917⟩,⟨Z1908,(R Z5674 u107 107),Z1908,Z1908⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R Z6841 u28 28),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨Z270,Z4115,Z270,Z270⟩,⟨(R u7 Z1146 7),Z5019,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5790 u107 107),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R Z3233 u64 64),(R Z7020 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4514 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1563,(R (R Z5157 u84 84) u107 107),Z1563,Z1563⟩,⟨(R Z2345 u125 125),Z6190,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3471,Z7490,Z3471,Z3471⟩⟩,⟨⟨(R Z700 u80 80),(R Z4745 u76 76),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1762,(R Z5308 u117 117),Z1762,Z1762⟩,⟨Z2651,Z6724,Z2651,Z2651⟩,⟨Z3674,Z7675,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3973 u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z980,(R Z4909 u84 84),Z980,Z980⟩,⟨(R Z1949 u46 46),(R Z5704 u117 117),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2951 121),Z6866,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4172 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1193,(R Z5047 u117 117),Z1193,Z1193⟩,⟨Z2196,(R Z5824 u117 117),Z2196,Z2196⟩,⟨Z3323,Z7062,Z3323,Z3323⟩⟩,⟨⟨(R Z491 u90 90),(R Z4576 u117 117),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u93 (R u91 Z1592 91) 93),(R Z5186 u84 84),(R u93 (R u91 Z1592 91) 93),(R u93 (R u91 Z1592 91) 93)⟩,⟨Z2443,Z6370,Z2443,Z2443⟩,⟨Z3528,Z7533,Z3528,Z3528⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4767 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1815 u107 107),(R Z5603 u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2674,Z6752,Z2674,Z2674⟩,⟨Z3722,(R (R Z7761 u28 28) u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4008 u76 76) u102 102),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u93 Z1060 93),(R Z4933 u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u71 Z2013 71),(R Z5727 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z3045 121),Z6888,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4236,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5072 u84 84),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2252,Z5958,Z2252,Z2252⟩,⟨Z3375,(R Z7156 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z555,Z4630,Z555,Z555⟩,⟨(R u1 Z1666 1),Z5256,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z6518,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3606,(R Z7576 u116 116),Z3606,Z3606⟩⟩,⟨⟨(R u48 (R u16 Z777 16) 48),(R (R Z4834 u76 76) u117 117),(R u48 (R u16 Z777 16) 48),(R u48 (R u16 Z777 16) 48)⟩,⟨Z1831,(R Z5624 u107 107),Z1831,Z1831⟩,⟨Z2744,(R Z6777 u116 116),Z2744,Z2744⟩,⟨Z3782,Z7823,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z877,(R (R Z4859 u76 76) u107 107),Z877,Z877⟩,⟨(R Z1867 u116 116),(R Z5658 u102 102),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u120 Z2856 120),Z6821,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4080 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R Z5003 u102 102) u107 107),Z1125,Z1125⟩,⟨(R u57 Z2095 57),(R Z5764 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u62 Z3181 62),Z6947,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z386 u80 80),(R Z4470 u102 102),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R (R Z5139 u84 84) u102 102) u107 107),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨(R Z2318 u46 46),Z6114,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3430,Z7335,Z3430,Z3430⟩⟩,⟨⟨(R u16 Z653 16),(R Z4719 u117 117),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1735,(R Z5283 u107 107),Z1735,Z1735⟩,⟨(R Z2608 u116 116),(R Z6646 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3649,(R Z7625 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3876,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z940,(R Z4882 u76 76),Z940,Z940⟩,⟨(R (R Z1922 u102 102) u117 117),(R Z5679 u107 107),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨(R u57 Z2938 57),(R (R Z6846 u28 28) u116 116),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z294,(R Z4124 u84 84),Z294,Z294⟩,⟨(R u71 Z1161 71),(R (R Z5025 u107 107) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2166,(R Z5795 u107 107),Z2166,Z2166⟩,⟨Z3256,Z7026,Z3256,Z3256⟩⟩,⟨⟨(R u26 Z452 26),(R Z4535 u102 102),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨(R (R Z1579 u27 27) u29 29),(R (R Z5163 u84 84) u107 107),(R (R Z1579 u27 27) u29 29),(R (R Z1579 u27 27) u29 29)⟩,⟨(R u126 Z2384 126),(R Z6226 u116 116),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3501,Z7498,Z3501,Z3501⟩⟩,⟨⟨(R Z704 u80 80),(R Z4750 u76 76),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1767,Z5588,Z1767,Z1767⟩,⟨Z2657,Z6736,Z2657,Z2657⟩,⟨Z3689,Z7713,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3977 u76 76) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z989,(R Z4915 u84 84),Z989,Z989⟩,⟨(R u7 Z1984 7),(R Z5711 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2961 121),Z6871,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4204,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),(R Z5053 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2209,Z5831,Z2209,Z2209⟩,⟨Z3331,Z7089,Z3331,Z3331⟩⟩,⟨⟨Z500,Z4586,Z500,Z500⟩,⟨(R u91 Z1598 91),(R Z5236 u102 102),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2451 u112 112),Z6390,(R Z2451 u112 112),(R Z2451 u112 112)⟩,⟨Z3534,Z7545,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4775 u76 76) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1819,(R Z5608 u107 107),Z1819,Z1819⟩,⟨Z2681,Z6757,Z2681,Z2681⟩,⟨Z3738,Z7798,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4016 u76 76) u107 107),Z141,Z141⟩,⟨Z1079,(R Z4980 u102 102),Z1079,Z1079⟩,⟨(R u71 Z2021 71),(R Z5738 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 (R u91 Z3057 91) 121),Z6892,(R u121 (R u91 Z3057 91) 121),(R u121 (R u91 Z3057 91) 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4248,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 Z1373 91),(R (R Z5118 u84 84) u107 107),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2256,Z6010,Z2256,Z2256⟩,⟨Z3382,Z7175,Z3382,Z3382⟩⟩,⟨⟨(R u16 Z564 16),(R Z4636 u117 117),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R u65 Z1694 65),(R Z5262 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2547 121),(R Z6546 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3613,(R Z7586 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),(R Z4839 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1835,Z5630,Z1835,Z1835⟩,⟨(R u62 Z2780 62),Z6799,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3789,Z7827,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z897,(R (R Z4864 u76 76) u117 117),Z897,Z897⟩,⟨Z1871,(R Z5663 u107 107),Z1871,Z1871⟩,⟨(R u120 Z2860 120),(R Z6827 u116 116),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4088 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R Z5008 u102 102) u117 117),Z1129,Z1129⟩,⟨(R u121 Z2119 121),(R Z5775 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3206 126),(R Z6961 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4478 u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R Z5147 u84 84) u102 102),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨Z2325,Z6134,Z2325,Z2325⟩,⟨Z3446,Z7347,Z3446,Z3446⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4733 u76 76) u84 84),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1746,(R Z5288 u117 117),Z1746,Z1746⟩,⟨Z2613,Z6690,Z2613,Z2613⟩,⟨Z3661,Z7636,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3880,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u91 Z958 91),(R Z4893 u76 76),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1928,Z5686,Z1928,Z1928⟩,⟨(R u57 Z2942 57),Z6858,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4147 u84 84) u102 102),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1169 71),Z5031,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,(R Z5806 u107 107),Z2177,Z2177⟩,⟨(R (R Z3260 u125 125) u128 128),Z7048,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z460 26),(R Z4547 u102 102),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R u93 Z1583 93),(R (R Z5168 u84 84) u117 117),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u48 Z2402 48),Z6270,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3508,Z7507,Z3508,Z3508⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R (R (R Z4757 u76 76) u84 84) u102 102),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1789,Z5593,Z1789,Z1789⟩,⟨(R Z2661 u116 116),Z6742,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3707,(R (R Z7746 u28 28) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3982 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1023,(R Z4920 u84 84),Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z5716 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6876 u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4212 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,(R (R Z5062 u84 84) u102 102),Z1222,Z1222⟩,⟨(R u48 Z2243 48),Z5855,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3351,Z7101,Z3351,Z3351⟩⟩,⟨⟨(R Z519 u27 27),(R (R Z4607 u107 107) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨Z1637,Z5245,Z1637,Z1637⟩,⟨(R u48 (R u16 Z2461 16) 48),(R Z6411 u28 28),(R u48 (R u16 Z2461 16) 48),(R u48 (R u16 Z2461 16) 48)⟩,⟨Z3550,(R Z7550 u116 116),Z3550,Z3550⟩⟩,⟨⟨(R u48 (R u16 Z765 16) 48),(R Z4782 u76 76),(R u48 (R u16 Z765 16) 48),(R u48 (R u16 Z765 16) 48)⟩,⟨Z1823,(R Z5613 u117 117),Z1823,Z1823⟩,⟨(R Z2689 u56 56),Z6761,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3759,(R Z7806 u116 116),Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z164,(R Z4030 u76 76),Z164,Z164⟩,⟨(R Z1100 u30 30),Z4986,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2030,(R (R Z5743 u102 102) u117 117),Z2030,Z2030⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z6896,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R Z4434 u107 107),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u91 Z1384 91),(R (R Z5123 u84 84) u117 117),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u48 Z2261 48),Z6031,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3388,(R (R Z7255 u28 28) u116 116),Z3388,Z3388⟩⟩,⟨⟨(R Z623 u29 29),Z4647,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u65 Z1701 65),(R Z5267 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2572,(R (R Z6562 u28 28) u116 116),Z2572,Z2572⟩,⟨Z3617,(R Z7591 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R u1 Z827 1),(R Z4844 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1839,Z5641,Z1839,Z1839⟩,⟨(R u62 Z2792 62),(R Z6804 u116 116),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3800,(R Z7832 u116 116),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,(R Z7849 u116 116),(R u1 Z6 1)⟩,⟨(R u65 Z853 65),(R (R (R Z4850 u76 76) u102 102) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1851,(R Z5648 u117 117),Z1851,Z1851⟩,⟨Z2836,Z6811,Z2836,Z2836⟩⟩,⟨⟨(R Z189 u76 76),(R Z4042 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1108,Z4992,Z1108,Z1108⟩,⟨(R u120 Z2075 120),(R Z5752 u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6920,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z344 7),Z4451,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z5129 u84 84) u107 107),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6070,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3417,(R Z7288 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z632,Z4691,Z632,Z632⟩,⟨Z1720,(R Z5273 u117 117),Z1720,Z1720⟩,⟨(R Z2582 u58 58),Z6602,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3635,(R Z7596 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3863,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4871 u76 76) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1893,Z5670,Z1893,Z1893⟩,⟨(R u120 Z2914 120),Z6836,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z267,Z4104,Z267,Z267⟩,⟨(R u7 Z1141 7),Z5015,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,(R Z5784 u117 117),Z2151,Z2151⟩,⟨Z3211,(R (R Z6999 u28 28) u116 116),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z422 65),(R Z4499 u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u126 Z1542 126),(R (R Z5153 u84 84) u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2339,Z6155,Z2339,Z2339⟩,⟨Z3456,(R Z7375 u116 116),Z3456,Z3456⟩⟩,⟨⟨Z695,(R Z4741 u76 76),Z695,Z695⟩,⟨(R Z1759 u102 102),Z5301,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2632,Z6714,Z2632,Z2632⟩,⟨Z3670,Z7668,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3886,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z974,(R Z4903 u76 76),Z974,Z974⟩,⟨Z1937,Z5700,Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z6863,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4167 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1182,(R Z5043 u117 117),Z1182,Z1182⟩,⟨Z2187,(R (R Z5813 u107 107) u117 117),Z2187,Z2187⟩,⟨Z3319,(R Z7058 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R Z488 u76 76),Z4567,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1589,(R Z5182 u84 84),Z1589,Z1589⟩,⟨(R u48 Z2411 48),Z6358,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3521,(R Z7520 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4763 u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1803,(R (R Z5599 u102 102) u107 107),Z1803,Z1803⟩,⟨Z2668,Z6748,Z2668,Z2668⟩,⟨Z3715,(R Z7755 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4002 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1049 u29 29),(R Z4928 u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u71 Z2007 71),(R (R Z5723 u102 102) u107 107),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z3029 57),Z6884,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4231,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R Z5068 u84 84),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u48 Z2248 48),(R Z5865 u117 117),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3359,Z7147,Z3359,Z3359⟩⟩,⟨⟨Z550,(R Z4618 u107 107),Z550,Z550⟩,⟨(R (R Z1658 u80 80) u128 128),Z5252,(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u57 Z2509 57),(R Z6486 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3568,(R Z7564 u116 116),Z3568,Z3568⟩⟩,⟨⟨(R u48 (R u16 Z773 16) 48),(R Z4830 u76 76),(R u48 (R u16 Z773 16) 48),(R u48 (R u16 Z773 16) 48)⟩,⟨Z1828,(R Z5620 u107 107),Z1828,Z1828⟩,⟨Z2740,Z6772,Z2740,Z2740⟩,⟨Z3776,(R Z7815 u116 116),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z869 26),(R (R (R Z4855 u76 76) u102 102) u117 117),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1859,(R (R Z5654 u102 102) u107 107),Z1859,Z1859⟩,⟨(R Z2848 u56 56),(R Z6816 u116 116),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),(R Z4052 u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1118,Z5000,Z1118,Z1118⟩,⟨(R u57 Z2089 57),(R (R Z5757 u107 107) u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6926,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u71 Z366 71),Z4463,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5136 u84 84),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2295,Z6098,Z2295,Z2295⟩,⟨Z3425,(R Z7322 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u93 Z644 93),Z4707,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1729,(R Z5279 u107 107),Z1729,Z1729⟩,⟨Z2596,(R Z6622 u116 116),Z2596,Z2596⟩,⟨Z3644,Z7614,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3873,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z921,(R Z4877 u76 76),Z921,Z921⟩,⟨(R Z1919 u102 102),(R Z5675 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R u120 Z2928 120) u128 128),(R Z6842 u28 28),(R (R u120 Z2928 120) u128 128),(R (R u120 Z2928 120) u128 128)⟩⟩,⟨⟨Z284,Z4116,Z284,Z284⟩,⟨(R u7 Z1148 7),Z5020,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5791 u107 107),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3234 u64 64),Z7022,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z436 u89 89),(R Z4516 u102 102),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R (R Z1574 u27 27) u29 29),(R (R Z5159 u84 84) u107 107),(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R Z2346 u125 125),(R Z6194 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3472,(R Z7491 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R Z701 u80 80),(R Z4746 u76 76),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R Z1763 u102 102),(R Z5309 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2652,Z6731,Z2652,Z2652⟩,⟨Z3675,(R Z7676 u116 116),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3974 u76 76),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z982,(R Z4911 u84 84),Z982,Z982⟩,⟨(R Z1950 u46 46),Z5707,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2952 121),(R Z6867 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4182 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1196,Z5049,Z1196,Z1196⟩,⟨Z2198,Z5826,Z2198,Z2198⟩,⟨Z3325,Z7064,Z3325,Z3325⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),Z4583,(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R u93 Z1594 93),(R (R Z5188 u84 84) u117 117),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2448 u107 107) u112 112),Z6374,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3530,Z7539,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z745 71),(R Z4771 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1816 u107 107),(R (R Z5604 u102 102) u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2675,Z6753,Z2675,Z2675⟩,⟨Z3733,(R Z7763 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4010 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u117 117),Z4935,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u71 Z2016 71),(R (R Z5728 u102 102) u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3046 121),Z6889,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4239 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5115 u84 84),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u48 Z2253 48),Z5974,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3376,Z7158,Z3376,Z3376⟩⟩,⟨⟨(R u16 Z557 16),Z4631,(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u1 Z1672 1),(R Z5258 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),Z6522,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3609,(R Z7578 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u48 (R u16 Z778 16) 48),(R Z4836 u76 76),(R u48 (R u16 Z778 16) 48),(R u48 (R u16 Z778 16) 48)⟩,⟨Z1832,Z5626,Z1832,Z1832⟩,⟨Z2745,Z6793,Z2745,Z2745⟩,⟨Z3783,Z7824,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u26 Z879 26),(R Z4860 u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1868 u116 116),(R (R Z5659 u102 102) u117 117),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u120 Z2857 120),Z6822,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4082,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R Z5004 u102 102),Z1126,Z1126⟩,⟨(R u57 Z2099 57),Z5766,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z6948,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩⟩,⟨⟨Z387,(R Z4472 u102 102),Z387,Z387⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R Z5142 u84 84) u102 102),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨(R Z2319 u46 46),Z6115,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3441,Z7336,Z3441,Z3441⟩⟩,⟨⟨(R u16 Z654 16),Z4730,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1736,(R Z5284 u107 107),Z1736,Z1736⟩,⟨(R Z2610 u116 116),Z6650,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3651,Z7627,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3877,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z941 u27 27),(R Z4889 u76 76),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R Z1923 u117 117),Z5681,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z2939 57),(R Z6847 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4138 u84 84),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1163 71),(R Z5027 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2171,(R Z5802 u107 107),Z2171,Z2171⟩,⟨Z3257,(R Z7032 u116 116),Z3257,Z3257⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z4539 u102 102) u117 117),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R u93 (R u91 Z1580 91) 93),(R (R Z5164 u84 84) u107 107),(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R u126 Z2393 126),Z6246,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3503,(R Z7499 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z705,(R (R Z4751 u76 76) u84 84),Z705,Z705⟩,⟨Z1773,(R Z5589 u107 107),Z1773,Z1773⟩,⟨Z2658,(R Z6738 u28 28),Z2658,Z2658⟩,⟨Z3690,(R Z7716 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z3978 u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z991 u28 28),(R Z4916 u84 84),(R Z991 u28 28),(R Z991 u28 28)⟩,⟨(R u7 Z1986 7),(R Z5712 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),(R Z6872 u116 116),(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4207,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1207 u56 56),Z5056,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2210,(R Z5833 u117 117),Z2210,Z2210⟩,⟨Z3333,Z7090,Z3333,Z3333⟩⟩,⟨⟨(R Z514 u27 27),Z4587,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨Z1606,Z5237,Z1606,Z1606⟩,⟨(R (R Z2452 u107 107) u112 112),(R Z6394 u116 116),(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,⟨Z3545,Z7547,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z751 71),(R Z4776 u76 76),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,Z5609,Z1820,Z1820⟩,⟨Z2682,Z6758,Z2682,Z2682⟩,⟨Z3739,Z7800,Z3739,Z3739⟩⟩⟩,⟨⟨⟨Z161,(R Z4018 u76 76),Z161,Z161⟩,⟨Z1082,Z4981,Z1082,Z1082⟩,⟨(R u71 Z2022 71),(R (R Z5739 u102 102) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),Z6893,(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4422,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u91 Z1374 91),(R Z5119 u84 84),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2258,Z6014,Z2258,Z2258⟩,⟨Z3384,(R Z7217 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z599,Z4643,Z599,Z599⟩,⟨(R u65 Z1695 65),(R Z5263 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2548 121),(R Z6550 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3614,(R Z7588 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4840 u76 76) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1836,Z5631,Z1836,Z1836⟩,⟨(R u62 Z2781 62),Z6800,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3793,(R Z7828 u116 116),Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,(R Z4866 u76 76),Z909,Z909⟩,⟨Z1873,Z5664,Z1873,Z1873⟩,⟨Z2868,(R Z6829 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4092,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5010 u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2126 121),Z5777,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3207 126),Z6965,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4480 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R (R Z5148 u84 84) u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨Z2330,Z6138,Z2330,Z2330⟩,⟨Z3447,(R Z7358 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z683,(R Z4734 u76 76),Z683,Z683⟩,⟨Z1752,Z5290,Z1752,Z1752⟩,⟨Z2619,(R Z6694 u116 116),Z2619,Z2619⟩,⟨Z3663,Z7637,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3881,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z961 91),(R Z4896 u76 76),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1930,Z5693,Z1930,Z1930⟩,⟨(R u57 Z2943 57),Z6859,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4151 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),(R Z5032 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,(R (R Z5807 u107 107) u117 117),Z2180,Z2180⟩,⟨(R (R Z3261 u125 125) u128 128),Z7049,(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z462,(R Z4548 u102 102),Z462,Z462⟩,⟨(R u91 Z1584 91),(R Z5170 u84 84),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u48 Z2404 48),Z6278,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3509,Z7509,Z3509,Z3509⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R (R Z4758 u76 76) u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1790,(R Z5594 u117 117),Z1790,Z1790⟩,⟨(R Z2662 u116 116),Z6743,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3708,(R Z7749 u28 28),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3983 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1024,Z4924,Z1024,Z1024⟩,⟨(R u7 Z1993 7),(R (R Z5717 u102 102) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3018,Z6878,Z3018,Z3018⟩⟩,⟨⟨(R u71 Z324 71),Z4215,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1223 120),(R Z5063 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2244,Z5856,Z2244,Z2244⟩,⟨Z3352,Z7113,Z3352,Z3352⟩⟩,⟨⟨(R u91 Z531 91),(R Z4614 u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1643,(R Z5247 u102 102),Z1643,Z1643⟩,⟨(R u48 (R u16 Z2463 16) 48),Z6422,(R u48 (R u16 Z2463 16) 48),(R u48 (R u16 Z2463 16) 48)⟩,⟨Z3551,Z7552,Z3551,Z3551⟩⟩,⟨⟨(R u48 (R u16 Z768 16) 48),(R Z4826 u76 76),(R u48 (R u16 Z768 16) 48),(R u48 (R u16 Z768 16) 48)⟩,⟨Z1824,Z5615,Z1824,Z1824⟩,⟨(R Z2691 u56 56),(R Z6762 u116 116),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3760,Z7808,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z165,(R Z4031 u76 76),Z165,Z165⟩,⟨(R Z1101 u30 30),(R Z4987 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u48 Z2032 48),(R Z5745 u102 102),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6897,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4435 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 Z1386 91),(R Z5125 u84 84),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2262,Z6038,Z2262,Z2262⟩,⟨Z3390,Z7273,Z3390,Z3390⟩⟩,⟨⟨(R Z625 u29 29),Z4675,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1703 65),(R Z5268 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2573,Z6570,Z2573,Z2573⟩,⟨Z3619,(R Z7592 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4845 u76 76) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1845,Z5642,Z1845,Z1845⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6805,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3801,(R Z7835 u116 116),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3809,(R Z7852 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z856 65),(R (R Z4851 u76 76) u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1853,(R Z5649 u117 117),Z1853,Z1853⟩,⟨Z2838,Z6812,Z2838,Z2838⟩⟩,⟨⟨(R Z190 u84 84),(R Z4043 u76 76),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1112,(R Z4993 u107 107),Z1112,Z1112⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5753 u107 107),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R Z3120 u128 128),(R Z6922 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4455 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R Z5132 u84 84),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨(R (R Z2292 u76 76) u107 107),Z6078,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3420,(R Z7290 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u93 Z635 93),(R Z4695 u117 117),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1723,Z5275,Z1723,Z1723⟩,⟨(R Z2584 u58 58),Z6610,(R Z2584 u58 58),(R Z2584 u58 58)⟩,⟨Z3637,Z7599,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z915 u90 90),(R (R (R Z4872 u76 76) u107 107) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1894,Z5671,Z1894,Z1894⟩,⟨(R u120 Z2920 120),(R Z6837 u116 116),(R u120 Z2920 120),(R u120 Z2920 120)⟩⟩,⟨⟨Z268,(R Z4107 u117 117),Z268,Z268⟩,⟨(R u7 Z1143 7),Z5016,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5785 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3231,Z7003,Z3231,Z3231⟩⟩,⟨⟨(R u65 Z424 65),Z4510,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u126 Z1546 126),(R Z5155 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2342 u125 125),Z6158,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3458,Z7378,Z3458,Z3458⟩⟩,⟨⟨Z696,(R (R Z4742 u76 76) u107 107),Z696,Z696⟩,⟨(R Z1760 u102 102),Z5302,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2634,Z6715,Z2634,Z2634⟩,⟨Z3671,(R Z7671 u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3898,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z976,(R Z4904 u84 84),Z976,Z976⟩,⟨(R Z1945 u46 46),Z5701,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R (R u57 Z2948 57) u58 58),Z6864,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4168 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1184,Z5045,Z1184,Z1184⟩,⟨Z2188,(R Z5816 u107 107),Z2188,Z2188⟩,⟨Z3321,Z7060,Z3321,Z3321⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),Z4568,(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 (R u91 Z1590 91) 93),(R (R Z5183 u84 84) u117 117),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨Z2413,(R Z6362 u28 28),Z2413,Z2413⟩,⟨Z3524,Z7521,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4764 u76 76) u84 84) u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1813 u107 107),(R Z5600 u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2669,Z6750,Z2669,Z2669⟩,⟨Z3716,(R (R Z7757 u28 28) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4004 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u93 Z1051 93),Z4931,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u71 Z2010 71),(R (R Z5724 u102 102) u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3030 57),Z6885,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4232,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),(R (R Z5069 u84 84) u117 117),(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u48 Z2249 48),Z5868,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3372,Z7153,Z3372,Z3372⟩⟩,⟨⟨(R u16 Z551 16),(R Z4619 u107 107),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1659,Z5253,Z1659,Z1659⟩,⟨(R u57 Z2512 57),Z6498,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3569,(R Z7566 u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u48 (R u16 Z774 16) 48),(R Z4832 u76 76),(R u48 (R u16 Z774 16) 48),(R u48 (R u16 Z774 16) 48)⟩,⟨Z1829,(R (R Z5621 u107 107) u117 117),Z1829,Z1829⟩,⟨Z2741,Z6774,Z2741,Z2741⟩,⟨Z3778,(R Z7817 u116 116),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z873 26),(R (R Z4857 u76 76) u102 102),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1862,(R Z5655 u102 102),Z1862,Z1862⟩,⟨(R Z2849 u56 56),Z6817,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨Z194,Z4071,Z194,Z194⟩,⟨Z1123,Z5001,Z1123,Z1123⟩,⟨(R u57 Z2091 57),(R Z5759 u107 107),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6928,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),Z4464,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u93 Z1475 93),(R Z5137 u84 84),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2310,Z6102,Z2310,Z2310⟩,⟨Z3427,Z7326,Z3427,Z3427⟩⟩,⟨⟨Z647,(R Z4715 u117 117),Z647,Z647⟩,⟨Z1732,(R Z5280 u107 107),Z1732,Z1732⟩,⟨Z2605,Z6634,Z2605,Z2605⟩,⟨Z3645,Z7615,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3874,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z924,(R (R Z4879 u76 76) u117 117),Z924,Z924⟩,⟨(R (R Z1920 u102 102) u117 117),(R (R Z5676 u107 107) u117 117),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R Z6843 u28 28),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨Z287,Z4118,Z287,Z287⟩,⟨(R u7 Z1149 7),(R Z5021 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2163,(R (R Z5792 u107 107) u117 117),Z2163,Z2163⟩,⟨(R Z3235 u64 64),Z7024,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z440,(R Z4523 u102 102),Z440,Z440⟩,⟨(R Z1577 u29 29),(R (R Z5160 u84 84) u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2347 u125 125),Z6202,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3498,Z7495,Z3498,Z3498⟩⟩,⟨⟨(R Z702 u80 80),(R (R Z4747 u76 76) u117 117),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1764 u102 102),Z5312,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2655,Z6732,Z2655,Z2655⟩,⟨Z3677,(R (R Z7695 u28 28) u116 116),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3975 u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z983,(R (R Z4912 u84 84) u107 107),Z983,Z983⟩,⟨Z1977,(R (R Z5708 u102 102) u107 107),Z1977,Z1977⟩,⟨(R u121 Z2955 121),Z6868,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4184 u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1203,Z5050,Z1203,Z1203⟩,⟨Z2204,Z5827,Z2204,Z2204⟩,⟨Z3326,(R Z7066 u116 116),Z3326,Z3326⟩⟩,⟨⟨Z493,Z4584,Z493,Z493⟩,⟨(R u93 Z1595 93),(R (R Z5189 u84 84) u117 117),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6378,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3531,Z7541,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z746 71),(R Z4772 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1817 u107 107),(R Z5606 u102 102),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2676,(R Z6754 u28 28),Z2676,Z2676⟩,⟨Z3735,(R (R Z7764 u28 28) u116 116),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4012 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1076,Z4936,Z1076,Z1076⟩,⟨(R u71 Z2018 71),(R Z5730 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z6890,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4240 u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5116 u84 84) u102 102),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2254 48),(R Z5990 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3378,(R Z7165 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u16 Z559 16),(R Z4634 u117 117),(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u65 Z1689 65),(R (R Z5259 u102 102) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2541 121),(R Z6526 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3610,Z7581,Z3610,Z3610⟩⟩,⟨⟨(R u16 Z779 16),(R Z4837 u76 76),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1833,Z5627,Z1833,Z1833⟩,⟨Z2772,Z6795,Z2772,Z2772⟩,⟨Z3786,(R Z7825 u116 116),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3840,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u26 Z882 26),(R Z4862 u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1869 u116 116),(R Z5661 u102 102),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u120 Z2858 120),Z6823,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4084,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R Z5006 u102 102),Z1127,Z1127⟩,⟨(R u121 Z2115 121),Z5767,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3204 126),Z6953,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4473,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5143 u84 84) u102 102),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2320 u46 46),Z6118,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3443,Z7337,Z3443,Z3443⟩⟩,⟨⟨Z657,Z4731,Z657,Z657⟩,⟨Z1740,Z5286,Z1740,Z1740⟩,⟨Z2611,Z6674,Z2611,Z2611⟩,⟨Z3656,(R Z7630 u116 116),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z35,Z3878,Z35,Z35⟩,⟨(R Z942 u27 27),(R (R Z4890 u76 76) u117 117),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1925,(R Z5683 u117 117),Z1925,Z1925⟩,⟨(R u57 Z2940 57),Z6856,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4140 u84 84),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1165 71),(R Z5028 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2173,(R (R Z5803 u107 107) u117 117),Z2173,Z2173⟩,⟨(R (R Z3258 u125 125) u128 128),Z7040,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u26 Z457 26),(R (R Z4540 u102 102) u117 117),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨(R u93 Z1581 93),(R Z5166 u84 84),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2396 u102 102) u112 112),(R Z6254 u28 28),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨Z3505,Z7504,Z3505,Z3505⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R (R Z4755 u76 76) u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1787,Z5590,Z1787,Z1787⟩,⟨Z2659,Z6739,Z2659,Z2659⟩,⟨Z3691,(R Z7732 u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z3979 u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z995 u28 28),(R (R Z4917 u84 84) u117 117),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R u7 Z1987 7),(R (R Z5713 u102 102) u117 117),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6874,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4210 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1212 120),(R Z5060 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2212,(R Z5834 u117 117),Z2212,Z2212⟩,⟨Z3337,(R Z7097 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z515,(R Z4590 u107 107),Z515,Z515⟩,⟨(R u16 Z1614 16),Z5241,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2453 u107 107),Z6398,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3546,Z7548,Z3546,Z3546⟩⟩,⟨⟨(R u16 Z761 16),(R Z4778 u76 76),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1821,Z5611,Z1821,Z1821⟩,⟨Z2686,Z6759,Z2686,Z2686⟩,⟨Z3756,(R Z7801 u116 116),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z162,(R Z4020 u76 76),Z162,Z162⟩,⟨Z1088,(R Z4982 u107 107),Z1088,Z1088⟩,⟨(R u71 Z2023 71),(R Z5741 u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3071,Z6894,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),(R Z4427 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 Z1375 91),(R Z5121 u84 84),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u48 Z2259 48),(R Z6022 u116 116),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3385,Z7224,Z3385,Z3385⟩⟩,⟨⟨(R Z620 u29 29),Z4644,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u65 Z1698 65),(R (R Z5264 u102 102) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2556 u117 117),(R Z6554 u28 28),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3615,(R Z7589 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z823 1),(R Z4841 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1837,Z5638,Z1837,Z1837⟩,⟨(R u62 Z2789 62),Z6801,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3795,(R Z7830 u116 116),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4867 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1874,Z5666,Z1874,Z1874⟩,⟨(R Z2877 u117 117),Z6831,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4099,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5011 u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2128 121),Z5778,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3208 126),Z6976,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4482,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5149 u84 84),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2332,Z6142,Z2332,Z2332⟩,⟨Z3449,(R (R Z7360 u28 28) u116 116),Z3449,Z3449⟩⟩,⟨⟨Z684,(R Z4738 u76 76),Z684,Z684⟩,⟨Z1753,Z5291,Z1753,Z1753⟩,⟨Z2620,(R Z6702 u116 116),Z2620,Z2620⟩,⟨Z3665,(R Z7641 u116 116),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3882,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z966 u84 84),(R Z4897 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1931,(R Z5694 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2944 57),Z6860,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4152 u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),Z5034,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,(R Z5809 u107 107),Z2183,Z2183⟩,⟨(R Z3263 u125 125),Z7050,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z473,(R Z4551 u102 102),Z473,Z473⟩,⟨(R u91 Z1585 91),(R Z5171 u84 84),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u48 Z2407 48),(R Z6286 u116 116),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3512,(R Z7512 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4759 u76 76) u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1791,Z5596,Z1791,Z1791⟩,⟨(R Z2663 u116 116),Z6744,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3710,(R Z7750 u28 28),Z3710,Z3710⟩⟩⟩,⟨⟨⟨Z87,(R Z3984 u76 76),Z87,Z87⟩,⟨(R Z1044 u29 29),Z4925,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u7 Z1995 7),(R (R Z5719 u102 102) u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3019 57),(R Z6879 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4216,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 Z1224 120),(R (R Z5064 u84 84) u107 107),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2245,(R Z5858 u117 117),Z2245,Z2245⟩,⟨Z3353,(R Z7133 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4615 u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1654 u128 128),Z5248,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u48 (R u16 Z2472 16) 48),Z6434,(R u48 (R u16 Z2472 16) 48),(R u48 (R u16 Z2472 16) 48)⟩,⟨Z3563,Z7554,Z3563,Z3563⟩⟩,⟨⟨(R u16 Z770 16),(R (R Z4827 u76 76) u102 102),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1825,Z5616,Z1825,Z1825⟩,⟨Z2722,Z6763,Z2722,Z2722⟩,⟨Z3762,Z7809,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4034 u76 76) u117 117),Z166,Z166⟩,⟨(R Z1102 u30 30),Z4989,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u48 Z2041 48),(R Z5746 u102 102),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z6898,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4436 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1387 91),(R Z5126 u84 84),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2282,Z6046,Z2282,Z2282⟩,⟨Z3412,Z7275,Z3412,Z3412⟩⟩,⟨⟨Z626,Z4676,Z626,Z626⟩,⟨(R u65 Z1704 65),Z5269,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2576,Z6586,Z2576,Z2576⟩,⟨Z3620,(R Z7593 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z843 65),(R Z4847 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1846,(R Z5643 u117 117),Z1846,Z1846⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6807,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3803,(R Z7838 u116 116),Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36946 ok36946)
