import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s37887 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391859) (lf 1071961177267748926) (lf 57349)) (node (lf 15101075617) (lf 116554004594728) (lf 15101075617) (lf 15101075617)) (node (lf 6778691653) (lf 1117019159478976598) (lf 6778691653) (lf 6778691653)) (node (lf 6778593321) (lf 1103512763743715396) (lf 6778593321) (lf 6778593321))) (node (node (lf 352267) (lf 109955995041803) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 981879283881033772) (lf 102816082665643) (lf 102816082665643)) (node (lf 5033730061) (lf 1103464381473275916) (lf 5033730061) (lf 5033730061)) (node (lf 958517) (lf 8191093033839028895752) (lf 958517) (lf 958517))) (node (node (lf 46731190509587) (lf 126452897759334) (lf 46731190509587) (lf 46731190509587)) (node (lf 11215841098488869093392) (lf 8265042165009354391606) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 47834326425623) (lf 1130507970141470742) (lf 47834326425623) (lf 47834326425623)) (node (lf 3244303) (lf 8191102043237306908684) (lf 3244303) (lf 3244303))) (node (node (lf 119859250970780) (lf 8486529180390187106332) (lf 119859250970780) (lf 119859250970780)) (node (lf 9224227824150620029098) (lf 8265096218100487585864) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1585320401457315872) (lf 1130511269750145062) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3506497) (lf 7305793446681575456800) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1204359) (lf 3473789) (lf 8191327250706466537534) (lf 1204359)) (node (lf 1351717) (lf 14630469672) (lf 1351717) (lf 1351717)) (node (lf 47834058006599) (lf 9150621011627589025888) (lf 47834058006599) (lf 47834058006599)) (node (lf 1941733) (lf 1103512765085892696) (lf 1941733) (lf 1941733))) (node (node (lf 647185) (lf 1008906378532012043) (lf 647185) (lf 647185)) (node (lf 11068262641749675245580) (lf 1026920777309929524) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1827023) (lf 1130507969470382092) (lf 1827023) (lf 1827023)) (node (lf 1693419988264583256) (lf 7010555456314998652936) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 47832446984211) (lf 85769020833820) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388643) (lf 8486511180285328752694) (lf 12282388643) (lf 12282388643)) (node (lf 12691792317210438565960) (lf 1103475377931894816) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3490077) (lf 6494001592850987663380) (lf 3490077) (lf 3490077))) (node (node (lf 14832345229) (lf 1035922479140667432) (lf 14832345229) (lf 14832345229)) (node (lf 106115691405487) (lf 9150593976835685220424) (lf 106115691405487) (lf 106115691405487)) (node (lf 6913024035) (lf 1130512369530224682) (lf 6913024035) (lf 6913024035)) (node (lf 3375445) (lf 972878685588357156) (lf 3375445) (lf 3375445)))) (node (node (node (lf 4630683653) (lf 9060122664) (lf 4630683653) (lf 4630683653)) (node (lf 1368103) (lf 864785690750517292) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 1103458883646619656) (lf 4899528773) (lf 4899528773)) (node (lf 15973843120) (lf 5903624711100845686792) (lf 15973843120) (lf 15973843120))) (node (node (lf 1695919) (lf 1008916276754251848) (lf 1695919) (lf 1695919)) (node (lf 8707655931444491223180) (lf 981901273039798324) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1728595) (lf 1103473178103300116) (lf 1728595) (lf 1728595)) (node (lf 2056413) (lf 7305793433487435923464) (lf 2056413) (lf 2056413))) (node (node (lf 14563942551) (lf 7379517370382741323804) (lf 14563942551) (lf 14563942551)) (node (lf 101717107957911) (lf 1026922976333447226) (lf 101717107957911) (lf 101717107957911)) (node (lf 1558312547588464714) (lf 1130525562998865952) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 3326251) (lf 828753600967917590) (lf 3326251) (lf 3326251))) (node (node (lf 1319071) (lf 837769590141796392) (lf 1319071) (lf 1319071)) (node (lf 1441187619047604256) (lf 14227783764) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1099008066820260004) (lf 1103500667773452336) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3473755) (lf 972878685722574886) (lf 3473755) (lf 3473755)))) (node (node (node (lf 319495) (lf 94561490010123) (lf 319495) (lf 319495)) (node (lf 22542605918217) (lf 8043681230626878980140) (lf 22542605918217) (lf 22542605918217)) (node (lf 13490495625) (lf 138001058430984) (lf 13490495625) (lf 13490495625)) (node (lf 2007219) (lf 8191029983444245594120) (lf 2007219) (lf 2007219))) (node (node (lf 11879587985) (lf 14227767307) (lf 11879587985) (lf 11879587985)) (node (lf 11879702695) (lf 123152416636980) (lf 11879702695) (lf 11879702695)) (node (lf 12544308436063486509076) (lf 1130525562193559572) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 3416479) (lf 6493920523659648335884) (lf 3416479) (lf 3416479))) (node (node (lf 972878685320429716) (lf 109961632350236) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 9076626847213796245654) (lf 116561118134336) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332690034775) (lf 1103492970386636836) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 8191246163922941165590) (lf 3359031) (lf 3359031))) (node (node (lf 10625612834976808796176) (lf 954868679756480552) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5033746499) (lf 136353669906516) (lf 5033746499) (lf 5033746499)) (node (lf 131407143297191) (lf 1130511271360757822) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211625) (lf 7453340383171314171946) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 548869) (lf 3375481) (lf 909835988728627270) (lf 548869)) (node (lf 2885984291) (lf 1035944469373550632) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 8412724223781565628506) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621361843396739112) (lf 1130522267014070342) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 3020136461) (lf 119852807651339) (lf 3020136461) (lf 3020136461)) (node (lf 95669055742114) (lf 1008900881645305900) (lf 95669055742114) (lf 95669055742114)) (node (lf 182526178574348) (lf 1130491476795719692) (lf 182526178574348) (lf 182526178574348)) (node (lf 2023543) (lf 7010510420318724866056) (lf 2023543) (lf 2023543))) (node (node (lf 46732801122309) (lf 868359) (lf 46732801122309) (lf 46732801122309)) (node (lf 11879702701) (lf 8412670160794827784246) (lf 11879702701) (lf 11879702701)) (node (lf 103367511405016791359471638) (lf 1103492969447112726) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178773) (lf 828759097855049740) (lf 3178773) (lf 3178773))) (node (node (lf 18143888187405) (lf 126454307012636) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559213) (lf 9150539933640156676168) (lf 12953559213) (lf 12953559213)) (node (lf 15101321433) (lf 1130514568285077542) (lf 15101321433) (lf 15101321433)) (node (lf 3195205) (lf 828753601907441700) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1597587) (lf 116557292929035) (lf 8781541999571487998020) (lf 1597587)) (node (lf 55528357437477) (lf 15033172008) (lf 55528357437477) (lf 55528357437477)) (node (lf 98531217821732469624815622) (lf 136354475212896) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61030076833871) (lf 5534653800828964536328) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647199) (lf 954865381221548043) (lf 647199) (lf 647199)) (node (lf 97318390292645) (lf 1026926274868150324) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714443) (lf 1130514566540247052) (lf 16040714443) (lf 16040714443)) (node (lf 1121531563521802424) (lf 7969786148149640167432) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 84023517546408279781031942) (lf 7822194192156302082076) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 837769598262853778) (lf 1026920777712959542) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136904298930389) (lf 134702523744288) (lf 136904298930389) (lf 136904298930389)) (node (lf 3244321) (lf 7969741118750436147220) (lf 3244321) (lf 3244321))) (node (node (lf 103914654638221) (lf 100059182432296) (lf 103914654638221) (lf 103914654638221)) (node (lf 105015911309487) (lf 9150611991234194735176) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504007363) (lf 1130522265135022122) (lf 15504007363) (lf 15504007363)) (node (lf 3490133) (lf 8191264186018032074788) (lf 3490133) (lf 3490133)))) (node (node (node (lf 11074084997) (lf 109960223064104) (lf 11074084997) (lf 11074084997)) (node (lf 88859811084653856798556166) (lf 94565113954348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 4899528713) (lf 1103464381204840456) (lf 4899528713) (lf 4899528713)) (node (lf 974899) (lf 7010429355525432049672) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 1035937874518523976) (lf 2214731789) (lf 2214731789)) (node (lf 1433647) (lf 1117009263874179124) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1103478675661520916) (lf 14698586323) (lf 14698586323)) (node (lf 2007229) (lf 7453376393276635529224) (lf 2007229) (lf 2007229))) (node (node (lf 10805747849) (lf 819740901202378780) (lf 10805747849) (lf 10805747849)) (node (lf 101717107859607) (lf 9150593969139103825978) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 1103475378200330276) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522861) (lf 8191102048734865047574) (lf 3522861) (lf 3522861))) (node (node (lf 1302679) (lf 100061329932328) (lf 1302679) (lf 1302679)) (node (lf 106115691389089) (lf 8412724220483030745172) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 1130534360165761072) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 7969849215037097885734) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1368199) (lf 954857684640038923) (lf 1368199) (lf 1368199)) (node (lf 2751782921) (lf 9150485875051465343020) (lf 2751782921) (lf 2751782921)) (node (lf 1663051) (lf 1103490769484300296) (lf 1663051) (lf 1663051)) (node (lf 2023603) (lf 6272613635771236352008) (lf 2023603) (lf 2023603))) (node (node (lf 1543675923) (lf 126450683002891) (lf 1543675923) (lf 1543675923)) (node (lf 12819226795) (lf 1117018059967332404) (lf 12819226795) (lf 12819226795)) (node (lf 119311307415701) (lf 1130491477466808342) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 7305577262904345001996) (lf 3178761) (lf 3178761))) (node (node (lf 10671595667) (lf 9150539909450900865052) (lf 10671595667) (lf 10671595667)) (node (lf 136902151184567) (lf 12885606464) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913153249393488019486) (lf 1130525563267301412) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3440955) (lf 6125057710773940551712) (lf 3440955) (lf 3440955))) (node (node (lf 10805829789) (lf 1035933474257109032) (lf 10805829789) (lf 10805829789)) (node (lf 15235326147) (lf 1117012562409111638) (lf 15235326147) (lf 15235326147)) (node (lf 1071983720075411622) (lf 1103500668712976446) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3441003) (lf 972878686393663536) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 286739) (lf 3506553) (lf 972888582535184458) (lf 286739)) (node (lf 12013838499) (lf 119852807929896) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 126458467762266) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288167125515646877738) (lf 1103500669518282826) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 774704907479523460) (lf 136348502523956) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1417261) (lf 9150611975841031946284) (lf 1417261) (lf 1417261)) (node (lf 5302214727) (lf 1103473177566429196) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7969741112153366380552) (lf 7986798679) (lf 7986798679))) (node (node (lf 14295408787) (lf 16643981323) (lf 14295408787) (lf 14295408787)) (node (lf 11879686289) (lf 116560447045686) (lf 11879686289) (lf 11879686289)) (node (lf 66526426882133) (lf 1103503964563554326) (lf 66526426882133) (lf 66526426882133)) (node (lf 3211543) (lf 7305766414088694906892) (lf 3211543) (lf 3211543))) (node (node (lf 1279039888305586188) (lf 819749693805658152) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1564735) (lf 1035937872303800392) (lf 1564735) (lf 1564735)) (node (lf 15101304993) (lf 1103512761730449446) (lf 15101304993) (lf 15101304993)) (node (lf 3260743) (lf 8781397866791225835556) (lf 3260743) (lf 3260743)))) (node (node (node (lf 872488965) (lf 1008892084880637963) (lf 8781623065464292442182) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 15301640232) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127007486189767) (lf 1117018059967381604) (lf 127007486189767) (lf 127007486189767)) (node (lf 1648378493358686254) (lf 6272523563778688778248) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1302673) (lf 12482723851) (lf 1302673) (lf 1302673)) (node (lf 103915728511141) (lf 12885426228) (lf 103915728511141) (lf 103915728511141)) (node (lf 15101190345) (lf 1130525561656688652) (lf 15101190345) (lf 15101190345)) (node (lf 1007723) (lf 882806691161735176) (lf 1007723) (lf 1007723))) (node (node (lf 100615985488019) (lf 94568469331996) (lf 100615985488019) (lf 100615985488019)) (node (lf 1387172460461588500) (lf 12214681654) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 16711885013) (lf 1130511269347491872) (lf 16711885013) (lf 16711885013)) (node (lf 3211559) (lf 999900282278887444) (lf 3211559) (lf 3211559))) (node (node (lf 8117414157133615890572) (lf 116553870114856) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 864796144299327646) (lf 1117002666804592712) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 6778806341) (lf 134702523875376) (lf 6778806341) (lf 6778806341)) (node (lf 3490135) (lf 828759099599880230) (lf 3490135) (lf 3490135)))) (node (node (node (lf 13221601413) (lf 125353386082344) (lf 13221601413) (lf 13221601413)) (node (lf 127005875298467) (lf 8412535047308448284716) (lf 127005875298467) (lf 127005875298467)) (node (lf 5973286921) (lf 1103472077786349576) (lf 5973286921) (lf 5973286921)) (node (lf 811091) (lf 8191020976244990836744) (lf 811091) (lf 811091))) (node (node (lf 3288604689) (lf 13422362635) (lf 3288604689) (lf 3288604689)) (node (lf 7449485359) (lf 125351037157428) (lf 7449485359) (lf 7449485359)) (node (lf 14698569875) (lf 1103486372243030036) (lf 14698569875) (lf 14698569875)) (node (lf 1126034063100707004) (lf 7969903241739952013320) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14563844233) (lf 102265050841116) (lf 14563844233) (lf 14563844233)) (node (lf 105015642841239) (lf 12483117114) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101305051) (lf 134702523777060) (lf 15101305051) (lf 15101305051)) (node (lf 3260721) (lf 8191147084731138834454) (lf 3260721) (lf 3260721))) (node (node (lf 14966579351) (lf 100062672109608) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118384) (lf 8486529211176512684116) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6912794663) (lf 134703463465030) (lf 6912794663) (lf 6912794663)) (node (lf 3440993) (lf 7969885243834116915238) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9740205138888510980100) (lf 1026915279751708683) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288670217) (lf 954857686116761644) (lf 3288670217) (lf 3288670217)) (node (lf 58829979639883) (lf 1103500665089097736) (lf 58829979639883) (lf 58829979639883)) (node (lf 1859795) (lf 7305631303900850290696) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 14630838362) (lf 12013707411) (lf 12013707411)) (node (lf 16040583343) (lf 868404) (lf 16040583343) (lf 16040583343)) (node (lf 9002984002601856041108) (lf 1130494776001740822) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3293449) (lf 8781316788803793485836) (lf 3293449) (lf 3293449))) (node (node (lf 14698127507) (lf 1026906483659030556) (lf 14698127507) (lf 14698127507)) (node (lf 1531963) (lf 9150593972437638709312) (lf 1531963) (lf 1531963)) (node (lf 1008928926708908190) (lf 1130496976098770982) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244351) (lf 7010510433512864399392) (lf 3244351) (lf 3244351))) (node (node (lf 123708011454623) (lf 954873077803057192) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161633475) (lf 123152416637014) (lf 14161633475) (lf 14161633475)) (node (lf 8121016421) (lf 1130534361105285182) (lf 8121016421) (lf 8121016421)) (node (lf 3162479) (lf 7969885249331675054128) (lf 3162479) (lf 3162479))))) (node (node (node (node (lf 1106053) (lf 3375485) (lf 8191237178713918963774) (lf 1106053)) (node (lf 15235080355) (lf 7114244136) (lf 15235080355) (lf 15235080355)) (node (lf 8412670170696942895236) (lf 8486529217773582450784) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742765) (lf 1103512764146368586) (lf 7315742765) (lf 7315742765))) (node (node (lf 94568470126724) (lf 864791188308672523) (lf 94568470126724) (lf 94568470126724)) (node (lf 26941055082509) (lf 11543593004) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731143) (lf 1130500272888872972) (lf 7449731143) (lf 7449731143)) (node (lf 16712130743) (lf 7305676339897124077576) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 900805692213231644) (lf 14295408773) (lf 14295408773)) (node (lf 3691421747) (lf 12214517814) (lf 3691421747) (lf 3691421747)) (node (lf 53332287332425) (lf 1103472079396962336) (lf 53332287332425) (lf 53332287332425)) (node (lf 3326231) (lf 8191264172823892541452) (lf 3326231) (lf 3326231))) (node (node (lf 10537312397) (lf 94563771711528) (lf 10537312397) (lf 10537312397)) (node (lf 96111964126363120197550110) (lf 9150566955237920948296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 6913040483) (lf 1130507971483648042) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 8781442902787499622436) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 10470088732) (lf 1409392645) (lf 1409392645)) (node (lf 125355869642914) (lf 136347495776296) (lf 125355869642914) (lf 125355869642914)) (node (lf 1035941177416278150) (lf 136354877866086) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 131407076245678) (lf 7453115184498247565320) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1433735) (lf 12885426187) (lf 1433735) (lf 1433735)) (node (lf 103915460010125) (lf 1035937872303685684) (lf 103915460010125) (lf 103915460010125)) (node (lf 15101141137) (lf 1130485979774369812) (lf 15101141137) (lf 15101141137)) (node (lf 2056379) (lf 7231979435594699227144) (lf 2056379) (lf 2056379))) (node (node (lf 12416376981) (lf 85769020932124) (lf 12416376981) (lf 12416376981)) (node (lf 11437512784544503578646) (lf 105565599039546) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1117015867454554312) (lf 1130514567882424352) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3326247) (lf 7969876226739257507860) (lf 3326247) (lf 3326247))) (node (node (lf 6375612447) (lf 125351036878888) (lf 6375612447) (lf 6375612447)) (node (lf 1581121) (lf 1008922871206690900) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 1103489672657010736) (lf 6778560549) (lf 6778560549)) (node (lf 3342681) (lf 855785095410728998) (lf 3342681) (lf 3342681)))) (node (node (node (lf 7231862348606289805445) (lf 136347495235595) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1035927981061849222) (lf 8412580083304722071596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14564270279) (lf 1103475376321282056) (lf 14564270279) (lf 14564270279)) (node (lf 2023669) (lf 6493929528659879837704) (lf 2023669) (lf 2023669))) (node (node (lf 1187981) (lf 1026937272333533268) (lf 1187981) (lf 1187981)) (node (lf 4228243495) (lf 119853881704500) (lf 4228243495) (lf 4228243495)) (node (lf 48933972254741) (lf 1103492969312894996) (lf 48933972254741) (lf 48933972254741)) (node (lf 3252619) (lf 5903624713299868942348) (lf 3252619) (lf 3252619))) (node (node (lf 14564139169) (lf 8265042150715703230492) (lf 14564139169) (lf 14564139169)) (node (lf 135801968320663) (lf 9150485886046581620800) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101304989) (lf 1103489671851704356) (lf 15101304989) (lf 15101304989)) (node (lf 3424565) (lf 7305766419586253045782) (lf 3424565) (lf 3424565))) (node (node (lf 53328528793629) (lf 102261695397928) (lf 53328528793629) (lf 53328528793629)) (node (lf 869298094524989600) (lf 9150621005030519259220) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 131407143526567) (lf 134705074077790) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457381) (lf 8191327237512327004198) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13490004101) (lf 11543830572) (lf 13490004101) (lf 13490004101)) (node (lf 58827831877675) (lf 1035922479141011500) (lf 58827831877675) (lf 58827831877675)) (node (lf 14631420107) (lf 1103512759717183496) (lf 14631420107) (lf 14631420107)) (node (lf 2007157) (lf 6125057697579801018376) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 15033171979) (lf 14161207443) (lf 14161207443)) (node (lf 35737416622121) (lf 102266795671606) (lf 35737416622121) (lf 35737416622121)) (node (lf 52232775720983) (lf 1130500273559961622) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 7969732107153134878732) (lf 3244301) (lf 3244301))) (node (node (lf 14698373279) (lf 119857237147676) (lf 14698373279) (lf 14698373279)) (node (lf 1414197357163462698) (lf 126456722931776) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 122610177917086) (lf 101166210834470) (lf 122610177917086) (lf 122610177917086)) (node (lf 3375425) (lf 7010555469509138186272) (lf 3375425) (lf 3375425))) (node (node (lf 106113677893777) (lf 1035937872303685672) (lf 106113677893777) (lf 106113677893777)) (node (lf 4899512387) (lf 125351439925334) (lf 4899512387) (lf 4899512387)) (node (lf 8121016361) (lf 1103500669115629636) (lf 8121016361) (lf 8121016361)) (node (lf 3309935) (lf 891817192172601406) (lf 3309935) (lf 3309935)))))) (node (node (node (node (node (lf 90117) (lf 3424627) (lf 891820490707484740) (lf 90117)) (node (lf 8265006124671624773776) (lf 981901273039798312) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 97926681115941660810297348) (lf 15435874390) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 8120770601) (lf 1130534361507938372) (lf 8120770601) (lf 8120770601))) (node (node (lf 614411) (lf 116553870114827) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 9150566939844758159404) (lf 102815948431523) (lf 102815948431523)) (node (lf 7315480589) (lf 1130485979237498892) (lf 7315480589) (lf 7315480589)) (node (lf 2040053) (lf 8781388844198808289288) (lf 2040053) (lf 2040053))) (node (node (lf 46732801122323) (lf 15436144742) (lf 46732801122323) (lf 46732801122323)) (node (lf 11215908654132681342992) (lf 8412616117599299239990) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232641372183) (lf 1103489670912180246) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260687) (lf 828755799320117260) (lf 3260687) (lf 3260687))) (node (node (lf 119859250954386) (lf 1026906484061798428) (lf 119859250954386) (lf 119859250954386)) (node (lf 12953559227) (lf 8412670170690432434248) (lf 12953559227) (lf 12953559227)) (node (lf 193520556818464) (lf 1103490771497566246) (lf 193520556818464) (lf 193520556818464)) (node (lf 3522881) (lf 7453367399271520305184) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335431) (lf 3506557) (lf 7453376426261984362564) (lf 1335431)) (node (lf 29139809902627) (lf 1026943867054456872) (lf 29139809902627) (lf 29139809902627)) (node (lf 56630687899719) (lf 126458870415456) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941677) (lf 1130534362850115672) (lf 1941677) (lf 1941677))) (node (node (lf 253963) (lf 1035927978913873974) (lf 253963) (lf 253963)) (node (lf 11068532859376786292772) (lf 100062672109620) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1958095) (lf 1103489670241091596) (lf 1958095) (lf 1958095)) (node (lf 136905775325369) (lf 7231916385199915925512) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256632915856606773254) (lf 1116978477548240924) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12282388627) (lf 9150593966940080570422) (lf 12282388627) (lf 12282388627)) (node (lf 12691900403601495457864) (lf 1130496975696117792) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3522845) (lf 828753600833699860) (lf 3522845) (lf 3522845))) (node (node (lf 88521223348365) (lf 94565113888808) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691405471) (lf 123158724870216) (lf 106115691405471) (lf 106115691405471)) (node (lf 15504023779) (lf 1103492970789290026) (lf 15504023779) (lf 15504023779)) (node (lf 3391829) (lf 8781505953182282924068) (lf 3391829) (lf 3391829)))) (node (node (node (lf 4630814725) (lf 100064618266664) (lf 4630814725) (lf 4630814725)) (node (lf 30239321546787) (lf 954857684640104492) (lf 30239321546787) (lf 30239321546787)) (node (lf 40136939708425) (lf 1130480481410842632) (lf 40136939708425) (lf 40136939708425)) (node (lf 1007735) (lf 6124985639985762959368) (lf 1007735) (lf 1007735))) (node (node (lf 927837191354318982) (lf 1008916274136809483) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488486540) (lf 1008922871206674484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5839167571) (lf 1130494775867523092) (lf 5839167571) (lf 5839167571)) (node (lf 2056381) (lf 7453367386077380771848) (lf 2056381) (lf 2056381))) (node (node (lf 12416376969) (lf 7822239228152575868956) (lf 12416376969) (lf 12416376969)) (node (lf 105015777091751) (lf 1116994970223034426) (lf 105015777091751) (lf 105015777091751)) (node (lf 1558312547387064394) (lf 1130534359092019232) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3440941) (lf 7010510428015306260502) (lf 3440941) (lf 3440941))) (node (node (lf 10805829783) (lf 864791188308672552) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 8265123246295321624660) (lf 175926222913568) (lf 175926222913568)) (node (lf 1099004218327990436) (lf 1130522265537675312) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3490139) (lf 999900283486847014) (lf 3490139) (lf 3490139)))) (node (node (node (lf 581639) (lf 819749693805658123) (lf 581639) (lf 581639)) (node (lf 2751782949) (lf 8265042159511796252716) (lf 2751782949) (lf 2751782949)) (node (lf 119310502109321) (lf 1130507969201946632) (lf 119310502109321) (lf 119310502109321)) (node (lf 2056439) (lf 8781325793804024987656) (lf 2056439) (lf 2056439))) (node (node (lf 1319057) (lf 123154362794070) (lf 1319057) (lf 1319057)) (node (lf 12819243183) (lf 1117015860944044084) (lf 12819243183) (lf 12819243183)) (node (lf 119311307530437) (lf 1103512760522489876) (lf 119311307530437) (lf 119311307530437)) (node (lf 3449251) (lf 828743704692031500) (lf 3449251) (lf 3449251))) (node (node (lf 972878684649324680) (lf 954848888681562140) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 9076653869361651826838) (lf 1008911876090413120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034767) (lf 1130514568150859812) (lf 53332690034767) (lf 53332690034767)) (node (lf 3408183) (lf 8781541974282720559126) (lf 3408183) (lf 3408183))) (node (node (lf 10625756950164884652048) (lf 105558888153128) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 13356277955) (lf 1008926169741606998) (lf 13356277955) (lf 13356277955)) (node (lf 135805189808295) (lf 1103490773108179006) (lf 135805189808295) (lf 135805189808295)) (node (lf 3309929) (lf 855785096081817648) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 155659) (lf 3408249) (lf 972886383511928902) (lf 155659)) (node (lf 2886000675) (lf 116555346772008) (lf 2886000675) (lf 2886000675)) (node (lf 125908377215173) (lf 1008926170412744794) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 1130525565549002822) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 123151745187851) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 102266259734699) (lf 9150593961442522431532) (lf 102266259734699) (lf 102266259734699)) (node (lf 1495254454881517580) (lf 1103472078054785036) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 8121147495) (lf 7231871349203642138632) (lf 8121147495) (lf 8121147495))) (node (node (lf 10182836931262867980292) (lf 1106026) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953460911) (lf 8486457137089800208438) (lf 12953460911) (lf 12953460911)) (node (lf 1777753) (lf 1130514567211335702) (lf 1777753) (lf 1777753)) (node (lf 3195157) (lf 7305703363693911605260) (lf 3195157) (lf 3195157))) (node (node (lf 156132798865428) (lf 10469851164) (lf 156132798865428) (lf 156132798865428)) (node (lf 12953559197) (lf 116561655005256) (lf 12953559197) (lf 12953559197)) (node (lf 123710025179297) (lf 1103500667102363686) (lf 123710025179297) (lf 123710025179297)) (node (lf 3162439) (lf 7010510435711887654948) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1597603) (lf 85770966990876) (lf 7969903275824812474438) (lf 1597603)) (node (lf 55528894308389) (lf 1035953265466703912) (lf 55528894308389) (lf 55528894308389)) (node (lf 98531217821735768226848774) (lf 1035953265735155812) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61030076833839) (lf 5903588682303826657288) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 647215) (lf 102260353220619) (lf 647215) (lf 647215)) (node (lf 97318390292621) (lf 1035933474257109044) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972615) (lf 1103500665357533196) (lf 14966972615) (lf 14966972615)) (node (lf 1121531563521802424) (lf 8191147077034557440008) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10671546515) (lf 774704903586414620) (lf 10671546515) (lf 10671546515)) (node (lf 1387172460461703204) (lf 125356540198966) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15101272277) (lf 1103486373048336416) (lf 15101272277) (lf 15101272277)) (node (lf 3277089) (lf 7305703368091958116372) (lf 3277089) (lf 3277089))) (node (node (lf 121506840682637) (lf 102258474123304) (lf 121506840682637) (lf 121506840682637)) (node (lf 105015911309471) (lf 125357748158536) (lf 105015911309471) (lf 105015911309471)) (node (lf 15504007331) (lf 1130525563669954602) (lf 15504007331) (lf 15504007331)) (node (lf 3539285) (lf 8191327236412815376420) (lf 3539285) (lf 3539285)))) (node (node (node (lf 13221568645) (lf 116557292929064) (lf 13221568645) (lf 13221568645)) (node (lf 88859811120682653817520134) (lf 1116987273641361452) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 1130485978969063432) (lf 5973286981) (lf 5973286981)) (node (lf 1007715) (lf 7231790284410349322248) (lf 1007715) (lf 1007715))) (node (node (lf 3288473613) (lf 109960223342664) (lf 3288473613) (lf 3288473613)) (node (lf 3288719403) (lf 14227767348) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1130500273425743892) (lf 14295916739) (lf 14295916739)) (node (lf 1941725) (lf 7969885227341442498568) (lf 1941725) (lf 1941725))) (node (node (lf 12416458901) (lf 9150404801462079504412) (lf 12416458901) (lf 12416458901)) (node (lf 135802102669479) (lf 123157785346106) (lf 135802102669479) (lf 135802102669479)) (node (lf 14967070931) (lf 1130496975964553252) (lf 14967070931) (lf 14967070931)) (node (lf 3178801) (lf 7453250300183650320406) (lf 3178801) (lf 3178801))) (node (node (lf 1564831) (lf 1008906378532012072) (lf 1564831) (lf 1564831)) (node (lf 106115691323553) (lf 8486511196778003169364) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913024071) (lf 134702926594110) (lf 6913024071) (lf 6913024071)) (node (lf 3342687) (lf 8191210143922015158310) (lf 3342687) (lf 3342687)))) (node (node (node (lf 1630343) (lf 94567060389932) (lf 1630343) (lf 1630343)) (node (lf 26940786647049) (lf 109962706092076) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181295691) (lf 1130512367248523272) (lf 7181295691) (lf 7181295691)) (node (lf 2056419) (lf 6493974564656153624584) (lf 2056419) (lf 2056419))) (node (node (lf 5570224147) (lf 136348502523990) (lf 5570224147) (lf 5570224147)) (node (lf 16040452267) (lf 15301640244) (lf 16040452267) (lf 16040452267)) (node (lf 121510330671253) (lf 1103472078725873686) (lf 121510330671253) (lf 121510330671253)) (node (lf 3211529) (lf 7453151215494289850380) (lf 3211529) (lf 3211529))) (node (node (lf 12550660253) (lf 116558702215196) (lf 12550660253) (lf 12550660253)) (node (lf 16711622839) (lf 119859653066816) (lf 16711622839) (lf 16711622839)) (node (lf 123710025195727) (lf 1103512761596231716) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473723) (lf 7305649331493499338784) (lf 3473723) (lf 3473723))) (node (node (lf 106113677910173) (lf 105560230330408) (lf 106113677910173) (lf 106113677910173)) (node (lf 13624729795) (lf 14630469718) (lf 13624729795) (lf 13624729795)) (node (lf 1108012517094375590) (lf 1130522266477199422) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457387) (lf 7305766433879904206896) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 548883) (lf 3539321) (lf 999917876880851032) (lf 548883)) (node (lf 15235063971) (lf 123151745466408) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276696404162) (lf 1117012562409242714) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1941613) (lf 1130522267282505802) (lf 1941613) (lf 1941613))) (node (node (lf 85771571798148) (lf 136347495333899) (lf 85771571798148) (lf 85771571798148)) (node (lf 26941055131685) (lf 125355869110316) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989323) (lf 1130494775330652172) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 8191102041038283653128) (lf 7986798647) (lf 7986798647))) (node (node (lf 117108525670547) (lf 774704900767809564) (lf 117108525670547) (lf 117108525670547)) (node (lf 12953460881) (lf 1008906378532274230) (lf 12953460881) (lf 12953460881)) (node (lf 53332287348809) (lf 1130525562327777302) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227927) (lf 7305793435686459179020) (lf 3227927) (lf 3227927))) (node (node (lf 10805813397) (lf 864785690750451752) (lf 10805813397) (lf 10805813397)) (node (lf 35738356244535) (lf 109958277021768) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101272225) (lf 1130534359494672422) (lf 15101272225) (lf 15101272225)) (node (lf 3293511) (lf 828755800930730020) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1409359877) (lf 1035913685262712860) (lf 8781650087062056714310) (lf 1409359877)) (node (lf 125905692565667) (lf 126450951569448) (lf 125905692565667) (lf 125905692565667)) (node (lf 927851487757353094) (lf 15301689444) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 13503516619794991923246) (lf 6493884492663606050824) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1433745) (lf 954868679756480523) (lf 1433745) (lf 1433745)) (node (lf 97318390243469) (lf 954873077803057204) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695945) (lf 1103512759985618956) (lf 1695945) (lf 1695945)) (node (lf 1007707) (lf 891813890416492552) (lf 1007707) (lf 1007707))) (node (node (lf 819742003734659206) (lf 819740897712701468) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499191) (lf 136351656640566) (lf 1499191) (lf 1499191)) (node (lf 15101272265) (lf 1103490771094913056) (lf 15101272265) (lf 15101272265)) (node (lf 3227943) (lf 7305766418486741418004) (lf 3227943) (lf 3227943))) (node (node (lf 1302559) (lf 5771788328) (lf 1302559) (lf 1302559)) (node (lf 864796144299262110) (lf 13422641224) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 6778806309) (lf 138001058758704) (lf 6778806309) (lf 6778806309)) (node (lf 3178841) (lf 7010555472807673069606) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074183301) (lf 125351036780555) (lf 11074183301) (lf 11074183301)) (node (lf 127005875364007) (lf 8486322023603420708908) (lf 127005875364007) (lf 127005875364007)) (node (lf 13490512069) (lf 1130493675550572552) (lf 13490512069) (lf 13490512069)) (node (lf 811059) (lf 5903633718300100444168) (lf 811059) (lf 811059))) (node (node (lf 9731940489) (lf 116557292945492) (lf 9731940489) (lf 9731940489)) (node (lf 3154468903) (lf 136347495612468) (lf 3154468903) (lf 3154468903)) (node (lf 981901281160872082) (lf 1130507970007253012) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162371) (lf 8191327221019652587528) (lf 3162371) (lf 3162371))) (node (node (lf 14564139157) (lf 8486367050803601473564) (lf 14564139157) (lf 14564139157)) (node (lf 100617327796375) (lf 136351925076026) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853205) (lf 101166076616740) (lf 14832853205) (lf 14832853205)) (node (lf 3309873) (lf 891813891356016662) (lf 3309873) (lf 3309873))) (node (node (lf 14966841503) (lf 12214255656) (lf 14966841503) (lf 14966841503)) (node (lf 869299194305118368) (lf 1026937270387376212) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029808136231) (lf 108864000188486) (lf 61029808136231) (lf 61029808136231)) (node (lf 3490145) (lf 8191246172719034187814) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760605864921497911300) (lf 1035922481355735084) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1400875) (lf 9150539918246993887276) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385788735498) (lf 1130522262853320712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 7453205256490795139080) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 14630469643) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 16643981364) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 9003002017000365523092) (lf 1103475377260806166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326217) (lf 7305631306099873546252) (lf 3326217) (lf 3326217))) (node (node (lf 14698373277) (lf 85769021210652) (lf 14698373277) (lf 14698373277)) (node (lf 34638576115755) (lf 123158187999296) (lf 34638576115755) (lf 34638576115755)) (node (lf 123160269373598) (lf 1130500274633703462) (lf 123160269373598) (lf 123160269373598)) (node (lf 3277119) (lf 7305658338692754096160) (lf 3277119) (lf 3277119))) (node (node (lf 10805813393) (lf 109956934729768) (lf 10805813393) (lf 10805813393)) (node (lf 15235375299) (lf 1117015860944044118) (lf 15235375299) (lf 15235375299)) (node (lf 6913040457) (lf 1103490773510832196) (lf 6913040457) (lf 6913040457)) (node (lf 3244399) (lf 8191246178216592326704) (lf 3244399) (lf 3244399))))) (node (node (node (node (lf 1204357) (lf 3391869) (lf 7969885257028256448574) (lf 1204357)) (node (lf 12013887651) (lf 136347495612456) (lf 12013887651) (lf 12013887651)) (node (lf 1026937276495052932) (lf 1026943867457142880) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 893029) (lf 1130534361910591562) (lf 893029) (lf 893029))) (node (node (lf 139275) (lf 900819990092513334) (lf 139275) (lf 139275)) (node (lf 59926672416805) (lf 136350985551916) (lf 59926672416805) (lf 59926672416805)) (node (lf 7449862223) (lf 134702523580428) (lf 7449862223) (lf 7449862223)) (node (lf 16577781943) (lf 7453250292487068925960) (lf 16577781943) (lf 16577781943))) (node (node (lf 117108525670533) (lf 85767678656540) (lf 117108525670533) (lf 117108525670533)) (node (lf 3959857203) (lf 8412697182392592056374) (lf 3959857203) (lf 3959857203)) (node (lf 66526963769429) (lf 1130493677161185312) (lf 66526963769429) (lf 66526963769429)) (node (lf 3375389) (lf 7305586274501646270484) (lf 3375389) (lf 3375389))) (node (node (lf 12684861589) (lf 981879282806915112) (lf 12684861589) (lf 12684861589)) (node (lf 11732417495893667069982) (lf 119860189937736) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181475939) (lf 1103489672254357546) (lf 7181475939) (lf 7181475939)) (node (lf 3342667) (lf 855785095276511268) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483134469) (lf 10469212171) (lf 2483134469) (lf 2483134469)) (node (lf 1026915284114751620) (lf 868392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1035941177349128326) (lf 16643981418) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1958125) (lf 7969624018563054534664) (lf 1958125) (lf 1958125))) (node (node (lf 1695879) (lf 954873077803057159) (lf 1695879) (lf 1695879)) (node (lf 130303739076749) (lf 1117002666804314164) (lf 130303739076749) (lf 130303739076749)) (node (lf 1646737) (lf 1103469879568367636) (lf 1646737) (lf 1646737)) (node (lf 1007725) (lf 7305766411889671651336) (lf 1007725) (lf 1007725))) (node (node (lf 14563860629) (lf 1116978477548339228) (lf 14563860629) (lf 14563860629)) (node (lf 11437512780695877238806) (lf 109963645616186) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 1103500666699710496) (lf 1794139) (lf 1794139)) (node (lf 3162411) (lf 7969885233938512265236) (lf 3162411) (lf 3162411))) (node (node (lf 4228112407) (lf 126450682724392) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1026937269984608340) (lf 35738356162593) (lf 35738356162593)) (node (lf 107598678076771388835266596) (lf 1103490772168654896) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3359067) (lf 882806693175001126) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1105927) (lf 327687) (lf 1105927) (lf 1105927)) (node (lf 1035927981531652230) (lf 864785693569187884) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13490512009) (lf 1130496974085505032) (lf 13490512009) (lf 13490512009)) (node (lf 2056437) (lf 7231799291609604079624) (lf 2056437) (lf 2056437))) (node (node (lf 10805715081) (lf 1035944471588290644) (lf 10805715081) (lf 10805715081)) (node (lf 7449468967) (lf 1117012562409111604) (lf 7449468967) (lf 7449468967)) (node (lf 12544308436063486623812) (lf 1130514567077117972) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3260675) (lf 6051198665889813790732) (lf 3260675) (lf 3260675))) (node (node (lf 14564139145) (lf 8412616103305648078876) (lf 14564139145) (lf 14564139145)) (node (lf 7010591510958326464662) (lf 109964048269376) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832803997) (lf 1130511269615927332) (lf 14832803997) (lf 14832803997)) (node (lf 3473717) (lf 7969849206241004863510) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293663) (lf 1116994970222805032) (lf 53330676293663) (lf 53330676293663)) (node (lf 1597507) (lf 126458065109076) (lf 1597507) (lf 1597507)) (node (lf 127008828350631) (lf 134706147819630) (lf 127008828350631) (lf 127008828350631)) (node (lf 3506533) (lf 8781650069469870669862) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13490069641) (lf 11543085067) (lf 13490069641) (lf 13490069641)) (node (lf 90067113590792198824411146) (lf 94565114232876) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14631395522) (lf 1130534357481406472) (lf 14631395522) (lf 14631395522)) (node (lf 991349) (lf 6493992579054663139336) (lf 991349) (lf 991349))) (node (node (lf 1466515) (lf 125351439925259) (lf 1466515) (lf 1466515)) (node (lf 35737416605737) (lf 7379562420672666271798) (lf 35737416605737) (lf 35737416605737)) (node (lf 48934106488855) (lf 134702523662358) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 6494001588452941152268) (lf 3260685) (lf 3260685))) (node (node (lf 14698373267) (lf 8412724189696705167388) (lf 14698373267) (lf 14698373267)) (node (lf 12819341499) (lf 12885770304) (lf 12819341499) (lf 12819341499)) (node (lf 1843297) (lf 138001058676774) (lf 1843297) (lf 1843297)) (node (lf 3408193) (lf 7305703374689027883040) (lf 3408193) (lf 3408193))) (node (node (lf 123705863938193) (lf 109958276907048) (lf 123705863938193) (lf 123705863938193)) (node (lf 5704851525) (lf 1117018059967332438) (lf 5704851525) (lf 5704851525)) (node (lf 6912811049) (lf 972885279906660420) (lf 6912811049) (lf 6912811049)) (node (lf 3342703) (lf 909831590682116158) (lf 3342703) (lf 3342703)))))) (node (node (node (node (node (lf 155653) (lf 3506547) (lf 972885284000301124) (lf 155653)) (node (lf 1335331) (lf 1008922871206674472) (lf 1335331) (lf 1335331)) (node (lf 117111478853827) (lf 868438) (lf 117111478853827) (lf 117111478853827)) (node (lf 1621361843396968520) (lf 1130514570432561222) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 1155085) (lf 9060401204) (lf 1155085) (lf 1155085)) (node (lf 102816082649251) (lf 119858310889516) (lf 102816082649251) (lf 102816082649251)) (node (lf 7315431437) (lf 1103469879031496716) (lf 7315431437) (lf 7315431437)) (node (lf 2007269) (lf 6494001586253917896712) (lf 2007269) (lf 2007269))) (node (node (lf 46731190509573) (lf 15435874315) (lf 46731190509573) (lf 46731190509573)) (node (lf 11215908654132681310224) (lf 8486403093894271664182) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 65427317907479) (lf 1130511268676403222) (lf 65427317907479) (lf 65427317907479)) (node (lf 3293455) (lf 7453250294686092181516) (lf 3293455) (lf 3293455))) (node (node (lf 119859250970770) (lf 9150611967044938924060) (lf 119859250970770) (lf 119859250970770)) (node (lf 12685107373) (lf 8486457146985404858440) (lf 12685107373) (lf 12685107373)) (node (lf 193520556769312) (lf 1130512369261789222) (lf 193520556769312) (lf 193520556769312)) (node (lf 3547567) (lf 7969885240535582031904) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597575) (lf 3539325) (lf 7969885260326791331908) (lf 1597575)) (node (lf 29140078338083) (lf 1035951066443415592) (lf 29140078338083) (lf 29140078338083)) (node (lf 98530627489893313900199942) (lf 1117015860944126048) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15906676909) (lf 1130534363252768862) (lf 15906676909) (lf 15906676909))) (node (node (lf 385035) (lf 12214919222) (lf 385035) (lf 385035)) (node (lf 11068532857727317475340) (lf 12482723892) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 13893198023) (lf 1103490769752735756) (lf 13893198023) (lf 13893198023)) (node (lf 136905708437720) (lf 7305703361494888349704) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10256777031044682629126) (lf 10469310492) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 123157516910646) (lf 12550824099) (lf 12550824099)) (node (lf 12691900407449987498056) (lf 1103478676466827296) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3178785) (lf 7010510426915794632724) (lf 3178785) (lf 3178785))) (node (node (lf 103914654638229) (lf 1116987273641295912) (lf 103914654638229) (lf 103914654638229)) (node (lf 106115691372719) (lf 8486529204579442917448) (lf 106115691372719) (lf 106115691372719)) (node (lf 15369789635) (lf 1130514568553513002) (lf 15369789635) (lf 15369789635)) (node (lf 3424597) (lf 7969885242734605287460) (lf 3424597) (lf 3424597)))) (node (node (node (lf 9463472261) (lf 100059182333963) (lf 9463472261) (lf 9463472261)) (node (lf 56628540153895) (lf 1008900880973856812) (lf 56628540153895) (lf 56628540153895)) (node (lf 5973286983) (lf 1103463281693196296) (lf 5973286983) (lf 5973286983)) (node (lf 974947) (lf 6493920521460625080328) (lf 974947) (lf 974947))) (node (node (lf 1187857) (lf 1026930675263766600) (lf 1187857) (lf 1187857)) (node (lf 8707709974640019669132) (lf 1026937269984591924) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6107603027) (lf 1103475377126588436) (lf 6107603027) (lf 6107603027)) (node (lf 2007277) (lf 7969876220142187741192) (lf 2007277) (lf 2007277))) (node (node (lf 14563860617) (lf 819740899860201500) (lf 14563860617) (lf 14563860617)) (node (lf 105015777091735) (lf 12482953274) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350219) (lf 1103473179177041956) (lf 122610379350219) (lf 122610379350219)) (node (lf 3457325) (lf 7305658333195195957270) (lf 3457325) (lf 3457325))) (node (node (lf 12819112095) (lf 900819985864507432) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421881) (lf 9150566961834990714964) (lf 106115691421881) (lf 106115691421881)) (node (lf 9003074083391570215076) (lf 1103503966308384816) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3539291) (lf 1071957877524906022) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1122439) (lf 864785690750451723) (lf 1122439) (lf 1122439)) (node (lf 26940786663433) (lf 8412616112101741101100) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564270217) (lf 1103489669972656136) (lf 14564270217) (lf 14564270217)) (node (lf 2023651) (lf 6051252706886319079432) (lf 2023651) (lf 2023651))) (node (node (lf 1450129) (lf 123151745466379) (lf 1450129) (lf 1450129)) (node (lf 16040468655) (lf 15033172020) (lf 16040468655) (lf 16040468655)) (node (lf 117112149942421) (lf 1130534358286712852) (lf 117112149942421) (lf 117112149942421)) (node (lf 3514795) (lf 7010429357724455305228) (lf 3514795) (lf 3514795))) (node (node (lf 972878685320429704) (lf 8265096193911231774748) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 9076653868811560468630) (lf 1035933474257289280) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909938767) (lf 1103500666968145956) (lf 52232909938767) (lf 52232909938767)) (node (lf 3359035) (lf 8191327228716233981974) (lf 3359035) (lf 3359035))) (node (node (lf 87046201075363972919820304) (lf 981890277923356712) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 13624713411) (lf 1035947767908483158) (lf 13624713411) (lf 13624713411)) (node (lf 1108016365720846534) (lf 1130512370872401982) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3342697) (lf 882806693846089776) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 286731) (lf 3424633) (lf 999907981276201030) (lf 286731)) (node (lf 11208532131) (lf 1117009263874179112) (lf 11208532131) (lf 11208532131)) (node (lf 117111478853765) (lf 123159932829786) (lf 117111478853765) (lf 117111478853765)) (node (lf 109412288176133265261609034) (lf 1103512763877933126) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 95118293082253) (lf 125351036878859) (lf 95118293082253) (lf 95118293082253)) (node (lf 102266125508770) (lf 123156845821996) (lf 102266125508770) (lf 102266125508770)) (node (lf 182526178525196) (lf 738667312957390860) (lf 182526178525196) (lf 182526178525196)) (node (lf 8121147479) (lf 7305658325498614562824) (lf 8121147479) (lf 8121147479))) (node (node (lf 10182981046450943836164) (lf 868363) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 106114751766673) (lf 954863183674900534) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348821) (lf 1103500666028621846) (lf 53332287348821) (lf 53332287348821)) (node (lf 3227925) (lf 855785093665898508) (lf 3227925) (lf 3227925))) (node (node (lf 156132798865420) (lf 136349911810076) (lf 156132798865420) (lf 156132798865420)) (node (lf 12684992669) (lf 1008916274136924232) (lf 12684992669) (lf 12684992669)) (node (lf 15101321377) (lf 1130522264866586662) (lf 15101321377) (lf 15101321377)) (node (lf 3211591) (lf 7305658340891777351716) (lf 3211591) (lf 3211591)))) (node (node (node (lf 873787397950718084) (lf 864776894657298443) (lf 8781560015069509140550) (lf 873787397950718084)) (node (lf 55528894341157) (lf 125351439925288) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821735768159698950) (lf 9150621013826612281444) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503516619794991923246) (lf 6051162634893771505672) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 81605370723245044590002182) (lf 1116994970222805003) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915460059301) (lf 105560230330420) (lf 103915460059301) (lf 103915460059301)) (node (lf 16040714439) (lf 972854493581082636) (lf 16040714439) (lf 16040714439)) (node (lf 136905573990584) (lf 8781442887394336833544) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 12282159251) (lf 8412490002516081475612) (lf 12282159251) (lf 12282159251)) (node (lf 1387172460461703188) (lf 9150620988537844842550) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 136903762026697) (lf 1130507970812559392) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195173) (lf 7969786154746709934100) (lf 3195173) (lf 3195173))) (node (node (lf 103914386137229) (lf 105557411659816) (lf 103914386137229) (lf 103914386137229)) (node (lf 7084410014100092207262) (lf 9150620998433449492552) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1876069) (lf 1103512761998884906) (lf 1876069) (lf 1876069)) (node (lf 3359063) (lf 828755801064947750) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 9060401192) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952419553286) (lf 11543150636) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166948361) (lf 1103469878763061256) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007699) (lf 7305577260705321746440) (lf 1007699) (lf 1007699))) (node (node (lf 2214731785) (lf 1117002667811340360) (lf 2214731785) (lf 2214731785)) (node (lf 3288719399) (lf 119852807929908) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 134702523645972) (lf 14295916691) (lf 14295916691)) (node (lf 1941693) (lf 8191246156226359771144) (lf 1941693) (lf 1941693))) (node (node (lf 14563942549) (lf 100066027552796) (lf 14563942549) (lf 14563942549)) (node (lf 135802102669463) (lf 125356808634426) (lf 135802102669463) (lf 135802102669463)) (node (lf 14967070923) (lf 1103478676735262756) (lf 14967070923) (lf 14967070923)) (node (lf 3211569) (lf 7010555464011580047382) (lf 3211569) (lf 3211569))) (node (node (lf 1826975) (lf 1026920777309929512) (lf 1826975) (lf 1826975)) (node (lf 106115557171377) (lf 9150593983432754987092) (lf 106115557171377) (lf 106115557171377)) (node (lf 7449927751) (lf 138001461477438) (lf 7449927751) (lf 7449927751)) (node (lf 3375457) (lf 8781505954281794551846) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1122313) (lf 94563771711499) (lf 1122313) (lf 1122313)) (node (lf 3288670245) (lf 954857684774584364) (lf 3288670245) (lf 3288670245)) (node (lf 7181262915) (lf 1103492968507588616) (lf 7181262915) (lf 7181262915)) (node (lf 2056403) (lf 7010483398720960593928) (lf 2056403) (lf 2056403))) (node (node (lf 10134659219) (lf 1106006) (lf 10134659219) (lf 10134659219)) (node (lf 12819226791) (lf 15435874356) (lf 12819226791) (lf 12819226791)) (node (lf 9003002018649834406084) (lf 1130493676490096662) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3227913) (lf 7969660049559096819724) (lf 3227913) (lf 3227913))) (node (node (lf 14698143901) (lf 981870486714236956) (lf 14698143901) (lf 14698143901)) (node (lf 16711688377) (lf 8412724209487914467392) (lf 16711688377) (lf 16711688377)) (node (lf 123710025195679) (lf 1130534359360454692) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506491) (lf 6494001599448057430048) (lf 3506491) (lf 3506491))) (node (node (lf 12953329823) (lf 1116998268757737512) (lf 12953329823) (lf 12953329823)) (node (lf 14161600707) (lf 1026943867054456918) (lf 14161600707) (lf 14161600707)) (node (lf 1108016365720617126) (lf 1103503967247908926) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3506539) (lf 7969849220534656024624) (lf 3506539) (lf 3506539))))) (node (node (node (node (lf 548899) (lf 3187075) (lf 7305793463174249873470) (lf 548899)) (node (lf 11476983971) (lf 125351037157416) (lf 11476983971) (lf 11476983971)) (node (lf 954873085387358340) (lf 14630600794) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7315742821) (lf 1103503968053215306) (lf 7315742821) (lf 7315742821))) (node (node (lf 94567664820356) (lf 1105972) (lf 94567664820356) (lf 94567664820356)) (node (lf 26941055131661) (lf 126455380754476) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449731147) (lf 1103475376589717516) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 8781397851398063046664) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537312389) (lf 85765396955164) (lf 10537312389) (lf 10537312389)) (node (lf 864788446912544912) (lf 1026920777310191670) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769431) (lf 1103512760656707606) (lf 66526963769431) (lf 66526963769431)) (node (lf 3277079) (lf 7453367388276404027404) (lf 3277079) (lf 3277079))) (node (node (lf 10805813389) (lf 900814488306286632) (lf 10805813389) (lf 10805813389)) (node (lf 35738356211759) (lf 1117002666804428872) (lf 35738356211759) (lf 35738356211759)) (node (lf 1013431976714764448) (lf 1130500274902138922) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3342663) (lf 828759099465662500) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483101701) (lf 1116978478555529244) (lf 8191327257303536304202) (lf 2483101701)) (node (lf 125905692565637) (lf 1117019159478976552) (lf 125905692565637) (lf 125905692565637)) (node (lf 8486430125394151096454) (lf 136354743648356) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911055) (lf 7231754255613330292744) (lf 16040911055) (lf 16040911055))) (node (node (lf 1695889) (lf 105560230330375) (lf 1695889) (lf 1695889)) (node (lf 103915728511117) (lf 109956934729780) (lf 103915728511117) (lf 103915728511117)) (node (lf 1843407) (lf 1130534357749841932) (lf 1843407) (lf 1843407)) (node (lf 1007675) (lf 972878683709308936) (lf 1007675) (lf 1007675))) (node (node (lf 10805764245) (lf 1026906483658752028) (lf 10805764245) (lf 10805764245)) (node (lf 34638307581975) (lf 7379562422871689527354) (lf 34638307581975) (lf 34638307581975)) (node (lf 16711950553) (lf 1130512368859136032) (lf 16711950553) (lf 16711950553)) (node (lf 3260711) (lf 7305793440084505690132) (lf 3260711) (lf 3260711))) (node (node (lf 2214846487) (lf 119852807651368) (lf 2214846487) (lf 2214846487)) (node (lf 864796144030826654) (lf 136352864600136) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 55531981545509) (lf 1103486374122078256) (lf 55531981545509) (lf 55531981545509)) (node (lf 3227993) (lf 7305703377987562766374) (lf 3227993) (lf 3227993)))) (node (node (node (lf 13221666949) (lf 126452897726504) (lf 13221666949) (lf 13221666949)) (node (lf 819750800901554310) (lf 9150404810258172526636) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119310502125765) (lf 1103473177297993736) (lf 119310502125765) (lf 119310502125765)) (node (lf 679987) (lf 6051207670890045292552) (lf 679987) (lf 679987))) (node (node (lf 10805715085) (lf 116554004594699) (lf 10805715085) (lf 10805715085)) (node (lf 4228243499) (lf 704564) (lf 4228243499) (lf 4228243499)) (node (lf 1744981) (lf 1103489670777962516) (lf 1744981) (lf 1744981)) (node (lf 3187075) (lf 8781623031379431981064) (lf 3187075) (lf 3187075))) (node (node (lf 12416458889) (lf 9150449837458353291292) (lf 12416458889) (lf 12416458889)) (node (lf 105015642742935) (lf 8265042170506912530496) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832853149) (lf 1103486373316771876) (lf 14832853149) (lf 14832853149)) (node (lf 3375413) (lf 972878684648833046) (lf 3375413) (lf 3375413))) (node (node (lf 1318945) (lf 954865381221548072) (lf 1318945) (lf 1318945)) (node (lf 869299194305052832) (lf 9150611997831264501844) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 108203214782563297027211302) (lf 138002266783818) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3514795) (lf 7969903258232626429990) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205152082650513412) (lf 94565113888779) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 25841543503907) (lf 116559775957036) (lf 25841543503907) (lf 25841543503907)) (node (lf 119860593516738) (lf 1103503963624030216) (lf 119860593516738) (lf 119860593516738)) (node (lf 1728691) (lf 7969714090555602108424) (lf 1728691) (lf 1728691))) (node (node (lf 1237139) (lf 1035951068658057312) (lf 1237139) (lf 1237139)) (node (lf 1450033) (lf 8264979114614571089974) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 1130496975025029142) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178765) (lf 6125057699778824273932) (lf 3178765) (lf 3178765))) (node (node (lf 12550660243) (lf 1116978477548617756) (lf 12550660243) (lf 12550660243)) (node (lf 11585104751532957909034) (lf 9150611986836148224064) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1008928926708908190) (lf 101166210785318) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309887) (lf 8191102054232423186464) (lf 3309887) (lf 3309887))) (node (node (lf 12953329821) (lf 1008916274136809512) (lf 12953329821) (lf 12953329821)) (node (lf 8338874188302428700867) (lf 15033172054) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 6913040425) (lf 1103492972534120516) (lf 6913040425) (lf 6913040425)) (node (lf 3260783) (lf 7969903263730184568880) (lf 3260783) (lf 3260783))))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 8191246185913173721150) (lf 1335429)) (node (lf 15235113123) (lf 704552) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276696404100) (lf 9150612004428334268512) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 7315693613) (lf 1103503968992739416) (lf 7315693613) (lf 7315693613))) (node (node (lf 253969) (lf 954863182198259723) (lf 253969) (lf 253969)) (node (lf 59926672416781) (lf 954863182198259764) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695947) (lf 101164466003980) (lf 1695947) (lf 1695947)) (node (lf 136356019617974) (lf 7969759126551875895304) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 954848892909928580) (lf 1008892084880736284) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 3959873587) (lf 119858981978166) (lf 3959873587) (lf 3959873587)) (node (lf 66526426865737) (lf 1103473178908606496) (lf 66526426865737) (lf 66526426865737)) (node (lf 3440925) (lf 7969669061156398088212) (lf 3440925) (lf 3440925))) (node (node (lf 14832345237) (lf 1008900880973791272) (lf 14832345237) (lf 14832345237)) (node (lf 11732412989545260630046) (lf 8486511190180933402696) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 7181492323) (lf 1130511270018580522) (lf 7181492323) (lf 7181492323)) (node (lf 3457357) (lf 882806693040783396) (lf 3457357) (lf 3457357)))) (node (node (node (lf 4630618117) (lf 94560953106443) (lf 4630618117) (lf 4630618117)) (node (lf 125355399856260) (lf 16643981352) (lf 125355399856260) (lf 125355399856260)) (node (lf 1646665) (lf 134700107522068) (lf 1646665) (lf 1646665)) (node (lf 1958065) (lf 8190984947447971807240) (lf 1958065) (lf 1958065))) (node (node (lf 1433759) (lf 954873081225707592) (lf 1433759) (lf 1433759)) (node (lf 6936768500368374268044) (lf 13422362676) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1843345) (lf 1130491477332590612) (lf 1843345) (lf 1843345)) (node (lf 208915397509228) (lf 8191210127429340741640) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10805764233) (lf 10469408796) (lf 10805764233) (lf 10805764233)) (node (lf 105015777091763) (lf 9150539925943575281722) (lf 105015777091763) (lf 105015777091763)) (node (lf 12765696389844703002698) (lf 1130522264463933472) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3195179) (lf 8191246162823429537812) (lf 3195179) (lf 3195179))) (node (node (lf 6375596055) (lf 136347495333928) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 1035944469373567060) (lf 175926223028272) (lf 175926223028272)) (node (lf 125909316706469) (lf 1130512369932877872) (lf 125909316706469) (lf 125909316706469)) (node (lf 3391835) (lf 891813892429758502) (lf 3391835) (lf 3391835)))) (node (node (node (lf 73735) (lf 1105960) (lf 73735) (lf 73735)) (node (lf 8486322024707295297670) (lf 9150449846254446313516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 1130500272620437512) (lf 119310502125705) (lf 119310502125705)) (node (lf 2007267) (lf 7305586267904576503816) (lf 2007267) (lf 2007267))) (node (node (lf 11879456905) (lf 1117009263874179083) (lf 11879456905) (lf 11879456905)) (node (lf 7449600047) (lf 14630469684) (lf 7449600047) (lf 7449600047)) (node (lf 12544308436063486623764) (lf 1103500665894404116) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3285391) (lf 6124985642184786214924) (lf 3285391) (lf 3285391))) (node (node (lf 828750302433935496) (lf 8486403079600620503068) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 9076653869361651925158) (lf 8486457142587358347328) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1008927827197329564) (lf 1103490771363348516) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3506485) (lf 8191210135125922136086) (lf 3506485) (lf 3506485))) (node (node (lf 53330676293661) (lf 12482723880) (lf 53330676293661) (lf 53330676293661)) (node (lf 4765294659) (lf 1117009263874359380) (lf 4765294659) (lf 4765294659)) (node (lf 135805726941383) (lf 138004682702958) (lf 135805726941383) (lf 135805726941383)) (node (lf 3539301) (lf 828759099868315690) (lf 3539301) (lf 3539301)))) (node (node (node (lf 900799099506311300) (lf 105557411659787) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 90068884478223274941366282) (lf 1116987273641639980) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 119860593516738) (lf 1103463281961631756) (lf 119860593516738) (lf 119860593516738)) (node (lf 958565) (lf 828752500516749320) (lf 958565) (lf 958565))) (node (node (lf 1728659) (lf 1117018059967332363) (lf 1728659) (lf 1728659)) (node (lf 35737416605713) (lf 7822284278442500816950) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641470535) (lf 138001058545686) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162383) (lf 828753600296828940) (lf 3162383) (lf 3162383))) (node (node (lf 102265185861778) (lf 8486511165991677591580) (lf 102265185861778) (lf 102265185861778)) (node (lf 12685107371) (lf 136352327729216) (lf 12685107371) (lf 12685107371)) (node (lf 53332690018337) (lf 1130507971215212582) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440961) (lf 891813892027105312) (lf 3440961) (lf 3440961))) (node (node (lf 123708011454621) (lf 1117002666804314152) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778593349) (lf 15301640278) (lf 6778593349) (lf 6778593349)) (node (lf 8121000009) (lf 1103503967650562116) (lf 8121000009) (lf 8121000009)) (node (lf 3482023) (lf 972881985465417790) (lf 3482023) (lf 3482023)))))) (node (node (node (node (node (lf 286725) (lf 3252619) (lf 999906881764573252) (lf 286725)) (node (lf 2617548835) (lf 1026937269984591912) (lf 2617548835) (lf 2617548835)) (node (lf 125907571876035) (lf 16643981398) (lf 125907571876035) (lf 125907571876035)) (node (lf 1621351947657871400) (lf 1103500669249847366) (lf 1621351947657871400) (lf 1621351947657871400))) (node (node (lf 1946296333) (lf 5771788299) (lf 1946296333) (lf 1946296333)) (node (lf 837765199746654370) (lf 8412724198492798189612) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 182526178574404) (lf 720652914447876108) (lf 182526178574404) (lf 182526178574404)) (node (lf 2007253) (lf 828753600028393480) (lf 2007253) (lf 2007253))) (node (node (lf 46732801187861) (lf 136347495776267) (lf 46732801187861) (lf 46732801187861)) (node (lf 106114751783085) (lf 109963377180726) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151174) (lf 1130512368188047382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326223) (lf 8191120057635816423436) (lf 3326223) (lf 3326223))) (node (node (lf 1286173) (lf 125354795368476) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 954873079279550536) (lf 12685107357) (lf 12685107357)) (node (lf 15101321437) (lf 1103492970520854566) (lf 15101321437) (lf 15101321437)) (node (lf 3178821) (lf 6494001601647080685604) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1335443) (lf 3383707) (lf 8191246189211708604484) (lf 1335443)) (node (lf 29140078370853) (lf 1117015860944044072) (lf 29140078370853) (lf 29140078370853)) (node (lf 98531217785703672605851654) (lf 15033253984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1957999) (lf 5460866824533992112136) (lf 1957999) (lf 1957999))) (node (node (lf 385055) (lf 900822184887795723) (lf 385055) (lf 385055)) (node (lf 11068532859376786243596) (lf 900825483422728244) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972619) (lf 1103492968776024076) (lf 14966972619) (lf 14966972619)) (node (lf 136905708437688) (lf 7453277314084833198088) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 10256777044239291965446) (lf 774704901304713244) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12550824083) (lf 8486529194683838267446) (lf 12550824083) (lf 12550824083)) (node (lf 123709622493385) (lf 1130500274231050272) (lf 123709622493385) (lf 123709622493385)) (node (lf 3211553) (lf 7305658332095684329492) (lf 3211553) (lf 3211553))) (node (node (lf 121506840682645) (lf 11543085096) (lf 121506840682645) (lf 121506840682645)) (node (lf 106115691372703) (lf 1026930673317609544) (lf 106115691372703) (lf 106115691372703)) (node (lf 15369789603) (lf 1103500667370799146) (lf 15369789603) (lf 15369789603)) (node (lf 3473749) (lf 8191246171619522560036) (lf 3473749) (lf 3473749)))) (node (node (node (lf 10000343173) (lf 105557411561483) (lf 10000343173) (lf 10000343173)) (node (lf 88858040197222780681601030) (lf 1026915279751774252) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 1130484879457419272) (lf 48933166964745) (lf 48933166964745)) (node (lf 974931) (lf 828743704423596040) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 1026930672914726923) (lf 1140957193) (lf 1140957193)) (node (lf 8707709976289488437388) (lf 116555346772020) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 6107619411) (lf 1130496974890811412) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 8191237149027105013768) (lf 2007261) (lf 2007261))) (node (node (lf 14564139159) (lf 8412535038512355262492) (lf 14564139159) (lf 14564139159)) (node (lf 135802505339063) (lf 119859250413626) (lf 135802505339063) (lf 135802505339063)) (node (lf 14832853195) (lf 1130494776941264932) (lf 14832853195) (lf 14832853195)) (node (lf 3506477) (lf 7969741119849947774998) (lf 3506477) (lf 3506477))) (node (node (lf 14966595743) (lf 954863182198259752) (lf 14966595743) (lf 14966595743)) (node (lf 106115691389105) (lf 119860995244116) (lf 106115691389105) (lf 106115691389105)) (node (lf 1099008066820014244) (lf 1130525564072607792) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3277151) (lf 7305766428382346068006) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1237127) (lf 900814492534374444) (lf 1237127) (lf 1237127)) (node (lf 3288670247) (lf 900814490588217388) (lf 3288670247) (lf 3288670247)) (node (lf 972888033719779464) (lf 1130511267736879112) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 2023635) (lf 6125039683181291503624) (lf 2023635) (lf 2023635))) (node (node (lf 1204243) (lf 126452897726550) (lf 1204243) (lf 1204243)) (node (lf 11745452199) (lf 125351439925300) (lf 11745452199) (lf 11745452199)) (node (lf 121510599237829) (lf 1103469879702585366) (lf 121510599237829) (lf 121510599237829)) (node (lf 3383707) (lf 7231790286609372577804) (lf 3383707) (lf 3383707))) (node (node (lf 972878685320413320) (lf 8412670146501176623132) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 12953526455) (lf 1116998268757917760) (lf 12953526455) (lf 12953526455)) (node (lf 105784551419033653416149022) (lf 1103503965503078436) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391803) (lf 8781623039076013375510) (lf 3391803) (lf 3391803))) (node (node (lf 10625756967207516225552) (lf 1008911876090232872) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 14161584323) (lf 119853881704534) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720846502) (lf 1130514569895690302) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359083) (lf 891813893100847152) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 1071965575314260038) (lf 548875)) (node (lf 11476967587) (lf 14227767336) (lf 11476967587) (lf 11476967587)) (node (lf 125907571875973) (lf 125358956118106) (lf 125907571875973) (lf 125907571875973)) (node (lf 109412288176133265261609002) (lf 1130534361642156102) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 95118293049477) (lf 7113965579) (lf 95118293049477) (lf 95118293049477)) (node (lf 102266259726498) (lf 1026915280154820652) (lf 102266259726498) (lf 102266259726498)) (node (lf 1695823) (lf 1130493675819008012) (lf 1695823) (lf 1695823)) (node (lf 8121147447) (lf 7453232278088559411208) (lf 8121147447) (lf 8121147447))) (node (node (lf 10537312403) (lf 16644104312) (lf 10537312403) (lf 10537312403)) (node (lf 12953460909) (lf 9150539923744552026166) (lf 12953460909) (lf 12953460909)) (node (lf 48934106603593) (lf 1130522263792844822) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162391) (lf 972878683977744396) (lf 3162391) (lf 3162391))) (node (node (lf 156132597465100) (lf 94561490010152) (lf 156132597465100) (lf 156132597465100)) (node (lf 864795044787617948) (lf 1026930672914841672) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 15101305049) (lf 1130525563401519142) (lf 15101305049) (lf 15101305049)) (node (lf 3227975) (lf 8191102056431446442020) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1089541) (lf 85770967367708) (lf 8191327255104513048646) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 1117018059967332392) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007083520195) (lf 126459138850916) (lf 127007083520195) (lf 127007083520195)) (node (lf 1648378493627121710) (lf 6124949611188743929864) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 1187975) (lf 12483354682) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 1116998268757737524) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040845519) (lf 1103503963892465676) (lf 16040845519) (lf 16040845519)) (node (lf 2056315) (lf 855785093397463048) (lf 2056315) (lf 2056315))) (node (node (lf 12282224791) (lf 9150359765465805717532) (lf 12282224791) (lf 12282224791)) (node (lf 11363716796102272647188) (lf 126456051843126) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14564368585) (lf 1103489671583268896) (lf 14564368585) (lf 14564368585)) (node (lf 3162407) (lf 882806691967041556) (lf 3162407) (lf 3162407))) (node (node (lf 121506572181645) (lf 109955995041832) (lf 121506572181645) (lf 121506572181645)) (node (lf 864796144299327662) (lf 126457259802696) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7315693667) (lf 1130534359763107882) (lf 7315693667) (lf 7315693667)) (node (lf 3424599) (lf 7453250308979743342630) (lf 3424599) (lf 3424599)))) (node (node (node (lf 11074117765) (lf 123154362794024) (lf 11074117765) (lf 11074117765)) (node (lf 88859811120685952352403462) (lf 7379517379178834346028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899512329) (lf 1130491476527284232) (lf 4899512329) (lf 4899512329)) (node (lf 1007667) (lf 7969660047360073564168) (lf 1007667) (lf 1007667))) (node (node (lf 3288473609) (lf 13422878792) (lf 3288473609) (lf 3288473609)) (node (lf 4228259887) (lf 123151745466420) (lf 4228259887) (lf 4228259887)) (node (lf 14698569923) (lf 138001058529300) (lf 14698569923) (lf 14698569923)) (node (lf 1810621) (lf 8781541966586139164680) (lf 1810621) (lf 1810621))) (node (node (lf 12416360585) (lf 9150422815860589019164) (lf 12416360585) (lf 12416360585)) (node (lf 105015642841255) (lf 126456320278586) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675210) (lf 1130500274499485732) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244337) (lf 7305703369191469744150) (lf 3244337) (lf 3244337))) (node (node (lf 12819095703) (lf 1035927976698888232) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 123159530176596) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449927719) (lf 134703329247300) (lf 7449927719) (lf 7449927719)) (node (lf 3408225) (lf 7453376409769309945894) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740061023700435124228) (lf 1008900880973791243) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 2751766537) (lf 8265096202707324796972) (lf 2751766537) (lf 2751766537)) (node (lf 7181393995) (lf 1130514566271811592) (lf 7181393995) (lf 7181393995)) (node (lf 2056371) (lf 7231844327605877866504) (lf 2056371) (lf 2056371))) (node (node (lf 1220755) (lf 704523) (lf 1220755) (lf 1220755)) (node (lf 16040452263) (lf 136347495776308) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406036) (lf 1103473178237517846) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3260681) (lf 8191020978444014092300) (lf 3260681) (lf 3260681))) (node (node (lf 12550643859) (lf 1008892084881113116) (lf 12550643859) (lf 12550643859)) (node (lf 136352328261814) (lf 8486511185782886891584) (lf 136352328261814) (lf 136352328261814)) (node (lf 123160269373646) (lf 1103475378334548006) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522875) (lf 828753601639006240) (lf 3522875) (lf 3522875))) (node (node (lf 15100813471) (lf 12885426216) (lf 15100813471) (lf 15100813471)) (node (lf 15235342531) (lf 1035951066443415638) (lf 15235342531) (lf 15235342531)) (node (lf 9076870067985174806694) (lf 1130525565012131902) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3539307) (lf 8781505959779352690736) (lf 3539307) (lf 3539307))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3219847) (lf 7969876249829001691198) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 126450683002920) (lf 12013854883) (lf 12013854883)) (node (lf 1026930679425286276) (lf 136354072559706) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 893035) (lf 1130525565817438282) (lf 893035) (lf 893035))) (node (node (lf 94568470151309) (lf 425995) (lf 94568470151309) (lf 94568470151309)) (node (lf 24741897609229) (lf 1116987273641803820) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1130496974353940492) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 6494019600652427411464) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295474325) (lf 819740897712603164) (lf 14295474325) (lf 14295474325)) (node (lf 1466419) (lf 1116992771199778870) (lf 1466419) (lf 1466419)) (node (lf 66526426882121) (lf 1130534358420930582) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293463) (lf 7969885229540465754124) (lf 3293463) (lf 3293463))) (node (node (lf 14832378013) (lf 954857684640038952) (lf 14832378013) (lf 14832378013)) (node (lf 34638576148527) (lf 13422477384) (lf 34638576148527) (lf 34638576148527)) (node (lf 1859683) (lf 134702523826218) (lf 1859683) (lf 1859683)) (node (lf 3162443) (lf 7305703376888051138596) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 1116978477548142603) (lf 4630585349) (lf 4630585349)) (node (lf 94569074278532) (lf 15435874344) (lf 94569074278532) (lf 94569074278532)) (node (lf 1035937878814244998) (lf 15435907174) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16040911023) (lf 7305541231908302716936) (lf 16040911023) (lf 16040911023))) (node (node (lf 1302663) (lf 12886007872) (lf 1302663) (lf 1302663)) (node (lf 130304007577741) (lf 1026930672914726964) (lf 130304007577741) (lf 130304007577741)) (node (lf 1843401) (lf 1103464382010146836) (lf 1843401) (lf 1843401)) (node (lf 2056411) (lf 999900281473581064) (lf 2056411) (lf 2056411))) (node (node (lf 10134659209) (lf 1035913683047710748) (lf 10134659209) (lf 10134659209)) (node (lf 11437512784544503578662) (lf 864793390150582330) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711885001) (lf 1103492970118201376) (lf 16711885001) (lf 16711885001)) (node (lf 3309863) (lf 7453367392674450538516) (lf 3309863) (lf 3309863))) (node (node (lf 4228128799) (lf 123151745187880) (lf 4228128799) (lf 4228128799)) (node (lf 860289795624386718) (lf 981901273039814740) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 7315693637) (lf 1130507971886301232) (lf 7315693637) (lf 7315693637)) (node (lf 3277145) (lf 8191147093527231856678) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221798021) (lf 136348502523944) (lf 13221798021) (lf 13221798021)) (node (lf 1035923583015338118) (lf 100067101294636) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 1130494775062216712) (lf 110514274869385) (lf 110514274869385)) (node (lf 111830139851395718072385586) (lf 6124994647185017716744) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456909) (lf 1008922873824018516) (lf 11879456909) (lf 11879456909)) (node (lf 7449468971) (lf 1008926169741606964) (lf 7449468971) (lf 7449468971)) (node (lf 46734814781461) (lf 1103490770289606676) (lf 46734814781461) (lf 46734814781461)) (node (lf 3195139) (lf 5534689831825006821388) (lf 3195139) (lf 3195139))) (node (node (lf 14563942537) (lf 105563585773596) (lf 14563942537) (lf 14563942537)) (node (lf 135802505322647) (lf 8486403099391829803072) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305045) (lf 1130507971080994852) (lf 15101305045) (lf 15101305045)) (node (lf 3391797) (lf 999900282413105174) (lf 3391797) (lf 3391797))) (node (node (lf 35736342749213) (lf 1035930175722176552) (lf 35736342749213) (lf 35736342749213)) (node (lf 869299194036617376) (lf 125358553464916) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143526599) (lf 134704671424600) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424613) (lf 8781559997477323096102) (lf 3424613) (lf 3424613)))) (node (node (node (lf 9740205152083120300038) (lf 1116987273641295883) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 58827026571307) (lf 1008900880974135340) (lf 58827026571307) (lf 58827026571307)) (node (lf 13826089154) (lf 1130525561388253192) (lf 13826089154) (lf 13826089154)) (node (lf 9224480056518695862450) (lf 8191075019440519381000) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12013723795) (lf 15033491552) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 9150422830154240180278) (lf 35737416622125) (lf 35737416622125)) (node (lf 52232775721031) (lf 1103478675795738646) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 828752500785184780) (lf 3195149) (lf 3195149))) (node (node (lf 14698143891) (lf 10469687324) (lf 14698143891) (lf 14698143891)) (node (lf 1414197357364863026) (lf 125357211287616) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 123160269275294) (lf 134702523793446) (lf 123160269275294) (lf 123160269275294)) (node (lf 3350935) (lf 7305676353091263610912) (lf 3350935) (lf 3350935))) (node (node (lf 15100813469) (lf 1026930672914726952) (lf 15100813469) (lf 15100813469)) (node (lf 1613893) (lf 1035953265466703958) (lf 1613893) (lf 1613893)) (node (lf 8121016393) (lf 1130514570298343492) (lf 8121016393) (lf 8121016393)) (node (lf 3285391) (lf 882809992917844030) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3441021) (lf 8781541996272953114686) (lf 1597573)) (node (lf 8338730055520019054755) (lf 119853881704488) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 125359358771296) (lf 1630279) (lf 1630279)) (node (lf 892973) (lf 1130525566756962392) (lf 892973) (lf 892973))) (node (node (lf 385041) (lf 100064618528822) (lf 385041) (lf 385041)) (node (lf 59926403915789) (lf 100061329932340) (lf 59926403915789) (lf 59926403915789)) (node (lf 1695943) (lf 1103486371706159116) (lf 1695943) (lf 1695943)) (node (lf 2039929) (lf 828759097586614280) (lf 2039929) (lf 2039929))) (node (node (lf 1237015) (lf 1026906483658653724) (lf 1237015) (lf 1237015)) (node (lf 12550856883) (lf 8412724203990356328502) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769417) (lf 1130494776672829472) (lf 66526963769417) (lf 66526963769417)) (node (lf 3473693) (lf 7010501419716539875348) (lf 3473693) (lf 3473693))) (node (node (lf 12684861581) (lf 1026915279751708712) (lf 12684861581) (lf 12684861581)) (node (lf 106115691405495) (lf 1008916274808094792) (lf 106115691405495) (lf 106115691405495)) (node (lf 6913024067) (lf 1103490771766001706) (lf 6913024067) (lf 6913024067)) (node (lf 3490125) (lf 891813892295540772) (lf 3490125) (lf 3490125)))) (node (node (node (lf 2483200005) (lf 3489988615) (lf 2483200005) (lf 2483200005)) (node (lf 125355869642884) (lf 819749693805723692) (lf 125355869642884) (lf 125355869642884)) (node (lf 48933166964805) (lf 138001460928574) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941681) (lf 5534689829625983565832) (lf 1941681) (lf 1941681))) (node (node (lf 1695903) (lf 109960223178824) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486564) (lf 116554004594740) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123159128375440) (lf 1103472078591655956) (lf 123159128375440) (lf 123159128375440)) (node (lf 2056429) (lf 8781505937789120135176) (lf 2056429) (lf 2056429))) (node (node (lf 12416458903) (lf 6863008536317934354460) (lf 12416458903) (lf 12416458903)) (node (lf 101717107957927) (lf 116560715481146) (lf 101717107957927) (lf 101717107957927)) (node (lf 1558312547588464722) (lf 1103503965234642976) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3244331) (lf 7305631311597431685142) (lf 3244331) (lf 3244331))) (node (node (lf 6375858207) (lf 426024) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 1117009263874195540) (lf 175926223028256) (lf 175926223028256)) (node (lf 1099008066820260036) (lf 1130514568956166192) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3440987) (lf 909828290939273254) (lf 3440987) (lf 3440987)))) (node (node (node (lf 188423) (lf 327691) (lf 188423) (lf 188423)) (node (lf 26940786663461) (lf 105564659515436) (lf 26940786663461) (lf 26940786663461)) (node (lf 14564270277) (lf 134702523547656) (lf 14564270277) (lf 14564270277)) (node (lf 2007251) (lf 7969669054559328321544) (lf 2007251) (lf 2007251))) (node (node (lf 1187977) (lf 14228185172) (lf 1187977) (lf 1187977)) (node (lf 11879702699) (lf 1026943867054456884) (lf 11879702699) (lf 11879702699)) (node (lf 12544308434414017740820) (lf 1103503964429336596) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3318163) (lf 6272559594774731063308) (lf 3318163) (lf 3318163))) (node (node (lf 972865490509791368) (lf 9150485866255372320796) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 9076653869361651925142) (lf 9150539929242110165056) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826911) (lf 1130512369127571492) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 7969885235038023893014) (lf 3522869) (lf 3522869))) (node (node (lf 53330676293649) (lf 900825483422728232) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033730115) (lf 14227947604) (lf 5033730115) (lf 5033730115)) (node (lf 135805726941351) (lf 1103489673596534846) (lf 135805726941351) (lf 135805726941351)) (node (lf 3457383) (lf 855785095679164458) (lf 3457383) (lf 3457383)))) (node (node (node (lf 106507) (lf 109960223064116) (lf 106507) (lf 106507)) (node (lf 90068884532267570048622602) (lf 11543429164) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7315480645) (lf 1130484879725854732) (lf 7315480645) (lf 7315480645)) (node (lf 958549) (lf 7453223270889304653832) (lf 958549) (lf 958549))) (node (node (lf 1220629) (lf 15301927012) (lf 1220629) (lf 1220629)) (node (lf 91880723694654925561987088) (lf 8486367065097252634678) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232641470487) (lf 1103486372377247766) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211535) (lf 7305658327697637818380) (lf 3211535) (lf 3211535))) (node (node (lf 119857371906194) (lf 123155772080156) (lf 119857371906194) (lf 119857371906194)) (node (lf 12819325099) (lf 954873077937373256) (lf 12819325099) (lf 12819325099)) (node (lf 193520556818520) (lf 1103489671985922086) (lf 193520556818520) (lf 193520556818520)) (node (lf 3473729) (lf 7305766425083811184672) (lf 3473729) (lf 3473729))) (node (node (lf 12953329809) (lf 13422362664) (lf 12953329809) (lf 12953329809)) (node (lf 55531042054213) (lf 126450951569494) (lf 55531042054213) (lf 55531042054213)) (node (lf 8120999977) (lf 1130525565414785092) (lf 8120999977) (lf 8120999977)) (node (lf 3359091) (lf 999903583229689918) (lf 3359091) (lf 3359091)))))))
set_option maxRecDepth 524288 in
private def p37887 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18489d913907621ae48878dc905c60aac6d7808105a6445488983b707660ccc1e382470e66201c87987010186123c0565113876244ec1558daf05a6020403086b903a6389487a80ad0e021b6439991030666444a88ac3b12276443c6e482ab0ea219ac337821f0796350c89c80cd18f601140e59114a227444c1d746dd8dba1c54091511580ca0b8c35c866f0cda19ac33183b70766030c1e3849d093e41841b083f5025a420a887c75107621b0c35f86b905ea0afc17491228ea3072c89d8751030e013c89c8092a20344543974751a2761d446a190dd832a447a3a8d13b07620acc6e486b7220a034489e80c105da364c030875118f643741998ddd068a056c68b8e23221e048c38786d50e4a078c2bd857d2201437689e82ed1b260184060913b07620acc6e480d1220a0abc6d782cb01021ae435b83af0772078439286d50dfa02b487a90fe8ea344ec1d882af1b5e44f41768d930566372416586b921ba0ebc1dc8750a1bb44ec1d882b31b9209941578daf04160b2c199911d21b9423617f908d048d44fe40a872ea27b075489d83b105661b0c35c83b707660d9c1ec513b83960ec489a82e30d72444c1d95123a2460a3a89ac6c30d7e1ae416182c705d244d289cc3b10d861afc35c80b101660ecc18680d9058644de1639135841e0a3a899c8150f1544c640b86fe8797071435c82e307960eca1d8c3b11bb944be39281e2a25b1ae41d980c30772123c895c1e1225302b487b8724a23f1ae435b8180a1e719bc331806700d20d8487943b18d72447c1d88dc9078e0ecc893c0b10629449636a86e900dd444635c81c507920eca1d8d1111b5e0ec41498d6d052a32d402782372247009c890c1cb21c51d4613280d1220a078439586dd0ea20c1288fd1111b5e0ec41718dc9052635b414a8cb5017a447a88ec061048e1cbc36a86e9019e441488e800500dd447e0278237004e438a88ec06104ca048c123911b8e2a1fdc39a5119824601bc88bc70f222b2054374470b902e1c2a1d8d1171bba0f1c6e481cb134e0ec435c82391ada097c6c9911506860eda88bc1cb0d720ecc88ac9a707620bb41718d931b92097c11c8d6ca2270f1c6ee51118d72441a887c0e721c5443636f8736a2171cdc05686df0e09442635c86b721f9441e174828a847308e400e823ea20b06cc35c86b7036a43f468b51038416091a880c5751c4943fe2bc8e24a1bb437468b50fd81ea061287dc2ff21f302b43a590f7902a1bf287ac6b7092e124c70790911c3543ce35c80b701720eda1d8c6bf07620b8c32043b187621ae4878c1cb076d43be5418d6ca1db02c405983b6a1bf01a41768a83841a095253cc06905da083412b4a6187b20eca1d8ca790d7e1adc335865b0b8216fc541845f20ca29841d88a669507015c876866b0cc61124707906321be179a53cc6bf0cd6198c32d8e2314f22a0c2e085bf0d4a015c534845121db418463d50eb80d60f8c21b50e9803e439e0158236a1cb012c830481990321af2541c6bf0d6e19ac331865b0b7e1a942038a97150611ec1d84a79a1ba29e2871c6b90d6e061253cd0df1c4619ac3318d170bce1adc53c84f909f6389470781d321c312ac2bc4a7994f217e44cc50df8686377286ec3451bb90ec62378e1a875f0ec405e83ae8dcf1ae41788639017e0eca370c3770eca1d9c37386e10eaa1d8c1958263066d42c68588764a1b7085c10c8676a1b309147a350d78a624356341836d0d51434e341852d0d491b963728810a1a31a1c36850cf81fe057a3abc81d0ead43360718202a1971a64864c68306d61a9a863c6910846141a862c6990d060dac35450b583a642ec1d945838d7a160c85a881aa1871f4c3728781077d430683e802ca17f1b9c3bc50bd8ef21d864138760a17703042bb50b98a6e429285bc7a3216b20743e750b383ba0efa858c8270ea941fe19687598d7a41fc3ac46a18cf61a82857c319048a0cda401c8030cad42b638e87a5901e1e923ddc7bb104e1c6a855c7a12153209c3dd50a78d9a0f52852c6830d49428e28387a10f5b209c3d650a1901e1d62189c3130616030a84fc38b0da142761748286a1370b9c14450998afe203440787d0a12f1a142df86cb09d9425633f850f0986136a849c01b00521052848c4a507d611f2000c00700020b34124908f8602423639788150e95422e1c486d0a11301ac21950878f2242163fb8714a10702ec01650818d7a1f5c83fc80f103d41f610882130ced41ee03584a5086541e603586a50d2e10ea83bc4af018541d60e385708d571a5c355507380520472838c0af016e080a356c6830d5941be05e8202a0db1ae45a8506b80ca037403e50698b221b42833c5870da141961f28474a0c7127c2b9c06b08a60f8c21a456f8ae602fc2b7506180ca037c230807ca0bf071c2c684a10ae94176032849f08b610d223ac49d08e9416e24f845b086540f635e83bd103620743bd46e3903e1b8c3ac881b0dc2202c81e5059871a1b4282bc6b308de185c82ac53d20a71af43dd9051904e2062827c215050d4136359861f20970a8c824c6bd0e8a1ff441050478d6611bc2a144b9896212e4061504581fa05fa821c6710cce17ac2f282ef04a9410633d868f0d41132e26584cd005940fe33d903d8d421924195503b8d6a0c741c98374a0730854173825ca06f1acc2b084c70a79) (ReplayFast.packedGroup 6 0x1ae45a88af106d630ec884866f0cc6472c1b2831b0d02242c35b8c150cb619ac35f91c706561d7c3c287ab0c0617e42ff8bb3186e30cc12885c10b7e0fdc02b840b080e2f7c01684c501de473426d51c794762bc432d866b0d7e471a8e6c50b02bd472e35783910686072c8c4919904d609841718d72a38b4424337866302ba46941af4767903a1d9a8dcc05d019a06d40f0812322861ca28bcc50b0b2912c635b856f096215e23dec6c10f7941b6035849f07c610ca61fc0d705660c5259bc123002209f2551c0d7056645e2370c80d0ef90e5e10a82e7051d079651d86e120da0e5c8e28b3122121b0c8dc8b37072207541ea890b03ca2a8c6788db3239a33b2551d10903ca30fc05886c323722cdc1c881d507aa1b0435b86b92396060c0d88aa30d8646e459b839103aa0f548e7c04f056602528e5c0b1221232e400d81691546262c0c48c830566024261fd10903ca1b0c8dc8b37072207541ea890b21c6009c6c68cf1187e2a8e1318cec83cb1b0c8dc8b37072207541ea890b066a07948718027154636361708254954707545788c3f2396351a484c6bd1016207440d41e5866a075448586c30d821adc35c80bd03ca06c44c58183004e09546618189192507960e680b122121adc35c81e50306006c04941e5866a242448686c323722cdc1c881d507a606dc0c38aa3198636346c780e902b6315c06681e103ca1ca48a1812495471b0c8dc8b37072207541ea83d31216196c33586bf1b660db461d85ff15454716370890b23722cdc1c88a3b0d862cc48e283d5221233a419a8d1f1b66346c8e6caf12397089c1878a98a38b1b848dc8b370d6e1ae48e25129803601142b2c1b103050e5e37086b70d7203bc0c190e3032607348e541e58d6e0e5c60a85610aca44a40f251cb8d8646e459b839107a61b0435b811706da054c2ca8c1517be30ec6028c270a22158470f4d8d8d8216546788d1f1b1e363427c857d17e147263618149029e0f4a372c6e50f5136ce1708a828dc31b8483647798d861b0405e80b103821de418a46e18dc22cc261fc6b70d7206140c086c30d82009c00d80ef0ef208da3dec57d09f2157c2ca8bf08ef30acc0d84765903a1ef2370c31d14761abc3b28c3b0cf61a3c3708af08ecb0c7457886810ef22dec51d86af0d720ddc3b288270eaa0db46e681cb076e0bb41718af11af636cc12f832a8ef328ec32d866b0d5e1afc35c83b9075e30fc3bc831d06ee1d94413875515e20cac8e3c22104562a8e2e08c328ef31ae41dc83af147630fc3578aa306360ddc3b288270eaa1de4195826d077947160e081f503012036407880ca3871c1405651c1a21234028dfc3cb226946f625085788f4720743d151bb8d020c6c19651b9877246e48364b378d722cdc8dccb3107262dea85fc3bd217e1d928dbc31b065546d635c828d0516009c05e90e28dc71b8c35e51b383824372884c1c9221146be35b86b9235d46c635b86b9006200cc6508cd3235f03bc0cc8182a303269c17a91472302099c6bd51ad8946030a8d5c2cb059a35c28d4c4af0ae9463e24b8493231d469e1358d46a34b03bc8905181a3020bc40e591998d7246628c4c6812311468e35c836d06d60eba8ccc3b706ce0eca8c9cd39036a342a8c4c31b231144c60d98d23036a442467a473d84fa02b4898873c8e77205439d518185ea4602647d199191e325a36cc6b71b4a42446d046d580c20b4405687010db21ccc37e86d50e961ae48c99102a343082c2e9824ea33f201c399519d824633d28cdc0cf0196310a8ccc299052a352a8cbc7290ddb201c37651958d6e31bc8488c6aa2ff0184132917ea3270ccc1d783b90609464635b84950932463e6c490911b09463602f80ad228204a28c5c6b70a0615e46c75189865642c41bb5187904e1d928c2c0bf076d460e06880cf189d452e39e914b0601460635f8640991f0a4c647517f806601ba888c6b90cde198c0e2911106c20eda8becd890ba638128bdc8170ded43e687c8300a0a3195c35e90510ffd45e60278090a2ef1cc48bac8170e7944f689e8732a2e701848b251719b1231bc8b280cf211d45be24e91628e5f125424c8e048dbf1cbc39b86d50dbe1ba43c9911ca2db1c04056516b815a1bf438086d50db21ba43c7911da23a01ca8b4c8070f1d459e39b87c90f2545961058248a2c71adc23c51619b7a457e1f085030859457635b8578a2b7009c147515985d20a3a8abd0dd1a4d455635b84950932454e6df90911b7945363898122a28f451c17686c30d7245341ec915183960eca8a6c2ed0d7207148a683b2a29f01bc0028122a29b07d488f514b902e1d328a4c49d0185451e17686b9068643c28a2d14101591b7636e80aca287201c38951418e2644f640387008dbb1b74381513b8cd6198c89cc49f0bc9448e056870506061d4e36f8752a23b00242135115902a1c3a889c05f006a033487bc06f21e702b487b86e89bbb0bb4034834304a9298636186b9016203545304d5b81b202523a8cd5b18a6110c6af43b18d861afc35c83b10ea242341768ddd057e08541474ddda11a43cc6ee510f87720782882d1330e4943ce35c83c706860eba846c7511ada364c13187511ada364c103806107620a4436186bf0d7243cc04e80a7036644146a183cb1b920afc17483b707660ccc1dc908ca1e71d446b68d93040e)) (q (ReplayFast.packedGroup 6 0x6cc05880bd00ba1adc35c8def1a8236ac066808105aa0e5405686fd0e02205440386f50e4a1c4c121812307720eec073800501d2371c0c18ce1062a061c8d78291011632c21cac1cd1b0245bc70b41218e0a02940e081cd039606cc05f80bd016e017435b8333072a363c6f78d41239603346d5808105aa1de46b4803504121c3c889806f0dd220543c586d31b02385c848847d1c1600ac1ed83e504ba005c6ff85c90242110c2144d81817e02f424884951c1638946a3c5e10c711c3e1ca81cd066602946c7877904de35a21cac0a50382072c0d980bf017a017435b86b90e1e46cc6be8d1f19da357c6a58d71236a0a3c14880270056083c0c1847d1a8e061c6c48083072a205c37b808b192647cc6b983bb059e09ac87d43958dfe1c9c056839503c1352e0528d5f19da072c6be91b30d5e06cc02e808105aa02b437e8701102a201c374878f1a9636243058d9300de09c431e8d729abf00c40198c93235e330a6abc05d006e113c0384d4b814a33b438280bf00ba1adc848847d1b0a0f6c1f28503084a110c6c04ced8d6e463a387c0bf017a1adc3878a838926126c24b90f50c72178423c8e048e1f07040e5805d0e1e1e2c40a86e9150600d46768d4b1a5933b654180350e1e1e2c40a86e92396070402e8ced1a46352e066826f00dd346e16e8dae99db2a0c387878f100e1c0435781c103660174036808105aa02b406691831a4e33b4680c60b0c7a350a541c70f0f1e201c38083330382072c0d9805d0ef2352c6ab8d1b01020b5406680ac8ea30eec182470f86661c1405e80b70e1e340454180bf00ba01b435b8d63212211f46af83db07ca140c3a884249a97472c3bc8d4a9a031c3c676d1cb06661c140e081cb036602fc05e80b70d6e0954015847d1a72379c6d2808105aa33b2387d1cb06661c1435781c1039606cc041870f0c16366469182dd0ef2352c676c26f22251de605e80b715051c3e1998705017a02dc02e870f0ef233b42e4915f1a0217845418d5e9a030ccc05e80b721dd33b605f80bd016e097431c820d1ad91de604191cb0e0a07040e581b3017e02f467686390106472c02e85c922be17846f28d350ef23682676cdf11a8636bc3bcc2d522251c3e05e80b700ba095412d820d0b92457c387826f1ad91c3e2f0826f1abd1c1688481cd1a261c3c0e58d01014a33c48e58cf505aa070467480cd0366017404080ad0e0a1f243fc8701100e1e3c37e88150dd21abc05f80bd016e1adc3bc8ced1a2e182c685847d005618c42e4825699db02fc05e805d0c7217842e48d07089244723bcd1090ef209c467c4779a2120734689870f039634040528cf1239633d416a81c119d203340d9805d010202b438287c90ff202f405b826f19da083412b85c90c621de28fdc0cd2306349a88cc05d229e1f2439b82470022001c88c514f80ba1bc438b914e8483126c87a40a584d2029488481cb0cde198c120836513a544f689e824c99431adc58e4c838e561c540d9805d0d6e1ae4091812701ce15840c1818703c52a8e3fb8772848706cc02e86b70d72048c0f080e723f5029612182690149090e0e081cb221201743618ce91a02033416c824307aa443c13283bb117244240e08ce9039634041dd81cd1a261c3c0d980ad0dfa20543a583048ef318f468b4243a2121de46418031039a344c38781cb1a020b640e08ce9019a06cc02e80bd194202b437f88170dae1bf440a87250dd21bd435780b10d6e1ae403782431546060c0c381e101160ee48b1c29106292a8e88480bf0d6e00a4073847d002e11b46854779a2120734689870f0396340416c81c119d203340d9805d017a328405686fd102a1c9437491af197200cc037826119da1de45514ca1810201fc67a91f319051c3e35b8493092e342c8488d06814b07040e580bd00ba1adc35c8335236234b4066806f0dd21bac40a88170dfa1c3c37b9163014a0b341698db71b3246d48f9828f05223284013808b23f7061c0c151638396070469680cd039a37bc0d9805d0d6e458c66980e9024a140c6f290911bce020c24980aca2c7072c0e08d2d019a07346f781b3017e01748d78ca100fe02b424991631bcd443e6db833519f11de60c381c1221206cc6768ce9221e1de28fcc1b3016202f436186bf058a346c8878314a3ef1ae417190f0a3eb083c16147958eee1e528f9c6b905560a2a8f8c04f055e47be1078236a3db1bfc05651b3819a031c68f91b3192547ae074910919e147a637083c29bbb08346ee51e780ba031c04580710dda1be28f2c4c70ac214fa8f1c561183d476607091d8a3c31ae48ee51df80d236ca8eec1cb23b70b8c1d951d98382438c0108027221219bc33183cb23b20d9213dc08104f5476617080c304ae44ee31a913aa3af1b0c36086b70d720b8418a80b101ae06048ead0e301de06c28e3c2fb078544e636186c10d6e1ae400d8053009e060c6a7c185038206c2357caf1238e0704871802721ba242c35c8b5123aa44240f28d4f15321b0c337866b0cc61abc35f918907220d948e582c301c20b8406182570c6a44e26a7c1c121c6006c01390dd221219bc3318291236a08dc6478d4f079603841af836506ce0b8418a51d5947608848e381c121c6437401391d315e2089c54c51d38d861afc35c91d1858e0b148e6c2df051d472e35c8396a38f28ec0f2806d238a) (q (ReplayFast.packedGroup 6 0x1ba436b87130e6644e4665910399e2462c0924ccb8d6e1ae4052818501de039c884805d0416005c0198ccb1972099419a9102a2731adc35c80a5030a03bc6ca8cc722fe35c2661c41f0cd6198c89c4cb19962330c6ca4daf8d5e029435b86b90c7a36bc6f8818500524534305847588ea379a8a6cdaf22b60b7c6cc4daf814a45346d782e1244936be8a680a50d6e1ae46d7847d005206126d7d2270c7a320c8a680a50d6e19bc3319109244a0d942bc82df0d724424357922d196a325c36c8d891a160cd457c82790612295a64bc6b70d7202940c280e722121abc02e8083092a182c6b88cf5066a048c38a87f70e0602b406680c71a46437464b4cb5a45a1adc35c80a5030a039c884805d1b5e3894917808104821c543fb8703196a02b2913d14d014a1adc2bc914d014a1adc913847d0052438a913c6630c7a19ac20f85ef1906453435780a50cde1cbc884922506ca0b7c91a8081244e182c8be8e172482342a913c6b70d7202940c280e7221248b468b90f51b260cd48c68cb5819a031c65a52258d861b0435b86b92465453635780a5018248948e59245229a489a922c0c1017618f435b86b9014a061401382570cd6198c20f85e4a48702048c6523799ea46e469152258942030435780a50d6e1ae491b9227030a009c147914da44a182c8a6849f1c0948de06080a5229a48da920c503180548de916863d1906030435780a50d6e19bc33186b9221206141b2802701ce0a3c8a080cd018e48d465a860b1a72437465452358cc619ac20f85ef246e48d291fc3350db9450624786af00ba450404080ad0e02201c389922f0c16362491c8d0aa45f017468b92391b25450624780c100ba48bc6b88cf501060cd40569141233948f60dd8d171a1648ee3058cf4a4730cd40914cb59a86437465a52379b5e174c6b852359ae233d419a8b2ea467447c0c2802101de030c06b80e1036148c689986e8a2b7029435b86b922b63662917c0a50d6e1ae46d2915ba2b60612916c1bb037e4424689522b9b7e124c6e34a838af237ba3c5ca830f15279636186b71be236bc71291cb20be364c1ea8d4304ca0eec4f25155a2aa37228a9c6b722a548a66e3850319f148263ca8424a11b320c904908ca35746ac1698d72a44f128c24f8e0ea44b127c6d04d2787c2349a911c503024944f689e80aca4430b4c881521f81ca48723c6c78d0f33205c3cc521d85be030a90dc05d015a1bf440a86e900e6001c5b552198622030a90bc02908f54856056914102491e3e05686fd0e02205440386e90f1e01c40048424a4271adc908d05f1a59483e1aa83b6a41b0b8c8a6520b8d6e11f2904c2d105b635ca903c06905c2030a6a3c2ef1a8d481602e85c904d22daa901c4a1240302948ae51ff866a44628fec2cf05b235ca8fdc4af0af147e619a918ca3e70b7c8f951eb893a11e28a6c6b7093a03948a6847c9be30ec46f851b38f921fe431851b18b9a18c236ac2650da9340606784911a01326606780c71931463e06784970ba2340288ed11d015945ae1328b6aa29b009406151458526460289cc5eb0c71447638086ed00e5442e2c984bea1eb38942818d16a1df116425f4d858e0e02b26a5cd17092a342a693c60b08e5346e16a8d1a9a3f0ccc12a4d0184e2112402e916a8e5f1cbc70784911c35338637e80ac998732c41678d9899431adc24984971bce42446f24c8399060b6c16e8d7c9907364c16c8df096d7442c1244801903a200432b4a838d6e1ae46508393168d1e2e35b8b6a8ee70f8c27484148e1f0174130803500dd1c1618783d4872b1bb43a742438af612fa090c0cd04ca0b3488c40a5836602fc05e86b70cde198c35c9109039607340e080a50e0a04841218365236635f46c78d1f1abe352c6b891b5051e0a44013802b030611f40c38d8901060e541dd8ca11ae6320c8f987f719261bec04543959abe46cc0f091b90e5647ac3fb8cc30df646bc0458c92848702fc05e86b723960e543698a8304851b4e040808304ef45bc6d24243a396048438281c1039606cc02e82771b32348c06686d3015a1c041218807000a4532369d1cb05ba0b3c6d7863d1b29090e38281c12396348c06681cb1b320e5409081b3016202f402e86b70d721bf43808815100e1bd439287130246090c07383b90776060c6ca8187062a1e2c148808a84ef1b4c0908705039606cc02e8277000a46c409182d5228909de369839502421c140e581b3017e02f405b805d0d6e1ae413b8183004e00a4073847d02461c543fb87030f2202b416a82d704ae379c6f885c90bc2457c6f246d3838201b406691830e1e349a13bc1c100da09dc8fd81cb04ee32c40c3839502421abc0d9805d015a1c0c3c587f70da61dcc14a8279073a36da658c2d5059636da13bc395039606cc02e82770e1e1e2c05682d505ae18f46f8478b82421c140e081cb221206cc02e86b70cde198c37e87010e06205440387f70dd21c4c0378071024603a43c58c83163a0d7c1b58c898c06305a3c5cc89235e32f2387c6af038203348b78d011a7109de0c391cb0d5e07040d9805d010a031c369829104ee0a5c05686fd102a1c948fc820d227208da369c0c7072a048438281cb036602fc05b805d0116479c37c86f7087a201c40b87130dfe049c056850305aa0b5c6f28df10bc210e21cad1cb02421c140e081cd0396) (ReplayFast.packedGroup 6 0x11bc58e4d178386030a672c02b0835330e106823c9803173427d8a1717ee17fc6004cb5895a351a64cc2eb0c71325e032804900f9324e3058e24991f1b0c35f86b9226e0a2a541c7030159279663181551b991b6607286af893e030a314c4c720ad17be07284758942030a219c3351b250906237878a814b1ae405282410db2090405286b70d7210cc8848185005211f406084a707660edc88883b9066617ba219c241014a1adc35c8185004e456435b86b9014a061400d8027221210cc12086af0c520ec4399847521ba44d48c08237191d11d623a86af2262182c8c946298482029488486b70d720bc41d983b722220ee419991fb0bdf1adc35c80a5030a039c88f8187221211d42f791b9037a35022f7cce90372344a23ac2410c52279423a9147048218a44f28475014a1ae417683b706aa0ccc1d983b923961adc1e5911f030a17bc912818701ce12a491b82d70761279612080a5241a326223ac629014a1adc35c8433030a00a423e80c1091e12a484684748c53090431480a50d721b6617683b706860ecc361911f0db21cde0fa83d88db31ae40528241076e01b41e591c48bdf1adc35c80a5030a039c013911f030e090417683b706aa0ccc1d983b9239601a402e83cb244a48dc05a848f010244b405685ef19d118a6120866f0cc618a48848c990dab47848fb83c706c118a612080a50d6e19bc33186b90c520b241d983b707720ccc884911f030a44441b08187004e039c1e3828f235648da314c241014a1adc35c8185004e456436a843304821abc02e806d0d721cdc1d88733093212548c886290db209944ee827922e11cde36a848f0d6e1ae405281850042447c12091a505e2462a36ac24108ea0ba436a80810106369236ac6af0866090423a82e905e21ccc1d8805d015a1bf440a86e92272182c36a8d8888eb1adc35c80a5030a039c013911f030e4424120805d07660edc888828f07720ccc91b8081015a1bf43808815100e1c9438981e1024633a2219c241014a19bc33186b905c60ecc1db83c722120d82120c0a50d6e1ae41208185005211d412091c10d6e1ae4052818501ce00840138daf19321abc04184331afa472c6cc8cb10c1637c4177873711d206f40da92111bdd23a602e85ef01591cde24784911a8e37922f7c05d0e02201c3898d1f024510ce12091c1086606f40da92131bdd10ce6d782411b6e1adc35c80a5030a03bc6698c9922fe1ba440a86fd059a020c02e80ad091e124c541424184821adc05286b9242e0612120c6af0e6e23a48e59109247a1cdc47491cb0d6e1ae4052818501de039c01480271b5e32648848d1b0bde01744f28e051a16336c6d28033010210cc056848f048215e470b443380d2017437e8701102a201c374871300e2048c21e83330865279639b88e923961adc35c80a5030a03bc0738029004e36bc64c91090d5e1ccc68d85ef00ba020c4f280ad091e124c24a90fe93cb1abc8e5806900ba1bf43808815100e1ba438989e50c163684663919d00660ccc038843d08670954060843293cb1bf440a86e900ba3394019827100dd23a62f780a50d6e442447481bb245a438468348e99b5e1cdc2f78c8319324424474914d22a523a639b8c831b5e442464c86b70d7202940c2802701ce330c3578c9704e623a48aa8493092a11c44f248e9a36a0a4404186b70d7202940c280e7223e061c64c910900ba02b437e8701102a201c37a86e90e2632d44748d5f0116324c03782af234d23a604188e8996b017467c92391ae5325e64b92011969332e14883008bdf1cdc6d786af0bde472c8848c99247a346c9018cca99eb0eec0f04ccb8d6e1ae4052818501ce442420f872f0d5e01746658083015a1c04403871319da33d430590f5024933d602e92231b5533b691d8d16999701746d28d0b1c2e020428192148e6736fc6ca860b1b9117be2f7922d0942332a2f7cdaf0e6e320c35b86b9014a061407380272212326466185790e6e320c6d7910919321adc35c80a5030a009c0738cc3083e1cbc02e85ef015a1c04403871322061cdc6d78c83221217bc35b86b9014a0614073866f0cc60d9464c841f0e5e1ccc67691b511d30a4467a45ef8cc6107c33585ef0106386c6858e1722fa140c4744cf584ca017487c4ced9b7e443c67c922901064632399d10919321adc35c80a5030a009c0738cc3083e1cbc02e8733246a32d46df8081041645f48b54cc38d72030414791408e6f029435b86b909461cdc03482ef223e061406180ef22ad1cde2518ccb0946029435b85791b5e128c052911f19321adc35c8185004203bc91382eb23fa017439b8d731ae2357c6c7808119da02b437e827122491cde6d784a319864424052911f19321adc35c8185004203bc91382eb005247f46de826519ea456c21d873723fe342a8add1ff1a0d1cde105808100ba1724902916509261cdc68987c9066a453a6decdaf1b7e36f4041915b0875489e052918b8186455e36186c122ad33d68ff8cf4a2b73654915820b2409330e25180a50d861b0435b86b9223e061401080ef19860bbc061915781c603640d84cc3894644246658daf193247f466182eb0e6636fc8a6cd891a1609948ff4ccb814a1adc2bc922c9933029406680cf22ae3262399c3e10922020c8fe86b70d7202940c280e72212017405686fd0dfe1c0440a8817100e)))) (q (q (ReplayFast.packedGroup 6 0x44241af81e50d860f441208dcc807701fc06582990076022a056c23f014a12c40aa8c6f18c6020c0e0911f0326061c86e9109014a1adc62e8c4b2336310c62382cf00be06ec01c86a501161bdc40b86ff015a124c82f8c768d4b02941488295236a316a258c23f014a2bf48e58cb1096247046318de71a5a36dc02f81b5029e020c0688cd301d2056c6f586a5039a37bc3c58c828d4b4704696823f1b6e03446f38083014a318c35281b500be472c65880690d861b0488f81b101a601f4830845b087a1cbc6f08de5015a0f7c27d92090e0d12c657e80690d8608fc1ea9109014a1b0437e8c6f1b7e34e4685814f01a20eec0ad8e130962073470b859509f215f45b144b19c2644246858cdb01d20294637805f0d4a34e48c986c30d82447c0c381b103c2034c394807d100e1c4c09284f90962385a37ec23f15fa472c65880690d860f5437e86a5029e056c380805f03761ccc05e80b1039a01f421e878b0e0632f469e8d4101d213e43fa47038d8216540dd91cb0dfa1c5406883bb0e051e2e2498d808e07017c04186b70d721c0c0c1818722551c566e18dc709f215f45fa470380be020c034802701ce095412b83330b92048c38a87f70e061e4405680d108b645846e34733847e1b0c1ea91cb19621bf438081bb00be1a9403486c10d6e1ae488f81850362039c069807d087a1cbc399878b0feb049438a87f70f22418422d8d311a6a0f7c212478b9a7a13e42588d408e5f01a424780c305de116c3974733a23e061c11f86c307aa472c65886fd0e0206ec02f80830e6603441dd912a8e6701a435286c30d82447c0d880d300fa08fc8e58dc30f161ccc3de84b11b8d1e2e03482ef23591c06041823f239632c436183d5221233a467c83bb0e021fd42488d4b196a341a380d1cb00c622d46838cb519d91bf60419109014a31748c18c4b189e017c0dd83bb14be311c0748b37039a31dc24980ad0dfa1c0440a88070e4a1c4c0f38123024a0ccc2b0878a966f02948848c4b00be020c35b911f030e078439587f70e0602b424784930af231da52fc0a518b6317436186bf235e310c161829514bd2bf611f9109014a33c457e91c118c6379c6be8d2d1b6e06d4352814f010603441668cd301d2056c6f58b37223e07346f78ca1190713e490a4b378cb61b0433684ef1bd6334c6be80a518c60194361866b0cc606c4069807d20c2116c6f08de50bd613642e884fb17792bf6884866f0cc60d94361823f07aa0294360865b0cda2cdc6378d891b7e34e468586a5029e0cd41dd8cdb02b613bc7098afd09b241846fb4b37847e4424337866306ca1b0c1ea878b08de07923fad10919d233e40db80d1077602b437e88150e4a079c0f08d0f0afa061c68981cd223d10ce0748122847f10cc03486b70d7208fc0e08185004e47646c6423f886608fc6f38dcd014a318c03491cb1b3234b48e082e102b637ac31e85651be237bc30587bc847f10cc8e5806922121b0c33786630d7e08fc1e9835f23ae07946d98d8d058a1fd400e91af01ae01f44f2c46502c108fe21982e100d219ac331823f03ca363412d802b0fea416c31e85e48feb10cc8e580a518de316c31e860b18f508fe21991cb00d2442419989e501ba1a9403e814f047e464c6d28d0b19b60b5402f80e902461c543fb87f50c7a116c70d872f2362381211fc43305c2279406e86a500d2053c0ad807d2396442432d866b0cc61afc31e90610aca116c25b85bf0bca08fc6418b37192638947058d691c3e37fc2e684fb0b722fda649c66b0cc6179464987bd09f234d46a185cd17fd324e704850318092cde59b8c931a46182c6a14c938cb61afc33585bf1926182c6b68e231c0615f427c85b917d9324e32d86c10cda13bc6638da91b3a15f426c8bce9907196c360866d09de33b465c8d0f1a0a13645ef4b37992636aa4f2c3330866472c88480a518de313c6258c5b010606dc02f82d50c7a31ec24a860b06ce475c148862f0fe61fec40387770e261d0459b4565839a17ba219c6b70d7210cc0e08185004e27942b24a538052006c230841893cb1ae48e6456588664424337866306ca02944f286b70d7207040c2801b0042009c88f80e121ba0794884865b0cd6198c35f856518c201f40fa8c830c7a418422d85bf0bce35cc11e824123a6358c70d8ca922fa0a5c5294c839abe33f2630c0a518c115961e781550f1602942378c6e886710cc6f380a518c61b0c36086b70d7215948f982df051e009c0c181b1029e37322b2d1090cde198c1b281e51b32182c31e8df088674424337866306ca346c0f286c30d821adc35c843323e60b7c6b84433a21219bc33183650c7a320c361843307a6159268fc0ef00591a960238d468acb347c0f244339a36037432d866f0cd6198c35f814f02b6159410f8d4720c216fc352836f07720c3c2194d478d861b0435b86b9225110ce03281e522121adc335866d00fa418422d84b707ea15bc016922d01ce35cc2198d891a160cd46a344339ae633b430584331a8d35ce91a8da08acb346c0a7865b0cd61afc02490610b7e08fe36186c10d6e1ae411e823f004e0acc2b24d71851e009c0c181b12392053c68f4d5f866a35ea6a3c66b0cc617ac67881230e26201c3b8839904f2294c4c885f514a1347e1208dd499e3017c0308cf09a37079488480a50d6e315c6378c4b066a) (ReplayFast.packedGroup 6 0x48628adc1d522f1455e1c286d08dc31b841df5155822e13ba8a9c107031d45362889130a2971c74391880d22831af432186a0a27b0c6c1bc513985d6083c144513781060204888513192121a82892d1250e3944be03f912d83ba0632895cc6b22531efc892c80d0d41447e2509113897a030a888c59b0c21443e2628542a2070ba41bf90f08e3f1e7438f50ff80c21e4c8b4910d22da003412450f5810612543ea50e1803608da86ec3e308aa42226bec1e11afa022a847c05101254236029823c9b4b038c6d2507b87c2112483cc427246201ca0fdc4ab0382382c2a581fb0ae141de0e380e308e941ce02f8503101e421c094506b8072017c06490610866445437a50618312022a82dc2cf07760e6281cc6850479389601b80cf04e2113c0394e23859e0eec8e184b10731387e2ac81b09c3700dc22184271c2f48c40384e13839203d40be4e0b8a964112704c08b1afa078a702c1bb066a048a701c0ef0382064c0be4dff82fa060407e854e9bef014404a4df1894215da2ebc5d70bba19da15ac2b50da137be2ad86d09bd70fbc1f686769bcf44041244de58356024a6f0c3e908293756103870f2202091a6e4c7150545371e03381cf0185370e1e686d09b7f0f1c1d64dbda22a44ba6dbc2e50629345e0338d169b6718fc3684daf862a36ae06084be9b53038425f863f20d136962c682029b4300640494d9d809a024a6ccc0d7239d36561d180c29b270b8c0e985ee9b1f074c6b44d8d87ba10926c4c0ed0265360602b84148e67073c03387329afb45ec3934d73802a10926b8c35706a219da6b6c2cd0b9e18b26b4c2f120ed358e25584389abf1c3437c4d4b87c6351e255908899531bb43869143195201c26a1c03100dd3506402879d09151dce02a87729a7b127c8444d39a10a005a15dc49f097d06b60d686d085730aec15c86d09a6b03640d780929a630f8c20a4d2d8056105a693c6830da1348e3fe810a9a370b342e78d13a11e0922687c5030251342e3ea912e9a0f13640864d05804608da680c753060933f62e4843a99f3013c0494cf18db61d52676c49f087533a6022809299c30bc4160c4ad01850af616086cd0579336e17883b499a742042dd47b18f62195a663c04f197b03640494cb981161be4376806e99630f8c20c4ca9821a143c0924ca18d7a1e0c1df41a9835206ac36843e987d20f9c33b4c93866e1d843aa4c8385960a4c104914b04f931ee40f87d30afd0d8e07184be86b70d6c334836296d7459c21348e980d223a2530c49b0c61209e0308b6a904b018489e482380aa41ca410c0831a012076166918e8f7b142c3de46df80c61b7a40dc1b522251d461678750902f020c693481580c64682407c49322bd201e03f91e690071a0c83c4433836a10ca36cc06b0db104860da81208ffb1ad48c447fb80a608da3fcc0b314c101ce02e807280df0174037407580ba01d2038c05d00e101de02e80768c231ac4308460f8d62183a306c6b10c19150635985408a7b1acc29e45bb8cfa16ea123c061048d09f6040827c8853018c214442780c6109a045c07f011510960318424885b018c216442b80c610aa125c0610495093e030824e84930184124424d80c20932094c05f0251049602f8124824f017c093412380be048a197c681065d0cb6340832c86631a0419844e18cfe138226fc67f09bd137633f84dc86571a041954473810611ca1bac6b506e9150e35985428a7f1acc29f43798d6a0de21bbc6b506ed136e33f84da84ff020413f47f7901e200a3d7c80f0f5d1f5e40787d68fe3207440d47b5900e1ed2386c8070e191f5640a8ce08f2f20543f84785902a1e5a3c1c7850f051dbe3c2876e8ebf1e143af47498f0a1d22391c7850e451f4e3ea87d28f871f543e147b18faa1ec23d4c7d50f511e7e3ea879e8e431f5439047eb8ffa1faa3efc7fd0fbd1e763fe879c8fb31ff43ec46db904e1b6a3f3c8270fcd1dde3bb87fa8fcb1ddc3f247cb8eee1f2a3dcc7770f711f263e487f88fc71f243f147c78fee1f1a3dbc7f70f6d1cae3fb872a8daf205c36b4789902e1e22396c8170e591af641286bc903f208c35e481b90361af2402c8210d791ffe40f86bc8caf201432b46db8ffe195a00bc6db002d1b5e36b801698ef01849104c7380d23632637c681236d31ae35991e48d571a0c3554c6780d6416a2e0c6850b810956034825484bb01a412e425980d2096212bc06904ad096e034825a89df1a1c277454f8d6e153a21ac06b086904ce03381328b7f1a142df45c78d0a171a2e1c6850b85171634285c489eb1a1c27a44f18d0e13c2276c68709d913ce34384f280fb019403e46a78d061a9a354c6830d510e0635c8380886f01ac21b443980d610e211fc469047d318e052919498bb1a5c8524c5b87d641ea62bc04920d5314e0349038989f029463d4c4b814a31da623c0a518e5310e0528c6e96c702946354b37814a319a57ec0a518b9297e0528c5a916b029462b47f5814a314a3cdc0a5189d1e2e0528c4a8eeb02946234745814a318a399c2f123591cbe15287158eb61c4e3fe87448e0f033c8bf470387120afa380c2cf01a20eec17f46ff87760c0a21dc06b08751bf68a187708def162c36ac1c70aed1a968a784b18f921dd2120c6cf07a108fe056866f0cc6442436a41e58eee1e6a056c0ad1baa08fc056866f0cc6)) (q (ReplayFast.packedGroup 6 0x2c09252ff8af64bd297ec5a30b814bee87a86e88e631e6439852f985b247fa2f6c757066117a62f686650bd14bde228844920154bd621e92daa5e701ac03482691f7936860578da0a5e3153c0bf52efa22a048a976c68523914bae01280190c42105a974c0bb004a11da973c80b0eae0caa972c22b18dd357e6af810ca16f42dc2705079802a001c83c52e38c4216fa970c7890dd53f6e1c4830f07b13f6634c83690d4d3e3631286d09ecb130c26d4e1b87ba386a7a4c06b00d201947468f8d04d63ed2283cfdb0a0d3b56943832a913f01ac0328ed50ba63b2a421c3950601141e44f836d0a0e3d240348fd900ce3d9447692e1113e02e405b836b04d2210c19a83b520413d2628388ed25c6019c0358f6100d23d2497085d104d2317442a52e3913e0db4034806b11da13ec7e9850725c2227c05c80b706d64b8c4218335076a4072971c06900d609a47e952e180d6019c0328ed31cc213ec766489f8a0e3f6c44f50339fb213ec7a4489f80ce01ac0349013201a3d5c7e184fb214a1a5c34c88e7113e09144264fdb817602dc2bb490b849e446c094484f80ce019473083351d791a8e3518fd30b9a3f6a351c5d10b9e40ca283c50b0a6e14c497186a306d6213c452850711da1a54035806910a217ac2cb88df112a23fc485867f09860c6497052e3816e02ec2bb92e30d4e1a5c47692e50846240a972c537119d4b8e035900ca5c3185435890509eeb1b442ad84149edb099c73d4e459cce099c73548f580d2019446d8e6704c6399246dc26904e23db2460cf7504d239da45ec38307a9228e2aa86d090cf39141348f208fa30cd483547cf84ca09847ca450790ce232447a88db11ce228c26186950afe1f3c3e887a30f5e136c220850690cf219c2fd88be90cf17ec46088bd0afe130c3e787d10eae1e8c3d784db218e0fdc44d887f06320cac110822b044e231443392df8c4a171a428c06b00d24b72427c06b00d2213c42688491096130c2bf87cf0fa21e8c3d79095218e0ffc42a885125bb168c2f54fe780d6019475982651fcd1ec634887b1218d4b6e05d80af097d49e63649278a0b706dc82d52d9859a209a36fc6df04914b5e1ee843f08494b5610392d385b60922968c55b09d94b3e00f80250056132c278520f85da483a966c0b5016618e2965c3e508f94b2616880cb22d94b1e2a58184a58b436c12a52c3837e0b741ce52c187e619da95fc54d21214af6169824ea577085414452b981f204ca95bc0d300f94ad695a87388e8309f43a092b58eee18b2959c19b23c14ac640287eb0c191f063f587c08fcf1f9c3aa52038706480a433c873218e219a3ddc7bb03194abe35c83830da14ab66768466a4ff191c324927e89af194426b85baa557168c2df52a98f3e1f6a8d8c5c10b7e015c8d852a78c3e0224952c8050f3a1232951c407081e00b2950c52b23354a7e0288098a5031a04940529d9d0e3eec2218fbca5373eb47df860b1f894a663ff90a106554a5e29886a89bcf379c0394f0385323c0a308c6170c214a5634b86a68b0348dc2c052938a6a1aa2948c657251f1ea426d528d88de40da945c32d0ebe204c3505289847a0b12943c7d90eb54a1618c832ca39f473c35e5283844e4a063ac8c6ea2cf19ec28d881f0ffe1ea48b34fe188de14f27d7c4c509b93d2e13c846f1fc23d2c19a8fae8c23166c13c846f0c2149fe26e927d865a49ee3af87aaa4f340e4162476b8fd61daa83dc49120f51d9e3b38762a4ef0c6c83f527583ea0f4a939d1710ffd49c68ce84daa4df0b9c10a8256a4db113c13785b913ed49ae6ab9117024549a61709260a4cf281c1fe89f0853f1a043ab87f1053e0cc2932c21b043a19da931c0810596470a930c20d04ad497e6ad838d01251e3624883e1085a1e34239525d81c20f3c18a525b892a0f842e9842ca4b3174c21552578106124c3ea525585b206fc8b64e2b81960344715525381ae0aac04a52518396493e1bf817ca49b0384925c1c5018549262568438a48f0b7c144524585be0aa41078286a483166c2dd523d88020fec46249098cf624248204e179c2e10927b1cf630b9e3d1291dc7770e8148e61718314a46f1f4c40f52358b1a12fa683c0411a0d48ce305862ea45f0ba4061522d85da0952915c4d90a4148a63118094a42b017c90a5227852a082c13d522580ae00b2911c209052e09ea910c5a924331a6c33b521785960824149827ca42712642e68426a423030405a8257003a01f2906c1c901ea04ca904c1cb06fe0ba41d6509d86fe427238fc089091a1c7c0c75205856e035c04a477da1421df2901c39f063e0e02900cd9307b147f629a86aca3f7130c28684dca3ef14d42ac8594a3e7155c36851e78aae13b28f2c6990d4d4786077817ca3b3132427651d78a52466a8e7c723031d47363eb87e8a393188436851c58d0647061c6841d8c461b42209c413003e10728dcc057083946de02891b187ca10528d7d0a50cca17028d5c7ab234f0c648d0c75f065546763d4881ea337154c26484eea32b185489b51938a361a828c8c8050fd618428c7c6710b8216fc02b83e70829462e3b490a123754626288917909b946060fe83d2a2ff1c8440f517d8f9e15fa84bc40b212d45e63d488110d4145c63d284dca2d7202c3505167901a137432386a0a2cb169c2d2802ca2c313242a7515f8612) (q (ReplayFast.packedGroup 6 0x3fc9814727887a02ec05784bf0e12029473887290e4e368437680cd006601ac0328b6300d2019c42b8f451b0603a4654841d1fa1215e066806b00ca2d8c07f80670e1e20d40af841d8b1e107241ac06b0032008c81c8d5c8e4f1c2405280cd00661ca4376806f01fe019c03287271c3e38dc0af85350c0620d2393c709014a033401987290dda01bc393917b00d601945b186cd0d921b3c748906105224bcc6e18d0510ae3d243878f969a0b00646824dc3817202bc6e183149d2301ac03482691dfd39c62bd8709014a033405c80b7015e01ac01081e303ce061c0c483b91b4205f471b838506f63c441dd83151e1538de05b8187004201ac05287091b4205fc2a88189087a38dc975844f1e2538de0358ca51d2136860c38da08e1301ac0328b63014a019c6348eb31cba03a475487091d963a6473881b5024a450c39492f50b1e3ca40648e369e53163c2bd806500d6019c72e81b518d22d8c0f181891c6f107471b4ec18102082c36b4e9980d6019438481591d951c26032806b087a009400c870909aa136420a8ec08e13019403580670a1603fc05b80211e521c2471b817f032a057a384c03900ca01ac0338e5d01d201a474680b9016e00840bf8185030e0434384870d222a1be470281251d7602740da837f011639c474c8291052a49747524f298a16466c4694ec9a3361052754d2f500ca01ac6348b63014a03fc21e80bb004a0064754858f0a56105420e8ec11c6e11dc2408ec89d533aa4032806702bd3aa6032806b00ce39742c685931d9a13e47654e4d8c7a17a2725c5d104ce0b3406890ff085a003c00a92d8814b3ca4754806b00ca029479e8eb2814b3ca4052806b00ca392c0a98e4c9e6b188446cc43d11b1392e7548f291c960292796c0b70042438a72dc06700ca110472d4e4b80ca11040a98e4a9e570cd40904f29889e112475480a500d6400c0a98f349e3b18849554f1b80ce01940dc81bd1ca50ad605c80af1b860ad418a4ecf832a024a754c0a51c8310f472092f49d3b02dc01081851c9f0e1c0bf48e78ebe0cc244fc59325b50296052843d004a008400c92f50ab2155c20a88e7023a227a71dc68d0d41239e0108019023a01ac03288e71c9a113479a48e7888e10fc725489f80d601947278f3b08863ce21e6c1dd0b090296052855f00ce227c74e92f51c76111c1e693071e390f360528e3b0a060f3444f8e9d25ea111c76788e71d523cb2767c55f00d24c1c7944e3b814a3a7497a855f00d601a471d93071e4d38ee0528e9d25ea157c03580671c764c1c78d4e3b814a0f3474e92f50abe01ac71d93071e5538ee44f8265014a3a7497a855f1c7601ac9838f3a9d6f033c13282cd0faa4854374800500dd3a7644f806b079a029403480671d3a402c7aa8fc11fd2140c754c26510993a7603580a500d2019c2238f531f7a3f9c71dc4f91099227e03580651c764bd405288e7113d3a460328b630da138fe222844b1d81239e2af9306913f01ac03288e6879b01ac03283cd113e239e72684451c9d227e1e6844900d6114479d43cd814a01ac44f83cd25ed227e2af806b00ce019471f814b0b2a18f444f8ecb1cba39c427c857d11c5227e034806b0bd2019c03284451cbe3a4444f850311cd38fe03580651c773acc2228eb49bab113c228902490671124703844d1be50f362af843d0296165496d43c58416209a052c3cd089238fc97a9305079a20cc052843d016e01ac03480670b0e16346ea900b1ebe3f447c28e07019a06d42278269204a4bac3688e3b1fe20b3409091ff0666406c1e28cdb0c8138ee03580231c763e9401a806b00d23f44134806f0dd244fc31e90310b9e4b5273ac2d322e538ee15887fa9bab11441e6487384c2375242bc2f504ca3d22419c43d00d640bc806844d2612409a1e6ce3f25ea4c1475b806700ca16340b292f51c7e4c1475b858722ba10f405b806b00d20194012802100320f34222844b18d23a34760841d082a105c9758e3720ce215c31e85e91d9e173c08b8833011221cc435c38502f9215e8ae806500d631a483380691d1a3aa41338857016e008c43587fa90af17048d788570b4617dc42a43cd80ca45742c38c71083a38ec8ae8587262202dc1e6886b870a4aca1e6c06522ba161c98886cd0b1a39d463880b9015e21ac1e683151d5121ae03480651d2201ac76580c900fe019c72f81b50172008c166826710d60a541448e9c90d7016c43590f8a6230194638806b1d9610f436892eb08823b1220ec0af0032497c20e8d5aa61f467c124530d84be4b62754c06b00ca3aa28aec0bb016e45721e6c06b00ca4c3483383cd1d533a942228ea8a61b019491e8afca617009400c86870d0a106275bc43d00d601947698eb71d9a10fc7639309a60e009400c84eb08294c1e0a58594a60b4bd471f8065260a16240a98eb6a28b451452f523d817601a40328025241608fe11f8c4290d7108443548d9a47a0ff446c5305a5ea38fc982844300d616249835305a5ea38fc2c49304a60f054c8065305887a14ac97f8153200d4bfe012801908293cf62208eb09c7f38fc032806b1c9a3cf405d80b708a23cec723c5890aed38fe2248e3e9c83009400c852b082938fe0328e5100ce38fc72392ff260a39040ac8e4f09f61634471530580ca394403381d52607057c2c492f4a6031e448b4908522da) (ReplayFast.packedGroup 6 0xff44408e5f11161fa44449037110d1fa63658613111e188444691370fda1e7c041807f09160ff4440840111060fdc3f4880d099213b4285852d112638ec4434e5b8a4e396a72fc08307ee1004441852709da130426485431111396e26491e69cb30b8412d4e17804e006c11e478f8f1e000c0078e169caf083412c4e558ce617aa729c0cf0dbd392e1ee84289b1336240b34e4181b2025a380c2930e011b7e83c86de9c73082c95e4e2b80a60472714c4012481142628884c30a11370e2ab84ee9afb1a443468c389ad31a6c2d185e492b72adc5c1810712b5236601888d89a0b03f49634ce980ca034c6b4492d81a633a2494c92d080224a265cc20f047532a633b83e9124f16ac01648e3842a426a46cc0c7197115d6253854d0ae9235e46b88d9124e08ac49648d9844e08a449a48d79226247c1168914913f15648e043598bd217941ac8132909f0b8412b4841803e4222414c82911ae145446948298a36144447142b586324142052c5d325a5016e052805b056a11240338065088a397a052c0a525e9159e0c48ca8814b0ad422480a486fb1ba403740a580ce019402d878b056a312441482431b860df4714806700ca016c2c985891cc23c6c729857b014a00e406481890ace0a44704456780ca016c03380691cae0ad42e884971a0a395413182070ace209c72c82db0c7a398a414c43d25d6396a383c4c509b5159e103930c80b7159c720805a884348dc2c2441d8a9a05fa02dd2e900b5090e2c786d080b70ad42b3889f083a21043838159014a03a4034806500b61084414849107c2090c7458e6f1d463ae416681b501a248fa121c0e900d2019402d80410486399c7358e6d059a06ec70283350dba1c4471586d71d82081c73491f11cc9090e02080e900d2019402d81b504863a847428e05066a0b6438886dd0dae3b0406482071d2e38cc8f88e7a848706d4074843d017602bc034806500b603444278e8907760b3c6be824303cd213e06881b501d202ec05b805b059a1b7471b85031c8e213a414c06508823b0a210c2b50ace227c20e88410e0e056405280e900d2019402d8023105239cc7478ec31d4e06d41ee804101a20b34210917b0dae3b041038e9b1cfe427414882af20c238e2414c707056a159c44f8841014a1244414841d02b203a421e80bb015e01a403284bf0b1214ac46c8e8b1d463b1c16685031cde38de0da80d12429236636686cf016e008400c802311b23a741bd854f02fa19c41c68e35846e1712414c2b50e0e159c44f8841087a02ec05784bf10520564032858f0b1214ac71a81b5037a39da71ace350da2124403480651e6a3a2c7378ea31d8e140c7254e3580ca1a1446c8c649c631a1c3418538905302e405b91990159107605d8065004a020c20e920b18851076718843d017602bc03284bf0a56107441483fb18c938c603f8065088238d21bec07f010202e405b80650042008c6e18e3106fa0a1c1c6817c9b8702bc00c925e88431c4421091ec9b430ccc9044d7d8e521c948a187d5084310840924841913e159c38388410569332e0c4886b819235f2425c3c70769210621e80bb015e2104032884b0c7e48f46d9923d00ca212c6e180b700420e34435484b88823192420c58f097d20ae425882b020e21022b3c567113f112415a45678ace0ad427d88ec90af199c8524567814a03fc033806502be0ad4052843d017602bc2b384be8f970f0c2c287d30f01159e07480b700ca00842bd858d1da606f424b850307f21c640fb87cb0ace1cfe29d817e8e4f311c368470998c21b42383c857087a02ec057910b00ca029407f806702c50fe60de850302490ad61fc82b5087a227a1fcc0a500ce0fe403280ff02c50fe615a8709014a01ac1fc873f0e0e11447f847078e7e1c9c15a80a50e12332c07f843d1c6e114406780bb015e01ac034805b1fa240ac16687070dd248d46d0902e9c6f009400c8da99d9241926d0c1bd24ad332e035806708a23d7a654c29901151cfe0ac82b48e4f0ad4384806b087a227c6ea470f87fe143c81243f98e4e0fe43874727887a227c21e806b25d63752387c06b00ca2d8c07f843d017602bc012801902b2375425f8da9082a105c2c884ef0ce217041588d0487f310f4035930b056f113c6f942b58e12029403587271efa32a47bd83f90e1e0adc0578019012601ac699806516c610f405d82b50ab212fa387c0af003202521fcc06b00ce3cfc07480691ee600cc21e805b004a0064779807f018e1cfc66586f901160a446828f6b0e1e081c37586d70e160fe40868f8109aa1052665c06b1de6031c0348f730066332a39fc06b1de6031c0338f3f01d201a47b98033017202dc0578021030e05f41b88da11efe06ec16c83351c0a47fc38b826109623dac1cc83b9062a0a44154873f1eed368601080b702fa0dc405c80af00d60f1c9288f7722c61cfe034806b1ee6082c16980c704f61cfc665c6ed04d201ba654c0a500d6019c3938f3f01d201a47b98709016e008438382cd0dd21cec88a8e051efe32a40c38ccb1de649440be8f7706e2489a665c0a50e121c9c0358ca9030e01a47b987070de21d4c1668265019e02bc00c8ccb012132a603580671e7e03a40348f730e0e1bac3858033087a043426a92ff07f63e0242bc0a501fe019c032815c8e4f1c9c0da806700d606e47b080a500ca))))) (q (q (q (ReplayFast.packedGroup 6 0x12f445f80c29e7b49fc79e502f893a457a794cb6715ca30a408386b10cfe185c35e875f065a19548178bf496cf05cc3228b67131605cc1c2923f16f630ec1c28f2896cf0e143228173247e2d9c89b52c78166030418484770586007c049523f861e459e15f8cc7058544de4c686b10a3624f430b88910d1a25da5b3c6b10c8a19fc8b39137155e185c083881f0f5247ec5b351378d6244da8b3c6b10cfe0e140ee923f15e6041c30b86bd0e461d7c1e08191062e02148b3832ea47f146c0ee86b10cfe185c21043c18e461e0c0ee838507020e4489683c1010a0bd4161519d8caa137a794c51b1e522bc28b3c221058944de558810722cd3ca689b82f51e5246725fbc4690d6219fc575840117ed48f633f86bd103e1fc4898875f0f52202c323903f09b616e44c351678c2e459a8b8ce290916088404282c49e53088415f46458c8a0a0c8b88f29055217041f988faa26f041c28d927f226d4676083927f0bd945c68b8802911f545c62d185c10b7e08d41f2908308ed452e2a89156a26f146c0ee91e89e930d9c1e84f298c82127464c4bf78c362e4e40f879f090d2b1e3ae875f0f521af432684de8c8b09cc234864517ae3e045ef48918d0244c2322cac70d0209cc0b983850d7211a43228d270aa222442858c5d17263e04602850d184d2e4e5c98bf717f2143460d4bf78c2e44da5c9cc190a1a2fda448c27311223e044c58f810d02041c200861b09c21e9c3d487d9103e192c8a585ba912330cc13989870d621a04083861722e11916563868104e605cc23486451f02224461d92c90a22147425b8b9291233e044c58107112230ea4c1d19d09c1224693f86a110161d5c79d92c68c8b2b1c139817308d219142a889830a161654071849d096e22447a4498393061ac4340923d020e26144b886171e5148f6358868125ea2fec30b84c324e519164c1868104e61914964904fa47e30724c1cc3117f2413c4c1464584e61914083923d25eb1ac434092f48c8b25ec30b8644a5eb49fc30b9130a5e710047b252eb8d720c7c9104ac788d209cc563867f15e23ce457552db87d6129423b52d38a2a2f22964c51b0a222fc479c8beca47b48f461d52c78f461a0426e84db020e4af42008982a57b1ac430b87f0a56f14444b752b38d0a455a944c01900464a22958c31925cd49e6358859b0c2a4ac293bc6030bee28aa2f6c5ed0d41497e34391578d72455a92ec0bf0769347e27684ef07ca347a8e6d1cd1d2149661f2853109d9495633d867d15d1233628f851717e11b861c986e09197016c46748c580b62332448c89111963ce402d88c49197016c46548918cf61a044484f0b8d1a3c2a8e7c02700520a3c060847ca2fb02f405f91ce8ecb1d948be524d81be01f28f4d1e90d41490628a8bbaa2231854888523f8a1a2fea91ec6811e7230d291bc5ff147548d60f480c2a4531ad4913c68124ed483e3d487daa3ef0fcc1f285be843b087410785c0a39f0a3c015847ca38314445f84cf1863233c49425199839203d40bf4f3d8d42202c3ab87a31e79464e93d84dca24b44947bf51719f4a1ffc3289170a3230e4485946458d621a0479c87f11f4a26144058645232546262d1915ca2e707740c84f859f0a13728b1d19d09bd457634b85e4a29728ec1158c32a26f16747d24b7f8a2a147c5bf45ed8bda202a885c107221542ae262910f2156136a894c0570479442e0ee92850efa0f0a827c4c3209d1f3685487cca163007c11e509b8cb21b4283ccd8902c941ce89e90b118dd418608391faa09f041c817c68d231140ae3d5875f25091b863709040a04f08d42e25025a1420cb2801c67b0cfe2b227f3c1c101853e96358919090ff016c43f446382c2118c0ae4f97820e13847c2d27b06612b1e5628ac71f0319f479c4f7f83ba062a7becbbb0a262e0a7bdc4c305693dde03e815c956b14642868ab49ed70bac3204f6188b217a27afc0ef02392e5628c851b0a1a2e527a9c1c104053d26140817901853ce635886151e713cf626e8f3b8caa0cb279cc59b23213cd633f8107239d3ca6346913095df2ba430a8aee9e37077472f4f1386de375a788c6b115e13c2e28a91309de707742104ed39e5a1b42764c67b229538260648e088acf03442b34ec78d8a49e2761c07f25913b0603092549d6703340f1471f8c3e1c7a754c1bd20e5346e1338d1a9c53185471445098d1a1422753c0611d8137562248dd49d4703649144e9d83ee47da74dc49924b13a66171924c9d2f00e4830475181a21d4240bc491102d205616b8814901f018c40748078062201a2bac1cd0ae910760e6841c9d2318549204e8f839e483a66dc1d319b53a2e06c925e9b4b071c6d24de581aa3792219c05f08651fe606b87f89cff1adc35c81830052060405f847d039602b2682c1cd1a0939ee02292b69c1707347054d35809a34d273bc2e7209d39ce23c847709920f9427948758ba61b7a3f4c7e910ea184c3588681010601fc4444e71803e23ee24e847690eb184c041807f010221d431088fb045a0a943a3879f091139be040913c9cdb02cc05a8289005611da735c4af05d6030a734c4ab21b9398e08b84f290eb188c43a4e5f8d7a1c8c0c6488f8d6623ca445c20d04a92226402879d0911221e18f835c91071a3489490368fd31b2c309808300fe1884447888d226e1fb43cf87c30916) (ReplayFast.packedGroup 6 0x3c6e1e0892b0aa61a1c95786130d0211a478d512da1421f5c19793270b7540fe34085530d0e4abc31086230c261ac4548808925fd296649583c114b2154c34392af0c4205cc812c9870bfe249252cc92b078219ec26485530d0e4abc31086230c261ac42348a590cf611a478d85ff134d3c6e35892e694b348ec549492b8782154c52c892a96eb455c31091c096b302248964aef91221ffc531c6492049297631091c10c424c8a52cc6212382188492f492b94b218541e08173264a13242a9892b14c61a043588a5d125e08b43ff87d71d220fdc1fe84ed0a5e257a52ec3c10992154c0b98a590b361854992892b14c611a45778a5d011208b452183f707fa13b42978b5895df0f04264855302e6347c52c859b0c2a4c944958a6308d22bbc545822d0112290c1fb83fd09da14bc5d04aef8992154c9904a59878205cc99284c90aa624ac53186810d622a4430c8b75130a347c52c8c1c94c71ac492a8aef149624ec5578d1f15c629660448f1a948f298c28b8a769483145c5f6499d844e288a4c9d2871d2124ae1e08173264a290426485531a3e264c33d86170d621ffc3eb880d2142154c2648987148e142c276899d07ee1454748822d1255291e81f822d1261264e9928a4108d20f0435884c90aa6185c68f8a4714b219ec3ff87d724f213b41fb89931d2149e629785fd16b5296633d8a592477207c04487210f3e4ca2523c6170cf60f042a986b10ffe207c3f890a1101a1f5c390879f0ef6291c91d899d0a1649e24cec553099213b41fb8e910bfe08b44ce5279a07e2a361168a8ca4773dfc739c0ff093a39ca523c4c90aa611a4523932b150d291e264855303ba44b47bf83c301fe13bc285903f05322a4a520ca4102e624f2520d325078213242a98371258e19ec35884691a3e1ffc40f87d70e421e7c9968a41225a3dfc52380ff24f23e042798e7305ae0fdc24785f11d2218c491d922294834cac5204d1f893a11dc0158025003e14ac68f532d948a4cae04493298916063c993c3f701fe13ca523c089148d4c9631183c12647154c92f53218c2e1ac4340881f0e423dfc07f84ef0a163bca98fc52f09dd4c7634d8ca8a637015c02984f29c6b188471a53198d02456a98bc6830d720c7c34c8676a62b0d9c4435313903e1f0c81b8bc0a51f131c5df47dba51e1f6a5f4c4c317d1264e116822b13254c463e487928b6316c482846e38cfe30545788a991876309c359861d045a146c371530d8c361004938530b8d162242982c4c524e145ae18c880122d540be2b08bfc92d702240c843c1878247aa494c6590cba17921e0c92917be05cc49483c112d529d63409298878340bc49483c10d621a04309846914ea4b9e044888894eb188c53a502f959624a61e0846902e64b9c4c586210c46184c619902f1532041c494502f9e2240ba973c4690d624b9c79a9304a61314dc356527da4fa1382982c3c10c4205cc4c392e70782184c98253078fc61e4a982c0890d6219fc97fc46911114b9e1e092e725fe188c309930486d30c7c901839f0d320da4471835ca60b1ac433f88050fb238a4981c22b134d4bfe310862315254bde00e8c72a5eb1ac479a52e7a5ce0f043118a4ca5cf11a41e086210d623cd457552c986321a4c36d52c78c2a18645235241a4822f22943d28706614ac62ff8a0ea05740ac8fd52a98986464e8c99284971b144428e8b8ca4e319fc938527f870e349a820d2b120812fde18c92e70d412b1647188869487122c95485ba9253022493f43c182e624a44b5892917be0f048e08929078211a4521868117ed290e30b86b114862b14044867d11112fde3588617103e1e7c53a808909112e4e06e8314925305cc5fb898b078247041e0817317ee24a435884691e6a261a494c6170cfe11a44948b92a5833b54714528986320caa79cc4d91d213cd620086170cfe207c3ff8f390f3e1f5c24582971c512fde1e091c107822fdc79a8a8f020e11a454c8089186649fe33f822d08022b1c245832f0f3a193c40251a787e24b02473c8e70d793cd62348f11238240ba5fbc3c123822fdc1e091a70d62185c0448f34a34f185c23491a7152548fe288851b17d948f6116833097ef0f045fb91c191f638d6015801f1c692e4e3588b92a34f1ac433f881f0f3e1004243519d8c820b848b8c0e50629456e8d386bc951f186c30f8a8ea29708042ca4f6b85120b7c7b5513781124124152502f8cfe2924573861f080235060448d409c6b0fcc1f28e349cbf292430f80891cbd3cf628d88bf820e3cf21e0c3850d720f042a38d268c8b077465043c1917e2f7c0b988bf12d605cc45f83850c8a48fc5658b610d021ac41c284690782452c33083810722185c40f903d0f3e0bd4161808509110f0634086b1070a0f0418b86170d7a1e0c3af832b04420afc17a83c303ba2f3a1e0c6810d62185c35e83c1179d1f763ed87dd0ebe1ea48ce832e9e531d7c30b86bc96cf146c79e48bf8c8a05cc5b38f29131605cc1c292c7205e05e45788107117e30ea817cc2515c2041c8e08f3c9e532d9c1c281730c8a48fc2348f2912ae1ac433f838512fe15448a586610d0a0e0430b8391127a207c402879f0fb240bc4c2840122e140be33f86bd0f0648f48ad83be9e531ac41c286451e52452c342817917ee185c79a808505864a2481748bf9e7a144428e849d096e)) (q (ReplayFast.packedGroup 6 0xdb493a5047844e0bec8264a9982e6191c54c8c0f18662ff457584c70ac21a0482b4a998c8e05cc9ab934b0cfa397c40c90a9208e2a649468a7ea08f19f472f88050fb2206485486bd0ebe411c23792f5206e2f0456a822d25123a4458c83fd0d32434c5cb50c98d2e43229abc647269605cc9ab4e738ab639cc2719352a6af19f472f8c15150a2b7411686bd100a1d7c3ec92891c523a4458e8bc707fa1a648698b9a9e6b11bc79a535587ee16ea9a9c1170a6213ba3e0c7c10c190b0603582c0a53308b494c5351a512089c516534f88de1004855534b8c2e2a3a9a3cdeb08754206358867f210238a2973c2ef258919262df8057046d191e1c386490aaa1ae49438646a2571a348954bb9817e12fa324c64917722bc2324c64917722b72324d34725ce2ee4561867f098a19229a3cbb925ce2b2c5dc867f098a2b8482b5337894e11e2990d0a90a7d472629b8a5a9773191c1c386b9177215549434f7ba54616fa5dcc64725ce18845dc869718ba3c7497e853700ae463c99082369773191c8e48e5f17721a0497390cb0c2e207c3e1933718222f1c58e8beb0b3a1a4c7bd533798d64cdc5e053418b8216fc99cc05721cf439c20a51c99772397c3409315103e1f0c60a904798d63012605c0270056134a17ec2fd05ee2a0a5dcc17318161a049738a89103e1f0c6138bb9266e30325dccbc3208e131c5dc4ad7816a15da323cad70c8d42563588c3a95af15548e44ac1894e11da3e6c3fb2129191e97386472006292456b8adb25ce2b043e69349159947061fb92e295af4b9c323900314922b2c3e6881f0f864ce2324ca490f9a207c3e18ad68c8f191c3248c1691230bbc12a47a7863241fa324c68118264bfc40f87c3187630a423791c08c8f1e9c54093472696146c54086811cbe192432391308c932a0428d86811cbe1ffc850927107ee2244324868b1822168c9a048919cbe22429a6c20f248d4d2e9738bc6a68f302c9738bc30d024d245f147a78f4e4d2c9a35341a6820caa9a5d315098a1acc340881f0f8631ac8238c04a6931a348a653478d661a04544881f0f864cdc61353458c424bf29a1c68126271acc99247a78f4e4b9c99d86b30d022f7c23793128f4f4b9c5e74487898a11bc28c83fb09b6121c3ce87a6a68308842e1533f8c42171a99ed0990d414cee30f861714e1292630b861f14914ce6887846f15e14cde2629046a66b0074015841498171acc3588c0aa4331a142d192189cbf1ac472f5333a2821d7c195864f0c9244c2540c61715012a2630b861f15114cae99585f70bf227c2996c3fb17454cae5c2860314112e562d38236971b089c94c4b7f971a2e545bf932a979b0c9c1c042858046087c14280c2971b2f345c6932c979b2ee45e6851717014cc684485e8a65f48340b2532d9742143c5f9532b977e144c5c44ad98d1e1a2c59747cd8d661ac456c45418afe1f342a04ae195ba158456a4ad795ae411c5704327864a0c9c016532985b221ca83fc68120fd304e35986b118254c9e2378764a283204c8a05325903242a4823532387ca11da990c6850d720c942d38676a62b185c30f8a989ce7156c73953058d6620648548c6a8ecb15843b29036a5ff185c30f8a96a5cf156c8e4c3870d0a1ae48e452c78ab6045c29784f49503187c54052878c42349a271c66709c6429293cc39f26294966113832aa47717ac2f39125895a4222577c3910d320c7c1c38aee9ce714c449c4e5f8d66305268fc22725112ffe347889096f71acc9824b758ef60f0a0c8c1dd1d9206425acc5a30b852bbe1c088e324f12b16901839f15892b9e14c8330955b1a34448464395de190c327928a8917122c8f54939822e13d2245c3c10aa6122c2648d1e89170f04245893914c714c452dc36d0d5924e61e086870aa6122c52e81731256296c5318aad12722b845738f1103ba19f472f4a63951e309c4c5868116f62a64619822d14aa298c7bf4a5581fe14c48cd448b8782154c264817312561a1c2348a55255e184c3118621091624e452492551e2248ea245c17313161a1c2a992af0c42188c30984c908d21a0454c8c33011208b45ac80ff09e60fdc2458a430f3a192c4024b598d02063c531c71d0e46428435e864f065d29564958a5515e12976311915694b718845ba4a5592560f0452e8a5b18760e142a984c902f205ec0b98687184e298c2858515233613b402a83e508ee02ec0609083050629545fc85f117fd298e4c58c2716f6154c7398f7f224a298c38e4a5b925630ec1e0892b02e629745478c2716b2142c28a919b01fe25cc7648f7f031e022452d4ec98d021c7439190a10d7a193c1964b59878224ac0b98a5d184e262c5478b7b1d922d6454c512d8c3a44b2495d1eb078213242a9892b24b223ea93cc36b110d497e1708640a38340dc603512d845a4c6281fc22d0456269278dc8e307012bbe33d8aee995319ec898492b925647aa52cc68b0d1a300a52ac6b9004e0c9465483810d360ed2495c6b107821a1c23484c90aa605cc49592af0c26188c3108a5914aa495449d923b1495295652c83c10992154c4958687255e1884311861302e61ac4234868114aa24bc4c2822d0b361ffc7c0912d04e60c64901894a94ab1a0452c83c10992154c4958687255e188c30986b108d240fc2cd8f1b0ffe3e04139920314aa0c644d2822b2259) (q (ReplayFast.packedGroup 6 0x6be373838b0c4206bc18181ab267e014420a802b2706448618782bf1d4f45641ea43038c420e2c34286d10cd60c0c2e24775a20e4512181d1b7274906be373838b0c421a140d7855926420c0c33585be8e9b182c13e41af809e1b9c31081af082a00ac11b808d061e4dd2181d3a7270506be373838b1cf618843428303035e1b44630815316fe311a181c6e7071639ec18181ab2106023418783d51b563f6c1b39305076d0c0e8f8804f07160ee431086850da21adc59b8c6114be1dd4020920b046e0a4418791eb15fa02b462182cb1bba0f241ef88b52306448418180e71d4e1d32905c02b004e1adc0c29121017e482c0565083809e356a731c4cb1cc53dd69c4836e8dcf3dd437393a9011e023435c86210d0a0e1c99085bf0b4a169c0b79082a7573a7c0af806700594ea635c86210d0a0e1c9908368a0071a0480153a186ba4e260a38364a65b0bb412b517785e218e28a3c36506dd313e9c48a9a96c72d4c1c98b328dcf4eac02786e71ab520566068bcf265a1c1a373cf751e3a39ec310868505220e349d493a10ab24c8433586b70b8a11ec15782b30dce310c0568a5f15fa313c1d79147059610dc3058333116a2d8c105881522ee09f29d0c08d1eea18849d085c6a107420c25f53ad88823b2a9d5cf75267d2fa63238be917894ea631085a51eea16fa9d0c2b326e93dd602886210d0a3dd497e93a10ab24e0c046823305660ae49d386411e5a44ec2048637005a05a406153a7a36e1a1415c93a5a1264e8e89080aca7434e0c7ba862125fa0234119939b0c6a12fa794c31b06561ac4794539f8d364e769be8676a73712fc060849f0bd235a412a5399957a4104583539790221f4c2c253958c3e0a9a9c9cbaf0bf227fa9c8c9d313ba0e4c4f747cf844e41ca12fc25f1cfa1f3c7c45047a7122df45798a3d182e1a04823538f89924d5a9c6c29105154e2e1138c6ea71330ec13c8b52a70f19ec56c9130a6fb0c849be538580d202e49a746e78dce1b427bacf75270701446ad538183a2059274fc12d02bd097e12f8e9e9eeb3dd49bfc49d26454df6191802ca6ef128425f4f759eea0acc046838d0c421a149bb93749f6f286c4f985f7142d3aae7558fb704e23a4a9bdca1d147a3c6c5104eab84ce09a4755484980b621229bcc2ef04ad4dde99086410dcf1b9c0565375897e128c32053738ade05b46f84eb780c23ada9b8c5f9147523262fc88c8a6df10542d285c0a6db185c5a84f7580a23dd25f1c4db0e0e130c5f144878c2e121a12fc26b04be3a1a7bac38d0c421a142e0866b0b4a3dd2478c8f711e21584476536b91be14344764ab5956a2afc2898ab2a6d3156c265802d022613ba9b3cbb50bf630e29b2cabd0c0626fa9b1c12f02bd4d8675a88d91e1d3a7e7d887cf1d3d1e3e031878e81e7156469340f181e203cc33b535f8ab613bc0ac81b0a6bb07cc03e523583e648d29adc1c507654c969928fb104d23a7a9acc9fd141a143c50d53578aaa153a57ac31b06322bd29aac42320193086513824518414d3e03380b707660d6a9a1c68b18054c9613382711d0d453633d914ca64315643685305839e4c0e29c815ea5eb0e340b581a101860b941614d9587423652958c019004a0194035841b08cd4a6605980b1076945563339154a22712d48894a1189862842947c2e3076949e63588bdea34346843d5523d8a6a31728b5d3211031435629a90d48dc71ea47b24647898a4a3a1b4c6e30c8e307c32386e318661b8c323916b06d21ac437186471e162ff28b5c61915253c2e33d8f0a95a3145456843698c8e1b8c1b48c34a2b70c4c1ec4f39898e2662604c67d25311b8e3718c2702e61b8c98149278b52249a547c6150d6219f411687ff21421f5c6044a818bfe28a2371c6e31e722a3c28a8c048dc71854547850b150219f4371855b0d66045c27784c126492a3e93c923d15023ce43238a8e955b18748b54a8f8d66456c53d8a8f1559456e33e861d22b549e691e8a811e72185435992b10c2a49e2958caad14fd49e633e915aa47b2bc454086150cfa4c1456a4bb78a2a146c5db4a6d8a2a146c5364a8182e62a0491e8f391cbe2fac28a8aaca47b05cc56e4ed59daa3a428b5c67d045a1ffc895c7d721420cc419580ff0ca64d542794f399e720da43598a970cfa20648548c6b180d3ce61b48173182d3c6e28a912a8dc73c6c33d836902e6397c958851b0dc6185435e88050ebe1f649a78a851e722b7278dc3690c8e3c6c61a48e391c649e278dc36915360da461d836922d605cc78d8c16952f187430a8a96a2d70da45f04f398cfa1874116923d1e724cca8adc22d26653cd62ff89c6944b17c42ff8a2498371a3c8b54c099d2213641984b6d8d62456a577d27b09bd195e34a83190cad2a669078e2886d3191c54c8f3518362a1c358861915de0da458f8adf0d020c643ff90a124b2288a577ca990c8e3cd460d8a870c321ac45b68c0915be1a0451182fb15de40f2604cf351532191c5438c1b0c324bd46048adf17da131c9a152f59e6a2a643238b1f26ae2f242ad92f4a6af3cd454c8647150e306c30c86b10cfe1ffc8508adf133a4a2279aca9926ae309a78dc6b11e69221e18f8f1b110d4d5e0b98a9926071854358867d181a2fd42639324a5eb13249a952f3845a4bca3fbc3190d2a1fda979d30314994a3628692f2a09b) (ReplayFast.packedGroup 6 0x35f41618c570e124e8c40a4487847e168c3108f1d0d164bf411a841507c600948c7909304660e3408a81af0d0a1b042ac84871b560c2462b88151c9a477c98e8d6906a618d491a853902c920561b7869b263a0cfc2f544878ab20094975836f090e4dd40f980df0a7206740b3448786220aa48ef85e90c6a4bd211fc68b071a06bc3108685047e0b0c163820f200a121c95091548e4f0c8c0c244878c422054342904702e6121a11fc68b071a06bc3108685047e40145f28dc92542315c345838d0c421c9a5f2c6210d0a455c5f3423f902a2314345838d0c421a148498be5046a08cc62b9269224208fc36888150d160e34310868517ca49a462b88c50466424c11a9121047e4c842aa848697cb1a2c1c681af0c421a14802915717c92d8e5b18b7ca00b15642aa8815090d1c9e342853916fe1c9a40ac68b071a06bc3108685102a40148be92a183ee4c8470f91d50d6e043c8709283817e47c623c80aca2fb06bc345838d102a40145f282330c421a1429c8b7f22aa0b0c62b8726a2ab49146d55005902a3c3e3458dc98c424aca40ac68b071a0a440d78621030e156440a8dc90a722dfc7878be5046636ac62b8eb526c2180c4034be58c420b141638be50b81372640a85590aaa06bc6e491550a722dfc7879011090240128aad33707813ede0b7802c9b931a2c40a8559052206bc31081871b9216941f1853916fe3c3c80585c1260a315c75a8fa18892201a6e4c55916fe188434581af071a105411a82c524de012c40a85590522061c29c8eb51f424d841308fc09b570b0c6bec28f1a0b02cc6d54be78c420b1416385c517cb0c242d3828e902b20543108be50b4a16fa5f2c68b022a0dbc40a85590c42171c11a82330a724c1462b819d032e4eaa40ac3f70ab215545bf8be70d42202c5f287a310292f9e6be934297cb202c3d1937b265617e426d870709862f925cac4db0e0e130c30b8be69273045c0fb852b0b2a3414277485190a2132a345c9391e3a2e54204862125fa015c2d1868b22fa08dc106850b22aa48ea5cad3a5127324e434286212712411c08a8a9b0c3e372249cd3890d16142c8be81af0c421a147db8b951272066c8cd4939a71207dc3458fb722fa142c9c486850c42411c49c850b21ca045c6e184cd23e13ede7db868a854709e41514b95a08e4c845ca866d23cd3ede99585110a3a3edc2fc8b90a26301f40af4b958cda4514277935d02963182345c6210d164bf478e8b9526723f7408a868b0b463c7431092fd2672102402b8237041a1a145ca923b0d12411c72f931519523722345c1150d0a18845ca9047262a2d443458dc996fa2a6c51e8af316a6313c17d82271b924e2a345c68b26ca19ec985938e8d1719ec54a868b2261411e35c838726413f7608b92a0972b04549d88b951e3a4dfc1b4862125fa08847ee9283208e2a6a941d3150cf64ccc9b24b95a76245f4310937306d22d4498a8b9525062a6a5cad31527664ed426484f30b7e171c08d8b94a6e70da45a893b126e64c549db9283947a2bcc5a9868125054ede98a93b526fe3f725a8c6b50d622d429dac67b1cbe44c43458aed271f28dc1139332a6e74ecc54d4b478d661ad45a34fdda6e64e3a7c9c6210b813c0e7ee8f031f254ece4d3860314d54ec69d29389a712188498253af88ee16948d853a78c0617dc51b51d5a3aa1b4271ace3508ed19260608648a74b18849d2517d8ab615648be8621260a4e9678e933925f94e2608a8daea6bb012c9ae4bb981622ee2982d375259a1902981d2cd26e9473e02b85bea34b180c5105127817a449a8bec1150ab236be0728dae8ff34b346db4649816a0c5208ac1af0c421a141c581150ab207f499081b10c9246943824115871606bc3108685022a156c95786d10d6e1fe41879135058602b47ead1cf22fa06123fcc6210ab607d4324c68507161b4433592af228a19242e24115871606bc31086850ff2045495786d11faa0c3c89a81f507a93f560fa86489d4f083c1464649871606c490587fa842319cc1088648822b07d43fc81af1faa04541c58621061e0b0c1198ea6a3e3057c0e48184a1c3072c0c241158ff218848708115046e00ac2d384150b7d46de13c9072a1c315547ea87f91fea06140588c9703924c0a7fac02721c13f561c581af0c420da418782c306fe0f52768cfd51da209947fa47f9871606bc31086850ff24abc368866b0b8a07d48a2cf2d0362482c07791a500aa02b4890c3e50059121e5f0848718511fe63fc91450c424bf496685550b8e4dd4849830b224218e28a2c7f90aaa18842e386412126039425f9121817e06123fcc621035e0e2c37383688feb002c3ea477581d20492373c30f058d121e61d8bb5090e305a0d7c6e7035e1a1431081a1255d06be37386850c420e2c0d7855b0da21adc8a291eb015a39ec3ba83c918c11dd637386850c420e2c2ad86d1015a19ac2e280510eea3f6c3fc80948eeb1b9c34286210716156c3688e7b015a1fd41e38afd0eea482c89051458dce1a14310838b035e156c36891b703fa451498287f923e14c1637386850c420e2c2ad86d10cd6198c33683c71bba045c31084f3081248ec32084b522ed47c60278fdb012946de37386850c420e2c0d7855b0da239ec6309145078e013c310920b046e02349ba51458d0a18841c5855b0da20c0e35b91eb0159)))) (q (q (ReplayFast.packedGroup 6 0xb247fc2cd1ca523de30d8c3091eb0704071914891e307040be404387be010c00b48ed80ba447246fc1bd09f21dd2467c49725ad22de06f806503a611d2457c2e70185229624883e1084922562298d4a90f315f40dc8eb290bb03d420e4839837a343a2eac46501be17162c493768b6b036424e8093003e11f2280c5d50a020cea283c5551a4d02ee93d91fa8173225445b85b50176141c47688790a1623dc71d880b0f461d5c02d80b9016e01a403388a5119e21741b3852f11be3cf47b2883907ee23d44788173076622bc1b286b518de19cc78582210456171247ad0991c75140628086da916f02ec28388ed0a16016c467852f11ee38ec40587a311be47ec08388390d1a217445b88af02e623dc478933c916f38ec40587a31eca0fdc26187570cf61ad46378c1b2692088411585970b8921e628588791c76202c3d1805b260a233a43cc879114a38ec40587570d1a01a40338065063222dc944928b044203fc0ae81d523d20bd412f885c90f302e4034806710f24d3a283c507121d21e618f83608a0f02ec29b88ca817702ec2da806700ca057c0ea887911da23dc28a93971c7502ee2da889511ea141c05d4879a14a243a283c8ed0a0e03fc47b806900ce045c41c90a5121e1a349458e3b062e0c6440988a50f060d9c1b29191116d141e47b806b00ce14544878507029613e427b857d1e7d02ee47a88ed0b6a23dc03380650176145448790d7022e41c40b240bb91da02ec05b85771da621e247ac8ed112a03fc47b802100324dac46f811d23f61eac3d4875f102223b48dd88af1c76243c283817311e121e603580671eae404c27d900c8b6b199c47f85b51e1e23dc9b588788b6b16d443c850b00ce0194838815f0b6a41c447b88ff0a0e23c443c857d0a16196405c80b7015e008400c8023023a3b142a9805b02fa233c205823d14ba0c5447a885c91ff23dc43c931d121d21e643c88ff0a0e243a47fc8ed11fe21e44874ed380d6019c80585031ea923fe34c8697114a016c467853711fd240e80585d11f8123fe481806900ce4a8486c487991fe23c444a88f71da6154c34486a110161d5c43c8f3d11bd3b4e76988fe90f320e443c885c9da7199c2af92b291ff4c2c47b48798cb205cc2aa88af18de4e2c115887911fe0e343128ed28b6b23dc97485b5263b145447645b58b6a23dc974930b8d124cf2980d34b19512fde08392848c87156c08b931e8c270c6c1bb45b591da2fdc27f88f725d2145447888950cf61a24332866700b638ec467880b0eae1e8c32188af0d6a0c6c63791bb1002088407f93011072155498588df1eca4d241fb85b50b8b184c2e288fea61713cc20588ff0c363c2a321d2e911ee145471d880b0f46016c46788f1112a19640b98839260247ec32188df0c26154c957530181fe041c98088de97ef225447b92e90d1223b428a8e3b10121d849858367114a217418c833b04c62fda985c8ed25d223dc28a8e3b10161e8c02d88cf112a019c7aa93058a5e23dc033806511be47ec07f810702ba07d441c53018a5e466a97ac31d066d4ba648791c91195436686c885ca5674ba42a752a180d601a428184f9120621741228fd0a52714bc7e0525588164b8a905cfbd23b3140c7e151bf80d2019c339866506c145f635a831b0db5455618e8393066d452e311830f0c81451634d81af0ce60d9282cc621200b102c95545678072159a3dec1d50f793c3e2ad935299d3074c6744e9781923a5a6bec6251af93b162a991d89cc71a0492a4e238d72482a707c69906d64a4a1d8c6b71c1e0ec484880ac856b1a0415a4a6185ba298236ec05f0db9387e0db8e229b93017c9804b6b8ba62dac0524b75836a1dd2573c04921811aee8238368853f2b9c14ec6bb053a0a7c5ba4ae78fe21ffc3bd90a115ce0f0a4c1c67f13050c1e1868307018536ae02a841497cf038c8d64be58a56370a464c52b229523166ea93ad1d89226e1a3867690ff034c04a486b8b4a10242df4851a6de171a1e5c3cb01592126339866506bd1a2e0db886a847f177c33b41f3871607f470f41af8d3617aa08ac23f10923c74204855b0d160e340d786210d0a2f9446481af022a1a2c1c6823f10923c74208862125fa08cc4288be50812168c2ad8685022e06c49ae8c6103e64e1434d84cb273907ce4248f1d047e156c345838d035e045c0d8935d022a104431092fd04662144110920d02c6142c0f9887f118a016c820889a83e708fc2ad868b071a06bc08b81b1109207cc31a8637246907ce11f88490ab61a2c1c681af022e06c431092fd046607cc9cd485186de045c34d885126bd2126465868b035e0e345f2884917ce08cc11f82350ab6398a424cbe5047e156c345838d035e188434284091092232699086b7228a46fc23d80ac90932f9411f868b071a04540d788491192008405b9385022e0614264935e91930454345838d047e18840d7855b081235f42088be5099600b408981b101ea4d7c46480c106c523268a8825706b5212608a823f06de36ac462805b119221226d5c6210d1606bc1c6855b081235f4208802d022606c49ae8c610ab61a1431090590d1535f62d382330b812f9611f855b1e1d20561cb84870bcd1c2610e828e890f18dc147423f847e168c31091b11e3a1a2c97e8235082a0f8c012918f212608cc1c68115035e1a142438dc92542) (q (ReplayFast.packedGroup 6 0x4b52111c6850cba196434385c90bca181422c8c71247e4b4c5dd404381ce0c3c188801b281a04b4624833306124ff4a078c4d036a048c842863d00be1a1470b8c510052197432c86830d0e106463285b9156e2ea44fb88c7044617e40218ba518da316c2f2540f8d0a385c628801b00521a1ca078419282331942dc8baaa81f0084259923527fd5036341836f18bd50160a98c5ea807144457153ff838212dc10149f18cb219840978364923324644f853fd861e50149ff9403087a197432c86610d92188c31e85e527fa37cc22284491bf231940ad8e7b028a50241b053fd887a4ff2a04d26f24d20b12a01c68306de37446e7844921ca317a9ffd403280a10f434286830c7a502415582b327fe366c6ac8c651c02316c1378df50c1628b42fe8a38a813500ca02843d281241b46325409893e501421e906d18b642246518df5281a5024763540d8612502e0e586d8a8130aa422883090c7a501421e8311281241b47005409818e01fc02e86d903661a143438495281236143bb8413057637e46ac8ddf0b1209bc6fe8e6714c1502616e906d1bbd50162279404a80f04bc36c54058d060c3c220940506de3744a018c5ea80b112c220843d0cba196433086c90c4650146348e070c7a056c9e38e7b028a17941b0926f0589501621e94030c7a50146208c5b090231b2a02cc790d0a1a0c15582b318b231442dc92db18da182c516860318613b1e015801f1d8d500e21e831126c9500600f8d3ca7ff014458553fd8d0a1a1c209523385ae48ca9fdd2151b924fe600984249cfb4fe413482631cf94fe67c4826f1d0d3e1e0e583809df716441b14e4583de1652719ce451c66099c7174e4584d209c477d48db91b639127b4c21104713c860ad8e789d0b03649bb4e67946217cc4ff4e6584c609a47414e439c863da41348e649c8709bc1318e6690cf219c79082671c8539e67428f871cf12e0e2dc8b82a7ef2c4459f839316c14fd65a28b1907262da2742c26d04de098c74253f38c3e0a929f8c681254d4fbe2508bb90aed4fb606e93eb809601f29f4c5350add4c4e30b9312a7cf114c2df514d8d1a45329f2c4c30a2213727c0c10720fd370e2378f808a4f149c6e147c188de185c3e0853c9e4309a41388f20a7c71a5c85c53e18cd219cc2f2448d811212327c3c26904e209bc7c353df898e14fa9eed0e525d139563348e549edb3b6c2dc8ee69cf33db473c4329805600a419453db8c46349a9ecc38527ae0a0c5e653d782f600b2813c6250822409a9eac2c501ae024a814d029089640c29e9cd1702c54f462a69074a79f0e54182514781c20f3e32c86610d063a641e79207228d4f3690385e68497081c130824a951b1a0c3438b7e950f2f541158a0c948b26dc56f822914892676546899d150d4f2e1158922a793194c1954bbb8d0a1a1c5008bbb04562afa9e3c685009208f410782390d921b1473d8c5705854f1689987b297931a143438bc9140a08ac56153c399ca08f2918d23111494efe0fe8594930b48c403a49678d0a1a0c4b3898499631a0c3438b891576041c4af48eb8d8e07bc0e9859490531a0c34380c3105223aa596c04b19612c2e3428687196125ee341868716162cb428d84b71641259e342868712ce146c4bd49f38d0622149df8a1b0a3a146c4f993c1896e284a9dfc683180e1a1428e851b0bfe2fb425b8b8e910b1a0c3438885177d4ef6083891c923326bc0838918a777116c73d4be78c6e2f9a469c6370c8122163428687177617fc500482f8d0e234c417810711092e7e34d8364919b2e7c4668c2486f30c6c13c8378a773426472c8640a76f03bc20e53b5811a0b1a6f7c6b10b360ad22a4c687071a37ba1f8c3f10a9211f2696c01d1a594ece31285c0a5eb091497a53b180ba017c0318e5ca75b00ac011801d070e2f329d5c20d21194d0e99e826b26854e7634386b70aa61b429cdc52b09e94e5e36586cf05853b4e2ad8ed290ff011443f538f80aa13b2851cf650986428a9c4c4c71fc14e162ad84f2a6f70bac5f353739ff217447dc536f85b2093243ac49910e94dae175828ea2ab1a4c1229154a17f127c21c503ba0760e4c85f502da05a09b41318fb0a05b3e541338f888fe319fc3f84fd78a5242927e7d02d1f9e17347eb502d8ba2173c81653659a7a4d8600f807c96d73b9c76e8ee90932081c1ee843f16d54d7e51789bd045a2692574c22704522ba251fca3f1542089c5284a3f845608a451f533d806a4cf29aec27100ed4d4e01a8070a69f096c12b834b21b54d26018808aa6870e5417f533d84d601ba99cc2690ba21b7a99bc4fb0a414cae229906ca63f0f842488426a63b00c403852b98aae14ac0b3859502be13bc1b381d12571105e00d841686ef0c741bb5311839a05f2985c7530ea1105e0148416a60b0b2c18252e9809208f411b92b38c4a16fa950c21505ce0952945cc1917a2146c6165191894a0fac21d512181ca447622d807ca1b3173c96a87390fca181a86bd0ff084e3c2e0078015104d34e61f28ac08c5b4c443164633893618ca381c6230e050cee19d8f0b00be34e284cc2ef04b541c62b5849d0a9d38ee067884300e51b963728e3a9eab015c91d8f3f84a208da785c337067606ec09245078d6e141a769c4cb09d9394e0f683a707ad1c161c487049a1f015c8904c1b8c464aba487c06701ea) (ReplayFast.packedGroup 6 0xb743ea849b0aca37f2480c6850d061a1c651826f0b7249b45038a2f1372247c25b8f3d144520a601a8683030e201c64280cd00e21ba437791150e5620a464f81b703c6326c2bd836f02a604e41998cab1902088c093482983960dfc1d9441b829a052c09a8901038a106c0c381f7100e32ac1118a531051106e343811d0032106a480c6590cc20d7c9508cfb1936372c6bb80c7066a4ca220dc1c5025648ba1e0d3fd0c461b240118221058a01740218311061e0a441e08c7d0c7a031c403931d19c6061c374826f083632ec7a984b713fd106e0c3807f24a233440db82dd0faa43d424d8cd9083a337a1e0d3fd0d9201b4363868306220c3c14883c106de106c0d8890126c6246436386c90362240431e865d0cb2188c22c85e52812072c4f849018c7a4ff431186c900460884162865d0cb21a1c18883090db21794a04890109664874137882a9203197432c85e51add106e31e865d0cb21b24184862302b204fc0e086d90bca502420d8d6e906b13ec4f9441b8d0a1a1c25992b1228d0f0664d8807030e062448c93ff1a51008e20d8ba705523b1c34286871456106c011830927fa24041e0863d1966126c24c8caf106a41da1e0d3fd12020c3c0218023174e106c1548ec70522201c0c383c10c7a36945e48e19093638525e4c49509023802480c41b174e0aa476380231792240447d8ca6920318f465982a90cba325432c83090c16070436c8ca50bca173493489011ade12cc8af4bc9818e106c5d382a91d8e01741848bc9192a328c31e8081006e32cc47d82d7194e0f7c03886e922661f5490981b30db232925e4c41b174e0aa4763802300860c44187829107822f242408d9b0c7a380401880710dd21e5c9194bc9806201fc02e86871b4618f470c82d700e2201c37481870faa38ac0d98cd9040612dc48c43c18d0e0f040c38806878311dc56080bf078205f25d3c41b00460174364831106120c3c3118291058a322c03f80c700624ff403888070dd2061c31e8bc91b4a35ac6ac8d670902126c6b0849d1a2e33ac0de87d505ba0b6c6aa8d45038a01a4917495b809a047248cc6850d0e32c44ad85ff12311cf602886850d0e1cf220dc41b05660aac6a48023061218f45e493fd1ad60b5c6728d5d09322e9a20dc2b300460c44184809f01424ff420d8ba719cb070436c4ba79ab218f46b58d5d07ba484c2e691b30f25106e342868700a2024c209841b0966009491a402386120c3c01180cd018e346461f8c849457015c20d49d780aa047239ec3e50835008e184830f1792008c68c8d2f187e0aa46428ec711f6120469b402397924ff431e865d0cb20c2418786230522008c2f385e500d2127c8af873d08b2275c6ac8c3f041a40e46518053100e062466a49d78366017401b89d705560acc6a48d6b05ae4b6c6b092fb00e1275e01b806d13ae08348ef903900a64d8a4ebc1b300d21b246b282c5254201c419986e9222a04bc2b28ceb1ace13e4093473d893e1a148448c5b0056007c11e8d591ac21cf4155848119151cf66b586850d0e352496d8d610c162e9c2008b8680474ff431e805d0d0a1a0c184802300d249a412b926f1ad600ac1028d490e7a10dc6ae85cd19c91cf631e8d6b05ae020414884b311f6457c6b081b30c16125439e402397924ff431e8309061e28ac61f82a91d8e35fc4eb8023003240e26bfc4371adf1a14341841919cb2eb44fc85ff1749275e31e93fd179228ac154830f061230fc76386610d9212cc23b915f03663e1c4eb8e011966120470c49d799ca275c1348d7f192212046c34ce580ba173c6488d6f1b0e4c7416b92fa93af19e44dd8a331e52275a515c6850d0e35ac6a28d590b9e09a4515840114112f269fe863d0d0a197432c86870612104c22985e51792095c8948d6b1aba351416d826910e92f263428687003a3392543c2db04d2486a021c0ef008504ae25a82028087010c03686851c2e039c341830f150e06cc09581c102ba0dbc1998bc9197e33ac68c8033024634560668c1da10a1bbc9fe807097930c240138a870cc204ac0e58659061e1a0c021806d038205741b7836504ae172419981cd01ce00d431e93fd17921ba460e4bc9836644543cb81231a2a33fc5308d10950f2a1c010915f0d061a1c25984b50a712a1e543804300da1a1470b80e7061e359401a8bbb066604b40b18d0d1792364609190850dde4ff460ec26f00e92f2619980a7013a06ec4398de90686362a5ddc6831e252a1e285804300da0084188830914a6030c09581c102bd294e3418687096612d45bf4a17844627ca463cceb09f63572111c6830d0e088c463850d0a2a2b22463c2230d06500c5e442238d0a1a0c1118bc90a2230741158a2684471a1434186870a1a145454340438622010c18482228c0b12b421d4223803601f43428e170042009c32e86590d0e18f422d8a53096e12cc23285e50186095c09582231a0637cc6ac8df91afe106427d8263142d088e32c865d0bca1a1470b86830d0e088c6758d651aba106427d928b08022212111c65d0cb217942dc8223083310642e785d11c1910666c885cd1b05088e34286830d0e28ac94582631b15010e187831100361a1470b80e70052009c343830918a25034199812d189218f49fe8c79281e31340da81230e2e44343f18043096e106c63285b90446095c62a85cf04c6))) (q (ReplayFast.packedGroup 6 0x354425b8a1708ca2eea011c0430046006432e865906120c3c31e803f01d6179412d81450692317a075c231280e503201fd3fd0086008c00c868506220c241878291007e1164075812b22422c2ca088c5081d7325c61f80eb18923104029906b188904ae22c9400807f4ff431e8043004601a400c865d0cb2198436483110612188c2f29269281249bc12b825b003a081401f835f1b2604ac25b807d18f231246348c750b9a140c5c8403f82b6054c6248c692762314462c8c45007e020407484330e221b5c1ee83e118ca1cf4636412b868638c42328c5e8087008c0ea80430cba196436486870c4604ac104863d03460584023811d224217940cc9408834718f4034865d0cb20c240d1821f151a12cc22d915f0bca04bc12d421f8c7a01a4021865d06120c3c5dd812f22be1b642598359242108260ea821f02c904ae01181d500861a14341830f06de0d24095815f2756082434388288413006431e8c5103aa31c4342865d0cb21b2434183090c4650242f286d904fa12dc22982230412319213ec6c70d061a1c5bf81cd0b2904ae011865d0cb21b24311812b0c7a09f4a0482310bc909f60a790e519aa33743418685056639ec65f84b7044608262dc8885247e2fea095c14f0d060c3c011836f06860d24148824b1a1a04ac6f4805f01d210cc15582b30e22369c6b291750102082416a827d007e1b5c1ed863d11f638843058e1084970c3c341836f0692197432c86c90c4627cc31e82310bca49a4a048e7b096e285c463423198ce007c89040eb8d0a330a011c0190522008c62a80eb1b1635dc0a78143198233bc4f9906b09f632449dd8d8281d7056c6bb40238032008c075821f028e317a10fc067061e0064a06812f22be294c63840eb804604dc0a18ccd03aa008c1878137028a068c0a1830901d6375a0d1c0670d8e165425a81d122bd03ae0ea86c70d920a4450b8d51187e0aa40d88c9b1b2e062474b89670df2467c63b85f51c71008e1488023034603ac10f815b19f641ac0a8815b1999087e0ad8c9a81d7068c011830f052203ac10f422f836a13ec093421f8cb219845dd812b029e0d82075d3fd034618f432c80eb00ca1984529915f043e072c1b2421f8cb219742f58d6f083225ea0d1c0eb0046006432c8661061e0a44a068c4918d231041b081b520d631140a98c7109f6049c38c87950c7a4ff474d8c7881d7008c00c86590cc21a0c184830f052203ac1b7836503463124620906b188a054c638806b0cba196431e86d91b26179c63c88eb18ea173c27c857d17dd068e32c865d062218f424f845b0bce01f400f8434825732ac686906b19b903ae00c86590cc20c44187829106c2503464d8cfb20d63334023911c8047006432c8661061e008c075836127765032075c6610cb21a0c184830f06de502c1b240238c7a19749fe866105660aac10f8019061e03ac01186590cba17ac3418c511892316463c8c69040e098c0da80810932174c6b790d913d228d441384b703be2892075c0430cba197c1888065008a39ec872802d09660fd48af809302da11e2011c2d305b636b200cc1a3019a04ac187868306de03ac1a28343066600641558023006a010c14893fd26a61ba43759115227e1cb4117887304960b6c13085c9040e31dc11885d10b7236b46cf8d9b095a15ca117c68719de10cc4148cc0834704ac187868306de03ac1a181a3066600641558023006a348468e826118ee44fc37483c081d7068c187868302560dbc1998023006a0f3c0a3815301d634ac65d8ce7037603a46c840eb883604ac341830f079e051c0758cff05aa06dc066802304120204330865906de0d940348019006a0a449fe935304de1bac476872d091e08c48af85b9039a340c688873d09263422075c0cd0046106c10480810cc21964187868302560dbc1e7814706ca01a40a98333006a19e414881b5105630f466882d527fa4d4c13786e90dd6206c39d91150e5a123c13d8123024e08bc118915f06e603ac8dd85b3039a1d5466f85050db520ae0668023061e1a0c095836f066600d460e843288370c3c341812b06de0f3c0a3815303460ccc00c82ab004600d46798cc51a42345421943cf83460c3c341812b06de0064155802300da010c34383cf0836057c414c19912b5106e1998139069232ec6628cd11982033416a8872879f068c187868302560dbc19980190556008c03680ff02be4d8c033834922be294c69d8da71b160334169887283470c3c341812b06de0064155802300860c440a58159027e068c0f781f708361b1c33086c90d0e197c478817f070241c41a183cf00d620ac417826119de360c27d8d8a88371b1c33086c90cbe337465b88f102fe0e048388343079e3304035826119ae13ec42641a3861e006418881951ea504ae00c841b032a106c1888309061e068c68b81c30255068e34380430032106c0d1806d06220c3c0b185931ea5068e0d1895a8837008c1378d29019a008c00c82ab1b2e082401a8311052201bc375872d046220a40cc806d02ce106c342868708be104a414d08f083716e46e743c1a7fa01d200cd3fd0c461b240118221058a010c343831106120c3c14883c101fe106c414811d0032015448080c7263a1ba492880c700ba18f44f886850d061a1c13785b924da28bc50389b9096e2d9c51449f180fe377c7008d2f036e) (q (ReplayFast.packedGroup 6 0x12411e85a327b90c561e78ed9016202f4930825704b63b6c199826d1dc63b840ad8367062a3bb44ad8ee909f608bc38c8795123218f424c8ef08feb389c05e826f1db63b8c445834906863b5c1cd87c783823b622b4c4f7119e15a43e387908d4b126424a8ee91dd6177e22c8c5a87e3140c215439b9c4e3b941cd8ef107e209bc3fa8eda87e31a941cd8ef11c4e033477281b3017e02f402e8c7f18fa298419991df1db600d484c8255254201bc2e485df0bc23b7c37690db1dd212e483d84971dd60fc47774a6187363bc471380cd0366298476d803500de1ba40e691151dde049c28184f91dd23bb42f08459249129861cd8ef11c4e3b943facca71dd232940e68eee8d4b389c0668ee5036602f477082cf077609c435283331a02453a352ce271dca0eec16780cd11163b6c9a1829105264aec76f439b9c4e033477281b3017a327c3528ee104e20e6c3a883330e9e222c376933d1db51a9671380cd039a3bbc24d8c9f1dca06cc05e80b700ba31fc63e86a504de3b6c771820d11163294934833306960cfc77485db0cee03f45038ee71aae49ac3fa86e88d4b3bbc24d86a50666477c76d881b90361f2695080811dbd1a967728eef093603340d9914f0f9229842e4926910be206c76d439b819a0eec13886a50735329e05e85e124c1329606681b30892140c24b878f05ba0b3c7788ca38c7a3b8264fc2dd1937072c7724c9586660952648c05d05b6173c1bec8270faa001c1be4c5980d6030c91782c905da0b8c76f8edd1dc2082c62c82490e721ddc6b6860b25b63baa642c4b3240d32064158e26916f074c45b4c7981ca3b8263bc1cf0265279676b83cf01ba0b8412b8c7700fa279406e807d087a0f3c76c833302b63bb487291210c7a3b9c7748ef107ba08bc843921298ef3b8c0258ee702b63bb4225804916b23db403c8baa89a7038468b40f980d20d4c33b83e901f2132c26948eb9dce0f744754c6d88b64d8482e4435887a113c21a83e31dcd31662e885cf1dd233847784c558b920b9c76f82e11dc20bbc778805f059246cc931424f8376017c19a890b22da46348cf8011049d242e005800d12150d560da81b71dae0d547724c419882037c7134c418bc23ba40628035089209bc03986f101ca1d4c7708c3d85960a4c1804c1d8af6079a4bdc50312f530061bf839697f736fc7714bc99dc6377476d4015a5aa325c76d401380260054092911b04912eee3c88793210a4434092801104912e9e03280dd01852d9e1b8818702f92d7e0db82cf0fa912e604082d522d9019e0338b0b09722d3e09f8ee29617051c7714067828a019a546c2cd05a63b8490f8ede916f128c723406798fe31f409e80671dca0d441ab89df1dd2126445b82f11de1277e6f58c668973059c1a28ee500cf3b6409780671dda2a3405980e501be3b84713816707760d241b3836b1dba09944f689e30a2a145c4f384b913bd2a360978067066602842478eed18fe31f413e8e2702ce0d241a683411dba2a3477493471bd6172469e84531dce355c13486e9227e4dba546c0a10156123c22384991de2030c17582e51dbe3b841058265048e2a1e880807694a70fac6334a259dc60d2476e4a0787d248924f8cee313d30d2476b497b82663b5a4adc215041a0af400e91208433083476d895b003a01f410c84570b863db451849679dbe3b6c77082bd0526259a4adc219042a3b7c11080b501ba3b8415e829312b6115c2e18f6d12cf09b44cf495b8056422245bc497116e3bba48cd2d721ca3b9a480c2eb095211dc23c802b0a8e0a3c52e828891e30d2477148eb8b9a3b9c7b6844124264c1c30348c7a5ee01f2442c07504d209bc76e888b1db51d0616b874090e70d0c771484d98b63ba21e2c081078920d607a9250904b0934412913f00060df2052c0df014a10f464b43cf82aa3b8a052c2db0932174c13383cf0ba612648b4919f084e0054052482f9dda20ae0ad8ee28cf303440dc86789053019406f8d8e8e7b3b64396c58d0aed19e62e782670b6602040068edf1a360dfc174938c8b670b34030882721f208141058291213a3b7a282c5cf0a0a2a1a2b9c1bf0a9a3bba282c003001a379a219c0771c4d106e8ff8ed6879f1fcc31843c18e961e5c31843739dc6050c0a38e27088e3bb213ec1431dc5092e2e983dd093210b2046c38d011a06c2118cb79169e0e4c597421f96562ddc1c98b4c841303340f041a3870a3e1a095cb5f12aa041c55740eb8312201a011c4c70f81006600c8023025631340d18159027e31c462489f309f613e46348c7500d603aa0d1c01918be04ae0118683061e04ac1b78d290346055c5dd41a3861e1a0c095836f004634a409e8cfb00ca27cc27d84f91ba23764075c1c701d504ae03280230cb21984095815502b6050c69d8ce7049627cc27d84f906ca34cc69f81d301d504ae0118d290256055c6eb412b804634a403289f3027a008c69486590cc233ec1af84fb09f207146e88dd901d712ac8af403f9aca33ac41a8d5c80470064188830f00460ccca06803f008e04dc03e815117761a0c1b78cfb0d0a197432c863d08b6376c6e885e5180100fe187801900460ccca06868306de075436386c90522333401f81b119363a5c37c91690c7a43949fe8ddb1b9e246422d8dd100870f74909403f861e1a0c011833306de0064a0682b31cf6) (ReplayFast.packedGroup 6 0x3d476b805f004e31cc95082551dc23b7c176831504e23b940dd825d24c60e4c3a99304824b049471381318052319a092c125091e03ec1998027002a04c4059827104d23b849038edc826309541348edc824b0494050848f00522f22092c029091e039c05480f51dae1ba488a8125211201b407d84591dda13e477784b11dc209c409880e302bd04c637887530dd244fc050848f0bae03ec01080150186176c76e85e105da22bc7788ee51dbe04c41c9825c8bb7175c2e480fb01ea3b5c0108015066a39d4772922f1dbd12c607a8ed70042005425845d7805233b2258cd9301ca3b9490383351db903ee24f8029211210f407d90850dde116c71384b11dc20c549ae41fb88a6355c77340fb81ea3b5c014801518fe31f42ed8ee50ee202a40da84b11db23b841e780fb01fa389c0fd8edd04ca10ec2eb80e318b23bc20fdc2ed03f51dc607a8ed701ce048a2edc0f51dae039c0dd8122896303d476b80e707320b9417082e305be3bc476e8ee51dbe173c71c910d0e2e3812252d11b1c710e6600a86d883f7008400a80c301ea3b5c0138c7f18fa06f40da8eef1db207ec07d85db04ad097604080f51dae0c9c0738027002a06ec12e8ee107323b74170839d0dba20bc77885e104ad0e76170802719290e6607a8ed70376020402f8327066a0e7424784ab095a2a0c7778ef115464b0a12ec0f51dae06ec040805f064e00a42528eeb04ba3b7419a84b1193e1dc48b6839920b6124c1dc8ed91dde36940b8905e8963123c25584ad24c63bbc2588ef084bb03f407d80f51dae06ec02f802718fe31f42ed8c410182123c25584ad04ba498c7778ef1066612c625892c2988331f463f80fb01fa176c64844a581fa03ec0148c7f18fa12946528c411db93296252839d81ea3b5c0dd832700520cd464f87710739327e8cf8cfd1c71326e8c6833304b13246014843a9883176c21d4bc980ee10f48444a8d802a31624f2c0e31db1210600a826704d23b845d38e268bc7008400a80c52359176e2ed85e30ced0c9e4f282c9004e09544f283271de20b74420432789460c9a530cea91dad0c9e4f282c90042009c00a80c3064e0a3c76f82d51dca095c6208bc8864f0b2401089e50052006c0138c7f18fa0c9c07e8257047f176411f49e59dba00844adc2db1de200542518a8c923306f40dc8ed711d72d3c76c482f893220a636c8ee88feb12b400a82e5174d1f9617291ac8f8f033403840098e7244fc3ca86e9084e002403a474d85ae1d32380c82f01be12841cd8ee9079e3b640328015088a030c3808ee101a21f1c41482ef05d63b9476e8edf077602dc2e88e75233e1d3c98247c79dc2037c7748ef121ca325c76d826d11d51c0603284a101be00540618ee9240e0b9476e85d10bd202dc4fc44299b9210921cdcd4701be4d82117c01505920b445d38ee0816f098c1338edb18ae3b82055d10d1c71005605b8edd01621c0471383cf1db200541318ee31db6056c64b81431dda116c2148ed71dd21e44842822e802b02ac77087011c4e0f3c76c80b71dba02c43f287f51dda1f1c38c89e51dae256c1178ee908b6005448c422f816e3b7411781cb0735256e3808e27016e3b7405885d112b63ba400f911c93cb1c0413e8e268feb1c0464047e58e02389c41787390f8f1e5421487011c4e02dc76e80b121ca01f43e3801f12b51f1e3808e2701563b843ca842918ae1f947738f6d0896181a214c7011c4e02dc76e843d08ca116c2308eed1dd23b9c2e88e4b09ee13ec3e38eee81571c0471383cf1db202dc76e81b304ce0b3406887f5087a119422d84611dda3ba477385d107ba435c05584970e723bbc3ca81d1085213ec76b495b8b92174482e8ee88feb02dc76e82670e02389c05890e500fa325c7738f6d003e4cfc4fb844118ce3ba23e3c1d11dad1c0638080cd0f8d1c064ad80b71dba09a40d987011dd2174422490d705b2326a380c7011dd6020c05b8edd04d21fd4777895b036602fc6488ef114c23bb44f28d5721ba3b9a4f2c0b71dba01840d986e913ca495a530c0b71dba09a43fa8eef08a201dc3768ec119351c0605b8edd04d2256c0d98c5b087a1414778870113cb0b346514701816e3b740d981c903961c02282c26905b614124adc0b71dba09a405f80a10fea3bbc24b84931dd23bac1f5847691e31ba403b47f5816e3b740d981d103a63b5c97c8ee48e03106c77240ab815602dc76e85d1092e093477781d103a63b5c1cdc3351dc90c5606880cf1db20f3c713413185a20c1205bc39b016e389c47887f4816f02dc1cd81c31db2033402e81d11dde073c7728315036602f403786f10dda1d4c09882552542083476f8edb0e0212e4770849b123318f4778413191e20e6a05bc39b017a02dc63f8c7d006a00dc76d8ee7041a095c12a869b06a604c4503484190e63b921cdc39b105624621cdc7c71dae072c1cd445d817e02c422e884100f924663fa83cf18fe31f40b0833f0696277c1e78eed1dae1fd41998ed91dd213ec11787190f2a0734777849712311fd60e68315017a0954058801d04323ba40e48ed700fa3b8c0ad8eed09f60f3c76c8eef0afa4f0218ac3151dae09f43fa431592b60c543fa495b817a095400e80b10fea01f422d8ee9017a09543fa820d04b63b8c0ad8eed09f643947b68b5917f90c5618a8251023e2794770826d1db6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3ba422480088263389c0668ed9169e3b5c18a8ee105c23b741718ee5066a09a41728ef10b9e0b7c76f8e75227e1ba439a9085013a048c0028075087a113c8368ee68253005406283151dc21f9477886d901863ba424e812107c23baa090c449242503ee00a8069115e3b7c374879701860bbc7788495246502ae0dc9256813703943f2405b9db2389c04d805b1945026e00a809b05ca17ba02dc0a1015200540348edd02423cac132805b06663b9403b8cdb0dde0ee439581e70af602aa04dced91c4e3b8404d8015223e02ae247857681370bbc1788edd1e563b92010c02901f63ba4010848f092e12441ce8eee804303d476b832701ce008400a809b1dde081c05581291de2175c25780c301c6159476c8e371dc104a604d8eef0156008409485651dc104a607d8ee903ca3b742e9809b1dde02ac098820701ea3b5c193802104ce10b40da90771db102ae10381e51dba03ec77480f51dae0c9c12e80ab078e3bc42e9824f1dca0b8c1748ee11dbe099c73a87390f2a496c1258eeb20ca3b9a055c0c1040e079476e809b1dde03ec77480f51dae039c04e83151dc212c417282df02523bc476f87170ba602aa1e3c20703ca3b7407a8ed7064e039c17882eb1dca3b7c0dd83352485097610381e51dba026c77780f51dae0c9c073854d1dd6020c12e83c71de20bc477281bb23f10f1e12e809b1dde1534775853b040e079476e80fb1dd203d476b83270ba6093c3c68ee50c160ba476f425d8182081c04d8eef01ea3b5c073809d062a3b8425882e505be04a47788edf0e221e642f0420783ca3b7404d8eef01f63ba407a8ed7002a13ec7768207062a04c477080c10b1212c417282df0ae23bc476f85d31c721cc42f0420781f63ba407a8ed709f63bb404d8eef0042081c0da8ed920ee030437b420783ca3b7407d8ee90bb63b9410382e305d20bc47708edf1de2020410585d304ce4b62103c4a501ea3b5c0f28edd078e3b8c19985db1dca03ec77484fb1dda017c193801522da1bb42f1820704ba212c770425d84ca0972103c1e51dba03d476b805f064e009c1e288271dbe081c1bf909d24123b6c9228291077243ec77045e3848a108c03b8c808bb703d476b81e51dba0cd41e3c0f51dae0c9c07384a50db90e761e38eea83cb0e740f282e11dc20c5407a8ed705da3b940dd8c5483cb026c777839d05ce3b7c1778ef101020c9c1708ee1062a03d476b805f05da3b940dd8d8503ca17843ea8725018200542ed8ed9077606ec60e85708bc303ec774853b0a9a205c77545db873a0b9c76f8081064e0b84770831501ea3b5c02f82ed1dca06ec6c281e505de3bc4060809b1dde03ec77485db09f63bb42c585b320ea3bac29d88168bb70e741708ee1062a03d476b82ed1dca06ec1738edf01020c9c0738027193516ce25393d0894b026c777802901062b0477543c78a9a11f21cec09b1dde04c407d8ee901ea3b5c19380e70042009c00a907709423b6406181b501be389c1ce84fb1dda16242b8854d1dd6020c474439d81363bbc07d8ee901ea3b5c19380e7242a1e3c04184431dd634e477341318042005406284748137026c76e8027073a0f1c18a8ee105c204c42e48256878f03ec77480e701ea3b5c1ce81bd0a060c9c477918c873b026c76e839d1dc20c5419980f51dae06f4013825918aa095204dc0f51dae0f1c19a809b1dc90f1e2ed8ee101f63ba42f08ef10ba6129407a8ed7037a140c19380e70262242c8c6409b81363b642ed8ee101f63ba42f08ef10ba6129407a8ed7064e039c00d8021002a0ccc77183c724123b7c04085b3018a03340618e27096601f22d9c1bd0a06485204dc5db1dc203ec77485e11de2174c25280f51dae06f42818327002a16cc040809b12163b7c12783331dca3b8c1e3837f075916ce2ed8ee101f63ba42f08ef10ba6129407a8ed7002a178c2d9813106660cd45fd8ee4894b03ec77480f51dae039c16f82e31dbe3b9419a84a51071178e2f08ef10bb63b8407d8ee901ea3b5c07383710bc60b8c772833525861bf441c45e3879e389c07d8ee90bc23bc42e980f51dae06f42818327004223d477582691776203a2f0c5db1dc203d476b81bd01f63ba4281832701ce0b942f192150baf00a4013808101063b7c2eb8eea8bb703d476b81bd01f63ba4281832701ce0c542ed8e27079e3b644178ef1242a009c0408edf0bc24daa417c31501ea3b5c0de80fb1dd2140c19387718ba6099c21645e181f63ba407a8ed701ce0dc41bf8ee5066a20e437e905a8bb70c5407a8ed7037a03ec7748503064e00a40138265085a174c77885b30102020c76f8eeb05d6175e254828f02f611f22d9c0f51dae0c9c0de80fb1dd2140c0739214885b43fc785842c84bb056c713413181f63ba407a8ed701ce008400a80c50186128424e8eef1d523baa092c2ed10e6095207dc1311c4e175c2e480fb066603d476b83270052008412e8edd066a3b947718125013a06f40da8eef1db212ac1e492091d323b7c770820b04ca092489f86e91791049612e8edd01ea3b5c07d83351dca0c9c2eb85c9024a04c471385db002a16cc36c8ee08b670c9c18a81250bae17240988e2704ca0f1476f80f51dae03ec19a8ee5066616cc1dc92088b670c542d98305001a4c3c3a745db85c60ba47708edf062a09941e2425d8262389c09280fb0666) (ReplayFast.packedGroup 6 0x1cc76e82cd062a0294713826501f604a477280251dd201ac6c74125801201cc76e82cd062a0294713826501f604a477280251dd201ac00a849b09263bc477582f1229103ee010801502490096010801501f602a4012812580ce04ca07dc0731dba17440528e27001209941668315045d009600480731dba0b340528e2704ca0c5400a8ed7004a172407d8ef1094608bc24b8eef0e5a016a07dc0a51c4e00240398edd1dae0b341328315002a21d424c8771088e140c7768eef0b1237c2012c00900e63b7416680a51c4e099418a805d004a3bc42e98499120a0df2012ced7001201cc76e82cd014a389c1328315002a1744224890511fe208440e8eeb1dde016c0128edf150e39d2012d37b004a2b02039c1250012029471380fb04e20b241778ef105ce3b7c1768ee500e610f418a80a51c4e082c47887970c5d082e1778ef105da3b940528e270932125424d8ee91dd63bbc2298ee71c4a1bc43a987511db2081e2c685b280e702947138315087a020402e860b1dd64dfc773803700e61ba437887530ea23b8c76c813f1dae06ec3ea8499024f4b6c77440fb824a0b9c76f82ef1de2002418a80a51c4e09c407d8edb190630f4305874f1dd61bb49bf8e251dcd03ee0048125014a389c13882c9018201a418a8021041a03ec6878ee71c4a1bc43a98301052243a423b40fb841a00240528e2704e204941738edf05de3bc4060806900423bac30580fb1c4a3b9c02b802d07c63ba422489fa824b01a400a91491dd6049c0928ee8824f01a400a86ae824b01a400a812508ea3bba092c0690012029471380150186128c77885cd05a22464410400980123b82009c60b0e8100260528e270042005400485c90416004c76e820724d2049c76d8035093e3ba42e684491de201cc25484af0dd23bac7779133114a3b8c28189e912f5004e00480150b9e17447788ee905ca0b02004c0a51c4e00240348edd04d22154004806b00d23932004c0a51c4e008400a8c7f18fa0024134826f1dba3b6c771920723be08341a58349091e0cfc0098a071dce127c70d8ee88013086477880a51c4e005412681251dba17a4125921d01863b7c00482e3010239d4772919f227e1ba403b80a51c4e113c2288ee71dda39a43528ec11ddd049612682191de202947138015240e093c7748449093a12847758eef07c204843ca86f3024a477c76d803500e904960528e2707c204843ca86f308921a6c0928074849f0b841cc424d802a093476e820705c249a476d8127049e20a212ed0db04ad093e0528e27089200d42478021002a41ec0398eeb0dd2129c8998eef08560fc44f8897a849b086477880a51c4e005416d824b243a030c76f80091cea44fc374824d1dd21264117424d814a389c21a80a50865092e16d80a51c4e0054060848f024e20a4117c4490dbd049e0528e27024e004a10cc0150135082e0528e2704d209bc76e92691db504960528e27004231fc63e8005006e00d47738edb23be0834503833306a62982052c0df043202947788065002a049404d8ee0824b3b740528ef100ca00548d6826704163ba42e880a51de20f3c76c82eb05e23b7c77281251ce908660528ef100ca005417780df2359082e06f80a51de21fd477084ad079e3b64032801501860b2417782eb05e23b7476f8ee504ce082c05b85c9049204968cf874f0ea1029605285c90b9a3ba405bc0df18d9029605b90e510563bb410c8edd014a3b6c1318b6a814b02dc774849921ca3b9c22083dd084e1e4c886812504323b7416d822f01be019400a80a51dc209f476b83351dca0b8c25980c2845f037c0328015049a38e41338edf1dc212cc90e42198432241409280b71dd212648728ee708820f74213879501be018c1e78ed9002a49bc76f82d7045e0d546c28315190a3b82117d26f1dbe396472b8ee1057a3b6c13682931341086605b8ee909324394773844107ba109c8b480630c4e0f3c76c8065004200542f482190092083401685a90bca0d6434d8ed723be4a8486f81b51dc23b7c77283150971086631380b70bd2049487280df00ca00545ac8219096622ba10cd0e51eda049406f8015190a259a092c0b71dd24394773844110563bb406f8c971eda1c0477784f717222d645c740b7893e01940108125016e3b84133826d1dba3b6c024820d005a0f8c1f792e8816f049400a80dd240e3b7422d80b6824b00541258edd024a3b8406e9206824b092c76e8219024a093c7774125845e0f3c76c825d024a3b9212ec49b07821d42125c22f079e3b641278eef0372097477283271dc20c541258750864f093c777822f00ca005406e921d1dbe39d439c87770c66182c5298eea84bb126c1e78ed9002a19e477082e3174d093e22d839a8497018403280210e9e1d2c8cf90f504924b5477582051db60fac024802c840f00540f2c0e5240d04c613283150dda01da094ced70376106a093c0cd11d5004e18a8ee1002a01b400486d91dd2033476c8ed7002613ec77681591dc5004e76b83151dc2005403680090db23ba422480a1013a027c0938eef0bde12840348edd108217440098bbb084d049e76b83151dc2005403680090db23ba422480a1013a049c09483f100d2174476e412788921e443ca90850de6049c1fc8333000a2212004ce27062a3b8405082e505c20b7c7788edd1dbe173c1348e750262)) (q (ReplayFast.packedGroup 6 0x4daa1ccc59306c50df67fa8e2a86530ca46f54375a542096c176838086e719fc9394337a17a0cda005c00b0bcd0d660e8857686ab2ed45d18515172d0d36189800680d708e411e862323e901a617881d300d2447c25782f103a60d341c5806922b646a40b98367076d01a61a681d3095e15e4035806903a60bc42578173076e0d9c8df81af22ed0d3617881d3095e0ecc0b98578869706d40f143498ce60c8c19092a325c50d060be8183039a153a193c085052a3c0a18ad267062a0fec4fb43158802499a180c36724e9028629087b30f6a44cc3948425015202840f142e7892e15f427b8425278a1482169c39316b50b0613785b900ea4b84201427d88fe31ea127c44d10f2465c3e3424d8c1e1dac1ba424b993245dc1c042498c36185c619401587120052123c0ef02fd08be0268cbc841703bc0e0817e810f021c1058531180d08666f584368417082c04385530aae142c10c8531264e305a10cc5311851082e04385311875021e04384e70a5e2ecc2fe85f718663c7461b4087810e154c237852f234a2e6a043c5570416021c10c852f174508662a9820b010e142c2978b9b11062e5a0ecc9ff0bfe2eaa043c55309ce076404385fd181e17dc78e8c1083b3155c3018a28810f154c72f84e70d96142c30180870bfa165c2df8a30810f180c2fb86170cf6222430b807f010e10844028fa503b21fac2a0860d0ac60b5c318877710b63612105c98b0aa625e4237855712fe142c3b2897684130fcc23d41fb8d0240f20ddce651d2a09bc7c841299f1e09a474041278a6e1a6435441259c9e0e02091c6cd07a103ee18f872681c30e2c8c040af861e0f42052c2d30789028e30f8d40811b187c89b407385421c541954067881613c433892e280b71d6468f40258bfe284a010c55b09de117c9c240158c464e72006ca81183d002e339866506b90026178924a800f0e2c1ea40059ce2356a001c0051dba001c0018009004200540398ee105960b3c76f8ee5042a0dfc928909d030a155404640058012000c057895a800700240718003000a3bac0058126800b009476b80a5092a124c002400b804a3b5c00480a50932125c07180059de2016c77740038016000c76e800510e6029471390df0245001e0718008800b038400580031dba001c0128ed7001203140528e2700ba43dc00280350dba3b6c19980fa800f02046008ede8007003400480c500e63b8403383b9279e003400480c5014a389c03780e10006001a033c00d0016009476b800900ce028c00340e18012009476b80a3836a2792003c0731dc200340128ed70012031405a80a51c4e01743ea916d21ee3adc374919f000e01dc124843d0846172421c8ee880cf009476b8009018a0294713808101463b7c6d09118801b002405a80b31081002e0128ed7001203140528e271dca06ec00580671db9002e0128ed7014a389c004800d1dc2038476c800b23be3b6c40d80a51c4e477c091c26f1db5003600580a51c4e00341358265024a3b6c1068edc801b002406280a51c4e009476b8ee50376003497c8edc801b002c0528e27001a00d476d80fb841a00240598254801b009476b8ee503760294713805d0012031487b800b1dca009476b800901660204001800d1dbe03ec76d820f024a048c374913f0252222c76e4129866a091a092c00901660294713826504aa3b72091c009018a02940378e2681f7002c0128ed71dca0294713826b01f63b7419a884481f71f24005c0251dae3b940dd8009018a02bc0528e2700420ccc07d8edd024a0204041800b1dbe3bac10a81291dce343c76d80e502463b82098c58b0b65048e0919117267904a60048c79024a002c0128ed703760ccc0128ed725de029471386e91c49049619980251dae06ec00480c5014a389c02e87d50e4a009476b81bb001203140528e2700ba008400a80e301ca3b6477083bb1c3e2d9c10440fb804a3b5c77281bb001203140528e2700cf09a497c4025804200540998a25004a3ba42e880731dc20b340528e2704ca00947748021002a04cc0338009018a0dcc36f407381ca0022012cb0b0042005409980670666002406280b5014a389c63f8c7d01c6039476c81671dc20d241a2834d06823b74772934704ca0b340db85c91049002607d80251dd201ac00480731dba0b340528e2704ca0c5402e8015093e049406182eb1dbe0204094916d078a1bb42e48e2520c63b9a094c125004a3ba4035849f002a030c1788130824b04a40128ee9041604947758ef1004a3ba424f801500d607ec098922f1dbe182c0398edd01f6002416680a51c4e099495a8e7483f70494775808303f6009477481290417172485f41fb81f600240398edd059a02947138265062a01741be41319dca127c00a81bf036e1cf477741299de203ec00480731dba0b340528e27087a04c43f985cf0c61049603980251dd2002477881251dca03ec76e80a51c4e0c54094843d0a0a15cc8484129804a2132092c0251dd2127c07d80a51c4e00240398edd04ca2a3207dc0251dd201ac00480731dba0b340528e2704ca0c5400a848f01f604a4772922f1dbe04940fd8ef120c63b9c01b806f0dd244fc2e78e7483f700540128ee900d6049477884951dd6123c00480731dba0b3418a80a51c4e099407d81291dca48bc76f85c91cea316c89f86e903f504960928eef0012) (q (ReplayFast.packedGroup 6 0x1ac4619476b874e030a26ec4c3020e1dac26e4c3d825e030a618caa315cd30b630d86bc983b14ac2ab859496771b2c3204b35845627fa57dc1fd000d03860fe80e107e50b4e59d8afb16760b4c59a4b3b96760e4c5834c01a3320d922c0c5610b0109361c9824c97f711ec1b441e9870e07a25f3c61f14c92e962fc8ba48f771eec2a14bd384f244425e6c0b320dd2f269b582c29777156c8cd84ef099a353a5d6c68120a52ea62b0858283d3045c2ad81f70a5606c49c188ea81f3059c0b181e9026502e605c80f881e302e40784ba7817239aa5c8c0b91fcd134605c84d0899f02e42674875817221d22b8c0b90ae11dc605c87708e7302e439c47b581721ed240ec0b910391ece05c87b28a0b02e42824009817200222a0c0b90a81038605c80e0869302e41a449278172249a1a6c0b906992e3e05c9148940f02e4503409b8172026a5bdc0b927b12dae05c939e96cf02e49eb4b59817245925a7c0b91da52cfe05c8be6961702e49bd4ae781722f32183c0b9060d23d605c88f4958f02e47db4aa9817248d2551c0b91b292a5e05c9368951b02e48894a8781724df2540c0b9254529de05c922e94df02e474c4a6d8172457a530c0b9223d297e05c8d8e948b02e46c94565817215922f7c0b90bdd0c4e05c8312818702e4061402d817200b2265c0b9099516c605c9042849b09e412645af8b6216bc2db86ae9487187430a8a6693f317fc2f889f8946b1ac45d9409981324a7c02684f2944b463c2a749fb8a222e5a4f8c1dd13c927a65c4840117512796861858493af1acc82a49a186864a824cec37f03010dce2618372930b041c815497f89861aba4bdc89f012925e646d81891c651526312854891ff124447f48cb9f9a174480f40b9919612dc05c49778d661ffa4b3c8891eb9256e32585ba92a3027403846e58a221b944a845b18b6249c24abc1b903c525462888f64929b140c7b3493991123d6a49ac2212399246626490449217242c48c8c2d0c022eb248cc5fb0bea2ea2485c9fd145e17cc51a466f8ce619a433786750bd64b9c9f0432d8c5e0cb4327865522c523c685286650b8523ae2ad84f48a5b1994333852d212d23a63108531235d03c634380f109ca15c2467c5a7041a1702400c31b0eae31bc40082210b2e3e4a464ca6d14ee14445374429933a29121a9d0a70c810a4e1498ef681f30d4c26880f8801f4fec0078428824b04940c24873870a0e02427c20d10e64de4024823d109e08dc31286408e831a343a048c7810201fc0418f04915f3fb427d8fea913713ec27c8ff29113222428184f92035222680e84fb2041221626c82e6910730146138c3b1e36305243ac73909e1100e26c80410805134635b8677099f1344267802c90e743941068049047a168c974485b8a22146c5094855809208f2426c36b0d324a5a425c04f0479211635a8b5290871a0408388e6908339dc883835c80030b3406780011c7520e60678271108638923c7c78f12a120be2b08b9690570e0c1c0482989161bda413cf9d04c63eea412d2f3137e08a41158a4c90432b542888aca903b4df444d481b836215548704815892e110c40a481781020b2c8b648159b1a00dc4c247b58c4a1ed46be92a2901f45fc7bf47f789ee13e47ac47f58cd219cc2f347f3952e2a4430c8c308fcb088463747b18a26131c2b087b08f970e344c64337866e0efa3b3d27b1f5d0dde1bb876722a9036e06d8c968f930dbc0b047bd8dba0e6a3dac7b50b7d0476014801f02391ed68b282350b8d1ece6be8f7a8f332a944a88107167d1e3e3c789568f2f424c4eb4793818e350a1bbc39306ed1e3e1c9894c8ee31b343b8478d820e489a3bbc67f0d0226c23b8d15f0c810b6656f893503ba2aa216ac2d905aa3eb23b5d27b065d03de07b8c768e9f19cc334866f0cea499440a47418d1e2c6239ec69516651ce6088811900590fc62a983f08013038c00440878ab6021a127c037049d0a8e30c82a28e6b033c9ae473184024ae22ebc4590bad108629784208a7b197429e412786d6049a396c0dd118d1c9e2c38e848e2f031c98e4703861e1c0a380c4f7119d1bf61b38e528bc3188c2f046f78aa64582105c19304151b9e0e490fc8dbf038c79680088dbb036484743b18cd6198c2f286bf08b6179c35c913b0d6e11e40568e8f096e15bc625864107961e6c20f8c630762472c52f860b08b2311c3de878a80cb01945734285864a0a12357c67f25211a9631191d08cf31a0499946338c364202318c67b228118be33f8ac68c1b186c52145f78ab224e22f1c6810fed17861c486e68bb717f493b45d7893e0e622e9c239047a083c9cb45b381aa423a2c5c453057515ce06a8ece8ae3014c8604563852a4d222a0c1cb245d010e22080428a7b1994339866b0431141608d8113124d12e6176825a8963282c2ff8bd284fb207c5bd87c304fa14f2256c06b058d12a60ee87ca894b14c4852447b8c46152223ac69325e910d612b92690b4e1702219c64123be10b699585e88857188c187806b0dcd109e34b918925ba4bf4177888a86030e2c180442182321034278441b9c1e04ca070c38b240203821f9c559277d0fc6762937f22c10fbe3428f8c8013128c00443cf8aae23221e3c68723e502be1c480ae878b041c27043c1a1ca057a1d9c08920920a9a1cec3870a0d0e6e16382bd070a) (ReplayFast.packedGroup 6 0x2c82c85a304a61884955869b268a115c11084b3152e1344554810f0f660da45a884c1151220845a392810a222d12260c00b01721884955869b268a115c1a48c4709824862087c10f1d3d094e34d863704a6179a260c4c10172002c31092ab07ee41641b48b51262a32a4938868d1781134600580b920b21884955869b268a088420785a306921a1456b8b3f1afa134472f896592ca2d1a22bc457109e4b725a3cbcf0a2a2f024b2c51b0a2225945678bf10c2e210a59fc00b017218849559059268a27e611089f895af002c05c93450c424aac207869b046e233c22992dc95132a2428d933a92cb4adc4b2498ba62a262c5658f1118b12a5e05c800b0c42117c95549f987ee262c56586e515a9262e33c861717be22fc4c549df8c2e2bc237bc62125c636042e040b981721bf22bbc5771c6a1bda49ecbb92199249e67c82c291a7095c4278bcd02b9202631086731011232643585bf0ce2169c43a435f8ce60d7a441c5c70b82208e2088b58842319cc1084811a6f231f2006c35d04ae4de4185800c901b18844679379229608da404c5a706ca4de4934864086bf19941af4211842217022f2c5611845036e0b180db02c10d867ed914b001202ba1afc3610bca0d7a3d6c5a70e711d3e170934e8dfb4e9c9c945e5919e4cb205cc69f001604543108f1d268a015c2d1869b017221ac91d82511cfe16ba05cc0570b461a6c3429335082a463c29c8b7f07c64b744278c472432208c05c833f02c5176e2ab8687022e07dc29585f711d60e1c52e9383036117661fd861f24e116a695e880a8b0b101454b45058aa21b4211dc02b003e08ea269c4a30c7a12ec5c883d488bb0f441e9835b0616134a218c39f07060d9c1e883d3061607b435d4301817e18e2005c00b025f04bc51885f9185d0bce28a8c84825f17c42ff8a368247176c4fc85db174a27da006c1230c81002e34d800d06ce0bcc00584b7097a12d41008c4b01860e9c09786fd060221241eb863d0bca14ac22e8d3d023a0572179c3670d360e7c057850480170034005863d0dfa0bcc63b400b801a16a400543d782c20594023924c801700341b3858507ae0d9c00582530d361aec0f6812f086116a604b8c7687af12fc1b180e507ad16162598c768a0b0e0c443442ba77a2812189c635062510862648553076303bc1a042f3896612ec179862306a70c4c46980c285e7025c1a9809709661a6c35d8313167e094c17985e70b560a321a9c4b30d760c4c31b835286b302c456b4345871210aa04bc3a7074a1aea010c15f068a059a006c00d18ee025c0108637069f072c35d40218762008409781c50a5e1a1c34d8359069e0d0c0b2816113be01e408889270bc90d6629785e70bd219c42d585a908a621d2010c52f0d761a6c12982e30bce2cec640400d98ee00341ac863700410d661ac82530043073435d400d98ee025c00686370a5e1aec1f891eb025e02b4010914504a2176421084cb0a0a16ba210c52f00f210342334021885e32d45cf867508422a1a006cc77012e1eb4058874f04a214bc34d800d0bca19c42d48c810042108443a86cf1676423c11e8927224e05d4352400d98ee025c3d684b7025e1d3c1288c910a5e10bc22d84530e72057c27a81d516760bd42c28c850a2a00323a7c69b0e9d1eb634d86bb04a61d3e2f385e90fea002c338836502721d3a3ccc01f08ed141620283f4804319c428280208e9f3d8422984f08b5f1a1c2658b6a80171a6c005409798ee12cc04b44319092179422d85ae812f025c63b435988621fd425b8358812f025c25b8c828d7712cc25d80c28b5f11640b24585a3d23252190c54f0d8e19da04bcc77096e12cc04b82530976030c19086bb0e9e05b4648867b0d42202c40887a30fa6321464a8489001a4f94261858503ba1e6449e85af130d1d3e5a384b08d7731dc259809704a612ec06184b7064205e464885098d3e397c4418617195112c664882491951122650785ff17ad0c8e50085151409025e63b8431192219ec25d809707522d4419186a1101a09243ff432398ee0c8625b8024854f188c320411f8a9e477459d409798ee12ec218869b012e17a472a8637187a0d9204bcc77096e324496d80970cea198418f832306421fd43a78b510c7618f4012811f0a9e1b3c4259300823f2d44980884b071a060a012c025190a14545e7409798ee1a6c96d845308b6107c25d8431096e32441ae8365023e04b40978139018618dc2f386710b2e197449382a7091218fc53682392696016404b86bb16a232a2244cc910d4220243d68b3b0a9e397c642850918da32a2153c0c30cf600942588c6d17861ac417a8a6d0472232402c8085012e4d5c35e881f0e921e7c1538489085211bc5db4bc38cf62cec179854f04e63e942378bb71785009691f85110a3600921acc69b06b20d9264fc6cd0c810ea61d483ab0185326e18f835d06c20ea46e34c9593de17fc5bb4c918d1a32165fe85ff143932062d58c80990707342bb4c818ce216a439c84ee90970afc42582c298ff12d40614c7d8d9a467263bc1d90c0631da63cc019224d31de2fe8a3098db185c2584c63a71e13ba2b8c57109e510c631a84310bd1290628f85fd148131668a68ad498ab074c06145af8d6a0c6c2d743b38c3e0eca625c3a504a60f5c34d82e305ca002a0d7c251035d285628a8a149883)))) (q (q (ReplayFast.packedGroup 6 0x76425b851d0aee16a68968a15144514764db851513650de60468577121102360ec8457078a1ac433d86bd0ede1ffc3eb90a10016142c2d4851d011a17fc51f8aa106560cc432a80ff23364c4c58d408d8d62245c4d489cd045a166c1bc808d065616ec19889c104e60c5c1fb80ff07060e042788ec50ee116a6358800b0b5217fc51f8aa11086251a2d4c9a9151e27321e2c6b10cf61ffc3d287d70472002c1e2851d0a5e39042d785a9122d16be00585ff147e19e455045a99352273411680891df10f1600583c511ae38a44a343c580160f142ff88bf15410f164d489cd08020f122bbc6b1246e310228ec00b1e6a2c2222bc00b165217fc4e841d983b21bf2218c67b0b521a821afc927057d0d56083927c83b314741af845703b2002c3128d7d0b464ecc4359027099610c4110869f160e0d5446440d581aa0b0a28bc77926e907661af81d888af115c1af8577268a088478e83f7001619ec2d785168b6710848cd45af946a1af43af92891579145e34f81150cf6145a2bbc61f0c2e299a28bca35149e4a9c4a0445786be115c28b8a350cf61d642bb85ff14ca347c55b4577946a27dc4ca912d135d145e005835f160617fc2d7445794862f9a1afc51d0a2e188c2bb855718ee35f4435835f08ad15de28b86230c06147463b93451afa21ac2bb800b0d3e0dbc1108739241a16cc06d477981b20b0a2d9c50b110515de63b85170c463c7434f811507120c3c8a586350c6e1b741b182c30e0a0dfc38445178a3a16cc2bb862110d6002c78e9345086644941fb869f022a180c33d836f0ef2145c2228dd30f791de61108603110d15de2bb85b30c061de23dec999254e246a3bcd3450a3a1a1c3108557255e3c7400584330c6a4c8c31b8ea700160f3c25e8a6114be15b40e8877913a6277451d8a211e96269a2bbc5b30aee147c28b869f1e3a0fdc08a8a47119a25bc35888d28aef002c2d9851d0c4221ac3a09345044215dc72f87bd0b66397c78e869f07ee0454301800b0cf6264495389168f7b1ef465445779e3a13242a9857711f612842a74577a64615da2fecff502fd15de26485530a9e07342bb45b38a3a16cc2fe85db148117f62fe85b30896180c33d899f145a247c4b6c6b1254d16ce2fe86030b66267c51689b90d6218645ff45b38bfa16ca469c67b254d203604481070005147663b9345044214744698b8b0c062032469c00b10b51476469851d13f5234e63b93450442002c4438603273123268208abc910f002c441c9d3208226fa42dcacb20822c42408d2711306130c0838a9e89831d04350880b0f463d9458c84c12082130c56a480d8a2e2802404c2f50c4e327a3ded04114911ece2a883408ee3072c82246f78c3245322f6c0e3172116ce00589cd0c062c0a2d7c00b138a17f44e642518b4621ac2df923b04a202e22b8c38d07dd013e0278053036114262d192dd07c648ea05cc409017113469ab8e1288c71ac461b445d8d6228ea191c0b3211d043e42d83228173168c20885ae801b24942fc89888017003425b800d0016188405c855710d60d7c0878d7d08af132c218c73917c90d7e00d841106be220a087c00b0172043c37e435f90d61a142df86710cd619942b8410f8c4221ac34d8f1d268a168c7aa40b98d3e002c08a80b9021e1bf21aecd7d0f7a171a087c00b0c42463c6be86851e3a168c84986f723620f8c9758d69090e043c36e93970681043e0058f1d07c618f46b440b980164e9437e400d801a02e4005810f08164b1a087c00d021e002c05c835d0f6a05c452c80650a110d760328a5906d2025a1adcc230bf228a21a4cb3b06121aea12bc25726f2497a006c0b900161884006811f881614bc464400d821e0034032c0650f66145440640658a3614445f785f91425003605c84b306ba27e400580b90692043c03287b506b604b40148d7d001a188434285c10ce219ac332847706be0d9421886210b8219c408f435fa69e49bc9bc82e1193e0afa1adc35d07ee02e400580650f6a04b400d8d7d001a043c310845714b23e4c110845d070a0d7c07f846311a605ec0ba85b306b6267453682c288bb08841fb800b1afa117407f8a5906bd117623188d3179a11721afc6a110161e8c27084d10bda277a1aec0b9001601943da812d0052006c6be800d021e0d2431086850b7e4cfc338866b0cca0d7c23b835d06ca047c218c4bb07510d769a7835d0166024a08fd1770396060485a811e86bb4d3c937937924d202f43b882c280cb002c05c810f0c420d74218806507ee103c52c88090442262a404c6a110161e8c00585c116b2202499d9279195120263838f6502f62b3445f896c80cb1ae431086850b7e4cfc33886650b4a3fd403292ad028e12ec1d488088863043c52c809686bb003400580b9021e18841ae840f08ae3e4c1be8430901b2f2c2fc8a048f672ef42fc8a0089a319e4565445d88c64d6c1ad44318976118422f816702c62f3468b435d821e002c31080b914b200342df86650b4e12ec04b8c9b07522044443409796a24c54654400d817212cc1ae866706ce0d8400580b90c42043c006840f08ae3e4c40684311fea101c23b809708ba1b3c1a0435d821e02e40058367001a103c31084571f2620341a4809706b913068bc84da88af0d7c0968b58801b0d2431085bf0cca169c04b800c84a711bc81a410f8172) (q (ReplayFast.packedGroup 6 0x1cf2120c0c70ac503de1a880f6847f1a0414f42178d6a45aa10ac05d21ed081601a82c083b3112499c41b385c210d2097c2f5064d04660688b5e820b125c2b440cb9e4240b2052c681259101ae35a928080cf188c1e340658842016623b80bf23c1009608b90e50e6100360b380ed02c9000603381d9001a188c08f8001025d004e205933e80030764033800d00020e342ad80130cda190a009c62321a1000601281d9097600340338623200a00041c4830f229611b400e80930689000601281d9096600340338623200a1724148843d00161a7c1b78241075e0004184863d14da40040d980131f7217a402c845b25b63e6c7578ffb187e0aa413484951e1a3f7c06380a480274a8412a8fdf0056081447d8ffb092a004a02cd001085a3ee47fb82630b724362000c00b004a019c1d7800d0c46076480282410d3e0dbc25d85c9052210f47f1805919f23c3406580010d9e0ab47ef84630596142c032823d040a08347dc82671a250196206805309e9000667c8fe30c460a441af806b25420124992800080b3002c0128067075e003431181d9200a090434f836f1fc612ec2e48291087a3e6c13680590d9e327c231850b00ca3a2c1cd82bd1e1a081410a80cb1f720b346894065803a10341cd822f09e901667f1829106be0b1c950892d000300047dc402583b212cc25d84b7001a019c35c805917f6009202cc62306a62a8c0f68704804b019c0ec84b3001a002c34f836f00ca0c2431e8a6d0862009421784592656116c3fa81a306b60aac1418059099621d202cc11900b101961c284b30976188c802835f05020a0c082823d0092014c03241058c4612ec25982c7045e24b4032c52f27a6059a012d2a104aa085c0d1400d801a019c0ec800b097612cc012914b03ea1c1455182f121e100960ec84b7001a019c01287b5005212cc23b800b0d3e0dbc082823f00ca07640058067071a35f412c87b50c7a076434f800b06de12cc25d80670c4632648bb82bf077e088444185f9264a08c42328ffc847f019c01281d9001a1ed425982a702d229b2082c1051afa1a1425b8623087a002c2e485a31e3a4d149f390e508be19bc2d884330c7a08fc992810f2016404475a8fe911fe3f02219c623001610ca153c2a700cd00960ec84b7004a118a236d36b1095118e2bb84b080030004757400d83b212ec00684b303b10df61c48623124e1c0a1adca6d0552068a006c00b0e82019c0ec84630f6a11b424484b700ca0df435088130f060efc1c8800d06b642cc26043bf870a00a400d84cd15cd0df60ec84b700ca002c3a086a110261e0c006837d06b613040ee83bf0dc208c42fc89dc89832ac479e8b608913076425b846303b2019c3da801b0126002c3118489070a130416184cd850205d406144c182ea29b2244d34504423c741fb8b5112ca130442d446d8f6a006c6be862307120c3c8a58093058632649b5817506a5118e0ec84b70aee002c3a080250d42202c8128489190a22fc3f886e50b6e2baa22bc6610cdd10c69f085e92542068a207c6b50d6227621e2d23f24810df60058b2f0bf2274a179c4c51fc1023696d937f08cd019e0ec84b705e6076404680670a160df2046c08d025d019e92a840b00ce169c3fd933e85e70bcc1bec08d262a002c56c938708624dc423142f3811a0192082c66b18c243949714097a1ca4cfa046c1d9096e07640828097011a41641be836900160ebc34f823904820dbc7cd82f308510df60ec8105011a0da400583c506f903e608b852f0c86133407c437d8716156c963811703ea37dc0d843798c421a1484f410583b212dc0058379268a02341b4822116a2025c4108b47020a0df204bc00b011a0da43a08096878b02cc05880b503f20edc1a64379a69602341b48b51004a0de21bec51b16490906005821f0bfe3254120839313a509064ee85ff16990416944875f0cf6410454486bc82030e0c61840a39676090400483d8811b17240ec808d20b212cc78e93451c6a0fdc207929f04420df411b91ef040a231c00580a314ae293433d810126762db4538410192620c645fb810706aa1444317861714f5028e2d680a30202002c3a081d9020a2bc421883c5157e145425b8ac2878b144428d84b7159d041633d8d1f20821d7c85081050a22203428e8972820b4cec93c86bc8203002c0808a9d12662a7c5248f110a222042080c67b0202250c4a489450d621bda080c80d12da2c32051c1d9087a002c30387e1078a19ec22b8af1122a20fc78889b10112028c001846d0202041436b44578cf64a243af90a108ae2034490851d8d6218643ff4457a676282c35886bc878b245c4d4880d138d02369a5808d078a17fc54943c5878a1a3c489899f131e268c6f783190d6210c47c0907f0a1603fc4cb919b1e72266a1e2c00b14a217fc4c8408d8d3e002c046836f047219ec7208457078a17fc5758d1f044e1d7c6a986bc878b002c046869f06de07641e28e4108ae14744dc8a2d0d6212dc2d4451d8016023434f836f03b20f147208457047216bc25b851c8b5f44b41168d5288af08e400585af0bfe28fc22b89468b5f245c4d489cd045a115e0448ef6878b08e4318875f078a1a3c65486b11aa62bc41169350878b07641e2845686f3002c654868f0b5e274a046c1d906f2023433d86030bfe15dc3ff90a11a3e12dc5688ade8c07) (ReplayFast.packedGroup 6 0x1f1c37481d71f86126c0dc87d483af037c06c8efd01c63dbc01d8fbb1d0e00c422687c701ef1bac8bd86e900763eec0728fb105a2037c743805d01b23bf403f80e31ede031407b81190faa3ee40da8f4109023efc2a6885d0dce061c120837f1f5903de24c84951f7a4afc7df403b81ca3ec416880df1d0e017406c8efd006201fc0718f6f018a35dc6bd932b1f7a126410a8fc1088e1f1c37486eb0de204643ea917b0ea63ee40dc81b51f863d040788f8900760a640eb825f05fd03c606f80e302ce03d406f80e30162362407b8357140e0fa4109907d01e2152c6054215a6563ef424c80e51f620b4406f8e8701b23bf4018807f018a0d64138821486b3038c7b781b91f8616241ac431d919e2242126c31d04f2167481d88090499147628e879a938b06dc3ea480d898a041c40649398aae4e6a196c67f06591fde8f886d08fbb0e241af4351a296128c8bb434585020b0a089c11302290cbe19787dd0eba16ec3d48350809f07f42ac838b0bc2013c1a246fb9296041c58742fd8fee24e213ac4f7087e1c043c887b70a49089637d84830926020c0648e9715060784112827505fa412a4e0c0bf113e12fa4dbc4a118a90d0e1a18c52919314ec2b7434d9192292a0fcc34d03f2030a424c84926bd26be027823690932124574903f1495268e18d831d135121265178ae915211c5601486b90d6e45bc87080ac85df168c34b923b1116030417790892311186642480ae85470bec151424d8c32093205cc69b0d0a1ae405c831f1bc10a8e11382a30e2a4e2a4cec53118b9266e11a8b7a90930dbc0ff8704846708d4119802c886710cc038474f8cca19cc3a7884893333abc1348fb890cf18844c544cb91b6132c4338e330072357c74b4995932a09c41338e8c932b3a941348fb49137226c7f8498f9fa213e47a241d9892e07624c5d1f711f525e64bc827104d23eca4bccea104ce3a224b9c705071203524b6c063010612448b6496b9ef2099c7b8496780ae01448e8428b86d20a2a2bbc57717f925264a485591d4e1ae41c392ed197207dc0274965886e13324a4c3691d4d15e60e68578928f0ebc0564945844201aa473c68111cd250e08b939a83b3033c16681d8928344548998503092e4fe41fc489b91363d4427b8f4e915f22bc7a647f78fee259a499d1a711f524c67d1826d1fdd24be7e582691d79215e42b84f0924f2ee40be4289851205fa490cfbd092e3f0a2ecd35913fa283450d89a509861762089c40b022616fa48cd26f265a0e0206ac0d506bd245e3598ba8848f24641238be489bb089c26e45818d66160248ac621023d244e34d8f1d268a142402b8f3e8f5b13247628c6308122a1c3d6490b8cfe1a0455949098a7a43ac2df48ff8a323df2411c823022523de34089b891c711bc78c48d788de3ea2469ca3d0bea30e2466c107141923265398107125d135e33e84d6918f2a6426f47db8a1e193626186910d5d135e26b864b0c9a1f6c2dd481188022042462c3a9077d22fe0728c7e914707346f84301817a0c022c2c585169d221e2978117177521d6331909a90b700ac85848438632137241fc2010e0920be014817e90431acc5104813990e056464e44df8802137a152c229054920461fe8b848a5b14b48694251a00a0942406c68119e10d76312835c8f631acc3d8437d861e0df2190c6b70641081622782048e9f1d3c1b2480b836203bc87047fb91c6480a3fac1f5000d1fc606f93748fc3007412c47d7871616ba1f7c38d07dd1ef60b787b483d307a42fb47ad8d0a19dc3d684ee8e6f1ac460245b387160d9c39b41138ce2044c9c240658b66466c76283e500c91e2e2518c988ef3041c5778bf68ee34fd4169842304611d660e680c286470c8c14747418c361d02130cf251c92098478f47418c3e267a094c12904de098c749473d83de39140e883c08e63248c04489a48e073d4c0af42bd8c460af237ec61711ed1836237860c8def188c059830905d20d7a372c4c514211b868278bd4821f043c5138a1b0a1a28322c0c1dd0b011b5e099815e8d4305640ad84ca8d1f2efc5ec842317111a362d489e88cf719f4669467987f62eaa144c0bd05123e1a1dac3811f0e0ed2337d015088a405a321c50f12d118c62208ff68c5f18bc75c8449202918be22784411d75181e9c090788c07110480d45f9818249722dbd01f08923afa2d8c5cf0b9a3f1a1fac6670cca0fd22d7c6b71145135e402898324e21f6426b439396962dcc1c98b248ad315a461145ada7aa0afa2d4c3fd07f62f52282c6b70a090cd619a8b308aef478c60745699822158460145639852305c2b08c068a3b06d4884878a8a3703942c5451181124e52266c8c51baa38fa265c97910cd130653c926907a112c62ab908a872b0e542e785d1201d0e567de85cd1f890a1e1758286860b4494216406f859a01ba132cf891dfa0a5c7d6406f819e0994182839500dd12267ff8f57066a3f0a236d1df21be0f42231c2a9269910d65cd882f174510ce0198031000510c606681e6885f03048c24421a01e17447e243ef8d6e15541f7426b84d608521e3c1dd12d50d4e73d82c686a3194426f43279cf63a1a160c4b702290af653693b501850ab63da81148347045c39c83250506068c123411b84564a22089c11b02262d62155c6b917f50a9e340917c8247048c485429f8d1a))) (q (ReplayFast.packedGroup 6 0x3f040268fbb087e003c2bd84fb1b1a1e443db80010a4903b60e58fb8809b00ec7e0803d001e00349958fbd00c61b7477e807f009a3efc24880ed02763a1c38b80c704be1ba427b84fb1f863d04250858d03a23dbc30391e101860ea416489c51f7103b69958fbd00763f0422380a6809b4cac7de803b1f824394743844721ca3a1c01e86dd1dfa4cac7de80550e2e1bbc3db804d09aa3d7a026c03b1f8200f4007857b266e14847a084f701da10747e1403b807601340a487731f7505260a48efd042600ec0268c5a8293003401e8d9c8077013401e803b1f7613a43cb403b801e164c7b785891f86054474380cd1f7a110c01b807100761ba2026c533001d00f66bd8d77001e00f477e800d009a25ea053d0e51d0d00f60cd81931ede0524743803d1f76003c2ac8d7b034e3f04274845f014d069e06381870af600349958fbd088e1c5c37586ef22f61cac0f18879036e3f0c7dc84a10a8229147d682411f61052601e8fbb027700340a88461026e052424140a7a5da104a01ec03d018e03240538e86807b003c01e8fc102763d040a881870af63a1c2c98f6f06961ca40d2c6ed1aad04ee09d803d807a3d040c381931ede12047df81371d0e093c0cccfc3029b15348f5403d807a13ec7de800f09023efc062c4b718b500f60078187018a1e4401e8fbd09024b6c7df40c5830e003c2bd872b0696064c7b7403d87ba10fc01e857b1aee1c0421288a51f8602a424c8fbf0b1a3f147b78e090c7a3ec414a89011f59003e28a82ff001e3dbc0d381a5029a05243568fc11af635dc6d99325021d003e0cc81ad1dfa14540c383571f7609d421e81e71f7a0f740078fc102a23a1c38b88070dd20a4489992131f8a18f40628fb0801f0d5c7dd8275033214540f3850b08ce1ab417f81371e8206b477e80c90a2a066413a843d1aee35ec087857503360674007835883cf061c22c845b1f823a1c12792bf1f8506b60d68514801f06d47de84fb1f8624844a0857d001e1c9417c81e68a2b0bfc0cc811d11f504ee09d8fc0835b01347518d351aee35ec0d641999f7e0d5c7dd8199009a126a272c7d505921d620cccfbf05fe3d7c1ab8fbb0902066477e435784ea10f422f846108a63f047438fbd06ae3d0427d937f1f7e078477e81990db90d5e9bf8275026a3dbc2298fbd08c23a1c22f8fc1087a3efc0e48515030e0d5c272451583921b7477e81e109ee13966f88fc286af13dc28a887884eb1394006827502a20d5c17f811d02763d0469e8fbd253a2e5c28193771f8513961ab8fbb03323bf40068481177234145c78fbe84eb3f0417f8b7f0ace3f0c34f8fc106ae3eec00684e51ede15f413a8c5d1f7a10dc21c86a9003e02fc34c807d20f113960a481351d0e3d0422684f9172d0d5e006805509ca3ef42a58fc10b163f0c27b83568b17152c2b3c4a11be21b540e883d68a970544743813b1e8213947de800d26ee3f0c2818449172d145688288a486af2e5c223835689cb0bfc02a8d3089074fac0b242ff85fe3eec2418fbf001a045c6ce849b89023bf2241c00d093a12fc94982ff0a163b148f542ffa6fe0bfa1accdb31f610bfe006858b06b2118427484eb09ca01540008d771af61ab417f863d0c764c943688e8b0222045c77e834122ae1cc21acc00d0b1613a425f84a305fd0d5e03e8e8685ff1ab42f4839505ef000461c425f888e078210ac44709f60786918871681ef18f47d840f1a6563ef2062c29505323eb44a48f88814f05247b7408d8b9200043044069831236f45ba4031828a3d02006c0e501b2037c7d88efd1d0e00341388792801b037c743800d00d24cac01840699d0e11247de4031889e3eea006c6e90e7600c47e280d91dfa038c7b78d771af603dc00680a7037206dc0da8fc31f723d040348e13106a21741b88fad1f7e488c2408f8901e23eea006c0f701be078404680e501be4c940728fb101b23bf406f8e870dd645ec0f0821501ee1bb402e80e3018a003412f8fad102e090449081870839097e05a847926fe39b47628fbb062a18949d7421581ee316c06f808c83c3036477e8fbf042a3ef40f08453059507867df821503c23ef210ac6e9226600c47e2931f0b924b320f0c0f701be3a1c0728fb104e212f47e080311f8a49245cb85dd0d5227d428a89fc81ef00c47e280df1d0e038c7b780d91dfa03947d882151e4603dc12f8fbf03c23f0c73482cb89023eea12fc0e51f62036477e80e31ede037c74380311f8a085479185df01ed07860718f6f00623f140eb80c501ca3ec406c8efd01be3a1c10a8f2301ee1164377872b0dd2017405880ab059e0b2c7dc8fad04be07840c380ef249d097e0728fb1059e3c8c28580df1d0e036477e8d751af20be417b88d90902120c3228fbb130612f42748b80842b1bac8bd81890ace3a5c1208f89052244e47d641d7837206dc7e188b71f7103de7de80311f8a037c743805d01c63dbc06c8efd01ca3ec407b849112423efc2c4857481ef1ba403f81191f7222dc7e1803b928204ec7a0403181be3a1c06c8efd0062031401d81d7253a01c412f80f71f85075e0eb8fc100763eec06c8efd08b2085212fc0e31ede06e406c8efd01be3a1c24d80e51f6200ec7dd805d1d861bb4712421598b6084e2408fbe83af00ec7dd80e51f620b4406f8e8700ba036477e803100fe038c7b780c5089a) (q (ReplayFast.packedGroup 6 0x3147dc809d1f860754007800d0086013401c82d5174e07440b0404d813a3f0c0318fbd1f82003c791889508b634f47dd92cf09b222ea021c0d101ed00e67e180111f8a12bc0628fb9036e00ec7df8083001a470c3ea87530e4a010c77e80450072061c0488291039a030c17286ff1f6100e60db803b1f7e020c3ea87250071010e0db800f1e46062401cc04d01ed00460628fb9036e00ec7df8083001e3c8c16e80111f76010c77e803901920414053810b80ba042a082c0111f7602747e08fc3112a11147de404380223eec7e1800d1aee35ec082843d09424e0c02186dc820b03147dc82dd036e00ec7df8083001e3c8c0828e8700ba00cc066810ba1e61f1a082c0111f763f0c0068d771af612849c186dd08c2010e1c6862320ce12fa008c0c51f720b740db809d1f8200ec7df8083001e3c8c1fb84d9018e3a1c00880631f7a120477e8043125a23ac22d88ba802300ec7df8083013a3f040628fb9036e0b740638e870022126c021c43d1cf5004601d8fbf010602747e080c51f7206dc16e80c71d0e003c79184d907ee3f0c00880c901a23bf47d88045240a04143c3913300863ef422d8c570e4e3e242e384f51705041601d8fbf07be003c79184030b7236647c4401180763efc04181b705ba031c743800f1e4645b48f690f50e1a45d439284811dfa0114496887f030e0a440268d071f620044929874d1f59031e02e844d019a43cc09d40c5813a07540078167018a3eec7e1803b1f7e031c7e28ce90935031e0628fc303a600342508a77013a29147d682d700763efc3058627001e3c8c7e08fbb09b2112c0638fbd08b62cec27a8b86818f010c2e6862c818b029c04e8fc1018a111c07840c5819a003c79180331f86074c00684a114ee1f1c375917b018a3bf40c4808b021a0992062c6eb0e161ba439d800f1e4600cc0e9800d094229dc7d6839100763efc9c186dd14be26dc5228291030e3f1494d82c91f621d3413f92170022348a050c75102321d2a04ecfc3013a00342e2409d88be00ec7df809d1f7a12440318083001a3eec25084651d0e033470d8d57072a1ba40eb84e4813b0034255858921dd01d60a28e86807b24b444f887e807700ec7b780a10bbe00f201dc00f1e4603147dd8041014200346bb8d7b00763bf424e85d707323ef421e846500c63a1c47a82c9018e3f147b08395008612644828e1b013a01d2063c49d0c7606a40d340759d0e45a43ca916d0de6033c03a8fb11b3239f201dc07f0142003c79181411e8203a40988fc3037a23d416481051f7a24842819215018e00ea082c5df014103b61fc85030e321e546c640c58142042c24e845f01d902860628efd001a12740508187034d028608280c51dfa05347e18fc1014205b40e0892d0dba3dbc743824f1f7502860828547001e466c6bd800d018a3bf47e08f230142024c72086dd00363eec000817d09b225a41c293da8143031477e814d1f8612747e081951ede11dc2be800f1e460f6c1f283eb1f763ef426c843f09ee0282082c0c51dfa05347e1849d1f82003c79185b52596424423e81951f763ef41ed8f6f09b210fc17340c5818a3dbc0828198818b048423480c5040e3f0a090ca53001e05447de8fc1027a3d0421f8fbd07ba003c79184d903aa35d46bc84fb024204dc96b8e4b01521dd438887190f121ee420185f10a4504de26c87910f6e148424285828243237c8438700820b11a4062800f1e463f0406481b9031215f40f181370e523eec8b487010209031674380c71f7e003c7918e870066003424e80c5097e10f403886e922664dfc7e08fbb0e024b6c7de40c5893a3a1c9918fc1001e3c8c0198fbb089a01c437491330e0203147de410d814e1c5c40386e9226604347d8863d1f8a4dfc7df81211f7a114c1f1849f2662418a090c3e1024104361488057052a47bc7d6410b88aa316a076c03d07323dba04acf41002e075416580699e82003c99581611f7a17548ec405f801a0aec9bb920a802f06d40078f2301d2017c0c480c90072020c0068d751af22dd40348711228642142bd870b0e520434085848109aa3eec0258461082a4ddc1ed8fc3044a005a01ecfbd093a00346bb8d7b01da3a1c23285d5097e3f0c01e8efd008a025444f892c81db3ef424e800f1e46003406681930dd21bbc899872b01da061c0c48efd034f1e6404940ed801a069c7dd80431f8a18f40eb81491f622e3c02680ec834f127400683e508be2b0425f8fc30af6255a0c9c0cd001e3c8c0198fbd089201c20a8c1371f75052617282f11f6201347dc413787ca012c2308da8820b294c7de404d81a233d201ec497093a15ec0078f23001a021401c803d1ede164c0e08b911f820b2427b8105013a06fc0de8fb91e820ba453780f51f5a3ec414a804d0116061c0be8371027a3a1c22384330dd21cec8998d7304f501367e086f922d21c0402641059f820414026d37f1f7500f603f849700c6003c791800d037203240c48d0b03c60b243948b8f228607247a085030ee900c627b850300623f0201dc1571d0d003e09b8fbd093e052484481371f7a013401d803d001e0fb48f3811c829312dc007413b806e1f1a09bc04d1f7600f40068d9d1dfa084c006803d1b3a3bf420f81371e8204ec9db8920826f00ec7e0804d1f7610fc01e81371d0e1c5c37491330e0221747e1413b8076) (ReplayFast.packedGroup 6 0x8c29a80ed0156188400d80c50b8e08d40298257058246640c1815d05120dec1c18f74818b008c29a84b7022a0312068c9230bf6257a062c0230a6a12dc29583f70036163c0008c13041218848c786850682297480192ff01a24a92011c621004603c433290a50046031425b801f015616542ab855901da03ec99f8dab2332057a07dc621004603c425b801f0b4610dc0768057099a03de0008bb481e3473c2e040238c42008c2df80c5015616542ab84b7097a15643cb91992261008e05584b701da03142ca85570c42214433285a50b4e42942d184370b7a13345cb85971316095c0008c3913fa2e645d8846f1f9e189c31e80231da213dc4ca40ed896e031405586210d0a03b42e0933f0cd619cc332804b183a3782076c4b7009212f403e40e984c638ba068c98d01122a6a064c31f180103160e691bc8157164c2c6862113160314310868520d202ac36f83cb0c8103160f781f70c421b3c25b80c910ce031434285fd14ba37fa062c6210b2216342c984b7018a03261f880c793162892062c62103ee07bc25b824702fe006c42840ab8d0a188428284b50b221fda054c3a3117900461b78010814f142c8528b7e813f083c7b5409d947e26a44c8822d1399026e4128a311526089c575409590923542048cb7d185207744c640118016004461c4075811214440c787210e8d01c6943841280d30914005406392ea108c4af405f8ce216f4279405ba5564bf421380571a610136340805a808b289c5b88c2515162d241518ae28087269451c89db109246dc4de4041808209c41368e8280833ab41378f98807730e45b19372807300e4008c5cf0841003e79b8f8303123c52006c0b305ca4f32005c00b00823eea005c00f1e4600447e084d900723a1c01d8fbf07be08147c4800b1ede00342408efd032a33e2008c04308b20042021c011008a422400f80411f7600ec7df800d1aee35ec24080431df9011624f801080834cac0084039a1ca3eec01d8fbf0022116c73d849a8023002c7b78011027a002c7b78e8700823ef422380391f810106022804100763efc7de800b1ede07840ca8efc808b01040058f6f002200ec7df8fbd001e3c8c09e8e8702823f0412f84471dfa229436e87911f761edc26c80010a4501060058f6f0022070c7de80411f8213dc7e18df11f7a01047e084f71f86002c2c68f6e8083002c7b780398282004200bc37f22b100460078f231e8203a401d8fbf1f7a12440058f6f00223eec2408efd002e4a740768fc3038e16346f84031808236343c88795210a1bcc4a88774802f002c7b780450ae500467a08fbd00163dbc00680111dfa005c743846100723f0c0de8030807316349bb403180163dbc00b8e8702ae3f0427d800f1e4600ec7df87750e321e5422288a4802f00ec7df8017042a3f0200bc03b1f7e002c7b7845f0b26017c22481e08023002c7b781950db9002e00581b900763efc0078f2300223eec0208017006200e421e846508b23a1c7de80cd00e21bb44b640439d460aec0498e8b264100e600b80111f7600ec7df800b092606e404180431dfa013401c8e8700ba06948b6404d819a0c9a021c0111f7600ec1094039806200ec7df8e7b1dfa051404a40319f8200447dd800b0072010c018844b172d00e601d8fbf010600447dd800b092606e400b80c71d0e003c79184d907be10f422d82e71f7900c60e4855f007635dc6bd84f7241a3ef424f8d3d08720fb491092eb09a203ea00bc00b001a005c01c8e87009a00c49b28fbc806300c4005404d88b611947de84f71f8100e60088fbb089e004403682c9001e3eec00581d5001a00e47de849f018607240ae4039801e3c8c020809f00e21ba401d8fbf0926107c70d89411e8200e47d8863d0729005e04f80111f76005c743804d089e2e5a026c00f1e4600447dd804100763efc0058493087a01c437486ef22661edc6c68fbd08b23f042be922a802f00ec7df80111f760f7c005800f1e46005c21e845b08ca3ef44428fc0802f005c7a080391f620b240088fbb03921b647de8b97087e05147e04039801a0b3c1688fb90e663f1200bc03b1f7e00447dd800f1e46002c5ba80391d0e005c77e8e7b001e3c8c074803b1f7e124c21e845b01da3ef201cd0850dde027c0088d571f75004600890e51d0e11240784011802200e47e0804d039201d401d8fbf0016124c0dc800f1e46003402e8033019a01c437486ef22661e14055872b0592078c06184a3093e3f147de83e1114a4c7c2b0862b08e50136005800f1e463d040268e870066033403886e9128203c2026c0391f82117c0ea8069172d00e6008800b0372003c791857d014e00cc3e391971d6500460078f23030e062436e8efc801700ec7df8fc3002212447de800b112a3eea005cfc3013a00ec7df801109223ef424a8fc50072003c791800b1d0e00cc3e386ef0e561ba439d80a9091e0034240846b1dfa07345d380c301363eb40a48fb1030e485c67c8f8880173f0c04e803b1f7e00442488fbd00723f040078f2308b6352c7dd84d9008607446b18d3d0d5600a49678b89001604ca021c00f03aa058201ccfc1087a352c2258fba802302747e0801108a23a1c01c90e51f7500e604e8fc1089600460088fc5018a3ee40db8fc300763efc041800f1e46003401c8e870066033408582d5039a2e9a01cc0111f8a))))) (q (q (q (ReplayFast.packedGroup 6 0x41c5ed41d1897239641e841c98cfa23da0e3ca5f07a9019601283cf00ca46f20e1c75f2791070618c8c93250906d60a481af804604da0d3d0cb0a6206bc310850b018e069c29b89ff121206d42df81c30b2e07044d883fb0391070631085bf0cca1a9c0ad81470eee165c28581d103a6071c0e041d38c4216fc2cb81c30b8e088418c869525121d543ae86db0fa615fc27f84fd089e39720e8c9c3138e0fec0e341b593fe031c310850b07ee06d47c985970eee07040e181c7039326a44dd89b10d2a108c3ed90a3134615844d581731369071e31081c3018e142c0e389c713a2130c30b9270838f18840e1850b0d061a5418c81c712fe28243d88a030b5e05cc1f789d5049a265a0e3ca330c9a282a0e1c6b30d62103c1ce8a1e83831ddc4d689e1138627ac2618f650d6207020dac3f70a1608840da41c18f52195a0dac9d3141e26fc8d58f64834f14dc29881af13fe283c49289ef034e26fa0d7c5370c420db429886a706c203b20d6c6b31019069e08381a683531d9c94241a78a320f341fd90b681471b3c05141a58d0e12c209dc44d0275066e2d581ae8333196c73f86bf0d861b0471189af056647540e586b7250506560a986a0806b00d413541938d3609420b6c38d0579059e30f848c804b1564012894281c30db429a80e0829b0a6414d8190829318840a44145a6062cea062c1310c4a051406281499e3a4d1421383e305dd05165a58ae52172199434b8f93072608846118b2518de1d543b0847514510316611813115ca03141b790bf27de05140b38bcf02921a443498b1282932d2c0a48625217e2bd40b683af03261ad434085970ca23e4c2df880104420fdc3b18c6f029a11d43ae850b0dc6284a0c9c1930bf6284a0c9c6b509861f6c15383f70eaa1f9496f416d969605242fd89ca82cf2b9457a8b4b028a04c4062836f0a6223a48528221075e1a2463787550ec22c940a6c33908ea222450941498d6a1a0458089f5172e2e7434984750ec61d5c4008c6f098608844748bce828b04c4312814525be4b8c11a85a507220e4c0a8838515cd05160988ae5018a0dbc1fb8625028a3e4c47491af0b2e2f3c29b8c230292272c2fd8b0082930c646138ba317ea1ac43ed414587260e141fb83910c4a088411a815110e62b9c18b8669080e10245e780a71f2e46841c987071eca30341ce896e818b35f412c8625001600040a286ad0d4e19a43328f930b7e0524062814d07260586439815185521e2c32040c5875e17e41c2824b018905369b98c2282931154484414598422c8a090c30f0976048209ec01b09460c3c1c48705077e37945e44137a296128c1b183510e0904c6000836106da30a2090c3510fea452c251837d05d6030c0f685410e0904661b3836082271884089410d870a0c241a2410b90a2014435240fb98ba031e3108f1d084e11541f182ef25f902ae1c4830f0a2d025e2cd867a80eb4a8486f82be804712dc011862101f6219c2a8810b0d0a01d4014801f10d60d044288a5d21d101d601185510c4203ec433854f018e483408580ab0d0a12f42c4809700ea297409040758156008c43385510c4203ec2a780c70b1212f404b856d0ad604c4844920d02160004720811900ea13346d583c080eb433c310810d07ee171c2df82210cca42944fe895f14d2022403a82f51c65025e64b80968263188418e81e50c8104861d8815e8233042c01185510c4203ec433854f0ada162406386850a0a02ac03284ef23ce0e0c07f83f721ca41e41b78c5d021a046438f89890bf6249208cc9a70bf62a52086ca6b0e3e2582063c0230aa2188407d810b0d0a02ac0638a5d097a262c2a787b30762162400d807d1d3d031e310802301f61adc06393451ed24862063c621004603ec08580010aa2262c2a78589018e199434c85c101e216fc1fb810d01fe466c873410d95361c7c4c640c78c42008c2a880fb1316153c2c486b70f5a031c000909526ce1762063c0230aa218848528fd70b12031a085c6850c42008c282817107de02ac25b84b5097a045471a80fb26ae05b42c4841b033646bc64b815e81f713248c740d1820e0cb2062c35b0c81014e1fd8b968047000434280530cc6188433285c1004614ac25b85bf266a03c411b889f018a03ec29a836f0cd2463c90c83f70442142c61c8af301a23e5c5f041058c4203b63329340818b008c2958535096e188402986650b8216fc84980c480a712dc31080230a56014c2df80f1266a1054076871501f503b601184b70c42014c07681050a56463c29a82c11cfe1a1433b833d06dd0416011852b096e188402980ed236202b48c786850cee163c011853506de0cfc31085c10a5612dc2df933501e208dc0a9868525da0ae415880010f961a8451e40ed8c42014c2df80230a5612dc84985c10a6a031607680ab022a38ac8cc815c80a7008c29584b70c4219ac2d3805310a203142ac8571046d03162d185a70c42095c25b80230cd6014c07680c5015646640ae80fb0d0a19cc29a836f2742072c0c0837b048503ee295862110a21a1411b838904850316011866b0d0a19cc29584b700a637842d1853d04120004011815301fe14ac31084b710a2088429a850b17d203147c28bc517ba1a3c2379008818b008c29a8c39096e2aec011852b0a6a2bc456d8ac915a611bc1fd84232045014e2d185a70ce6) (ReplayFast.packedGroup 6 0x8c15e85550ade24bc2b485fb08690af63a2826f8c4215c43fc82a083b70c3c5b08d7d0c4a095c0c382911f264b7c42891af0cca1694025802f0d4e10dc0a3829f2762390c074863d03be076c04580410dea0a3c16d82dd1f1609bc7444073870a1ae403993da80d30dbc03442bb96421de44be42b9804627240d389ca8567008c0d3891c855b1a4418c92890eb61d543ef87610a010aa6582895d15722e145ce910b16ad0a9e0d389b2854b325c9f585c2854345c4320429f80462f3c0d38a00816302c4893937481af366406b8df70b8d0a6e62b93ed0b8d028631085c10046315c3f84017802e028201ac01700690a5e00b833a852b005c476428f802e1f5213fc017224509ee4f98dd684ef1b342e093450b4e095a0f3c4010456186c0f386530caa16ec90784de80d301a461c426b96ba14645b741e39cf6078a132c22d09ad097e54c928c84a335f4310870926d60c2432041278002305c1358b9b024e14b412f8c0e824f09946078023178e30345f5850d04a2049c510425195ba1a048508e5f182a185c3ff4127824e2c7434a8001182e09441328c0f15ba0c649448d1f04422a1447893b307ee397c2cb897e84a3000460b826b04a1049e0008c1704d6049c5cd426b9442322413582772192031c1328c0e84ef31741354275870e03ca135cc110bf62882132ca2104be17fc60b425f9442097c5cd86011441097e85c86970bea3042128c537173504be781812f052e3e52114c21310a9085646689bc8177041c05d833080d32c5c0348a1a833f3f241338fec830312843ac417f830205fc00d8214831b31bc3f3861082e303fc47340838cfe1af2040c93b0112292a03fc545091501ce011855c80a70e7c901838308c63d2200bc001002e014c423801700a621f412888990106219403f80811a3e089c3ad871327e5005e041801710c2020c00b883d04be020c00b807310de44bc38e87a5122205c4431884d10d2418443641718106005c12f807310de44bc38e90a112224a245fb811b044221a4474887080e7005c0418911004621c429a8c5d107a17d4482401790be097c03f8017031a1c843c091c6802f005c113825f03ba2b9400b82270452008c446401785f6094412f801700fe020415087430e8e4284390912f033e075444b915300e60cc445081711139067e389877f238d01ce18c807f01020bec11380728107067c00b808300fe23cc41d826b11c2443c3e2872304c909ae13588f9002e20ec0cf88f3010601fc47784c70a861eec3e281d50e46063c0b8c0ff02e109ae00b883b00a6067c041807f11e622e40ee87bb098e23ba0cfc897033e22c41c280531172097c13a88f9225e09ac38e88e10f4a041c8fd88ee84eb067c45883851222005c73f87e9034909ae3f4939c84bf005c41d419f802e067c41d4251a19624420cfc91104be067c47c91d701fe09420cfc07f11c2067c3b6872104cb454c44b425f84be44bc38d9187033d097e488801700a601fc416887d1cde1db43909153031e2954459424d8cfa30b20d2c5511a4d05c62ab852b17ca382c2ca4017802e2442056c1710559005e056801706d2005c43d88b10102225c3e7885e802f020c0d2807f002e093412f82651e3106960d2807f002e020412f8f07049a09920d2c1a5049a3f52132c8ef11f21584479425f849a15ba0d2c6b9034909461328896834b0e34311847b0a0e223c04188f311c219fc88790a904be20620cfce6f112d005e0d08016815b15640cf8017a38a388c35b86b90da6005c14780ad018211e20cfc0830102067c8da8276833f12dc29a819f1102008c4468c5d0be624120cfc535033e1fa4079419f870e17dc43d81a51152229c455850f18ba0e1c45388ab00fe241485f8423033e3c5a0d2c08120e608b4113802310a5014e02981a503fb14d452d41a580a609ac3f4890700a646543f787ed0ede09d443b825103fa22b446e86b9034909d68ca87ef0e92185442c807f01020a920fec1fd106e01fc3909153112507f6483889303fa014c13a88fd232a1fbc3b78e6f115a0e8c1d08a8c84eb008c029426b804623f20fec89300a607f4382826b115a014c57d82f500fe020443b8859044e01cc18b882b02d60b7c45f426b9cde1da4850826b10ee4e2c42c426b80a607f438242519cde224a029c25111f2014c4884265a31639ba029c8f314b614c429b850b0106099446a8053215509962b084c706da296c29b853104ca1efc3d7850b252a241486388d084cb020c887903711a9094603f89110d06296c1288ae50a6e14c447288c3179e1fa43eb883122a642b43e6425184a21a0c13287e90fae20ea132c3830fd24e7444b88e114b6142c03f810722a61c743d284e123f614dc029425184a222c452d807f112e20ec737876d0e4214c48a988e084bf185c48642518d060e2c3f485ae849b155435b91c483f3001c0fc4247874a1daa120c84f0015089635c8946822304440af4215905e2b9a109d1f5058d082636585ad0d960c8c8e842078c460c3c4b941eb93da248c0ee8a26800f07ac0034205999a333c36841f7853e301a0f7cfd104d23b2a0ddc4c9237903a60748e2d04d23bd2074c26f01d101060dd8e590081079e115861b08020cba0f2ca2b2559078e16380490ba507460e8806883c30e2c82641d798062cbc5ed8baf0986143c8c941d39312)) (q (ReplayFast.packedGroup 6 0x2bcc5a88b53020226343c68be0807700446be805b0c4a00041b7803b072e096418e922d1e3a2d8c9bf8fdf20023fec3058c3a807701cc11a805b00220dbc000802f1afa008c3128685075e2d8c7ff8563015a133c01d8f1d008208cc03884b310ce153c0bb86cf14da094425d835e80e3168c02d836f00462ed403882a51d5e26642288a2713da07ac4f2407186de002c18880711fc501064358407023a14e470980da80770ebc5b18dcd00761a74194804080e7016c008836f000235f49a293b304b21694020c00b18720ebc5b1803b0c0a0102038c267147901062e79000805f12840118c82802300446be80230ade00bc3da801b00522d9a017c0110043008c9f7401180b6189400885c12566008401780410a1219a434b869b20da0dbc00085e90c6a0d6c51e90e5264901060088021005e4acc1fb86250b820e1435c805b00460a444848041000201c4039886b01164a1c0a890e5028a0e0418483170cd2483435390a5014e054c0ac8c3f0046023c51b826b030e05cc15e8569118202940578f011f423a4a057c2691c7a39843e88e50814b3f4c1348ecc811f30fc01180010116088416081370bf628d44858b97160e09140478f731e4e3a340758efe811f17342e582ad0c9a2b2a045c36f0a722dfc4818c3880e70e1431280f10b820544573407180b6010401092990bf2008c25f40418042004495986250b821ae40118685063e0104038886b07ce0fa498b8d71068e045429c811d01b501c61d5862501e24acc2e083850d72016c0118685046601c40b780fd01ea03bc40e80e706221b7416140718c4a05442e04041863e189400881610b8100be1c28d7d005e096418f8918805f189407892b3070a35f4017922d25420e0457383e308ad00be31280f1256635f405c402180224acc20386250b820e143de8021133605e437b86ba80431ef4008802324aa02ba008c6250ce6168c008887302a2199400880210d721a142d186710ce621cc140802f04ba00043da817b019203bc07a805b0046004c039856306de2bcc24486fb1e6100be33985a300220084017805b0cca169435c86850ce221cc140825d0002010486590a50c4a14c41c292870046051417a806300d30bd402885fb160e2e2c55e8b5b22162582031c1a7057204c40d7829f2216246a028c1d715d9010602d8437070a35f401186251872010411a85c7009610440288b7d0a722dfc16382f50952248c03181ee808330e421b890f16f60d942b1836f00d24d545da402f8b460084339801110e619940118625005e000402090a502a214c4428402f8046000401790a5008330e45d085fb144d00be0118625046a171c2088bcf07ee2b9429c90cb005e300c26182ba805f142c0118ae5005e0d5418c8b070bf60ae2017c9590bf62472010c673002221cc14083850b46169433285970ce21ae46be805b004618943428291030e05cc563816b02de397c0178235011e1ed441185c702da09741638437022a0fdc0388dab0096123c86590a5032e483428593b1004201045728c23179e2f8c60687a1098a02945924041816a01040d38a1c8083123c72180e9036e077c04584a30dea010416e828e816b06bc721868b01d10086011850b05ea18942e383f7022a397c02d82910042076c09e80b5034606be0d389e2834704a41308e4301d206e4665413d95c204a409840b583f60ef43bd87a3172900865e78be30f561e0c1de8b6f13ce17ec5aa401180b600442fc80b5070a169431290cb027a00840bd837f04660b1484785c6827b1ef408a40218d0a29740118021122a1572010c6850022016c2fc90cb14ba008c01080870a71008605f805b016a008c101868514ba17e42d286250946190414d802103461572008c6730b46199435c8685268e168c1c286730496199402d80230c4a190418881b314da0ea40008bb92172004209bc50b053e04c47cb82b3123504c601182a715c9040630b8c3a81cf325c101815c815f1a142ae8a5c81270d7c9b5801d0126084a02dc119015e06d43128685071204048a582eb061e02bc08a835d055e323c368822109460c74011813100b60a4409b855d1df612fc78e84d510d613ac06f823301ce132c4ff8a3d0a3e220a090ce7b0bc1040616480af8f6a12ec6be914b003600a425180af06fa040409082f102d20eda090c4a300b60e243128685027a1fda057d14b09461ed400d8d7d0976016c18783890c4a0bac05781f91546121c09040af85d6008c3428093191e1b442ae90050c71016e18783890c4a0fbc02d86f7035e12ec35d835f074e02ba0d7c625004602ac1b08367015f440c02dc38907de081c02d914b05d6134a02dc0af06ce0b2c00a862500b606ba165c625061e008c30c93748593008c31280aa8553347c3be91c684d7008c17a82a904420b245b08aab16ca09ac57f884312a50b2601182c903ae2ad457242c980460bd416481d783a6075a164cae5095224da160c26f07ee188414d82bd00460b049c882ab070e0e741da8821062e19a4852850b053e0ae437286930d5e167451d42c184de015c61f862105360af49dc8023030e17ec1698387073a0ed49d68669046e42941488b0727d2091421a8f01100e3a4a137c62105360af42df866b0ce609bc367838105a608c42fd9390857b42fc31093b9057a27fc31e85b70b6228da15ec6212772) (q (ReplayFast.packedGroup 6 0x1ccc03b8ddf26161bc206dc00d01b637041388e250e661bc49858de881b70034343857d0276093c5e78ae50dde041c39580db027233241dd873319a103a606e800d0d8a03a46d88dd901ee34a407584bb01f6375c07e84531b9e190409d82710de21ccc3a987511b9503f66eb8dd91ba213dc4f940fb897600346d8805d0d8a11643208dd104e2125c39980171b9503ae06e86850d0e03aa07bc0e90282375c6ec86c70d921a0c34386c5026a081413d84f71ba24cac6e784d901eb00045f040e981d23762076c4131bf903a667d80dd01da13e42818dd71ba2116499580e881db197432c86610cbe03b4285816502c6082c701848b064103b606e80ed001a1a0c3438dd71b6214e422c845f1ba2373c138881481db1a1434384b701d7104c074c0b5089e373a06ecc7501ba31240748c7109f227ca074cc7501ba31240de80e7087a116422f8c6918ca140c24b8d8d0f2242143ba94051889039e34386830d0a104c63280e580021a3206ecc5f18ea1b1c3418687028e04fc09c8c71189a1654622857d13e62f3c27b84d916fe31a42298c6481b706e421840c988a202d2062d20d0bda057a04ac5d11871015e42d90888033015c34286872785003631e800d0d0a1a0c0918095001a1a143418929018a000400c823910923142062c0dd26c90256062800d0cba196469e90bf093e00ac00c863d0bce0b84639917100020252062c00d016a1a14343841300db01b406240c7889e37e2062c0c5056e31a2062c4410892319205dc3c50dc10036072800101760004006868318f200643248db7240e24a420c8c38812b1b241b38095061a0c1c12381ed07a50036000800d017712dc06280c70d0a006434188490d061a1c6038af317c202ec61440c78d062632062c6850d0600644248239096e0c2c1b4828b189e3522006c0e50019030620084d6801b030463c865d0cb2030c903800d0d0a10ec42d86830032212405b8d4518a209a451e40c198f2030436c40b98002158a04ac6850d0608e404a40a78ab2029a05ac0f7016a0dac05a91e501ed02d607b802117562ecc30a8abd160e0c6451a8b3514e902be2e481d0815b1ae413a8368814f1ae493f40a588020342045c599056901a611d81e480c73c0c09782931e1100be1c5880a8043432c01091c901f600bc03180230c4201a2010c02100c501a66f880bd06020a82031c06314c600bc8e4836d020a1a9a031d0cb004600bc0318daf0c4203ec9dc8063005e449c94786490a6e42e443391af0cd2199411090e91fea16fc3fc809f10062a04099846100e601a49fa82310d46022c2e6808f89ee2532034d3ad07021b3c034408b9ec64c5404589bf08ba4c644e9408b83de13e439b8a7f1632013456a407385fa300c038c5b11195018e031802f0c42190486580fb0946008c108836906024b34245824b0d9e01a429b937480d346bc8528ff50cce4bc2031c6210c8200bc031821d050d018e0178621219603ec031836d14c6472407686a680c700bc86583af0c420844320806300d214dc85c8867235e199c7fa854f06020492034c6210c82128c01180ac80c7018c03480230c420512034c02f0c42190429b91af1fea029a031c6cf005e432c1d786210422190401185070602051429b91af1fea049201dc2fd143900be011862100b60044047802f0cd619942d185710d4e09441b590b900e22ee468285bd075a09bc0a2402f8046016c039808f0cd61994852808b005e157401d86251a4e018c2d180a50562171c22f90cb00d10296011805b00e6023c33290a50d4e022c008803b0c4a018c0ad8d7d0b46095c73c8cc7219614dc5dc8d05075a0292045c08f0cca1292038c6250b8e35f41c685490215018e3bb8070805f023c33583ef005e4bb400880631afa18942e389670411018e31283ef005e023c3358685273a004412891670cca4294353815b06120bd428585a30ce201cc02d82210b7a00ec709915101161d3c0bb90b900c61b6413580af09520ddc3c7862f160d02be05785fb05a502be31787fd154d00be047866b0cca19cc33886850d9e00bc499854e814b1a9c852850b219602940d381af272227c448d40a5832a1e3c4bc408f814a18942e0808f0562432c32084a300460524056cd050c71029604792b321ca0e34008805b0046117c25d80af0f69023e02d92b30022023c05280ad0f6a008c22f90e5097602be70980ef0e0502b60119093124d029e180817c814b189405288750949029631292b309ce023c008852d214a1a6402d8251075e4e740118bb902fd023e00890cb0c4a016c433822525da02940478251014e0d2431e81a10585029e0b487b4811f317404740a5a19614dc063808fa566439402d83af0c4a17040118251028a0c2416082310579022e2d28d7d0c4a08cc01689670b8d01ce008802321960312038c50b0d6a069c0d78a191236185c779403b80222d449b680710d020044000803b0c4a01cc28590a5235e1a6411087ff21424a2457c407380e21a0400880231696000401d805b00e60bd459c8ef303f6432c3c7407380e20044000803b00b61894320835d04422ce4340802316963bcc53a8319219624fa038c01115490106000803b82020044422803b0c4a010457986810d7a1dbc5a9806b04424ecc2e386730cca10445ac812d0c2644f41c8827306ca09dc2d640418022) (ReplayFast.packedGroup 6 0x59409c804103d6185407d86b100ba29d4115819881f70104731813902fa05cc09380b90c510106089804081c3077407d4001800203820f5c0011869033600080cc80bb000402e4081800202020f2c0010429077e00081f6808b000402240438002010a048c0010121076e000884883b3000446941d780022fa20e8c0011089071e00087f28257000409541c38002191a0dfc001212906f600092fe837300045a141b780022fca0dac00115a506ce0008922835f000455741a780022b220d1c001144d06660008a3c832b0004539419180022a6a0c4c0011645061e0008b7c82ff00045a9417d8002301a0bbc001185105be0008b3282d7000457b416980022cf20b2c00115e5058e000895482c300044a741598002276a0a9c001131905460008a4a829b00044d24149800224ea0a3c001137905160008974828300044a5413f8002283209ec00112d104ee000805b0df904e60008c3a826f17cc05a413580021bf2098c0010046100461a412f8992049a096ce7b18ae08a2092c9650169048e47d8df126ad04766198a93169a2ddc1518aea821f00bc23d410b8a9e049a082c3f707fa25dc05a8e5b024d03869e5893a809f1024182402f87161afc017830f057e07d42d9910307a900be0fa819903ea1b0435b86b907160f5401782af0d7e388c02d884a804b038401284b700b6039402d84b7004a104c064804f1cf62cda080c50f016903f64098cac81f703dc11f8190819b061c06640f7853a45cc38e872121421e04198814d078503b6262827c819b1f2c31180cc81d7180405a40e98c0217cc51b40e7937e03762fa8aec81b724943bc84c31439022e2638691011500f61fe80b48007000c01e40d380062702067c0030431033600185ae8193000c44f40c78006306a05dc003208d02760019156812b000c121408d80064aba03dc003258901de0018db280db000c368406991ce1e9c04e405d95e60c6c5a94057a3be233c9508255046e02cc3ee40498a561cf449c403f9d3a12d42bc40378cf6070c126403587fa12dc05a40318c3a302200cc3ff0169005e0018a5c801b07742c14003819a005c00c80350d0a000c32c800d02aa056c3638595109e000432e86830d0e116c2f58037187202ec2fa810e801b005c00c86c50d9200d43428239009240e40a7800d0426050c0698155109e000c32c866114be0d9401840358006005c23280010032005c00686850d921a0c3628057007e37046b2803704da212415f92a1134205541b3803513d900fe4f980570006006400b8143007e12dc11140578006116c00b40379b16197432c86831c0e17ac04a4003802e003436486c5006e0d4c0014037a78e005a001c0171cf6005c00c814f02b600dc05a80010d8e1b2434186870362015c001805d1a32322c6b281890c8627ca02ec0010d0a1a0c4244003801a32fc66482990005015e05a86830d0e29cc1a68cdd0a1e29f201bc01902aa005a01ac00d1bd237041dd8d3a8063005c03d80190286056c00686c90d06071c3e44019802e00640188465001a36c400b86830d0e375c0878a1704ce09046a8403180321a0c05a86870062374422280348063006434180b50d0e00c46e7844b006b14e46eb4031802e1a143438b2c80331a143418687096e02d420980311b9d005e00b81cd003212dc6f84019803203240734031800216a200cc01918e2005c2c48e308033005c00c8031095616246414019816a1a1434384131066005c34185890a71005e342868701ba006405a8017006a104c41940318d0a1a1c2098031016900d600b8019016a0374995803188a2031a00bc0190d0a1a1c20980e9003200c406e8017089e02d200bc6830d0e14e401b801709264b6c6fa401782b234bc01b84b5097a00346dc805d006a380413880171bbe0bc40e580c2806b06e40068db9019e1a14168803500ae356201bc06d016900c600c80dd016a1a14343844f01d9006607480dd001a1b1400c845f0c8200c46e28dfd1c4a09c4378875302b234fc3a880691bd900c600686c50c82117c22c843d028e054c0ac80310e6a09c437887530fc6023401b8d330ea201a46f140378e6a1bc43a986ed0dd209c4067805d092e07644a08cef19ce06e43a8881719fe0d0c6794031801a36e46dd8cf71992125c2818030803300dc03b84b701ba119c00686830d0e00640878a1704e2353203bc077006e10f406e805d001a38746e08de91c0e033c16781bf092e0a3c3748734819b00343628640806f0034362864100d200da03bc00d0d8a1904034c2f1069d00de25b80dd001a1a0c34380371b6a03346f44037801a114c25b80dd0d061a1c01b8db9019a37e201bc0dd00ee036c25b800d0d0a1a0c343803719ee370427c80bb080200045df403781ba00dc06d81bf0cbe12dc21e86c70d0a1a1c0678271059e389441c82950de20a4424987e3011a01a48c88d610a9e16e42bb40db8d0e12dc00686831b8a3874066c271021d01de00686c50c82114c25d80e901ba1ccc03b8dc51bfa37b41388e250de21d4c3a8813f1a7d01de06e80e9097612dc00686c50c8201dc066813f1a55033606e80e9097612dc00686c50c8201dc06680dd001a10f407480db027e349206dc037037e033c13882cf1c4a0a5437884930fc6023409f91911a6d0336229813f1a5d01de229843d001a033406d8db904e2)))) (q (q (ReplayFast.packedGroup 6 0x849c88071096e029c18a80b880e31ab40a790e5214a199c27880730042026c51d8a291462097c507403b860237c201cc07f015a02dc865809500724294356866900fa12dc2598079028600ec0388a1d011e320c351408f811e1734069408f811e3d8c27c903080e3396464f837480770ebc9c8807104b602f46f8803a80f301cc85290e5096e12cc06f86ad00fe02b405b90cb004202ec11c80790286031c05f83af0bea087c0608df1017a449c12d85b11261030617e8bfc817f008411c866919060dd435180c10cca05ec0bc8285017e00b2063c021214a199c36686cf071e327c9dc91271be21a8c245854f018317d42bb40bb8d5a01fc05680b700e6432c010814306d20ebc2fa821f0176228c17e40bb96d22d041bb8b1480fb02b404a80b50bf6037c86580ad012a00e4356814f21ca429433384f10042055473d80b50cd201fc05b807300fa0c5406080c7247202ea060c021062a4e4405d863f014e02e205dcc9f167606c405cca0f13a6036c4df407d81be01f400d801d016a439405c80c72722341425f93771726127464f8b3b0a9e0da414440b98bf212fa01cc0b701be11940ad807d0fc200e2056cc5d02b64a5204aca370042025425b80ab81d630ba04acc0300e6439401080ab016a119485c93090cce053c27880950c36026c6118bdb0a1a0302055c601012b0084617407f80e6432c87280df14b611940ad80b500fa325c73d9295003a02dc12c807f001602541ca8a37104e098c2208f9e812b008431e82870196018c51b85f3133d01fe52d815b2196037c232807d003a4a5412c80b702ae01cc1c183d90c7a18fc056807e80e7003c1b0815b14b5003e87290cb001e11940ad9295016e188c9dc80df192e02ac1c28e7b058e18f435c809500e605cc03fc531072a0142039d3e9072a15a405a900d0882401a007c0df0d5a053c87290a50cce13c4865862318ba4ee405b80ab002e0e1435c802102aa050c05d80b500fa325c73d81e3003e0b1417a863d00fe003c25f9377177217e403980cd024e048c06a8b69180602e406c84a90be623fa06cca1301d62fb206ac0b518ba4ee402886a3084640a4069c5cf131d033605a853b01a60354611856901b2144c129400f8b0e06940798127019a440c03980d3016a035406c846f001e204461740d9946603ac61540d59f9e1a8c211846f1ec60cd44c740d398063f3c2378a1901d62fe2066c0b501d2261a05dd0cb01be3174852866921ca02ac1c280b7002e188c25980790176092c32081cb251d02fe24583f481770e143348381077e0a0c03f83f5005902ae05584650d5a050c0aa90a500f212dc8728667029e13c4865862318ba4ee422d83af004202ec066805b017e0e34451802105fa2da45fa8a1d033e25ac0ee857d12c625c42009018819b02ac23290a50cc624b40d091c4817702ac23286ad0286037c22d90cb061218f43118c5d27720ebc01080bb017f4e4411885f5043d02ee0c080728157432c872802101be01f464b8e7b003a006c00f804718ce474c05d83090c7a1cb405f8857015502fe2f483af02b602fc1ca823081571cb42f483af01be1ab405581430bd201cc2f780d32621031e337844b0c0502fe05a815b0c623fe205dc6230736190205cc5fb123502ae05a93f50ee24fdc387821e81532b945a5842900d501fe03f91ea810b0c6c18c816a80eb4ab4092400980ea00240038001030d01d609c80110d6204d400383850c460dfc03a82bf058a021417a80ab015101d600383910012088409c8011037e04d403a80ab82e602aa03ac1eb200618cc03a40ab824e004409a81bf001202e40e1853f175a0592054d00307221af481e872302c604ac0c7407580ea2f3a049c01103d604e41398dc280eb2d84322813c80db02fc35d40098c460e1435c8009000e01b41d581cf06de12dc04a83d680db188c1c280bb0dee2a32004c00900da001c0ea8391002207ac73181af027206fc30a8ca08013002403682f5072200440f58007027206fc30a81fb030d01b600481c5000e476a030c02301c61aec08a820280b7188c25640098c46002432040078c460e240038025061e452c8b384b5097a0bac06181f10152024a003c01500b6001c07281eb061e188c09c813b0b36452c05593750c4e09cc06c860f126a1782017c38900b6188c0968120802b046400a8389005e155c03380c70272001c41f8715024e0e2418783b90c460a4489a842f00ea39ec23e8c6115fa22d462183c9059a018423891830a3a09fa017c06d000e0e24187805b0c46033406383a303c600bc06c80e30bc2084c70b908d0266021c0af402f861e001c01740cd885e43b425f406d8e0a001c0ff830f005f188c9ba40078272452c0668389061e188c25991770e0a001c64c80d4800f0e24017806d000e06ac5859396819b016c0f5859b096e452c31381a3021e033409380b903ae1f020d1c6230976452c31b84b301860c3c1c4809303da02a2000c139008207ac30a8e630d621ffc0fb8001036e2b940f784c90aa644ac11581a28003010473181390d6207ac30a80fb077207dc00080b503f2144c63d41f78abe20a405c40018272010473181eb0c2a03ec35888050fb21af4391852f03ee04e48cd8ec501fe0fdc7488f7f000107e65b481b7001a05120fbc0b902fa07be09381390d62207c3e1938881f7) (q (ReplayFast.packedGroup 6 0x5da026c045000e023c11c809702ca023c1109003007601340228007011e18841c1808d0332014c0b7846d015e0bdc78e809f1ed2028c2168f870625025e0b2808f04420114003803b071608e47fa8621275207440fa83d307b2035c0b8881a811f05940cc808f044e0114049c0070321023e0478d530076010c473408f810600ec060806b02fd020e09c80830332008c07c80450006023c0da84c3118e07aa047c023008a000c0f381ea8107066401180f9008a000c0f581a70272264c25b80e4809b074435e875f009901160b28083011e011407a803b20061ad440f87a902fa3d942868176811f024c065808f02fd024e022803b01ea03440a9408381ea059401180450076025c3af80930d6a020a04bc02303d6025c9728198812f008c022803b012705fc06880c302a501160c380f502ca024c065808f0076011431183f7080207ac2e3894502fd011604980cb011e00ec04b804503d6006425b803b01510116065808f00460112047c387011d025e2bd80c103a20fdc04b805d14e9025e110933f03b5024e01d809301ea025c0bb81650322010c06d88e701c2089c0d940db8c9e05f40cc81530a1a137204bc13101e9024e07a800103a2400c0b2803b01261ffc3d2809701b647ec0dc40978076025c0b240938002400c0b2803b0126025e02192288127074401d80db16961ffc01190a103d60cc41158158811f1ae497680c2809b31bc06d8330800b00140354049a716089c39740118d02089c1d9804d028100262f28c028003002400b81870002004200bc08f002d00460bb81870092054c00881eb027218540df867d021500260048097063e024c4394097802207ac09c81bf0092059404b80430c2a19f435e875f1e764c4a04bc165002207ac09c859b0c2a19f41c286b900ce025c0008b68821b077c0e190508217203c021c04301e903be35981d1012a023202cc0ef00b20d02080c027064a083c7c3873e80d301a44df40fb9082086c14640e9828e2ab40a640e7820225fa06dc161020e05a2065c03b014e1acc2ad9003103242a406580db05e604e206dc55b01e9032e2ac80d5014d031e82b8138818703040b281eb018608b402481390c6607a407a40c38182012409c802303d6076c31985db032903060248368812f1ac4263846f0ffe275c2f185610311012635c80c9015a04e400881eb01f619f407a84c501aa415a021c165020e054a001c4b70092000c0fe8043004603ac0f5404383ca06ca012c4a7018d00160d38195044e04fa001c0ff004a07cc0118005039a025c57d80c1000612f425a8589210629845518a5b05da39e402140c1839a438c00d8d5a812f0c2c2b240058ab203fc1c5802503e6356c002801b012e4e8c03b40978ab203fc0f980251ab6006c8418005096a12f41f9802315f6072c55180c301820bb408580cb0cce4354021404981fe0f3c5f28049037501c6531893c806f00dc4ce8070809f0254085403787ee01c402780db08be10342028453033212ec25984b703d6439407386dd01f2025c0e38239006e32340a98089032100de33e8805006e1e740a881670291025e07c81eb002a03a40cd802d118a074409c8135012d03e60f5822b02c903a61b78f53265d039e03880db08be103422990e50b0a066c073836f01f1039e25b800705560e2c9c1888681b7013c030c1eb01d60662027c07120b2045436e9345082243940cc815300c2001c0c8823701120834719804f1c9901860cc802300e241646828bb90c4204549a290e500c202443cd81931116236c31e851b0bd101c603882f703320764039840b03d502ae0a6814727e206ca038c07101b602ac61185f5145102ae03880ab08be296c0738b790bea27ba073c10d00e202ac22f84e301d20fdc30d80211ce6043c073867d0226046c942892501fe077427789170129044e33e875b0ebe42843ec86bd12ee192c04a85bb002e08ac207410f8136039c9a5928906321d6c53a87d912b504360388c030bea2872038c0ab08be434c3448a5b0966118401080e901b639cc36e833314622ddc6178aeb183e261c122831903ba0aa419b8a93043e005c03884eb018902ae05580f3026e28da079c021146102ae0108073015503a642680e900422cac2fa89d281d3213459740e3825e025427740db896e036a06fc0df026e01cc4e640df939e03ac59340db8046036606c813700e628c206ccc2f01d628da06ac1770ac205f2069c023006a07aa05ac4470169033628980b4818f14ec23c40c18a76061205fc53b030502ee2b68126816f05ec09340ad82e6049a053c555024d02562a98126811f1544093407f8d6e049a01fcfdd007d01262ab804880fb1a4c85740798042044a038c623021900ee30b8138807302b404a80ad219600e484c863d01be008401d846502b602d464b902d0be628c201dc03b004228742fa8bfc8077432c06f86ad028602b401c9099007601c403c8a5f0ba23d0c27d8fc880f31744047407181be439486580ad016e00e484c86ad0286053c01d8071094601e48bb82fc80f3429433384f114be406c80a8f3309b2283a038c63d00fa297c45782671f8d00ee86580ad016e4264356807100f2050c31e807f0ba200ec047d0330a0613dc7a3407f807601f644d8267131e3f4a03cc4b700e717ec05a40718d5a053c87290a50cce13c431d807f2196) (ReplayFast.packedGroup 6 0x4285884d13a600ac62e8a368057287401580e301fe11743d34033800221344e98529143a00cc07f80e30056267451b4033800214a434092850f4e428408280371bf500be04a80070a161602016c61b0149009e0008027141e00840758bd6804f000429b8a0f0002008462e802680571acc045402797ae17d45ed4023a47a0002007d0cb0001000e000836d005a2874016800f141e0004001802d2392009c01180210055008e019802d004e008c3d5875f17ee2492001c001006600b400781fd0046296c2858003005d00ce01689d31fb20002015c0010046296c285802a805f4aa45e7402d8002008400081fd2392007c0138023001e00b47ec807301be300c4c08bd1130a3062016c0012392007c013800f077200b401a82391c2e46e41c4802f061e38ac7978eb109823f94019806f001500d6000802304564724016800f08263e72016c001239200f2001c003004e008c007842a80573d948308019123d00a600c927c804f00040fe80271fb207841c581f507b20b8c1b0836917720eda013d1c90001008e00091c90002008401180eb15d5008e000836d13724a5409b89ba803f4a5400040118002096c03d867122b9003e5318000800f000401c800100224294333801f001e13ac3678021000e1a642ad86dd0966016c18480c4802300048528667003e001c00780210ab6155c52d8d2d047a24f4008401f8002429434c80950ab6155c3658a5b003e02c400d920d0e7e24f4088401f8036008c0008a5b003612ec259801f214a1a6434b8669012a1acc36786cb2656200c42b802b01fe009c320924724720e02013c001004208e436593b90c7a39e43a08068803f000401c801f012a156c00084b30046200c01480be804700dc233401f8002429434c8a5b004208e404a855701361a5c36593b9119242fc00a8009003634148b88e791ccd006e01c8000802b00047d38fab016a00e4740401398ba0002008c00f0dba000436786cb058e2134010800f09d6155c008841727da057c5dc81328023003c20284b30d9e1b2c16380070b5a29b4008802d02ea4742008c095004e0a0c05f400f89da479c27892d1000e00040068005045e03fc04a86cf0d96296c0078c5d1192016ca0490a500ea1a6442d814b0022390c00980090251004e00086b314b617d416c82490f4e2caa008c00114b628c40e48011124a28a40ee89ee8023186c5148917143900363568000800f000400f800718ba103427880472559001e00684f1008e001a006c00118c6156c2ab801b09d6012c0388bb9214a1a6436b40078002007c02a8c5d024900160108001800e00040208004800f001c0c38001004600140068095025e004404c8007002605940de819102fa05dc04881530d02033404480fd1de5004e0028095025e000492a80130b4e169402f931b008a010a008c00500f20002006c1bd00221acc000802301aa030400a81b5036e0514340800c802b131c000802301aa059434080c6802300040bf802302fa059406a84c70d02085a000c005000e00440c88001006a054c01d817702fa07ac33e861b03a220648548c6b103e1c840488061031603fc29780e2802300d4003803b0122054c0028291011200543598011253e204c6438c9d0296038a00ac291006a054c0f5861b0cfa207c3cf801502cd00ee25b8060806b030c0028061006a05dc02e816502fe07440f5861b20fe01ac07f81db0a4e0e343368066806b030c0e881eb0cfa186c40c90a90af600140be80610a5e045c07180d527bd00560a981910112076c003818703d619f41fb8035012200441d982fb0331004600286b3012a04bc04c881309d9001e00880050aae00541c1800700fe01dc0028011002a001c1e780bb040222f41d08a60802b001400380110a560f3c05d8064800f001c0088003004607ac01d81390b36076c00a80d30102183200ac023002a07aa01dc5db0009005601a89928023001400a801100a6076c11c8049027207dc026803b11ae013a01dc03b00da320a026c5751255012602480111cc6021c04981d102ca02145c6819880930044002801503b60124026808701261a6c02b82f50ff604e40e88e630766412c13c816080af01340088005002a08e402480930d360d9c7208063158a03ea024c005002a00440ed81eb0ab604e406080870126015c0b2817f27160c6c13c875b1daa01243f5848117a5015e0e88005028e03a40ac818d025d014e0308011809a18840028015268a416448981151e3a4a7c2d180a101de03c404380930332015c7fa82370a1210b402c86670c6a4c8c04180d51192014c755808105ea0042043c005002a06f2041c09506810136003804c80a7238c09c404d809a001431080ef00a501661c1808d02020252029c2f7000a01e40298059267e4b8c338805f010e13c202cc00507ee102c03980aa80a7001403c862110d61ce408f85a700e64704055404f825e013a026c1d903d5011605b802c808702540978058807702f485d4005808a00ec0038083008603040b2804d000a05a2026c1650106010c0608045009a001c1b3808500a601fc0538379027207ac0ed92c080a705940418043018201340228367010a0744801800700761ffc850832b0442076c7c985970219010e0218045000e00ec029817d01ea47ec28687ab06e61d7c3278165032249640cc40538106))) (q (ReplayFast.packedGroup 5 0x8841249318802300dc0084007800e2f6a00cc019004303ac00a4019800e009c00789871656006400b801f06321de41aa84c30a16004c601400180020c0a00bc0050056003c00b80290042261c01e800d01920094023402b802e00844c38021183e001c0108bd7005614345fe402b800e00845eb800f003e00540148681001a2cac35981a9063204240818033005640bc0764033848a1a4c26286b309b61abc3d0859f0b4242a43b08c6b052d00ae23f876517f9005e0038027003e041c00a8029004200140078b2b0d2609140e080410056307c00b81ad0b3a30ca015c007004e0014083902b17f900a600a8021000a2a4c0108029000a007c007802b16560bec11380051a3e1d6c4c387130a2100ae0108005006500a600780150042007c002809b16564a243aa807321521d8425b807d17fa307c01a8040804317d400a401f802a007c0028aea803f037401b803f01d5003603f800c803b001c013401b800e300c0e9902a800f008400380390cce00aa000c03b00010046251849f002217a200cc0190cf10006007920d000100360538042801718741324001803e003401780150016006c0028c61000208e40218197033a0572000c001003639f4682825a8017003401080050002007c025800b002a037c013800d0a16007418c8045205600a4024404580e6300a00ecaed0bea2baa005c04b003e03fc00e80150016037c1228050803b000412d82590166011400e8f76809700bc0064049963e4aa45f6400380060472023c003044900068fe8000808b000c5e64043a38a0002020c003043d00fe85c8000807b3a74000403ba346000201cd0a5000100de34b80008067000c5bb4031a7c60002017c537000100ae01b84ec804314c40004015805600bc00a892500420da42074021800200544928033141e00840978f0e8043000400a89250066283c7878667000200cc50790d3000200cc5078531143a00ac5148561119200bc4d389bf019a404c1b589d3063200c40794015800200bc0198a0f143a00ac5148531000e00e407f80e309de23242b086670cda19d40108c5d2172026c11c80cf002900e600189ef005628a44df802f134e077407b8ec9078d00be0008033141e00bc492847b0cda3c3a017c003000228ec0108a310c2a188c22e8033141e28744df8681005628a44f7802f0c8a02744269390806b31ac0564033943a00ac51484c30a1a001422e930d146100ae22e84b700020014518861b137e00ac019803f141d00ce0008005146200f44df8a3b0b36383c4e98319143a1a54073402d8a6a0002015c001005600cc50784010a6a431405c402b924a00ac0168a0e8057) (q (ReplayFast.packedGroup 2 0x5c001800f005e004c5974003800200c400b801d0cfe007c001801a800f0074285850d0026005c6014003800e000c54a84010015000e2bd8007001a1acc004861b01d90006002801900420004008836900060052008c02301b1000606c8013005a006406c80211882007c0078001165634145dc801102da) (ReplayFast.packedGroup 1 0x200c400b8003000212dc6114003800e000c0008005002e00c461740038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37887 : (runProg 6 (evenMask 217) (s37887,get4 s37887 0) p37887).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4185 := (m.poolC true [19, 62] [2] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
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
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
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
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h52 h63 h64 h76 h77 h84 h90 h102 h104 h107 h116 h117 h120 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u13 := (R u77 Z599 77)
  have u40 := (R u104 Z2030 104)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have good : Claims4 f s37887 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3835,(R Z7740 u28 28),(R u1 Z3 1)⟩,⟨(R u76 Z803 76),(R (R Z5148 u84 84) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u38 Z1729 38),(R Z5809 u107 107),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u52 Z2682 52),Z6626,(R u52 Z2682 52),(R u52 Z2682 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4267 u90 90),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,(R Z5288 u117 117),Z1051,Z1051⟩,⟨(R u38 Z1931 38),Z6034,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6803,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z447,(R Z4694 u117 117),Z447,Z447⟩,⟨(R Z1205 u56 56),Z5447,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2204,Z6200,Z2204,Z2204⟩,⟨Z3385,Z6968,Z3385,Z3385⟩⟩,⟨⟨(R u77 (R Z649 u69 69) 77),Z5042,(R u77 (R Z649 u69 69) 77),(R u77 (R Z649 u69 69) 77)⟩,⟨Z1495,Z5665,Z1495,Z1495⟩,⟨(R (R Z2477 u46 46) u64 64),Z6420,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3618,Z7461,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3877,Z7791,(R u65 Z25 65)⟩,⟨Z864,(R (R (R Z5171 u63 63) u84 84) u127 127),Z864,Z864⟩,⟨Z1770,Z5845,Z1770,Z1770⟩,⟨(R u126 (R u120 Z2809 120) 126),Z6698,(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z306 7),Z4343,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1097 u30 30),(R Z5321 u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6068,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6830,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z509,(R (R Z4917 u84 84) u117 117),Z509,Z509⟩,⟨(R u121 Z1276 121),Z5489,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2264 u12 12),Z6302,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3456,Z7096,Z3456,Z3456⟩⟩,⟨⟨(R u77 Z687 77),(R Z5068 u84 84),(R u77 Z687 77),(R u77 Z687 77)⟩,⟨Z1581,Z5691,Z1581,Z1581⟩,⟨(R u57 Z2522 57),Z6468,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3707,(R Z7527 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4126 u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z917,(R Z5195 u90 90),Z917,Z917⟩,⟨(R u52 Z1821 52),Z5954,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),Z6733,(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4486,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1125,(R Z5374 u90 90),Z1125,Z1125⟩,⟨Z2083,Z6118,Z2083,Z2083⟩,⟨(R u126 Z3198 126),Z6856,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z579 76),Z4954,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1370,(R Z5553 u107 107),Z1370,Z1370⟩,⟨(R (R Z2319 u13 13) u46 46),Z6340,(R (R Z2319 u13 13) u46 46),(R (R Z2319 u13 13) u46 46)⟩,⟨Z3525,(R Z7217 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u77 (R u71 Z733 71) 77),(R Z5088 u84 84),(R u77 (R u71 Z733 71) 77),(R u77 (R u71 Z733 71) 77)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R (R Z5760 u63 63) u107 107) u127 127),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2608 u116 116),Z6518,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3738,(R Z7593 u28 28),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z973,Z5250,Z973,Z973⟩,⟨(R u104 Z1857 104),(R Z5992 u28 28),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u121 Z2953 121),Z6761,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4587 u63 63) u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1161 71),(R (R Z5399 u90 90) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2162 u46 46),Z6160,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3331,Z6890,Z3331,Z3331⟩⟩,⟨⟨(R u76 Z595 76),(R (R Z5001 u63 63) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1391,(R (R Z5616 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2402,Z6378,Z2402,Z2402⟩,⟨Z3572,Z7275,Z3572,Z3572⟩⟩,⟨⟨(R Z779 u12 12),(R Z5117 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u1 Z1672 1),(R (R Z5788 u63 63) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2658,Z6572,Z2658,Z2658⟩,⟨Z3794,Z7654,Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3858,(R Z7748 u28 28),(R u1 Z7 1)⟩,⟨(R u1 Z817 1),(R Z5152 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z5817,Z1746,Z1746⟩,⟨(R (R u52 Z2691 52) u56 56),Z6640,(R (R u52 Z2691 52) u56 56),(R (R u52 Z2691 52) u56 56)⟩⟩,⟨⟨(R u38 Z267 38),(R Z4283 u90 90),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R (R Z1072 u69 69) u117 117),(R Z5294 u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z6044,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z3018,Z6809,Z3018,Z3018⟩⟩,⟨⟨Z460,(R (R (R Z4717 u63 63) u117 117) u127 127),Z460,Z460⟩,⟨(R u120 Z1212 120),Z5467,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2213,Z6210,Z2213,Z2213⟩,⟨Z3412,(R Z6982 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z663,(R (R Z5050 u63 63) u127 127),Z663,Z663⟩,⟨(R u126 Z1541 126),Z5670,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u104 Z2485 104),Z6428,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3633,(R Z7491 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3935,Z7802,(R u65 Z32 65)⟩,⟨Z877,(R (R (R Z5177 u63 63) u84 84) u127 127),Z877,Z877⟩,⟨Z1789,(R (R Z5852 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2837,Z6714,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z315 7),Z4383,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1103,(R Z5346 u90 90),Z1103,Z1103⟩,⟨(R u71 Z2019 71),Z6080,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3120 u128 128),Z6835,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z519,Z4927,Z519,Z519⟩,⟨(R Z1282 u90 90),(R Z5495 u117 117),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2280,(R Z6310 u28 28),Z2280,Z2280⟩,⟨Z3471,Z7103,Z3471,Z3471⟩⟩,⟨⟨Z692,(R (R Z5073 u84 84) u90 90),Z692,Z692⟩,⟨Z1590,Z5696,Z1590,Z1590⟩,⟨(R u121 Z2547 121),Z6480,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3713,Z7554,Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4142 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z940,(R (R Z5204 u90 90) u117 117),Z940,Z940⟩,⟨(R u52 Z1828 52),Z5962,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z2941 57),Z6739,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),Z4494,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1129,(R Z5380 u90 90),Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z6126,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3206 126),Z6863,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u76 Z583 76),(R Z4962 u117 117),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1375,Z5570,Z1375,Z1375⟩,⟨Z2332,Z6354,Z2332,Z2332⟩,⟨Z3534,Z7224,Z3534,Z3534⟩⟩,⟨⟨(R u77 (R u71 Z742 71) 77),(R (R Z5093 u84 84) u107 107),(R u77 (R u71 Z742 71) 77),(R u77 (R u71 Z742 71) 77)⟩,⟨Z1638,Z5768,Z1638,Z1638⟩,⟨Z2613,Z6532,Z2613,Z2613⟩,⟨Z3756,Z7601,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4215,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u52 Z980 52),Z5256,(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1871,Z6002,Z1871,Z1871⟩,⟨(R u121 Z2957 121),Z6781,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4603 u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1169 71),(R Z5406 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2177,Z6176,Z2177,Z2177⟩,⟨Z3351,Z6894,Z3351,Z3351⟩⟩,⟨⟨(R u77 Z626 77),Z5019,(R u77 Z626 77),(R u77 Z626 77)⟩,⟨Z1427,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1427,Z1427⟩,⟨(R Z2426 u63 63),Z6392,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3593,Z7398,Z3593,Z3593⟩⟩,⟨⟨(R u76 Z785 76),(R Z5122 u84 84),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1695 65),(R Z5794 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2662 u116 116),Z6586,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3805,(R Z7693 u28 28),Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R Z7755 u28 28),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),(R (R Z5157 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R (R Z5831 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2744,Z6658,Z2744,Z2744⟩⟩,⟨⟨(R Z294 u69 69),(R Z4306 u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1076,Z5301,Z1076,Z1076⟩,⟨(R u7 Z1990 7),Z6050,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z6814,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z4731 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u120 Z1224 120),(R (R Z5472 u63 63) u127 127),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2245,Z6222,Z2245,Z2245⟩,⟨Z3424,Z7002,Z3424,Z3424⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5058 u84 84),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1553,(R Z5675 u107 107),Z1553,Z1553⟩,⟨(R u104 Z2495 104),Z6446,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3647,Z7500,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4095,Z7829,(R u1 Z36 1)⟩,⟨Z887,(R (R (R Z5182 u63 63) u84 84) u127 127),Z887,Z887⟩,⟨Z1797,(R Z5858 u117 117),Z1797,Z1797⟩,⟨(R (R Z2850 u56 56) u63 63),Z6719,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4419 u63 63) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1113,(R (R (R Z5351 u63 63) u90 90) u127 127),Z1113,Z1113⟩,⟨(R u104 Z2061 104),Z6092,(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6840 u28 28),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z531,(R (R Z4936 u63 63) u127 127),Z531,Z531⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R (R Z5505 u63 63) u117 117) u127 127),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u76 Z2284 76),Z6320,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3500,(R Z7134 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z704,(R (R Z5078 u84 84) u90 90),Z704,Z704⟩,⟨(R Z1602 u127 127),(R Z5703 u117 117),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u52 Z2563 52),(R Z6494 u28 28),(R u52 Z2563 52),(R u52 Z2563 52)⟩,⟨Z3722,(R Z7578 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4166 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,Z5216,Z958,Z958⟩,⟨(R u52 Z1838 52),Z5974,(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u57 Z2945 57),Z6745,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4511 u63 63) u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1139 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2128 121),Z6134,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6870,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z4978 u63 63) u127 127),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1379,(R (R (R Z5583 u63 63) u117 117) u127 127),Z1379,Z1379⟩,⟨(R u126 Z2377 126),(R Z6362 u28 28),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3548,Z7245,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5098 u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1654 u128 128),Z5774,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u52 Z2623 52),(R Z6542 u28 28),(R u52 Z2623 52),(R u52 Z2623 52)⟩,⟨Z3760,Z7614,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4231,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u52 Z989 52),(R Z5273 u117 117),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1885,Z6014,Z1885,Z1885⟩,⟨(R u121 Z2961 121),Z6786,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4646 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u71 Z1175 71),(R (R (R (R Z5414 u63 63) u90 90) u117 117) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2186,Z6184,Z2186,Z2186⟩,⟨Z3357,Z6900,Z3357,Z3357⟩⟩,⟨⟨(R u77 Z632 77),(R Z5023 u107 107),(R u77 Z632 77),(R u77 Z632 77)⟩,⟨Z1447,Z5636,Z1447,Z1447⟩,⟨(R Z2449 u107 107),Z6404,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3609,Z7414,Z3609,Z3609⟩⟩,⟨⟨Z794,(R Z5128 u84 84),Z794,Z794⟩,⟨(R u65 Z1703 65),(R (R Z5798 u107 107) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2668 52),Z6600,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3818,Z7714,Z3818,Z3818⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3873,Z7773,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1762,Z5838,Z1762,Z1762⟩,⟨(R u62 Z2781 62),Z6670,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z4319,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1088,(R (R (R Z5309 u63 63) u117 117) u127 127),Z1088,Z1088⟩,⟨(R u7 Z1996 7),Z6060,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3048 121),Z6822,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u76 Z481 76),(R Z4909 u84 84),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u57 Z1239 57),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2253,Z6294,Z2253,Z2253⟩,⟨Z3430,Z7024,Z3430,Z3430⟩⟩,⟨⟨(R u77 Z683 77),(R (R Z5064 u84 84) u107 107),(R u77 Z683 77),(R u77 Z683 77)⟩,⟨Z1574,Z5685,Z1574,Z1574⟩,⟨(R u57 Z2509 57),Z6460,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,Z7521,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4118 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z5188 u84 84) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1816 u107 107),(R (R Z5868 u63 63) u127 127),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6725,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4467 u63 63) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1119,(R Z5358 u90 90),Z1119,Z1119⟩,⟨(R u104 Z2074 104),Z6104,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6848,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z4948 u90 90) u117 117),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1364 u28 28),(R (R Z5520 u63 63) u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2289 u107 107),Z6328,(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3506,Z7148,Z3506,Z3506⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5082 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1606,(R Z5754 u107 107),Z1606,Z1606⟩,⟨(R u52 Z2576 52),Z6502,(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3732,(R Z7588 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨Z87,(R Z4183 u84 84),Z87,Z87⟩,⟨(R Z967 u84 84),Z5241,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z1849 104),Z5982,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u121 Z2949 121),Z6753,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4566,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u7 Z1146 7),(R (R Z5393 u90 90) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2151,Z6146,Z2151,Z2151⟩,⟨Z3322,Z6886,Z3322,Z3322⟩⟩,⟨⟨(R u76 Z591 76),Z4995,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1387,Z5596,Z1387,Z1387⟩,⟨(R u126 Z2390 126),Z6370,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3566,Z7258,Z3566,Z3566⟩⟩,⟨⟨Z762,(R (R Z5111 u84 84) u117 117),Z762,Z762⟩,⟨(R Z1658 u128 128),Z5781,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2652,(R Z6558 u28 28),Z2652,Z2652⟩,⟨Z3780,Z7627,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R Z4250 u63 63) u127 127),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1032,(R Z5280 u107 107),Z1032,Z1032⟩,⟨(R (R (R Z1921 u69 69) u102 102) u117 117),Z6026,(R (R (R Z1921 u69 69) u102 102) u117 117),(R (R (R Z1921 u69 69) u102 102) u117 117)⟩,⟨Z2965,Z6793,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4671 u63 63) u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1187,(R (R Z5430 u63 63) u127 127),Z1187,Z1187⟩,⟨Z2196,Z6192,Z2196,Z2196⟩,⟨Z3375,Z6955,Z3375,Z3375⟩⟩,⟨⟨(R u77 Z641 77),(R (R Z5035 u63 63) u127 127),(R u77 Z641 77),(R u77 Z641 77)⟩,⟨(R (R Z1472 u13 13) u30 30),(R (R Z5646 u63 63) u127 127),(R (R Z1472 u13 13) u30 30),(R (R Z1472 u13 13) u30 30)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6411 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3614,Z7435,Z3614,Z3614⟩⟩,⟨⟨Z798,(R Z5133 u84 84),Z798,Z798⟩,⟨(R u38 Z1713 38),(R (R Z5803 u107 107) u117 117),(R u38 Z1713 38),(R u38 Z1713 38)⟩,⟨(R u52 Z2675 52),Z6614,(R u52 Z2675 52),(R u52 Z2675 52)⟩,⟨Z3824,(R Z7734 u28 28),Z3824,Z3824⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R Z7741 u28 28),(R u1 Z4 1)⟩,⟨Z808,(R Z5149 u84 84),Z808,Z808⟩,⟨Z1736,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1736,Z1736⟩,⟨(R u52 Z2686 52),Z6628,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4275 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,Z5290,Z1054,Z1054⟩,⟨(R u38 Z1934 38),Z6036,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6805,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z450,(R (R Z4706 u63 63) u127 127),Z450,Z450⟩,⟨(R Z1206 u56 56),Z5448,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2207,Z6202,Z2207,Z2207⟩,⟨Z3386,(R Z6972 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u77 (R Z650 u69 69) 77),(R Z5043 u117 117),(R u77 (R Z650 u69 69) 77),(R u77 (R Z650 u69 69) 77)⟩,⟨(R u126 Z1530 126),Z5666,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z6422,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3619,Z7462,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,Z7797,(R u65 Z26 65)⟩,⟨Z866,(R Z5172 u84 84),Z866,Z866⟩,⟨Z1773,(R (R Z5846 u63 63) u127 127),Z1773,Z1773⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6700,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z308 7),Z4350,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1098 u30 30),(R (R Z5323 u90 90) u117 117),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z6070,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨Z3107,Z6831,Z3107,Z3107⟩⟩,⟨⟨(R Z514 u12 12),(R Z4919 u84 84),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1277 121),Z5492,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2266 u12 12),Z6304,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨Z3458,(R Z7097 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z689,(R (R Z5069 u84 84) u117 117),Z689,Z689⟩,⟨Z1582,(R (R Z5692 u63 63) u127 127),Z1582,Z1582⟩,⟨(R u121 Z2535 121),Z6470,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3708,Z7538,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4130 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z919,(R Z5198 u90 90),Z919,Z919⟩,⟨Z1822,Z5956,Z1822,Z1822⟩,⟨(R u57 Z2938 57),Z6735,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4487,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1126,(R Z5375 u90 90),Z1126,Z1126⟩,⟨(R u57 Z2086 57),Z6120,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3199 126),Z6857,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u76 Z580 76),Z4956,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1372,(R Z5557 u107 107),Z1372,Z1372⟩,⟨(R (R Z2320 u13 13) u46 46),Z6348,(R (R Z2320 u13 13) u46 46),(R (R Z2320 u13 13) u46 46)⟩,⟨Z3530,Z7218,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z736 71),(R Z5089 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5761,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2610 u116 116),Z6520,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3739,(R Z7594 u28 28),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4195,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u52 Z974 52),Z5251,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨Z1859,Z5996,Z1859,Z1859⟩,⟨(R u121 Z2954 121),Z6763,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z4594 u107 107),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u71 Z1163 71),(R Z5401 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2164,Z6166,Z2164,Z2164⟩,⟨Z3333,(R Z6891 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u76 Z596 76),(R Z5012 u107 107),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1392,(R Z5618 u107 107),Z1392,Z1392⟩,⟨Z2403,Z6380,Z2403,Z2403⟩,⟨Z3574,Z7277,Z3574,Z3574⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5118 u84 84) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1689 65),(R Z5789 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2659,Z6574,Z2659,Z2659⟩,⟨Z3799,(R Z7688 u28 28),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R Z7750 u28 28),(R u1 Z12 1)⟩,⟨(R u1 Z823 1),(R (R Z5153 u84 84) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1752,(R Z5819 u117 117),Z1752,Z1752⟩,⟨Z2735,Z6644,Z2735,Z2735⟩⟩,⟨⟨Z268,(R Z4287 u90 90),Z268,Z268⟩,⟨(R (R Z1073 u69 69) u117 117),Z5296,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R (R u38 Z1949 38) u46 46),Z6046,(R (R u38 Z1949 38) u46 46),(R (R u38 Z1949 38) u46 46)⟩,⟨(R u57 Z3020 57),Z6810,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z461 u12 12),(R (R (R Z4718 u63 63) u117 117) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u120 Z1217 120),Z5468,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2242,Z6212,Z2242,Z2242⟩,⟨Z3413,Z6985,Z3413,Z3413⟩⟩,⟨⟨(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z5053 u63 63) u117 117) u127 127),(R (R (R Z675 u13 13) u30 30) u46 46),(R (R (R Z675 u13 13) u30 30) u46 46)⟩,⟨(R u126 Z1542 126),(R (R Z5671 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2487,Z6434,Z2487,Z2487⟩,⟨Z3642,Z7492,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4050 u84 84),Z7819,(R u65 Z33 65)⟩,⟨Z879,(R Z5178 u84 84),Z879,Z879⟩,⟨Z1790,(R Z5853 u117 117),Z1790,Z1790⟩,⟨Z2838,Z6716,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z316 7),(R Z4387 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1105,(R Z5347 u90 90),Z1105,Z1105⟩,⟨(R u71 Z2021 71),Z6086,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z3121 u116 116),Z6836,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4928 u107 107),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5498 u63 63) u127 127),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u76 Z2281 76),Z6314,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3472,Z7121,Z3472,Z3472⟩⟩,⟨⟨Z693,(R (R Z5074 u84 84) u90 90),Z693,Z693⟩,⟨Z1591,(R (R Z5697 u63 63) u127 127),Z1591,Z1591⟩,⟨(R u121 Z2548 121),Z6484,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3715,Z7561,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4150 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,(R Z5206 u90 90),Z941,Z941⟩,⟨(R u52 Z1832 52),Z5964,(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R u57 Z2942 57),Z6740,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4498 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5381 u63 63) u90 90) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z6128,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3207 126),Z6865,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u76 Z584 76),Z4964,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1376,(R (R Z5571 u63 63) u127 127),Z1376,Z1376⟩,⟨(R u77 Z2334 77),Z6356,(R u77 Z2334 77),(R u77 Z2334 77)⟩,⟨Z3545,Z7232,Z3545,Z3545⟩⟩,⟨⟨(R u77 (R u71 Z745 71) 77),(R Z5095 u84 84),(R u77 (R u71 Z745 71) 77),(R u77 (R u71 Z745 71) 77)⟩,⟨Z1640,Z5769,Z1640,Z1640⟩,⟨(R u52 Z2616 52),(R Z6534 u28 28),(R u52 Z2616 52),(R u52 Z2616 52)⟩,⟨Z3757,Z7602,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4218 u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R (R Z5257 u63 63) u127 127),Z982,Z982⟩,⟨(R u38 Z1874 38),Z6004,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u121 Z2958 121),Z6782,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4614 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u71 Z1171 71),(R (R (R Z5407 u63 63) u90 90) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2180,Z6178,Z2180,Z2180⟩,⟨Z3352,Z6895,Z3352,Z3352⟩⟩,⟨⟨(R u77 Z628 77),(R (R Z5020 u63 63) u127 127),(R u77 Z628 77),(R u77 Z628 77)⟩,⟨(R u76 Z1430 76),(R (R Z5631 u63 63) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2429,Z6398,Z2429,Z2429⟩,⟨Z3594,Z7404,Z3594,Z3594⟩⟩,⟨⟨Z787,(R (R Z5123 u84 84) u117 117),Z787,Z787⟩,⟨(R u65 Z1698 65),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2663 u116 116),Z6588,(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3806,Z7698,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R Z7763 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z847 65),(R (R Z5158 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1759 u102 102),(R Z5833 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨Z2772,Z6660,Z2772,Z2772⟩⟩,⟨⟨(R (R Z295 u69 69) u102 102),(R Z4307 u90 90),(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1077,(R (R Z5302 u63 63) u127 127),Z1077,Z1077⟩,⟨(R u7 Z1992 7),Z6052,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z6815,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z473,(R Z4904 u84 84),Z473,Z473⟩,⟨(R u120 Z1228 120),(R Z5474 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2247,Z6224,Z2247,Z2247⟩,⟨Z3425,Z7009,Z3425,Z3425⟩⟩,⟨⟨(R u77 Z679 77),(R Z5060 u84 84),(R u77 Z679 77),(R u77 Z679 77)⟩,⟨Z1554,(R (R Z5676 u107 107) u117 117),Z1554,Z1554⟩,⟨(R u104 Z2498 104),Z6448,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3649,(R Z7502 u28 28),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4102,Z7831,(R u1 Z37 1)⟩,⟨Z897,(R (R Z5183 u84 84) u117 117),Z897,Z897⟩,⟨(R Z1813 u107 107),(R (R (R Z5859 u63 63) u117 117) u127 127),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R Z2851 u63 63),Z6720,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4431,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1114,(R Z5353 u90 90),Z1114,Z1114⟩,⟨(R u120 (R u104 Z2062 104) 120),Z6098,(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z6841 u28 28),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4937 u90 90),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1341,(R (R Z5508 u63 63) u127 127),Z1341,Z1341⟩,⟨(R u76 Z2286 76),Z6322,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3501,Z7138,Z3501,Z3501⟩⟩,⟨⟨Z705,(R (R (R Z5079 u84 84) u90 90) u107 107),Z705,Z705⟩,⟨(R Z1603 u127 127),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u52 Z2564 52),(R Z6496 u28 28),(R u52 Z2564 52),(R u52 Z2564 52)⟩,⟨Z3725,Z7579,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4167 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z961,Z5217,Z961,Z961⟩,⟨(R u104 Z1845 104),Z5976,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u57 Z2946 57),Z6749,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4554 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u7 Z1141 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2131 u107 107),Z6136,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3317,Z6878,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z588 76),Z4986,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1381,(R (R Z5586 u63 63) u127 127),Z1381,Z1381⟩,⟨(R u126 Z2380 126),(R Z6363 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3550,(R Z7250 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5101 u63 63) u84 84) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1655 u128 128),(R Z5775 u117 117),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2632,(R Z6543 u28 28),Z2632,Z2632⟩,⟨Z3762,Z7615,Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z164,Z4234,Z164,Z164⟩,⟨Z1023,Z5275,Z1023,Z1023⟩,⟨Z1897,Z6016,Z1897,Z1897⟩,⟨(R u121 Z2962 121),Z6787,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4647 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1177,(R (R (R Z5417 u63 63) u90 90) u127 127),Z1177,Z1177⟩,⟨Z2187,Z6186,Z2187,Z2187⟩,⟨Z3359,Z6939,Z3359,Z3359⟩⟩,⟨⟨(R u77 Z635 77),(R (R Z5025 u107 107) u117 117),(R u77 Z635 77),(R u77 Z635 77)⟩,⟨Z1458,(R (R Z5637 u63 63) u127 127),Z1458,Z1458⟩,⟨(R (R Z2450 u107 107) u127 127),Z6408,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3610,Z7416,Z3610,Z3610⟩⟩,⟨⟨(R u76 Z795 76),(R (R Z5129 u84 84) u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1704 65),(R Z5800 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 Z2669 52),Z6602,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3821,Z7715,Z3821,Z3821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3874,Z7778,(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z5163 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1763 u102 102),(R Z5839 u117 117),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u62 (R u38 Z2789 38) 62),Z6672,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩⟩,⟨⟨(R u7 Z302 7),Z4322,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1089,(R (R Z5312 u63 63) u127 127),Z1089,Z1089⟩,⟨(R u7 Z1997 7),(R Z6062 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3059 121),Z6823,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z484,(R (R Z4912 u84 84) u107 107),Z484,Z484⟩,⟨(R u57 Z1242 57),Z5482,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2254,Z6296,Z2254,Z2254⟩,⟨Z3451,Z7046,Z3451,Z3451⟩⟩,⟨⟨(R u77 Z684 77),(R Z5065 u84 84),(R u77 Z684 77),(R u77 Z684 77)⟩,⟨(R Z1578 u63 63),(R (R Z5686 u63 63) u127 127),(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u57 Z2512 57),Z6462,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3670,(R Z7522 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4119 u63 63) u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R (R (R (R Z5189 u63 63) u84 84) u117 117) u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1817 u107 107),(R (R (R Z5871 u63 63) u117 117) u127 127),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 (R u104 Z2907 104) 120),Z6727,(R u120 (R u104 Z2907 104) 120),(R u120 (R u104 Z2907 104) 120)⟩⟩,⟨⟨(R u71 Z329 71),Z4473,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1121,(R Z5361 u90 90),Z1121,Z1121⟩,⟨(R u120 (R u104 Z2075 104) 120),Z6110,(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨(R u62 Z3181 62),Z6849,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u76 Z576 76),(R Z4950 u90 90),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R Z1365 u28 28),(R (R Z5531 u63 63) u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,Z6334,Z2295,Z2295⟩,⟨Z3517,Z7154,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5083 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R Z5755 u107 107),Z1614,Z1614⟩,⟨Z2585,Z6506,Z2585,Z2585⟩,⟨Z3733,(R Z7589 u28 28),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z88,(R (R (R Z4185 u63 63) u84 84) u127 127),Z88,Z88⟩,⟨(R Z968 u84 84),(R Z5243 u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u104 Z1851 104),Z5984,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u121 Z2950 121),Z6756,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4570,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1148 7),(R Z5395 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2157 u46 46),Z6148,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3323,Z6887,Z3323,Z3323⟩⟩,⟨⟨(R u76 Z592 76),Z4996,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1388,(R (R Z5597 u63 63) u127 127),Z1388,Z1388⟩,⟨(R u126 Z2393 126),Z6372,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3568,Z7261,Z3568,Z3568⟩⟩,⟨⟨Z768,(R Z5113 u84 84),Z768,Z768⟩,⟨Z1659,(R (R Z5782 u63 63) u127 127),Z1659,Z1659⟩,⟨Z2655,(R Z6566 u28 28),Z2655,Z2655⟩,⟨Z3782,Z7631,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z4251 u63 63) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1044,(R (R Z5281 u107 107) u117 117),Z1044,Z1044⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),Z6028,(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6795,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u77 (R u65 Z430 65) 77),(R Z4679 u117 117),(R u77 (R u65 Z430 65) 77),(R u77 (R u65 Z430 65) 77)⟩,⟨Z1193,Z5431,Z1193,Z1193⟩,⟨Z2198,(R Z6194 u28 28),Z2198,Z2198⟩,⟨Z3376,Z6960,Z3376,Z3376⟩⟩,⟨⟨(R u77 Z644 77),Z5036,(R u77 Z644 77),(R u77 Z644 77)⟩,⟨(R u77 Z1476 77),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u77 Z1476 77),(R u77 Z1476 77)⟩,⟨Z2454,(R Z6412 u28 28),Z2454,Z2454⟩,⟨Z3615,Z7437,Z3615,Z3615⟩⟩,⟨⟨Z799,(R (R Z5134 u84 84) u117 117),Z799,Z799⟩,⟨(R u38 Z1723 38),(R Z5805 u107 107),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u52 Z2676 52),Z6615,(R u52 Z2676 52),(R u52 Z2676 52)⟩,⟨Z3825,(R Z7735 u28 28),Z3825,Z3825⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3840,(R Z7744 u28 28),(R u1 Z5 1)⟩,⟨Z811,(R Z5150 u84 84),Z811,Z811⟩,⟨Z1740,(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),Z1740,Z1740⟩,⟨(R (R u52 Z2687 52) u56 56),Z6632,(R (R u52 Z2687 52) u56 56),(R (R u52 Z2687 52) u56 56)⟩⟩,⟨⟨Z247,(R (R Z4278 u90 90) u107 107),Z247,Z247⟩,⟨Z1060,(R (R Z5291 u63 63) u127 127),Z1060,Z1060⟩,⟨(R u38 Z1943 38),Z6042,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6807,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z458,(R (R Z4707 u63 63) u127 127),Z458,Z458⟩,⟨(R Z1207 u56 56),Z5449,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2208,Z6204,Z2208,Z2208⟩,⟨Z3388,Z6976,Z3388,Z3388⟩⟩,⟨⟨(R u77 (R Z651 u69 69) 77),Z5045,(R u77 (R Z651 u69 69) 77),(R u77 (R Z651 u69 69) 77)⟩,⟨(R u126 Z1535 126),Z5667,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6424,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3620,Z7470,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3879,Z7799,(R u65 Z27 65)⟩,⟨Z869,(R Z5173 u84 84),Z869,Z869⟩,⟨Z1787,(R Z5848 u117 117),Z1787,Z1787⟩,⟨(R u126 Z2816 126),Z6708,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4366 u63 63) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1101 u30 30),(R (R (R Z5339 u63 63) u90 90) u127 127),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2016 71),Z6074,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6832,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z4920 u63 63) u84 84) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1279 121),(R (R Z5493 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2267 u12 12),Z6306,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3469,Z7098,Z3469,Z3469⟩⟩,⟨⟨Z690,(R Z5071 u84 84),Z690,Z690⟩,⟨Z1584,Z5693,Z1584,Z1584⟩,⟨(R u121 Z2541 121),Z6472,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3710,Z7548,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4131 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z926,(R Z5201 u90 90),Z926,Z926⟩,⟨(R u52 Z1826 52),Z5958,(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R u57 Z2939 57),Z6737,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z334,Z4490,Z334,Z334⟩,⟨Z1127,(R Z5376 u90 90),Z1127,Z1127⟩,⟨(R u57 Z2089 57),Z6122,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3204 126),Z6859,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4957 u107 107),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1373,(R (R (R Z5558 u63 63) u107 107) u127 127),Z1373,Z1373⟩,⟨Z2323,Z6350,Z2323,Z2323⟩,⟨Z3531,Z7220,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z739 71),(R Z5090 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1633,Z5766,Z1633,Z1633⟩,⟨Z2611,Z6522,Z2611,Z2611⟩,⟨Z3741,(R Z7596 u28 28),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4203,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z976,Z5252,Z976,Z976⟩,⟨(R u104 Z1862 104),Z5998,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u121 Z2955 121),Z6779,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4595 u107 107),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u71 Z1165 71),(R (R (R Z5402 u63 63) u90 90) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2171,Z6168,Z2171,Z2171⟩,⟨Z3337,Z6892,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z597 76),Z5014,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1393,(R Z5620 u107 107),Z1393,Z1393⟩,⟨Z2412,Z6386,Z2412,Z2412⟩,⟨Z3589,Z7287,Z3589,Z3589⟩⟩,⟨⟨Z782,(R Z5119 u84 84),Z782,Z782⟩,⟨(R u65 Z1692 65),(R Z5791 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2660 u116 116),Z6576,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3800,(R Z7689 u28 28),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R Z7751 u28 28),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z5155 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1753,(R (R Z5822 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2740,Z6650,Z2740,Z2740⟩⟩,⟨⟨Z287,(R Z4291 u90 90),Z287,Z287⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R Z5297 u63 63) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6047,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨(R u57 Z3021 57),Z6811,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1222,(R Z5469 u117 117),Z1222,Z1222⟩,⟨Z2243,Z6218,Z2243,Z2243⟩,⟨Z3415,(R Z6992 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z676 u13 13) u30 30) u46 46),(R (R Z5056 u63 63) u127 127),(R (R (R Z676 u13 13) u30 30) u46 46),(R (R (R Z676 u13 13) u30 30) u46 46)⟩,⟨(R u126 Z1546 126),(R Z5673 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u104 Z2489 104),Z6436,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3644,Z7494,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4071,Z7822,(R (R u65 Z34 65) u69 69)⟩,⟨Z882,(R (R Z5179 u84 84) u117 117),Z882,Z882⟩,⟨Z1791,Z5855,Z1791,Z1791⟩,⟨(R Z2848 u56 56),Z6717,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z317 7),Z4415,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1107,(R (R Z5348 u90 90) u117 117),Z1107,Z1107⟩,⟨(R u71 Z2022 71),Z6087,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R Z3123 u116 116) u128 128),Z6838,(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z522 76),Z4931,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5501,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2282,Z6316,Z2282,Z2282⟩,⟨Z3489,Z7124,Z3489,Z3489⟩⟩,⟨⟨Z695,(R (R Z5075 u84 84) u90 90),Z695,Z695⟩,⟨Z1600,Z5700,Z1600,Z1600⟩,⟨Z2560,Z6490,Z2560,Z2560⟩,⟨Z3716,(R Z7568 u28 28),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4154 u84 84) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z942,(R (R (R Z5207 u63 63) u90 90) u127 127),Z942,Z942⟩,⟨Z1833,Z5970,Z1833,Z1833⟩,⟨(R u57 Z2943 57),Z6741,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4506,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1135 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),(R Z6130 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3208 126),Z6866,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z4965 u63 63) u127 127),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1377,(R (R Z5576 u63 63) u127 127),Z1377,Z1377⟩,⟨(R u77 Z2336 77),Z6358,(R u77 Z2336 77),(R u77 Z2336 77)⟩,⟨Z3546,Z7239,Z3546,Z3546⟩⟩,⟨⟨(R u77 (R u71 Z746 71) 77),(R Z5096 u84 84),(R u77 (R u71 Z746 71) 77),(R u77 (R u71 Z746 71) 77)⟩,⟨Z1643,Z5772,Z1643,Z1643⟩,⟨(R u52 Z2619 52),(R Z6536 u28 28),(R u52 Z2619 52),(R u52 Z2619 52)⟩,⟨Z3758,Z7604,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z141,(R Z4219 u107 107),Z141,Z141⟩,⟨(R u52 Z983 52),(R Z5268 u107 107),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R u38 Z1877 38),Z6006,(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R u121 Z2959 121),Z6784,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1172 71),(R (R (R Z5411 u63 63) u90 90) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2183,Z6180,Z2183,Z2183⟩,⟨Z3353,Z6897,Z3353,Z3353⟩⟩,⟨⟨(R u77 Z629 77),(R Z5021 u107 107),(R u77 Z629 77),(R u77 Z629 77)⟩,⟨(R u76 Z1439 76),Z5632,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2431,Z6400,Z2431,Z2431⟩,⟨Z3595,Z7412,Z3595,Z3595⟩⟩,⟨⟨(R u76 Z790 76),(R Z5125 u84 84),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1700 65),(R Z5796 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2664 u116 116),Z6590,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3808,Z7701,Z3808,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,Z7769,(R u1 Z17 1)⟩,⟨(R u65 Z849 65),(R (R Z5159 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u102 102),(R (R (R Z5834 u63 63) u117 117) u127 127),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u62 Z2777 62),Z6662,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R (R Z296 u69 69) u102 102),(R (R (R Z4310 u63 63) u90 90) u127 127),(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1079,(R (R Z5306 u63 63) u127 127),Z1079,Z1079⟩,⟨(R u7 Z1993 7),Z6054,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z6817,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4905 u84 84) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1229 u84 84),(R Z5475 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2248,Z6230,Z2248,Z2248⟩,⟨Z3427,Z7010,Z3427,Z3427⟩⟩,⟨⟨(R u77 Z680 77),(R Z5061 u84 84),(R u77 Z680 77),(R u77 Z680 77)⟩,⟨Z1558,(R Z5678 u107 107),Z1558,Z1558⟩,⟨(R Z2503 u128 128),Z6452,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3651,(R Z7512 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4114,Z7837,(R u1 Z38 1)⟩,⟨Z909,(R Z5185 u84 84),Z909,Z909⟩,⟨Z1814,(R (R Z5862 u63 63) u127 127),Z1814,Z1814⟩,⟨(R u120 Z2857 120),Z6723,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4453 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1116,(R (R Z5354 u90 90) u107 107),Z1116,Z1116⟩,⟨(R u120 (R u104 Z2064 104) 120),Z6100,(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z6844 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u76 Z573 76),(R Z4946 u90 90),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1358,Z5509,Z1358,Z1358⟩,⟨(R u76 Z2287 76),Z6324,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3503,Z7145,Z3503,Z3503⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5080 u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1604 u127 127),(R (R Z5707 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2570,Z6498,Z2570,Z2570⟩,⟨Z3727,Z7581,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4170 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z964 u84 84),Z5220,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1846,Z5978,Z1846,Z1846⟩,⟨(R u57 Z2947 57),Z6750,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4555 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1143 7),(R (R (R (R Z5389 u63 63) u90 90) u107 107) u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2136,Z6138,Z2136,Z2136⟩,⟨Z3318,Z6880,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z589 76),Z4989,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1384,Z5591,Z1384,Z1384⟩,⟨(R u126 Z2384 126),Z6366,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3563,(R Z7253 u28 28),Z3563,Z3563⟩⟩,⟨⟨Z758,(R Z5105 u84 84),Z758,Z758⟩,⟨(R Z1656 u128 128),Z5777,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2639,(R Z6548 u28 28),Z2639,Z2639⟩,⟨Z3763,Z7619,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4239 u117 117),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1024,(R (R Z5276 u63 63) u127 127),Z1024,Z1024⟩,⟨(R (R Z1919 u69 69) u102 102),Z6018,(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,⟨(R u121 Z2963 121),Z6789,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u77 (R u65 Z424 65) 77),Z4654,(R u77 (R u65 Z424 65) 77),(R u77 (R u65 Z424 65) 77)⟩,⟨Z1182,Z5424,Z1182,Z1182⟩,⟨Z2188,Z6188,Z2188,Z2188⟩,⟨Z3372,Z6946,Z3372,Z3372⟩⟩,⟨⟨(R u77 Z637 77),(R Z5027 u107 107),(R u77 Z637 77),(R u77 Z637 77)⟩,⟨(R Z1469 u30 30),Z5641,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2451 u127 127),(R Z6409 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3611,Z7420,Z3611,Z3611⟩⟩,⟨⟨(R u76 Z796 76),(R Z5131 u84 84),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1706,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1706,Z1706⟩,⟨(R u52 Z2670 52),Z6606,(R u52 Z2670 52),(R u52 Z2670 52)⟩,⟨Z3822,Z7719,Z3822,Z3822⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,Z7779,(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u102 102),Z5841,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R u62 Z2790 62),Z6690,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z304 7),Z4331,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1092,(R Z5317 u90 90),Z1092,Z1092⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6063 u28 28),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z3069 u107 107) u127 127),Z6825,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4914 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u57 Z1248 57),(R (R Z5487 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2256,Z6298,Z2256,Z2256⟩,⟨Z3454,Z7049,Z3454,Z3454⟩⟩,⟨⟨(R u77 Z685 77),(R Z5066 u84 84),(R u77 Z685 77),(R u77 Z685 77)⟩,⟨(R Z1579 u63 63),Z5688,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R u57 Z2518 57),Z6464,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3675,(R Z7523 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4123 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5192 u63 63) u84 84) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1818,Z5883,Z1818,Z1818⟩,⟨(R u120 (R u104 Z2914 104) 120),Z6728,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨(R u71 Z330 71),Z4474,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1123,(R (R (R Z5362 u63 63) u90 90) u127 127),Z1123,Z1123⟩,⟨(R u120 (R u104 Z2076 104) 120),Z6112,(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z6853,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u76 Z577 76),(R (R (R Z4951 u63 63) u90 90) u127 127),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1368,Z5549,Z1368,Z1368⟩,⟨(R Z2316 u46 46),Z6336,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3519,Z7155,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5086 u84 84) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5756 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2596,Z6508,Z2596,Z2596⟩,⟨Z3735,(R Z7590 u28 28),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z969,Z5245,Z969,Z969⟩,⟨Z1853,Z5988,Z1853,Z1853⟩,⟨(R u121 Z2951 121),Z6757,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4583,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5396 u63 63) u90 90) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2159 u46 46),Z6154,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3324,Z6888,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z593 76),Z4997,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1389,Z5612,Z1389,Z1389⟩,⟨(R Z2396 u102 102),Z6374,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3569,Z7262,Z3569,Z3569⟩⟩,⟨⟨Z774,(R (R (R Z5114 u63 63) u84 84) u127 127),Z774,Z774⟩,⟨(R u1 Z1663 1),(R Z5784 u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2656,(R Z6568 u28 28),Z2656,Z2656⟩,⟨Z3783,(R Z7633 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4263 u90 90),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1046,(R Z5283 u107 107),Z1046,Z1046⟩,⟨(R (R Z1923 u69 69) u117 117),Z6030,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6796 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u77 (R u65 Z431 65) 77),Z4687,(R u77 (R u65 Z431 65) 77),(R u77 (R u65 Z431 65) 77)⟩,⟨Z1196,Z5433,Z1196,Z1196⟩,⟨Z2200,(R Z6196 u28 28),Z2200,Z2200⟩,⟨Z3382,(R Z6961 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u77 (R Z646 u69 69) 77),Z5037,(R u77 (R Z646 u69 69) 77),(R u77 (R Z646 u69 69) 77)⟩,⟨(R u77 Z1481 77),(R (R Z5652 u63 63) u127 127),(R u77 Z1481 77),(R u77 Z1481 77)⟩,⟨Z2461,Z6416,Z2461,Z2461⟩,⟨Z3616,(R Z7446 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z800,(R Z5136 u84 84),Z800,Z800⟩,⟨(R u38 Z1724 38),(R (R (R Z5806 u63 63) u107 107) u127 127),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u52 Z2680 52),Z6618,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3830,(R Z7737 u28 28),Z3830,Z3830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3854,(R Z7745 u28 28),(R u1 Z6 1)⟩,⟨(R u1 Z814 1),(R Z5151 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1741,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1741,Z1741⟩,⟨(R (R u52 Z2689 52) u56 56),Z6638,(R (R u52 Z2689 52) u56 56),(R (R u52 Z2689 52) u56 56)⟩⟩,⟨⟨(R u38 Z262 38),(R (R Z4279 u90 90) u107 107),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R Z1070 u69 69),Z5292,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z6043,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6808 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z459,(R Z4715 u117 117),Z459,Z459⟩,⟨Z1210,(R (R Z5453 u63 63) u127 127),Z1210,Z1210⟩,⟨Z2210,Z6208,Z2210,Z2210⟩,⟨Z3390,Z6979,Z3390,Z3390⟩⟩,⟨⟨Z652,(R (R Z5046 u63 63) u127 127),Z652,Z652⟩,⟨(R u126 Z1536 126),(R Z5668 u117 117),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u104 Z2482 104),Z6426,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3632,Z7490,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,Z7800,(R u65 Z31 65)⟩,⟨Z875,(R Z5176 u84 84),Z875,Z875⟩,⟨Z1788,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1788,Z1788⟩,⟨Z2825,Z6713,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z314 7),Z4375,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1102 u30 30),(R Z5340 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2018 71),Z6078,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3119 u116 116) u128 128),Z6833,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4921 u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u121 Z1280 121),Z5494,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2279,Z6308,Z2279,Z2279⟩,⟨Z3470,Z7100,Z3470,Z3470⟩⟩,⟨⟨Z691,(R (R (R Z5072 u63 63) u84 84) u127 127),Z691,Z691⟩,⟨Z1585,(R Z5694 u117 117),Z1585,Z1585⟩,⟨(R u121 Z2542 121),Z6478,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3712,Z7549,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4139 u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z938,(R Z5202 u90 90),Z938,Z938⟩,⟨Z1827,Z5960,Z1827,Z1827⟩,⟨(R u57 Z2940 57),(R Z6738 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),Z4491,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1128,(R (R Z5378 u90 90) u117 117),Z1128,Z1128⟩,⟨(R u57 Z2095 57),Z6124,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),Z6860,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4960,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1374,(R (R Z5565 u63 63) u127 127),Z1374,Z1374⟩,⟨(R u77 Z2330 77),Z6352,(R u77 Z2330 77),(R u77 Z2330 77)⟩,⟨Z3533,Z7223,Z3533,Z3533⟩⟩,⟨⟨(R u71 Z740 71),(R Z5092 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1637,(R (R Z5767 u63 63) u127 127),Z1637,Z1637⟩,⟨(R Z2612 u116 116),Z6524,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3754,Z7598,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4206,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u52 Z977 52),(R Z5254 u117 117),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨(R Z1868 u116 116),Z6000,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2956 121),Z6780,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z387,(R Z4602 u107 107),Z387,Z387⟩,⟨(R u71 Z1167 71),(R (R Z5404 u90 90) u117 117),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2173,Z6174,Z2173,Z2173⟩,⟨Z3341,Z6893,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z598 76),Z5015,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R u76 Z1426 76),(R Z5623 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2423,Z6390,Z2423,Z2423⟩,⟨Z3591,Z7289,Z3591,Z3591⟩⟩,⟨⟨(R Z783 u12 12),(R Z5120 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u65 Z1694 65),(R (R Z5792 u107 107) u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2661 u116 116),Z6580,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3801,(R Z7690 u28 28),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z7753 u28 28),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R (R Z5156 u63 63) u84 84) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1754,(R (R Z5827 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2741,Z6652,Z2741,Z2741⟩⟩,⟨⟨Z290,(R (R Z4299 u90 90) u117 117),Z290,Z290⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z5299 u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z1977,Z6048,Z1977,Z1977⟩,⟨(R u57 Z3022 57),Z6812,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4730 u63 63) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u120 Z1223 120),Z5471,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2244,Z6220,Z2244,Z2244⟩,⟨Z3422,(R Z6997 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R (R Z677 u13 13) u30 30) u46 46),(R (R Z5057 u84 84) u90 90),(R (R (R Z677 u13 13) u30 30) u46 46),(R (R (R Z677 u13 13) u30 30) u46 46)⟩,⟨(R Z1547 u90 90),(R Z5674 u107 107),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u104 Z2491 104),Z6440,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3645,Z7498,Z3645,Z3645⟩⟩⟩,⟨⟨⟨Z35,(R Z4086 u107 107),Z7827,Z35⟩,⟨Z885,(R Z5181 u84 84),Z885,Z885⟩,⟨Z1794,(R (R Z5856 u63 63) u127 127),Z1794,Z1794⟩,⟨(R (R Z2849 u56 56) u63 63),Z6718,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4418 u63 63) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,(R Z5350 u90 90),Z1108,Z1108⟩,⟨(R u71 Z2023 71),Z6090,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3124,(R Z6839 u28 28),Z3124,Z3124⟩⟩,⟨⟨(R u76 Z525 76),Z4935,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1312 u28 28),(R (R Z5502 u63 63) u127 127),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u76 Z2283 76),Z6318,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3498,(R Z7129 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z696,(R (R Z5076 u84 84) u90 90),Z696,Z696⟩,⟨(R Z1601 u127 127),(R (R Z5701 u63 63) u127 127),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u52 Z2561 52),Z6492,(R u52 Z2561 52),(R u52 Z2561 52)⟩,⟨Z3719,Z7572,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4162 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z943,Z5210,Z943,Z943⟩,⟨(R u52 Z1834 52),Z5972,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u57 Z2944 57),Z6744,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4510 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1137 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2126 121),(R Z6132 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3209 126),Z6868,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u76 Z586 76),Z4977,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1378,(R (R Z5580 u63 63) u127 127),Z1378,Z1378⟩,⟨Z2342,Z6360,Z2342,Z2342⟩,⟨Z3547,Z7241,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z748 71),(R Z5097 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,(R (R Z5773 u63 63) u127 127),Z1649,Z1649⟩,⟨(R u52 Z2620 52),(R Z6538 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3759,Z7612,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4227,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u52 Z986 52),Z5270,(R u52 Z986 52),(R u52 Z986 52)⟩,⟨(R u38 Z1879 38),Z6008,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u121 Z2960 121),Z6785,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u77 (R u65 Z418 65) 77),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u77 (R u65 Z418 65) 77),(R u77 (R u65 Z418 65) 77)⟩,⟨(R u71 Z1174 71),(R (R Z5413 u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2185,Z6182,Z2185,Z2185⟩,⟨Z3355,Z6898,Z3355,Z3355⟩⟩,⟨⟨(R u77 Z631 77),(R Z5022 u107 107),(R u77 Z631 77),(R u77 Z631 77)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5633,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6402,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3596,(R Z7413 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u76 Z791 76),(R (R (R Z5126 u63 63) u84 84) u127 127),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u65 Z1701 65),(R Z5797 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2665,Z6592,Z2665,Z2665⟩,⟨Z3809,Z7704,Z3809,Z3809⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3868,Z7772,(R u1 Z18 1)⟩,⟨(R u65 Z851 65),(R (R Z5160 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u102 102),(R (R Z5837 u63 63) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u62 (R u38 Z2780 38) 62),Z6664,(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩⟩,⟨⟨(R (R Z297 u69 69) u102 102),(R (R (R Z4311 u63 63) u90 90) u127 127),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1082,(R Z5308 u117 117),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6056,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z6818,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z479 76),(R Z4906 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1235,(R Z5479 u107 107),Z1235,Z1235⟩,⟨Z2250,Z6232,Z2250,Z2250⟩,⟨Z3428,Z7018,Z3428,Z3428⟩⟩,⟨⟨(R u77 Z682 77),(R Z5063 u84 84),(R u77 Z682 77),(R u77 Z682 77)⟩,⟨Z1564,(R (R (R Z5679 u63 63) u107 107) u127 127),Z1564,Z1564⟩,⟨Z2507,(R Z6454 u28 28),Z2507,Z2507⟩,⟨Z3661,Z7515,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4115,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5186 u63 63) u84 84) u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),(R (R (R Z5865 u63 63) u117 117) u127 127),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2858 120),Z6724,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4466 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1118,(R Z5357 u90 90),Z1118,Z1118⟩,⟨(R u120 (R u104 Z2073 104) 120),Z6102,(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6845 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4947 u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R Z1363 u28 28),(R Z5517 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u76 Z2288 76),Z6326,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3505,Z7146,Z3505,Z3505⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5081 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1605 u127 127),(R Z5753 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u52 Z2572 52),Z6500,(R u52 Z2572 52),(R u52 Z2572 52)⟩,⟨Z3729,Z7585,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4182 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z966 u84 84),(R (R Z5221 u63 63) u127 127),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1848,Z5980,Z1848,Z1848⟩,⟨(R u57 Z2948 57),Z6751,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4562,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1145 7),(R Z5390 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2145,Z6142,Z2145,Z2145⟩,⟨Z3319,Z6884,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z590 76),(R (R Z4990 u63 63) u127 127),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1386,Z5593,Z1386,Z1386⟩,⟨(R u126 Z2386 126),Z6368,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3564,(R Z7254 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z761,(R Z5110 u84 84),Z761,Z761⟩,⟨(R Z1657 u128 128),(R (R Z5778 u63 63) u127 127),(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2651,(R Z6554 u28 28),Z2651,Z2651⟩,⟨Z3778,Z7622,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4247,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1027,(R Z5278 u107 107),Z1027,Z1027⟩,⟨(R (R (R Z1920 u69 69) u102 102) u117 117),Z6020,(R (R (R Z1920 u69 69) u102 102) u117 117),(R (R (R Z1920 u69 69) u102 102) u117 117)⟩,⟨(R u121 Z2964 121),Z6790,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4670 u63 63) u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1184,Z5429,Z1184,Z1184⟩,⟨Z2194,Z6190,Z2194,Z2194⟩,⟨Z3373,(R Z6949 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u77 Z638 77),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u77 Z638 77),(R u77 Z638 77)⟩,⟨(R (R Z1470 u13 13) u30 30),(R (R Z5642 u63 63) u127 127),(R (R Z1470 u13 13) u30 30),(R (R Z1470 u13 13) u30 30)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6410 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3613,Z7427,Z3613,Z3613⟩⟩,⟨⟨(R u76 Z797 76),(R Z5132 u84 84),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1712,(R Z5802 u107 107),Z1712,Z1712⟩,⟨(R u52 Z2674 52),Z6608,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3823,(R Z7733 u28 28),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3876,Z7781,(R u65 Z23 65)⟩,⟨Z859,(R (R Z5168 u84 84) u117 117),Z859,Z859⟩,⟨Z1765,(R (R Z5842 u63 63) u127 127),Z1765,Z1765⟩,⟨(R u62 (R u38 Z2792 38) 62),Z6692,(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4334 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1095,(R (R Z5318 u90 90) u107 107),Z1095,Z1095⟩,⟨(R u104 (R u71 Z2010 71) 104),Z6066,(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3071,(R Z6829 u28 28),Z3071,Z3071⟩⟩,⟨⟨Z493,(R Z4915 u84 84),Z493,Z493⟩,⟨(R u121 Z1274 121),Z5488,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2259,Z6300,Z2259,Z2259⟩,⟨Z3455,Z7086,Z3455,Z3455⟩⟩,⟨⟨(R u77 Z686 77),(R Z5067 u84 84),(R u77 Z686 77),(R u77 Z686 77)⟩,⟨Z1580,(R Z5689 u117 117),Z1580,Z1580⟩,⟨(R u57 Z2521 57),Z6466,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3677,(R Z7524 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4125 u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5193 u90 90),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1820,Z5918,Z1820,Z1820⟩,⟨(R u120 (R u104 Z2920 104) 120),Z6731,(R u120 (R u104 Z2920 104) 120),(R u120 (R u104 Z2920 104) 120)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4478 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1124,(R (R Z5373 u90 90) u107 107),Z1124,Z1124⟩,⟨(R u104 (R Z2078 u102 102) 104),Z6114,(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u126 Z3197 126),Z6855,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4952,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1369,(R (R Z5550 u63 63) u127 127),Z1369,Z1369⟩,⟨(R (R Z2318 u13 13) u46 46),Z6338,(R (R Z2318 u13 13) u46 46),(R (R Z2318 u13 13) u46 46)⟩,⟨Z3521,Z7195,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z5087 u63 63) u84 84) u90 90) u127 127),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5759 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2607 u116 116),Z6512,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3737,(R Z7591 u28 28),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z971,(R (R Z5246 u63 63) u127 127),Z971,Z971⟩,⟨(R u104 Z1855 104),(R Z5990 u28 28),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u121 Z2952 121),Z6760,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z4586 u63 63) u127 127),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u71 Z1158 71),(R Z5397 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2161 u46 46),Z6158,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3326,Z6889,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z594 76),Z5000,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1390,Z5615,Z1390,Z1390⟩,⟨Z2401,Z6376,Z2401,Z2401⟩,⟨Z3570,Z7274,Z3570,Z3570⟩⟩,⟨⟨Z778,(R Z5115 u84 84),Z778,Z778⟩,⟨(R u1 Z1666 1),(R (R (R Z5785 u63 63) u117 117) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2657,Z6570,Z2657,Z2657⟩,⟨Z3789,(R Z7643 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4266 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1047,(R (R (R Z5284 u63 63) u107 107) u127 127),Z1047,Z1047⟩,⟨(R u38 Z1930 38),Z6032,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6800,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z440,(R (R Z4690 u63 63) u127 127),Z440,Z440⟩,⟨Z1203,Z5438,Z1203,Z1203⟩,⟨Z2202,Z6198,Z2202,Z2202⟩,⟨Z3384,Z6964,Z3384,Z3384⟩⟩,⟨⟨(R u77 (R Z647 u69 69) 77),(R (R Z5041 u63 63) u127 127),(R u77 (R Z647 u69 69) 77),(R u77 (R Z647 u69 69) 77)⟩,⟨(R u77 Z1487 77),(R Z5663 u107 107),(R u77 Z1487 77),(R u77 Z1487 77)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z6418,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3617,Z7454,Z3617,Z3617⟩⟩,⟨⟨(R u76 Z801 76),(R (R (R Z5137 u63 63) u84 84) u127 127),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1726,(R (R Z5807 u107 107) u117 117),Z1726,Z1726⟩,⟨(R u52 Z2681 52),Z6620,(R u52 Z2681 52),(R u52 Z2681 52)⟩,⟨Z3833,(R Z7738 u28 28),Z3833,Z3833⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37887 ok37887)
