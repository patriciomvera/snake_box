import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s37619 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539325) (lf 90117) (lf 90117)) (node (lf 88858040197222780681601030) (lf 7822239236948668891180) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535388921925) (lf 1008922873220038740) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941681) (lf 134703328395332) (lf 1941681) (lf 1941681))) (node (node (lf 7379382255801213173892) (lf 15301959780) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11879702695) (lf 126456051843126) (lf 11879702695) (lf 11879702695)) (node (lf 48933972254741) (lf 1103503963624030216) (lf 48933972254741) (lf 48933972254741)) (node (lf 2105581) (lf 7305658325498614562824) (lf 2105581) (lf 2105581))) (node (node (lf 5570207763) (lf 7822239225953552613400) (lf 5570207763) (lf 5570207763)) (node (lf 136352328261784) (lf 119860189937736) (lf 136352328261784) (lf 136352328261784)) (node (lf 761933) (lf 137999849668630) (lf 761933) (lf 761933)) (node (lf 3244321) (lf 792710506137124876) (lf 3244321) (lf 3244321))) (node (node (lf 1302559) (lf 900819985864507432) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 8486511185782886891584) (lf 125907840311491) (lf 125907840311491)) (node (lf 13208400242012121219110) (lf 1130511269750145062) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3293521) (lf 891813891624452122) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1204359) (lf 1116976279532273688) (lf 1204359) (lf 1204359)) (node (lf 1333091880732508168) (lf 11543756844) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1062970472097464460) (lf 9150621008329054142554) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007267) (lf 1130525565817438282) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 1035937874518523976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11215908654132681342992) (lf 900819988146356278) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14899888326) (lf 1130500272888872972) (lf 14899888326) (lf 14899888326)) (node (lf 2105593) (lf 855758701360300040) (lf 2105593) (lf 2105593))) (node (node (lf 696341) (lf 7527136356769936703512) (lf 696341) (lf 696341)) (node (lf 864796144030826654) (lf 123159530176596) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 123710025195679) (lf 138004682096662) (lf 123710025195679) (lf 123710025195679)) (node (lf 3326251) (lf 7305604288900155785236) (lf 3326251) (lf 3326251))) (node (node (lf 794655) (lf 15301640232) (lf 794655) (lf 794655)) (node (lf 1630279) (lf 918844283602698312) (lf 1630279) (lf 1630279)) (node (lf 15504023753) (lf 1130512369530224682) (lf 15504023753) (lf 15504023753)) (node (lf 3162463) (lf 891802891542118436) (lf 3162463) (lf 3162463)))) (node (node (node (lf 4630618117) (lf 8456044555) (lf 4630618117) (lf 4630618117)) (node (lf 59926672416811) (lf 918828889097732140) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040714443) (lf 125352782151780) (lf 16040714443) (lf 16040714443)) (node (lf 2007253) (lf 7305541231908302716936) (lf 2007253) (lf 2007253))) (node (node (lf 1187975) (lf 116556688949259) (lf 1187975) (lf 1187975)) (node (lf 20669939748) (lf 9150539923744552026166) (lf 20669939748) (lf 20669939748)) (node (lf 1794139) (lf 1130534357749841932) (lf 1794139) (lf 1794139)) (node (lf 3326211) (lf 5682263784414951669772) (lf 3326211) (lf 3326211))) (node (node (lf 13745439023113) (lf 918817893981454360) (lf 13745439023113) (lf 13745439023113)) (node (lf 1153027620096901296) (lf 126459138850916) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 17181712606) (lf 137999044771866) (lf 17181712606) (lf 17181712606)) (node (lf 3473719) (lf 792714903646765076) (lf 3473719) (lf 3473719))) (node (node (lf 15235063971) (lf 1117002666804314152) (lf 15235063971) (lf 15235063971)) (node (lf 40136939708425) (lf 1117002666804592712) (lf 40136939708425) (lf 40136939708425)) (node (lf 109412288176133265261609034) (lf 134701986218032) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3408231) (lf 882796791798988838) (lf 3408231) (lf 3408231)))) (node (node (node (lf 73735) (lf 1116992772206690358) (lf 73735) (lf 73735)) (node (lf 8707655931444491223180) (lf 1008900882987483180) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6107586627) (lf 1103478674856214536) (lf 6107586627) (lf 6107586627)) (node (lf 206716307161176) (lf 891787497707847688) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 139277) (lf 136348502573176) (lf 139277) (lf 139277)) (node (lf 105015777091751) (lf 1035927976967716918) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245001371) (lf 1103489670777962516) (lf 122610245001371) (lf 122610245001371)) (node (lf 3162383) (lf 792710503452557324) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 1026904285038542872) (lf 1269787) (lf 1269787)) (node (lf 14161633475) (lf 7822338327135587500096) (lf 14161633475) (lf 14161633475)) (node (lf 1603340847750594628) (lf 1103492970386636836) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3227975) (lf 101166075904022) (lf 3227975) (lf 3227975))) (node (node (lf 88255274378863047984037892) (lf 1026940568519524392) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829979623499) (lf 8486511192379956658252) (lf 58829979623499) (lf 58829979623499)) (node (lf 15906676909) (lf 134705074077790) (lf 15906676909) (lf 15906676909)) (node (lf 3252619) (lf 107764488208452) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 3441023) (lf 155659) (lf 155659)) (node (lf 88859811120685952352403462) (lf 819749697295401004) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388872717) (lf 9150621005030519259220) (lf 44535388872717) (lf 44535388872717)) (node (lf 974947) (lf 1103512763743715396) (lf 974947) (lf 974947))) (node (node (lf 1138699) (lf 1106026) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 7379562420672666271798) (lf 12819226795) (lf 12819226795)) (node (lf 12544182333624451366932) (lf 1103463281961631756) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 2007261) (lf 6494019600652427411464) (lf 2007261) (lf 2007261))) (node (node (lf 10403094675) (lf 819738703521300504) (lf 10403094675) (lf 10403094675)) (node (lf 35738356211759) (lf 13422641224) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305045) (lf 16845832214) (lf 15101305045) (lf 15101305045)) (node (lf 3162407) (lf 909828289194442764) (lf 3162407) (lf 3162407))) (node (node (lf 778271) (lf 1008906378532012072) (lf 778271) (lf 778271)) (node (lf 125908377215173) (lf 8486529200181396406336) (lf 125908377215173) (lf 125908377215173)) (node (lf 15504007335) (lf 134701315129382) (lf 15504007335) (lf 15504007335)) (node (lf 3375445) (lf 828753601907441700) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1335435) (lf 1138728) (lf 1335435) (lf 1335435)) (node (lf 90068884478223274941366282) (lf 7527172396562072010796) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 8486529217773582450784) (lf 5436465227) (lf 5436465227)) (node (lf 2023651) (lf 138003608223824) (lf 2023651) (lf 2023651))) (node (node (lf 918813498284261508) (lf 109960491941960) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12953460911) (lf 8043699250522946633782) (lf 12953460911) (lf 12953460911)) (node (lf 135254830104774) (lf 1103489670241091596) (lf 135254830104774) (lf 135254830104774)) (node (lf 2105537) (lf 882780299124572168) (lf 2105537) (lf 2105537))) (node (node (lf 954846693886673028) (lf 8486367048604578218008) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 175926223028272) (lf 14228111444) (lf 175926223028272) (lf 175926223028272)) (node (lf 14967070879) (lf 1130496975293464602) (lf 14967070879) (lf 14967070879)) (node (lf 3211569) (lf 6272631656766815633428) (lf 3211569) (lf 3211569))) (node (node (lf 794689) (lf 1032232) (lf 794689) (lf 794689)) (node (lf 12027736542807803314182) (lf 9150539933640156676168) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2040037) (lf 138000118448170) (lf 2040037) (lf 2040037)) (node (lf 3342687) (lf 828759099599880230) (lf 3342687) (lf 3342687)))) (node (node (node (lf 9463472261) (lf 918828887084204043) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 8265096202707324796972) (lf 59926672416805) (lf 59926672416805)) (node (lf 1071978770998051014) (lf 1103463281693196296) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 8121147447) (lf 6124985639985762959368) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302667) (lf 1117015862219309152) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 8486484158687564480566) (lf 1499191) (lf 1499191)) (node (lf 52232909905947) (lf 1130488178797658132) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 6493920523659648335884) (lf 3547567) (lf 3547567))) (node (node (lf 48929945346057) (lf 8486457120597125791768) (lf 48929945346057) (lf 48929945346057)) (node (lf 5570601027) (lf 15435907174) (lf 5570601027) (lf 5570601027)) (node (lf 6778806339) (lf 1130494776941264932) (lf 6778806339) (lf 6778806339)) (node (lf 3309887) (lf 101165002588180) (lf 3309887) (lf 3309887))) (node (node (lf 12013887651) (lf 1026932871938015272) (lf 12013887651) (lf 12013887651)) (node (lf 48933703852101) (lf 8265096220299510841420) (lf 48933703852101) (lf 48933703852101)) (node (lf 109412288176132714901618730) (lf 1130525564072607792) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3391851) (lf 91265371340838) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1122439) (lf 13422878792) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 9150620983040286703660) (lf 1433647) (lf 1433647)) (node (lf 14698586323) (lf 1103486371437723656) (lf 14698586323) (lf 14698586323)) (node (lf 1040507) (lf 7305604282303086018568) (lf 1040507) (lf 1040507))) (node (node (lf 3288473609) (lf 864774695634141208) (lf 3288473609) (lf 3288473609)) (node (lf 1107989974287311026) (lf 109964048269376) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 9224362949183415074970) (lf 1103492969312894996) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3293455) (lf 7010456379322219577356) (lf 3293455) (lf 3293455))) (node (node (lf 86871821664394) (lf 11543085096) (lf 86871821664394) (lf 86871821664394)) (node (lf 55530236715075) (lf 918839884214009920) (lf 55530236715075) (lf 55530236715075)) (node (lf 1603340847750348836) (lf 134701180977188) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3457353) (lf 882802288551657494) (lf 3457353) (lf 3457353))) (node (node (lf 125355869642914) (lf 119855223881768) (lf 125355869642914) (lf 125355869642914)) (node (lf 99740291179273090748661770) (lf 1026932872340865100) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 61030076833871) (lf 1130511271360757822) (lf 61030076833871) (lf 61030076833871)) (node (lf 3449251) (lf 111063023157322) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548883) (lf 9060024331) (lf 548883) (lf 548883)) (node (lf 1035927981061849222) (lf 109962706092076) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 121509793849541) (lf 1117009264277127252) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007699) (lf 138001997496390) (lf 1007699) (lf 1007699))) (node (node (lf 614411) (lf 16643981323) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 864791191127326774) (lf 16040583343) (lf 16040583343)) (node (lf 1098999269653364932) (lf 137998104707084) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1810621) (lf 792708307113869320) (lf 1810621) (lf 1810621))) (node (node (lf 14161240211) (lf 116558433779736) (lf 14161240211) (lf 14161240211)) (node (lf 11732696719620923834398) (lf 119860458373196) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1826911) (lf 134703730999318) (lf 1826911) (lf 1826911)) (node (lf 3309863) (lf 747678904554274836) (lf 3309863) (lf 3309863))) (node (node (lf 4228112407) (lf 1116992771199516712) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 1116998268758081600) (lf 125907840311429) (lf 125907840311429)) (node (lf 16577781927) (lf 1130525563401519142) (lf 16577781927) (lf 16577781927)) (node (lf 3490133) (lf 828759099465662500) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1597603) (lf 116553870016523) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 900814490588217388) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5302214727) (lf 1035951066711900256) (lf 5302214727) (lf 5302214727)) (node (lf 2056403) (lf 138003608223832) (lf 2056403) (lf 2056403))) (node (node (lf 253969) (lf 1035940073541779532) (lf 253969) (lf 253969)) (node (lf 12953460881) (lf 918834386655871030) (lf 12953460881) (lf 12953460881)) (node (lf 66526426865737) (lf 1103492968776024076) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195139) (lf 909801897425715208) (lf 3195139) (lf 3195139))) (node (node (lf 116558434312324) (lf 7822320290746845429784) (lf 116558434312324) (lf 116558434312324)) (node (lf 141300197744817) (lf 14630600794) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510338137) (lf 1103489671180615706) (lf 6510338137) (lf 6510338137)) (node (lf 3391797) (lf 6494001592850987663380) (lf 3391797) (lf 3391797))) (node (node (lf 2617548835) (lf 1026926274868150312) (lf 2617548835) (lf 2617548835)) (node (lf 13893181639) (lf 981894678385999944) (lf 13893181639) (lf 13893181639)) (node (lf 136354878750920) (lf 1103512761998884906) (lf 136354878750920) (lf 136354878750920)) (node (lf 3514795) (lf 882806693175001126) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10000375941) (lf 12214255623) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 9150539918246993887276) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553310987325458780586000) (lf 1103466580228128776) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2040055) (lf 7305577260705321746440) (lf 2040055) (lf 2040055))) (node (node (lf 1433735) (lf 125351439925259) (lf 1433735) (lf 1433735)) (node (lf 65425170161703) (lf 8412724203990356328502) (lf 65425170161703) (lf 65425170161703)) (node (lf 104576584825608357357961242) (lf 1130494775867523092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 7305577262904345001996) (lf 3227913) (lf 3227913))) (node (node (lf 5972893705) (lf 8412697165899917639704) (lf 5972893705) (lf 5972893705)) (node (lf 97322144410151951708749891) (lf 1032298) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15369789635) (lf 134702523777060) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 882786896731209748) (lf 3522881) (lf 3522881))) (node (node (lf 2751766563) (lf 981901273039798312) (lf 2751766563) (lf 2751766563)) (node (lf 12101460473106039078920) (lf 954875279644983372) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 7315742765) (lf 134703463465030) (lf 7315742765) (lf 7315742765)) (node (lf 3211631) (lf 909828291610361904) (lf 3211631) (lf 3211631)))) (node (node (node (lf 40134926016521) (lf 14228185172) (lf 40134926016521) (lf 40134926016521)) (node (lf 7449485359) (lf 1116987274044571692) (lf 7449485359) (lf 7449485359)) (node (lf 1728707) (lf 1103490769484300296) (lf 1728707) (lf 1728707)) (node (lf 1007725) (lf 6493992579054663139336) (lf 1007725) (lf 1007725))) (node (node (lf 5436219409) (lf 1026904284635398168) (lf 5436219409) (lf 5436219409)) (node (lf 106115288719513) (lf 123158187999296) (lf 106115288719513) (lf 106115288719513)) (node (lf 6241869909) (lf 134700107235348) (lf 6241869909) (lf 6241869909)) (node (lf 3227927) (lf 693631314334793740) (lf 3227927) (lf 3227927))) (node (node (lf 981871590588432522) (lf 954857684640038952) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 55530236715013) (lf 954868681233039424) (lf 55530236715013) (lf 55530236715013)) (node (lf 15369543845) (lf 1130534359360454692) (lf 15369543845) (lf 15369543845)) (node (lf 3342667) (lf 12348751894) (lf 3342667) (lf 3342667))) (node (node (lf 125355869642884) (lf 1117015860944044072) (lf 125355869642884) (lf 125355869642884)) (node (lf 120410416455883) (lf 112158642618444) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826438291503) (lf 138001460625470) (lf 69826438291503) (lf 69826438291503)) (node (lf 3187075) (lf 891820484265033796) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138821) (lf 864774695634010119) (lf 1138821) (lf 1138821)) (node (lf 22542605918217) (lf 123156845821996) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 8486529214475047567450) (lf 130305886822541) (lf 130305886822541)) (node (lf 679987) (lf 134703731048522) (lf 679987) (lf 679987))) (node (node (lf 1663115) (lf 918844280247222279) (lf 1663115) (lf 1663115)) (node (lf 35737416572945) (lf 8043681236124437119030) (lf 35737416572945) (lf 35737416572945)) (node (lf 1098999269653250196) (lf 1130493675819008012) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 69826438225983) (lf 909828288926007304) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 204821) (lf 10201415704) (lf 204821) (lf 204821)) (node (lf 864796144030826654) (lf 13691076684) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105785658228184424664121374) (lf 16442392598) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195179) (lf 6125012668180596998164) (lf 3195179) (lf 3195179))) (node (node (lf 14966579355) (lf 13690830888) (lf 14966579355) (lf 14966579355)) (node (lf 8412634141899923931268) (lf 8043699260418551283784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805189808295) (lf 138001058709546) (lf 135805189808295) (lf 135805189808295)) (node (lf 3342681) (lf 855785095276511268) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1409359877) (lf 126453166161960) (lf 1409359877) (lf 1409359877)) (node (lf 95668988559498) (lf 8043699245025388494892) (lf 95668988559498) (lf 95668988559498)) (node (lf 7449731143) (lf 123153758896224) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 5682227753418909384712) (lf 1728691) (lf 1728691))) (node (node (lf 647199) (lf 1117004867103031372) (lf 647199) (lf 647199)) (node (lf 417811) (lf 8265096208204882935862) (lf 417811) (lf 417811)) (node (lf 53332287234073) (lf 134699570364428) (lf 53332287234073) (lf 53332287234073)) (node (lf 3260675) (lf 999873890375893000) (lf 3260675) (lf 3260675))) (node (node (lf 10256632915856673923078) (lf 900803496814116888) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 9445602264933595545776) (lf 126458870415456) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 140752589668572) (lf 1103492969715548186) (lf 140752589668572) (lf 140752589668572)) (node (lf 3522869) (lf 747678907372978196) (lf 3522869) (lf 3522869))) (node (node (lf 6644129827) (lf 954873077803057192) (lf 6644129827) (lf 6644129827)) (node (lf 8486430125394151096454) (lf 1026930673317609544) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 59930564976683) (lf 1103489672657010736) (lf 59930564976683) (lf 59930564976683)) (node (lf 3457381) (lf 101166210547750) (lf 3457381) (lf 3457381)))) (node (node (node (lf 13221666949) (lf 918834388602028086) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511117) (lf 981879283881033772) (lf 103915728511117) (lf 103915728511117)) (node (lf 12396644407632368042000) (lf 1103473177297993736) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023607) (lf 738665108095549448) (lf 2023607) (lf 2023607))) (node (node (lf 1695919) (lf 126452897923174) (lf 1695919) (lf 1695919)) (node (lf 11437512784544503578646) (lf 1008906380545622070) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350171) (lf 134702523645972) (lf 122610379350171) (lf 122610379350171)) (node (lf 3178765) (lf 8191020978444014092300) (lf 3178765) (lf 3178765))) (node (node (lf 12349284500) (lf 1008889886529028120) (lf 12349284500) (lf 12349284500)) (node (lf 15235326147) (lf 8265042170506912530496) (lf 15235326147) (lf 15235326147)) (node (lf 1035953273856082082) (lf 1103489671851704356) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195205) (lf 81369766690836) (lf 3195205) (lf 3195205))) (node (node (lf 2751766533) (lf 116555346772008) (lf 2751766533) (lf 2751766533)) (node (lf 13490495625) (lf 981896876067078220) (lf 13490495625) (lf 13490495625)) (node (lf 1941733) (lf 16443179088) (lf 1941733) (lf 1941733)) (node (lf 3342703) (lf 909831590682116158) (lf 3342703) (lf 3342703)))) (node (node (node (lf 79791760605864921497911300) (lf 14630871130) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243495) (lf 116560447045686) (lf 4228243495) (lf 4228243495)) (node (lf 51132995625029) (lf 134699301863432) (lf 51132995625029) (lf 51132995625029)) (node (lf 2056429) (lf 738665111048454152) (lf 2056429) (lf 2056429))) (node (node (lf 96766755176584) (lf 8412490000317058220056) (lf 96766755176584) (lf 96766755176584)) (node (lf 105565532897432) (lf 136352327729216) (lf 105565532897432) (lf 105565532897432)) (node (lf 6510321741) (lf 1130534358286712852) (lf 6510321741) (lf 6510321741)) (node (lf 3195163) (lf 7453223273088327909388) (lf 3195163) (lf 3195163))) (node (node (lf 1812111373) (lf 94565113888808) (lf 1812111373) (lf 1812111373)) (node (lf 112713432342723) (lf 8412697187890150195264) (lf 112713432342723) (lf 112713432342723)) (node (lf 65428391780391) (lf 134702523793446) (lf 65428391780391) (lf 65428391780391)) (node (lf 3178833) (lf 828753601236353050) (lf 3178833) (lf 3178833))) (node (node (lf 56628003282983) (lf 8456585256) (lf 56628003282983) (lf 56628003282983)) (node (lf 981897982156300426) (lf 981901275455766612) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 16040911023) (lf 1130534361105285182) (lf 16040911023) (lf 16040911023)) (node (lf 3416479) (lf 999907975236354118) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3359103) (lf 155653) (lf 155653)) (node (lf 88859811084653856798556166) (lf 8043600165833586163756) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 51132727140427) (lf 1026937270387376212) (lf 51132727140427) (lf 51132727140427)) (node (lf 2105521) (lf 138001863278660) (lf 2105521) (lf 2105521))) (node (node (lf 900799099506311300) (lf 15435874315) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819243183) (lf 12214681654) (lf 12819243183) (lf 12819243183)) (node (lf 51132995510293) (lf 1130525561388253192) (lf 51132995510293) (lf 51132995510293)) (node (lf 2105565) (lf 747672310303211528) (lf 2105565) (lf 2105565))) (node (node (lf 1812127763) (lf 8043600154838469885976) (lf 1812127763) (lf 1812127763)) (node (lf 12953559213) (lf 123158724870216) (lf 12953559213) (lf 12953559213)) (node (lf 15101305051) (lf 138000118136854) (lf 15101305051) (lf 15101305051)) (node (lf 3277089) (lf 855785093665898508) (lf 3277089) (lf 3277089))) (node (node (lf 253979) (lf 918834384642424872) (lf 253979) (lf 253979)) (node (lf 125908377182403) (lf 1008911876761583680) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 1130512369261789222) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3342673) (lf 7305793443383040573466) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1335431) (lf 94560953106443) (lf 1335431) (lf 1335431)) (node (lf 1333091880732491784) (lf 7527136367765052981292) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8707854107422429315212) (lf 1035947769519194202) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007251) (lf 1130534361910591562) (lf 2007251) (lf 2007251))) (node (node (lf 112711552868493) (lf 109960491778120) (lf 112711552868493) (lf 112711552868493)) (node (lf 11215908654132681310224) (lf 9150485880549023481910) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 16510599378) (lf 134702523580428) (lf 16510599378) (lf 16510599378)) (node (lf 17249018081) (lf 855758701897170952) (lf 17249018081) (lf 17249018081))) (node (node (lf 117108257235091) (lf 7822284261949826400280) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015575691422) (lf 125358553464916) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101321423) (lf 1103472078994309146) (lf 15101321423) (lf 15101321423)) (node (lf 3457325) (lf 693635711844433940) (lf 3457325) (lf 3457325))) (node (node (lf 532505) (lf 15435874344) (lf 532505) (lf 532505)) (node (lf 56629748359235) (lf 8043735289215570313288) (lf 56629748359235) (lf 56629748359235)) (node (lf 2040039) (lf 1103492970789290026) (lf 2040039) (lf 2040039)) (node (lf 3244383) (lf 891802892078989348) (lf 3244383) (lf 3244383)))) (node (node (node (lf 2483200005) (lf 11543085067) (lf 2483200005) (lf 2483200005)) (node (lf 24741897609229) (lf 9150503889449974857772) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972615) (lf 136347898544234) (lf 14966972615) (lf 14966972615)) (node (lf 2023543) (lf 666607513118081032) (lf 2023543) (lf 2023543))) (node (node (lf 1302673) (lf 1008926172627337306) (lf 1302673) (lf 1302673)) (node (lf 20669939732) (lf 954863185017077814) (lf 20669939732) (lf 20669939732)) (node (lf 52233044189211) (lf 134700106694676) (lf 52233044189211) (lf 52233044189211)) (node (lf 3350935) (lf 6051198665889813790732) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346069) (lf 8043735262827291246616) (lf 48929945346069) (lf 48929945346069)) (node (lf 1597507) (lf 15301689444) (lf 1597507) (lf 1597507)) (node (lf 17181712604) (lf 1130525562596212762) (lf 17181712604) (lf 17181712604)) (node (lf 3522871) (lf 792714904183635988) (lf 3522871) (lf 3522871))) (node (node (lf 11476983971) (lf 954875276826345512) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852103) (lf 109959619362888) (lf 48933703852103) (lf 48933703852103)) (node (lf 109412288176133265261609002) (lf 138000521101360) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3424615) (lf 882796792335859750) (lf 3424615) (lf 3424615)))) (node (node (node (lf 188423) (lf 12886007872) (lf 188423) (lf 188423)) (node (lf 8707709976289488486540) (lf 1026915280154820652) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 6107586579) (lf 1130500272620437512) (lf 6107586579) (lf 6107586579)) (node (lf 25233924184) (lf 74772159578120) (lf 25233924184) (lf 25233924184))) (node (node (lf 3288473613) (lf 136348771008632) (lf 3288473613) (lf 3288473613)) (node (lf 135802505339063) (lf 1035927978309894198) (lf 135802505339063) (lf 135802505339063)) (node (lf 9224371956933029675210) (lf 882786899080019988) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3211535) (lf 6051225687487578062860) (lf 3211535) (lf 3211535))) (node (node (lf 6107160603) (lf 1026904286380720152) (lf 6107160603) (lf 6107160603)) (node (lf 15235375299) (lf 8265060184905422045248) (lf 15235375299) (lf 15235375299)) (node (lf 1603340847750594596) (lf 1130514568150859812) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3260743) (lf 101166210138134) (lf 3260743) (lf 3260743))) (node (node (lf 125905692565667) (lf 1035947767908483112) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 1008918473831350348) (lf 58829979639883) (lf 58829979639883)) (node (lf 15906480301) (lf 138003608961118) (lf 15906480301) (lf 15906480301)) (node (lf 3375481) (lf 909835988728627270) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 286731) (lf 3473791) (lf 286731) (lf 286731)) (node (lf 127005875298467) (lf 9150404810258172526636) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939109294114947140) (lf 1035944470984310868) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 974931) (lf 1130534361507938372) (lf 974931) (lf 974931))) (node (node (lf 106507) (lf 868363) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 7527136373262611120182) (lf 16040452267) (lf 16040452267)) (node (lf 12544200348022960848916) (lf 666609718919331852) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 2007229) (lf 828755799051681800) (lf 2007229) (lf 2007229))) (node (node (lf 12013707411) (lf 105563317338136) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956087) (lf 136352864600136) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305037) (lf 138001460477974) (lf 15101305037) (lf 15101305037)) (node (lf 3211559) (lf 101164465651724) (lf 3211559) (lf 3211559))) (node (node (lf 2080595991) (lf 1026920777309929512) (lf 2080595991) (lf 2080595991)) (node (lf 117111478853765) (lf 1026926275271098432) (lf 117111478853765) (lf 117111478853765)) (node (lf 16040911047) (lf 137999850012710) (lf 16040911047) (lf 16040911047)) (node (lf 3391829) (lf 7305658340891777351716) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1597579) (lf 112159246352424) (lf 1597579) (lf 1597579)) (node (lf 10994736874783114616842) (lf 7822320301741961707564) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 5436465223) (lf 1026943867457142880) (lf 5436465223) (lf 5436465223)) (node (lf 2023635) (lf 134706147213392) (lf 2023635) (lf 2023635))) (node (node (lf 7527046280383705464964) (lf 954875276826345479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 8265060179407863906358) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287332425) (lf 1130511268005314572) (lf 53332287332425) (lf 53332287332425)) (node (lf 17248821441) (lf 882780299661443080) (lf 17248821441) (lf 17248821441))) (node (node (lf 116558434312338) (lf 864774698452910104) (lf 116558434312338) (lf 116558434312338)) (node (lf 106115691421881) (lf 123159932829786) (lf 106115691421881) (lf 106115691421881)) (node (lf 1008928926708908190) (lf 1130500273828397082) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3244337) (lf 6493992585651732906004) (lf 3244337) (lf 3244337))) (node (node (lf 6510092313) (lf 918839882200645672) (lf 6510092313) (lf 6510092313)) (node (lf 12027736546106405347334) (lf 954873080621727816) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1876169) (lf 134701583630378) (lf 1876169) (lf 1876169)) (node (lf 3408225) (lf 7305703377987562766374) (lf 3408225) (lf 3408225)))) (node (node (node (lf 10000343173) (lf 918828891312324652) (lf 10000343173) (lf 10000343173)) (node (lf 11068532859376786243596) (lf 8412670155297269645356) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 53331750412361) (lf 1130484879457419272) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 6493920521460625080328) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433739) (lf 123154363039840) (lf 1433739) (lf 1433739)) (node (lf 34638307680295) (lf 981884781439172662) (lf 34638307680295) (lf 34638307680295)) (node (lf 52232909840411) (lf 1103472078591655956) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 828743704692031500) (lf 3383707) (lf 3383707))) (node (node (lf 1677893641) (lf 954846691000483864) (lf 1677893641) (lf 1677893641)) (node (lf 5033746499) (lf 136354877866086) (lf 5033746499) (lf 5033746499)) (node (lf 7181492323) (lf 1130496975964553252) (lf 7181492323) (lf 7181492323)) (node (lf 3350935) (lf 7305793440084505690132) (lf 3350935) (lf 3350935))) (node (node (lf 15235113123) (lf 112157300195368) (lf 15235113123) (lf 15235113123)) (node (lf 44535120437257) (lf 8412670172889455689804) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 1130534360165761072) (lf 1941613) (lf 1941613)) (node (lf 3441003) (lf 828759099868315690) (lf 3441003) (lf 3441003)))) (node (node (node (lf 1368199) (lf 13690830859) (lf 1368199) (lf 1368199)) (node (lf 3288719403) (lf 1035922480751755308) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1130507969201946632) (lf 14295916739) (lf 14295916739)) (node (lf 1007723) (lf 693629115311538184) (lf 1007723) (lf 1007723))) (node (node (lf 5435957257) (lf 918817891967893528) (lf 5435957257) (lf 5435957257)) (node (lf 1107986675685277862) (lf 112163071557696) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956382669815962) (lf 1130514567077117972) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3326223) (lf 7231817308207136849932) (lf 3326223) (lf 3326223))) (node (node (lf 981871590588432522) (lf 864785690750451752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 46734412161093) (lf 9150503900445091135552) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369789637) (lf 1103503965503078436) (lf 15369789637) (lf 15369789637)) (node (lf 3162443) (lf 891809487940616214) (lf 3162443) (lf 3162443))) (node (node (lf 1026915284114751620) (lf 1026943867054456872) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99740291233317385855918090) (lf 9150611993433217990732) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 61030076833839) (lf 1130512370872401982) (lf 61030076833839) (lf 61030076833839)) (node (lf 3473785) (lf 130854232637528) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 548899) (lf 100064618266635) (lf 548899) (lf 548899)) (node (lf 1035927981531652230) (lf 112161729380396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 112713566560397) (lf 8412724223781565628506) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007667) (lf 134703462678598) (lf 1007667) (lf 1007667))) (node (node (lf 1155211) (lf 16644137080) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 9150449851752004452406) (lf 1450033) (lf 1450033)) (node (lf 1098999269653364884) (lf 1103466580496564236) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 9445858999802391134396) (lf 855785093397463048) (lf 9445858999802391134396) (lf 9445858999802391134396))) (node (node (lf 945853788618653843) (lf 119856968712216) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 11732696719070564040734) (lf 123158993305676) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701915) (lf 138002265882646) (lf 69825498701915) (lf 69825498701915)) (node (lf 3326247) (lf 101165002047508) (lf 3326247) (lf 3326247))) (node (node (lf 6375596055) (lf 100064014286888) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 105561572851776) (lf 125908377182341) (lf 125908377182341)) (node (lf 15503777959) (lf 1130534359494672422) (lf 15503777959) (lf 15503777959)) (node (lf 3539285) (lf 7010555471708161441828) (lf 3539285) (lf 3539285)))) (node (node (node (lf 7158066364012550996100) (lf 123154362794024) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 783720904639398026) (lf 9150485875051465343020) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 9150621011627589025888) (lf 6375989323) (lf 6375989323)) (node (lf 2056371) (lf 138004682096728) (lf 2056371) (lf 2056371))) (node (node (lf 647185) (lf 112159515033676) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 9150503894947532996662) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48933972287513) (lf 1130514566540247052) (lf 48933972287513) (lf 48933972287513)) (node (lf 3219847) (lf 8191264170624869285896) (lf 3219847) (lf 3219847))) (node (node (lf 84022336846697872777953286) (lf 8265042148516679974936) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 106115557171377) (lf 136354072559706) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510338129) (lf 1130511268944838682) (lf 6510338129) (lf 6510338129)) (node (lf 3424565) (lf 828753600833699860) (lf 3424565) (lf 3424565))) (node (node (lf 2885984291) (lf 105560230330408) (lf 2885984291) (lf 2885984291)) (node (lf 15503794375) (lf 1008916274808094792) (lf 15503794375) (lf 15503794375)) (node (lf 61030211084363) (lf 1130534359763107882) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375461) (lf 891813892429758502) (lf 3375461) (lf 3375461)))) (node (node (node (lf 11074117765) (lf 12214951990) (lf 11074117765) (lf 11074117765)) (node (lf 95119232770189) (lf 954857687458938924) (lf 95119232770189) (lf 95119232770189)) (node (lf 12396576851988690042896) (lf 1130488177992351752) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16712130743) (lf 7453151213295266594824) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695879) (lf 1117018060974129252) (lf 1695879) (lf 1695879)) (node (lf 65425170161687) (lf 8486511180285328752694) (lf 65425170161687) (lf 65425170161687)) (node (lf 104576584825608357357895706) (lf 1103475377126588436) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260681) (lf 7453151215494289850380) (lf 3260681) (lf 3260681))) (node (node (lf 101715094446217) (lf 981868288764755992) (lf 101715094446217) (lf 101715094446217)) (node (lf 13356277955) (lf 16644030584) (lf 13356277955) (lf 13356277955)) (node (lf 15369789603) (lf 138001058660388) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 891794095449096212) (lf 3547567) (lf 3547567))) (node (node (lf 6778298403) (lf 1008922871206674472) (lf 6778298403) (lf 6778298403)) (node (lf 13490512069) (lf 8265123241897275113548) (lf 13490512069) (lf 13490512069)) (node (lf 7315693645) (lf 138001998348358) (lf 7315693645) (lf 7315693645)) (node (lf 3244399) (lf 1071957878195994672) (lf 3244399) (lf 3244399)))) (node (node (node (lf 40134926082057) (lf 14227767307) (lf 40134926082057) (lf 40134926082057)) (node (lf 3154468903) (lf 105565330604086) (lf 3154468903) (lf 3154468903)) (node (lf 1728659) (lf 1130512367248523272) (lf 1728659) (lf 1728659)) (node (lf 893021) (lf 828752500516749320) (lf 893021) (lf 893021))) (node (node (lf 9731940489) (lf 94568200896536) (lf 9731940489) (lf 9731940489)) (node (lf 136902151184567) (lf 125357211287616) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869901) (lf 137998642118676) (lf 6241869901) (lf 6241869901)) (node (lf 3277079) (lf 6125057699778824273932) (lf 3277079) (lf 3277079))) (node (node (lf 221205) (lf 981879282806915112) (lf 221205) (lf 221205)) (node (lf 55531042086981) (lf 9150539929242110165056) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074083391570215076) (lf 1130496976098770982) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391821) (lf 108857557303318) (lf 3391821) (lf 3391821))) (node (node (lf 1368103) (lf 1117018059967332392) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 1117004866230616140) (lf 120410282221763) (lf 120410282221763)) (node (lf 13503516619794991923246) (lf 134702925807678) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3219847) (lf 107758045757508) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204357) (lf 954846692946640920) (lf 1204357) (lf 1204357)) (node (lf 26940786663433) (lf 125355869110316) (lf 26940786663433) (lf 26940786663433)) (node (lf 1062970472097464516) (lf 1026940568922259546) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 13651140118577370775602) (lf 138002265931850) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1155085) (lf 918844284206678088) (lf 1155085) (lf 1155085)) (node (lf 91880723694654925561987088) (lf 8265042165009354391606) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14967005383) (lf 1103473177566429196) (lf 14967005383) (lf 14967005383)) (node (lf 14093884496544902529118) (lf 101164197216264) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 5704458261) (lf 136349643374616) (lf 5704458261) (lf 5704458261)) (node (lf 105565935550638) (lf 136353133035596) (lf 105565935550638) (lf 105565935550638)) (node (lf 12913288357932668928030) (lf 16845045782) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244331) (lf 828747003763834900) (lf 3244331) (lf 3244331))) (node (node (lf 14966841503) (lf 14227767336) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 8265060189303468556360) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 1130507971483648042) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359067) (lf 101166076264484) (lf 3359067) (lf 3359067)))) (node (node (node (lf 2483101701) (lf 9329000488) (lf 2483101701) (lf 2483101701)) (node (lf 1417261) (lf 8265060173910305767468) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 1117015861346893920) (lf 7449862223) (lf 7449862223)) (node (lf 9224480056518695862450) (lf 6051162634893771505672) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 647215) (lf 1008922873824018516) (lf 647215) (lf 647215)) (node (lf 12282388643) (lf 8412670160794827784246) (lf 12282388643) (lf 12282388643)) (node (lf 66526963769369) (lf 1103503963892465676) (lf 66526963769369) (lf 66526963769369)) (node (lf 3285391) (lf 1071931485487562760) (lf 3285391) (lf 3285391))) (node (node (lf 10256632915856606773254) (lf 7822338305145354944536) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1153027620231151800) (lf 15033253984) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 15101313244) (lf 1130514567479771162) (lf 15101313244) (lf 15101313244)) (node (lf 3359031) (lf 747678907909849108) (lf 3359031) (lf 3359031))) (node (node (lf 11208532131) (lf 1008916274136809512) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1026930674659786824) (lf 1646665) (lf 1646665)) (node (lf 61030076801067) (lf 1130512369932877872) (lf 61030076801067) (lf 61030076801067)) (node (lf 3506533) (lf 999900283486847014) (lf 3506533) (lf 3506533)))) (node (node (node (lf 13221798021) (lf 1008906381149601846) (lf 13221798021) (lf 13221798021)) (node (lf 103915460010125) (lf 8412724198492798189612) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728595) (lf 1130494775062216712) (lf 1728595) (lf 1728595)) (node (lf 2039929) (lf 747672307484508168) (lf 2039929) (lf 2039929))) (node (node (lf 7600842271574581133446) (lf 126452293746699) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11437512780695877238806) (lf 8486529194683838267446) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 121510733439131) (lf 138001058529300) (lf 121510733439131) (lf 121510733439131)) (node (lf 3195149) (lf 8781316788803793485836) (lf 3195149) (lf 3195149))) (node (node (lf 101165338624136) (lf 9150593950447406153752) (lf 101165338624136) (lf 101165338624136)) (node (lf 13624729795) (lf 900825485704495168) (lf 13624729795) (lf 13624729795)) (node (lf 1876069) (lf 1130511269615927332) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 891797393312530454) (lf 3227973) (lf 3227973))) (node (node (lf 6778331173) (lf 1117009263874179112) (lf 6778331173) (lf 6778331173)) (node (lf 110514207752328) (lf 9150566957436944203852) (lf 110514207752328) (lf 110514207752328)) (node (lf 1941709) (lf 16845832272) (lf 1941709) (lf 1941709)) (node (lf 3482023) (lf 104465953325118) (lf 3482023) (lf 3482023)))) (node (node (node (lf 79791760605869320014209030) (lf 15033491552) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 7449468967) (lf 119858981978166) (lf 7449468967) (lf 7449468967)) (node (lf 51132995624981) (lf 137997836746760) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056413) (lf 738665111585325064) (lf 2056413) (lf 2056413))) (node (node (lf 1204243) (lf 100065759117336) (lf 1204243) (lf 1204243)) (node (lf 136352328261814) (lf 12885934144) (lf 136352328261814) (lf 136352328261814)) (node (lf 794717) (lf 137999044263958) (lf 794717) (lf 794717)) (node (lf 3391773) (lf 738667310608580620) (lf 3391773) (lf 3391773))) (node (node (lf 172045) (lf 1116987273641295912) (lf 172045) (lf 172045)) (node (lf 117111478853827) (lf 981890278997311552) (lf 117111478853827) (lf 117111478853827)) (node (lf 61029808136231) (lf 138001058676774) (lf 61029808136231) (lf 61029808136231)) (node (lf 3211601) (lf 7305658335394219212826) (lf 3211601) (lf 3211601))) (node (node (lf 56628540153895) (lf 136347898544168) (lf 56628540153895) (lf 56628540153895)) (node (lf 981896882577490058) (lf 8412724220483030745172) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 131407076245678) (lf 1103490773510832196) (lf 131407076245678) (lf 131407076245678)) (lf 3441021))))) (node (node (node (node (node (lf 286725) (lf 3383707) (lf 286725) (lf 286725)) (node (lf 88859811120682653817520134) (lf 8264961094718503436332) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535388921869) (lf 1026937271729553492) (lf 44535388921869) (lf 44535388921869)) (node (lf 140753462198448) (lf 134703328460868) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 900803497552822404) (lf 15436177510) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 16040468655) (lf 136351656640566) (lf 16040468655) (lf 16040468655)) (node (lf 12544200349672429731908) (lf 1103512759717183496) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 2105533) (lf 747672310840082440) (lf 2105533) (lf 2105533))) (node (node (lf 3422773267) (lf 8412535036313332006936) (lf 3422773267) (lf 3422773267)) (node (lf 12886450348) (lf 125357748158536) (lf 12886450348) (lf 12886450348)) (node (lf 14832853205) (lf 134701985955862) (lf 14832853205) (lf 14832853205)) (node (lf 3178789) (lf 882806691430170636) (lf 3178789) (lf 3178789))) (node (node (lf 253975) (lf 954863182198259752) (lf 253975) (lf 253975)) (node (lf 117111747322053) (lf 9150593972437638709312) (lf 117111747322053) (lf 117111747322053)) (node (lf 13208400242012120989734) (lf 1103492970520854566) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3277139) (lf 7453376403172240179226) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1597575) (lf 100064618266664) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 8412580083304722071596) (lf 1400875) (lf 1400875)) (node (lf 1062970472097415308) (lf 1117012562409242714) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 2007219) (lf 16442392656) (lf 2007219) (lf 2007219))) (node (node (lf 112711552835717) (lf 1117002667811340360) (lf 112711552835717) (lf 112711552835717)) (node (lf 106114751783085) (lf 900819989488533558) (lf 106114751783085) (lf 106114751783085)) (node (lf 16510501062) (lf 138001058463756) (lf 16510501062) (lf 16510501062)) (node (lf 17249018049) (lf 8191210127429340741640) (lf 17249018049) (lf 17249018049))) (node (node (lf 117108257235077) (lf 8265006119719660945432) (lf 117108257235077) (lf 117108257235077)) (node (lf 1581121) (lf 14227947604) (lf 1581121) (lf 1581121)) (node (lf 15101321375) (lf 1130493676758532122) (lf 15101321375) (lf 15101321375)) (node (lf 3522861) (lf 693635712381304852) (lf 3522861) (lf 3522861))) (node (node (lf 794649) (lf 868392) (lf 794649) (lf 794649)) (node (lf 12027628456416746422278) (lf 8265096218100487585864) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1892553) (lf 1130514568553513002) (lf 1892553) (lf 1892553)) (node (lf 3277151) (lf 90165859713060) (lf 3277151) (lf 3277151)))) (node (node (node (lf 4630683653) (lf 11543863340) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964965) (lf 918828890439909420) (lf 59926403964965) (lf 59926403964965)) (node (lf 16040714439) (lf 1103458883646619656) (lf 16040714439) (lf 16040714439)) (node (lf 8523817079) (lf 5682263782215928414216) (lf 8523817079) (lf 8523817079))) (node (node (lf 1433745) (lf 123152416636939) (lf 1433745) (lf 1433745)) (node (lf 169328146415636) (lf 8265123229802647207990) (lf 169328146415636) (lf 169328146415636)) (node (lf 51133398278219) (lf 137998641578004) (lf 51133398278219) (lf 51133398278219)) (node (lf 3449251) (lf 6124985642184786214924) (lf 3449251) (lf 3449251))) (node (node (lf 1677910025) (lf 8265096191712208519192) (lf 1677910025) (lf 1677910025)) (node (lf 4765294659) (lf 136354743648356) (lf 4765294659) (lf 4765294659)) (node (lf 6913040483) (lf 1130534358689366042) (lf 6913040483) (lf 6913040483)) (node (lf 3244351) (lf 882806691967041556) (lf 3244351) (lf 3244351))) (node (node (lf 12013854883) (lf 981896874993221672) (lf 12013854883) (lf 12013854883)) (node (lf 44535120453641) (lf 1117002667207360584) (lf 44535120453641) (lf 44535120453641)) (node (lf 109412288176133265261412394) (lf 134701986283568) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3457383) (lf 891803991053746214) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 12885426187) (lf 319495) (lf 319495)) (node (lf 8707709974640019669132) (lf 9150611975841031946284) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12470404363979179180050) (lf 134702523547656) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 1153058410315284664) (lf 74772696449032) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 5435957261) (lf 774702701744554008) (lf 5435957261) (lf 5435957261)) (node (lf 135802102669479) (lf 100064014712886) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 1130511268542185492) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3244303) (lf 6125012663782550487052) (lf 3244303) (lf 3244303))) (node (node (lf 6107127827) (lf 83571340296216) (lf 6107127827) (lf 6107127827)) (node (lf 8338874188302428700867) (lf 8412634137495366893632) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1603336999258325028) (lf 134701180911652) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293511) (lf 91265370996758) (lf 3293511) (lf 3293511))) (node (node (lf 125905692565637) (lf 119853881704488) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 9150593979034708475980) (lf 58829979607107) (lf 58829979607107)) (node (lf 1957999) (lf 134706147819630) (lf 1957999) (lf 1957999)) (node (lf 3408249) (lf 108863999836230) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 548875) (lf 3539327) (lf 548875) (lf 548875)) (node (lf 819750800901554310) (lf 819749698637578284) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939107644646129676) (lf 1117009263874359380) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 974899) (lf 1130514570432561222) (lf 974899) (lf 974899))) (node (node (lf 221195) (lf 1138794) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 7822284278442500816950) (lf 12819226791) (lf 12819226791)) (node (lf 12544200349672429617172) (lf 1130484879725854732) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 1941725) (lf 828759097586614280) (lf 1941725) (lf 1941725))) (node (node (lf 14161191059) (lf 109961363914776) (lf 14161191059) (lf 14161191059)) (node (lf 69823216672815) (lf 13422805064) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832804045) (lf 134703328296982) (lf 14832804045) (lf 14832804045)) (node (lf 3227943) (lf 693635708220522516) (lf 3227943) (lf 3227943))) (node (node (lf 4228112411) (lf 1035927976698888232) (lf 4228112411) (lf 4228112411)) (node (lf 125908377247941) (lf 9150611986836148224064) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 134701315194918) (lf 16040911015) (lf 16040911015)) (node (lf 3424597) (lf 747687704002871332) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1335443) (lf 116553870016519) (lf 1335443) (lf 1335443)) (node (lf 10994736874783047434250) (lf 8265042159511796252716) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 6376005711) (lf 9150612004428334268512) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 138004682096720) (lf 2023603) (lf 2023603))) (node (node (lf 918828891648401546) (lf 954875276826345483) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12953460909) (lf 8412634131997808754742) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769429) (lf 1103490769752735756) (lf 66526963769429) (lf 66526963769429)) (node (lf 3162371) (lf 891787498379329544) (lf 3162371) (lf 3162371))) (node (node (lf 954846693886673028) (lf 9150449835259330035736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115691421873) (lf 125358956118106) (lf 106115691421873) (lf 106115691421873)) (node (lf 1843297) (lf 138001058578458) (lf 1843297) (lf 1843297)) (node (lf 3309873) (lf 738671708118220820) (lf 3309873) (lf 3309873))) (node (node (lf 10625756967207314849808) (lf 954868679756480552) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 12027736546106338197510) (lf 981894677043822664) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16711983305) (lf 138000118513706) (lf 16711983305) (lf 16711983305)) (node (lf 3440993) (lf 792724799788285990) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11074084997) (lf 981879286095626284) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 8486457131592242069548) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395977) (lf 134699301388296) (lf 53331750395977) (lf 53331750395977)) (node (lf 8523800631) (lf 828743704423596040) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695883) (lf 123153758814219) (lf 1695883) (lf 1695883)) (node (lf 34638307680279) (lf 9150566945342316298294) (lf 34638307680279) (lf 34638307680279)) (node (lf 50033349713947) (lf 1130493676355878932) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 7010429357724455305228) (lf 3178761) (lf 3178761))) (node (node (lf 5972893717) (lf 9150539907251877609496) (lf 5972893717) (lf 5972893717)) (node (lf 5570617411) (lf 15436071014) (lf 5570617411) (lf 5570617411)) (node (lf 6913024067) (lf 1103478676735262756) (lf 6913024067) (lf 6913024067)) (node (lf 3408193) (lf 7453367392674450538516) (lf 3408193) (lf 3408193))) (node (node (lf 8338730055520019054755) (lf 1117004865827602472) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166948361) (lf 8486457149184428113996) (lf 48933166948361) (lf 48933166948361)) (node (lf 7315742821) (lf 134702926594110) (lf 7315742821) (lf 7315742821)) (node (lf 3457387) (lf 792726998811541546) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 13691347020) (lf 1630343) (lf 1630343)) (node (lf 3288719399) (lf 1116987273641803820) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1103489669972656136) (lf 14295916691) (lf 14295916691)) (node (lf 1007707) (lf 8191047997842755108872) (lf 1007707) (lf 1007707))) (node (node (lf 401425) (lf 954846689523728408) (lf 401425) (lf 401425)) (node (lf 1107989974287311014) (lf 116561118134336) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 1810525) (lf 134700107169812) (lf 1810525) (lf 1810525)) (node (lf 3162391) (lf 7305604284502109274124) (lf 3162391) (lf 3162391))) (node (node (lf 119857371897994) (lf 900814488306286632) (lf 119857371897994) (lf 119857371897994)) (node (lf 55530505183301) (lf 8265096213702441074752) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789605) (lf 1130525563267301412) (lf 15369789605) (lf 15369789605)) (node (lf 3195211) (lf 96762392346646) (lf 3195211) (lf 3195211))) (node (node (lf 125355399856260) (lf 1035951066443415592) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385788735498) (lf 1026932873683042380) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 69826438324303) (lf 1103492972131467326) (lf 69826438324303) (lf 69826438324303)) (node (lf 3506553) (lf 891817185730150462) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10201653272) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 116559775957036) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121509793849485) (lf 1008926170412744794) (lf 121509793849485) (lf 121509793849485)) (node (lf 811091) (lf 1130525565549002822) (lf 811091) (lf 811091))) (node (node (lf 1269899) (lf 1032203) (lf 1269899) (lf 1269899)) (node (lf 35737416622121) (lf 7527172402059630149686) (lf 35737416622121) (lf 35737416622121)) (node (lf 1098995421161226388) (lf 1130488178260787212) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 69826975227967) (lf 882806691161735176) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1220629) (lf 123155503644696) (lf 1220629) (lf 1220629)) (node (lf 106115691372719) (lf 125358016593996) (lf 106115691372719) (lf 106115691372719)) (node (lf 69825364451359) (lf 16442327062) (lf 69825364451359) (lf 69825364451359)) (node (lf 3457321) (lf 81369766215700) (lf 3457321) (lf 3457321))) (node (node (lf 6375858207) (lf 12885426216) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172896167502018) (lf 1116998269160849472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 127008828350631) (lf 1130500274902138922) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178841) (lf 7305703376888051138596) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1089541) (lf 125353654517800) (lf 1089541) (lf 1089541)) (node (lf 95669055742090) (lf 900814491930394668) (lf 95669055742090) (lf 95669055742090)) (node (lf 7449731147) (lf 1035951068054077536) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 1130534363252768862) (lf 1859795) (lf 1859795))) (node (node (lf 253963) (lf 1117004865827602439) (lf 253963) (lf 253963)) (node (lf 1466419) (lf 918834387998048310) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 134699570298892) (lf 66526426865689) (lf 66526426865689)) (node (lf 3227907) (lf 74772696924168) (lf 3227907) (lf 3227907))) (node (node (lf 10256524826167014998022) (lf 900803495471939608) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 141300197695665) (lf 14630764634) (lf 141300197695665) (lf 141300197695665)) (node (lf 6510288977) (lf 1103490770692259866) (lf 6510288977) (lf 6510288977)) (node (lf 3473717) (lf 7231871355800711905300) (lf 3473717) (lf 3473717))) (node (node (lf 2886000675) (lf 1116998268757737512) (lf 2886000675) (lf 2886000675)) (node (lf 15503777987) (lf 9150593976835685220424) (lf 15503777987) (lf 15503777987)) (node (lf 61030211084331) (lf 138001058758704) (lf 61030211084331) (lf 61030211084331)) (node (lf 3391845) (lf 909828290939273254) (lf 3391845) (lf 3391845)))) (node (node (node (lf 13221601413) (lf 864791188308672523) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511141) (lf 8265123224305089069100) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502292496) (lf 1103472077786349576) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2023655) (lf 666607517010395144) (lf 2023655) (lf 2023655))) (node (node (lf 1433759) (lf 125352782102539) (lf 1433759) (lf 1433759)) (node (lf 11437260579116744491030) (lf 1008906379203444790) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 104576584816600607743361050) (lf 1130496974890811412) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 666609716033650700) (lf 3293449) (lf 3293449))) (node (node (lf 101165338624136) (lf 8412724187497681911832) (lf 101165338624136) (lf 101165338624136)) (node (lf 13624713411) (lf 7527172407557188288576) (lf 13624713411) (lf 13624713411)) (node (lf 15504007363) (lf 1103486373316771876) (lf 15504007363) (lf 15504007363)) (node (lf 3391811) (lf 891794095985967124) (lf 3391811) (lf 3391811))) (node (node (lf 3020234789) (lf 1026937269984591912) (lf 3020234789) (lf 3020234789)) (node (lf 110514274869385) (lf 8412697194487219961932) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693613) (lf 134703731900490) (lf 7315693613) (lf 7315693613)) (node (lf 3285391) (lf 855780692129726512) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79790579942186610048679940) (lf 14228217940) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4228243499) (lf 109963377180726) (lf 4228243499) (lf 4228243499)) (node (lf 14698569923) (lf 1103492968507588616) (lf 14698569923) (lf 14698569923)) (node (lf 208915397443676) (lf 7231862342004387381256) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 11879456909) (lf 7527046284777389129752) (lf 11879456909) (lf 11879456909)) (node (lf 136901614297241) (lf 126456722931776) (lf 136901614297241) (lf 136901614297241)) (node (lf 761947) (lf 1130525562193559572) (lf 761947) (lf 761947)) (node (lf 3293463) (lf 6272631652368769122316) (lf 3293463) (lf 3293463))) (node (node (lf 221197) (lf 1008900880973791272) (lf 221197) (lf 221197)) (node (lf 97926090784102505085681668) (lf 954868682575216704) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892455) (lf 1103478676869480486) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 5906235414) (lf 3457357) (lf 3457357))) (node (node (lf 30239321546787) (lf 125352782102568) (lf 30239321546787) (lf 30239321546787)) (node (lf 8043708269824413548682) (lf 8412697198885266473044) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13503584176538449985582) (lf 138001460691006) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3375485) (lf 8781560015069509140550) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1335429) (lf 954846693215076376) (lf 1335429) (lf 1335429)) (node (lf 26940786647049) (lf 11543593004) (lf 26940786647049) (lf 26940786647049)) (node (lf 990904631520952460) (lf 9150612001129799385178) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2023669) (lf 134703731114058) (lf 2023669) (lf 2023669))) (node (node (lf 24740152582149) (lf 981894678989979720) (lf 24740152582149) (lf 24740152582149)) (node (lf 11215908654132681343016) (lf 8412616117599299239990) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 16577716423) (lf 1130494775330652172) (lf 16577716423) (lf 16577716423)) (node (lf 14093884496544902529086) (lf 101164197281800) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5704458261) (lf 10201579544) (lf 5704458261) (lf 5704458261)) (node (lf 105565935550622) (lf 13691240524) (lf 105565935550622) (lf 105565935550622)) (node (lf 12913288357382577569822) (lf 138003608223766) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260715) (lf 7010456383720266088468) (lf 3260715) (lf 3260715))) (node (node (lf 122058542669978) (lf 14630469672) (lf 122058542669978) (lf 122058542669978)) (node (lf 8412670172895966150788) (lf 918844282260521032) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1892581) (lf 1103489672254357546) (lf 1892581) (lf 1892581)) (node (lf 3391835) (lf 7305793448880598712356) (lf 3391835) (lf 3391835)))) (node (node (node (lf 4630585349) (lf 136348502523944) (lf 4630585349) (lf 4630585349)) (node (lf 26941055131685) (lf 8412634126500250615852) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893198023) (lf 1035953267077333092) (lf 13893198023) (lf 13893198023)) (node (lf 2040053) (lf 6272523563778688778248) (lf 2040053) (lf 2040053))) (node (node (lf 81605370723245044590002182) (lf 1117009264881107028) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12282388627) (lf 8486457137089800208438) (lf 12282388627) (lf 12282388627)) (node (lf 66526426767385) (lf 1130525561656688652) (lf 66526426767385) (lf 66526426767385)) (node (lf 3293443) (lf 8781650052977196253192) (lf 3293443) (lf 3293443))) (node (node (lf 1253401) (lf 8265060162915189489688) (lf 1253401) (lf 1253401)) (node (lf 1153027620231151792) (lf 136354475212896) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 140752589668572) (lf 137999044706330) (lf 140752589668572) (lf 140752589668572)) (node (lf 3408183) (lf 6494019607249497178132) (lf 3408183) (lf 3408183))) (node (node (lf 11476967587) (lf 1026930672914726952) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453701) (lf 9150620998433449492552) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076604459) (lf 1103492971191943216) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539301) (lf 1071957877524906022) (lf 3539301) (lf 3539301)))) (node (node (node (lf 7231862348606289805445) (lf 1026920779659116598) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6936768500368374268044) (lf 1008900881645305900) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 1103475376321282056) (lf 6107603027) (lf 6107603027)) (node (lf 206716307161176) (lf 792708304429301768) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1187857) (lf 136348770959466) (lf 1187857) (lf 1187857)) (node (lf 11437512784544503480342) (lf 1026920777712959542) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 122610245066955) (lf 1103486372243030036) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244301) (lf 738667307118805004) (lf 3244301) (lf 3244301))) (node (node (lf 12349284488) (lf 1008889887871205400) (lf 12349284488) (lf 12349284488)) (node (lf 14161600707) (lf 9150485886046581620800) (lf 14161600707) (lf 14161600707)) (node (lf 55531981545509) (lf 1103490771363348516) (lf 55531981545509) (lf 55531981545509)) (node (lf 3162439) (lf 765702099425329174) (lf 3162439) (lf 3162439))) (node (node (lf 6778363941) (lf 116556688949288) (lf 6778363941) (lf 6778363941)) (node (lf 1663051) (lf 981896877409255500) (lf 1663051) (lf 1663051)) (node (lf 1941677) (lf 16443179096) (lf 1941677) (lf 1941677)) (node (lf 3359091) (lf 891820490707484740) (lf 3359091) (lf 3359091)))) (node (node (node (lf 110511187435657) (lf 15033524320) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449600047) (lf 123157516910646) (lf 7449600047) (lf 7449600047)) (node (lf 51133264076869) (lf 134699301928968) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056381) (lf 828753600028393480) (lf 2056381) (lf 2056381))) (node (node (lf 1543675923) (lf 7379517368183718068248) (lf 1543675923) (lf 1543675923)) (node (lf 136351858475160) (lf 112163608428616) (lf 136351858475160) (lf 136351858475160)) (node (lf 6241820749) (lf 134701180551190) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 828753600296828940) (lf 3522845) (lf 3522845))) (node (node (lf 761877) (lf 94566456066088) (lf 761877) (lf 761877)) (node (lf 125907571876035) (lf 9150566950839874437184) (lf 125907571876035) (lf 125907571876035)) (node (lf 65427854647335) (lf 1130507971215212582) (lf 65427854647335) (lf 65427854647335)) (node (lf 3244369) (lf 7305703371390492999706) (lf 3244369) (lf 3244369))) (node (node (lf 56628540137507) (lf 7379517379178834346028) (lf 56628540137507) (lf 56628540137507)) (node (lf 981897982089117834) (lf 1008922871877861460) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2105583) (lf 1130512371275055172) (lf 2105583) (lf 2105583)) (lf 3473789))))) (node (node (node (node (node (lf 548869) (lf 3408255) (lf 548869) (lf 548869)) (node (lf 88859811120685952419553286) (lf 8412535047308448284716) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 42336231399437) (lf 1035944469642133588) (lf 42336231399437) (lf 42336231399437)) (node (lf 1007735) (lf 1130525565414785092) (lf 1007735) (lf 1007735))) (node (node (lf 900803498022609030) (lf 868359) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11745452199) (lf 12214845494) (lf 11745452199) (lf 11745452199)) (node (lf 12544200349672429731860) (lf 1130534357481406472) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 2007277) (lf 8191102041038283653128) (lf 2007277) (lf 2007277))) (node (node (lf 5570256915) (lf 819738702179123224) (lf 5570256915) (lf 5570256915)) (node (lf 1564735) (lf 126457259802696) (lf 1564735) (lf 1564735)) (node (lf 14832853197) (lf 138000520839190) (lf 14832853197) (lf 14832853197)) (node (lf 3195173) (lf 891813890684928012) (lf 3195173) (lf 3195173))) (node (node (lf 516127) (lf 981884780365135912) (lf 516127) (lf 516127)) (node (lf 125907840344261) (lf 1008911878103760960) (lf 125907840344261) (lf 125907840344261)) (node (lf 15504007367) (lf 1130514568285077542) (lf 15504007367) (lf 15504007367)) (node (lf 3342675) (lf 891797393983979546) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1204363) (lf 100059182333963) (lf 1204363) (lf 1204363)) (node (lf 10994466657705893576714) (lf 864785693569187884) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 119855224012890) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 16845045840) (lf 2056439) (lf 2056439))) (node (node (lf 774698310208405636) (lf 109960223506504) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879702701) (lf 7822338321638029361206) (lf 11879702701) (lf 11879702701)) (node (lf 16510599366) (lf 1130507969470382092) (lf 16510599366) (lf 16510599366)) (node (lf 2105569) (lf 7305793433487435923464) (lf 2105569) (lf 2105569))) (node (node (lf 83572884127876) (lf 8412580072309605793816) (lf 83572884127876) (lf 83572884127876)) (node (lf 4362592305) (lf 136353669906516) (lf 4362592305) (lf 4362592305)) (node (lf 14967070927) (lf 1130494776270176282) (lf 14967070927) (lf 14967070927)) (node (lf 3178801) (lf 6125057704176870785044) (lf 3178801) (lf 3178801))) (node (node (lf 794641) (lf 16643981352) (lf 794641) (lf 794641)) (node (lf 98531217785703672605851654) (lf 954873079279550536) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16711999689) (lf 134701583564842) (lf 16711999689) (lf 16711999689)) (node (lf 3318163) (lf 828755801064947750) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630814725) (lf 900814492534374444) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 8043735273822407524396) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040845519) (lf 1130480481410842632) (lf 16040845519) (lf 16040845519)) (node (lf 8121147495) (lf 6051198663690790535176) (lf 8121147495) (lf 8121147495))) (node (node (lf 1695889) (lf 1117015861950873696) (lf 1695889) (lf 1695889)) (node (lf 20669825044) (lf 8412697182392592056374) (lf 20669825044) (lf 20669825044)) (node (lf 51133398212635) (lf 1103466581033435156) (lf 51133398212635) (lf 51133398212635)) (node (lf 3514795) (lf 6272559594774731063308) (lf 3514795) (lf 3514795))) (node (node (lf 5972893719) (lf 8412670144302153367576) (lf 5972893719) (lf 5972893719)) (node (lf 5033730115) (lf 15301853284) (lf 5033730115) (lf 5033730115)) (node (lf 7181475939) (lf 1103473179177041956) (lf 7181475939) (lf 7181475939)) (node (lf 3277119) (lf 101165002522644) (lf 3277119) (lf 3277119))) (node (node (lf 15235080355) (lf 1008918473160097832) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 8043735291414593568844) (lf 48933166964745) (lf 48933166964745)) (node (lf 109412288167125515646877738) (lf 138000521166896) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3359083) (lf 891803991590617126) (lf 3359083) (lf 3359083)))) (node (node (node (lf 581639) (lf 12886040640) (lf 581639) (lf 581639)) (node (lf 8707709976289488437388) (lf 1026915281496997932) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1745107) (lf 138001058430984) (lf 1745107) (lf 1745107)) (node (lf 2056315) (lf 999873890375352328) (lf 2056315) (lf 2056315))) (node (node (lf 139273) (lf 10200875032) (lf 139273) (lf 139273)) (node (lf 855785096552530086) (lf 1116992771602710582) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 9224371956933029609626) (lf 1130512368053829652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3260687) (lf 828747003226963980) (lf 3260687) (lf 3260687))) (node (node (lf 10404368998033136959498) (lf 819749693805658152) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1613893) (lf 8486421113790339317824) (lf 1613893) (lf 1613893)) (node (lf 13134568224772871192612) (lf 137999715794980) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3342663) (lf 792726996127137814) (lf 3342663) (lf 3342663))) (node (node (lf 94569074278532) (lf 1117012562409111592) (lf 94569074278532) (lf 94569074278532)) (node (lf 99739700883462732043010058) (lf 1008918475173527628) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 69826438324327) (lf 138004682702958) (lf 69826438324327) (lf 69826438324327)) (node (lf 3424633) (lf 111063023091786) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 286739) (lf 83571943604235) (lf 286739) (lf 286739)) (node (lf 1035923583015338118) (lf 105564659515436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 100344827939109294114897932) (lf 116556689129556) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007715) (lf 134703462613062) (lf 1007715) (lf 1007715))) (node (node (lf 352267) (lf 16644104312) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 8412580088802280210486) (lf 16040452263) (lf 16040452263)) (node (lf 121510330671253) (lf 134699569823756) (lf 121510330671253) (lf 121510330671253)) (node (lf 1941693) (lf 7305703361494888349704) (lf 1941693) (lf 1941693))) (node (node (lf 12013756563) (lf 112160387203096) (lf 12013756563) (lf 12013756563)) (node (lf 11732417495893667069982) (lf 116561923440716) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008927827197329612) (lf 138001997414422) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3260711) (lf 738671705165316116) (lf 3260711) (lf 3260711))) (node (node (lf 6375596059) (lf 100062672109608) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289221) (lf 1026926276613275712) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781959) (lf 137999850078246) (lf 16577781959) (lf 16577781959)) (node (lf 3473749) (lf 765702102512386084) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1597587) (lf 116557292929064) (lf 1597587) (lf 1597587)) (node (lf 96218878664867) (lf 8412616112101741101100) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449747535) (lf 1026943868799320160) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 134705073340504) (lf 2056419) (lf 2056419))) (node (node (lf 918828891447050372) (lf 1008918473160097803) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11879686289) (lf 8486421108292781178934) (lf 11879686289) (lf 11879686289)) (node (lf 53332287332377) (lf 1130512367516958732) (lf 53332287332377) (lf 53332287332377)) (node (lf 3187075) (lf 891787498916200456) (lf 3187075) (lf 3187075))) (node (node (lf 116558232961156) (lf 864774699795087384) (lf 116558232961156) (lf 116558232961156)) (node (lf 106115691389105) (lf 126458467762266) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332690018385) (lf 1130507970409906202) (lf 53332690018385) (lf 53332690018385)) (node (lf 3375413) (lf 738671708655091732) (lf 3375413) (lf 3375413))) (node (node (lf 1335331) (lf 1008911876090232872) (lf 1335331) (lf 1335331)) (node (lf 13490512067) (lf 9150566955237920948296) (lf 13490512067) (lf 13490512067)) (node (lf 2040009) (lf 1130525563669954602) (lf 2040009) (lf 2040009)) (node (lf 3490145) (lf 855785095410728998) (lf 3490145) (lf 3490145)))) (node (node (node (lf 13221568645) (lf 94567328989228) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511147) (lf 954857686116761644) (lf 103915728511147) (lf 103915728511147)) (node (lf 53331750363153) (lf 137997836271624) (lf 53331750363153) (lf 53331750363153)) (node (lf 7986798647) (lf 7231790284410349322248) (lf 7986798647) (lf 7986798647))) (node (node (lf 1302663) (lf 1035953267681312868) (lf 1302663) (lf 1302663)) (node (lf 34638307581975) (lf 981884782781349942) (lf 34638307581975) (lf 34638307581975)) (node (lf 104576584825608357357961290) (lf 1103473178103300116) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 7231790286609372577804) (lf 3211529) (lf 3211529))) (node (node (lf 48929945329673) (lf 954846692342661144) (lf 48929945329673) (lf 48929945329673)) (node (lf 6644359235) (lf 16643981418) (lf 6644359235) (lf 6644359235)) (node (lf 15504023779) (lf 1130500274499485732) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 882786896194338836) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 112158642372648) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 954875278302806092) (lf 48933703852041) (lf 48933703852041)) (node (lf 7315742797) (lf 134703329247300) (lf 7315742797) (lf 7315742797)) (node (lf 3506539) (lf 891806190613872682) (lf 3506539) (lf 3506539)))) (node (node (node (lf 1122313) (lf 14227767303) (lf 1122313) (lf 1122313)) (node (lf 4228259887) (lf 94566456573996) (lf 4228259887) (lf 4228259887)) (node (lf 1794259) (lf 1130511267736879112) (lf 1794259) (lf 1794259)) (node (lf 2056411) (lf 6272631650169745866760) (lf 2056411) (lf 2056411))) (node (node (lf 663569) (lf 1008889885857480728) (lf 663569) (lf 663569)) (node (lf 1107989974220161190) (lf 119859653066816) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510321755) (lf 137998642053140) (lf 6510321755) (lf 6510321755)) (node (lf 3211543) (lf 693631313797922828) (lf 3211543) (lf 3211543))) (node (node (lf 119857170497674) (lf 918828887084204072) (lf 119857170497674) (lf 119857170497674)) (node (lf 55531042054213) (lf 8412670166292385923136) (lf 55531042054213) (lf 55531042054213)) (node (lf 15906676933) (lf 1103512761596231716) (lf 15906676933) (lf 15906676933)) (node (lf 3293515) (lf 96762929217558) (lf 3293515) (lf 3293515))) (node (node (lf 1026915284114751620) (lf 123152416636968) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 113813212455107) (lf 1117004865827848268) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438291535) (lf 1130514569895690302) (lf 69826438291535) (lf 69826438291535)) (node (lf 3539321) (lf 891820483728162884) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1106053) (lf 10201686040) (lf 1106053) (lf 1106053)) (node (lf 26940786663461) (lf 119858310889516) (lf 26940786663461) (lf 26940786663461)) (node (lf 121509793800333) (lf 1008926171754922074) (lf 121509793800333) (lf 121509793800333)) (node (lf 811059) (lf 1130534361642156102) (lf 811059) (lf 811059))) (node (node (lf 1400971) (lf 900825483422728199) (lf 1400971) (lf 1400971)) (node (lf 35737416605737) (lf 7822320307239519846454) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002017000365523092) (lf 1103472078054785036) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 69826975096895) (lf 891813890416492552) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 172051) (lf 125354526933016) (lf 172051) (lf 172051)) (node (lf 106115691372703) (lf 126457528238156) (lf 106115691372703) (lf 106115691372703)) (node (lf 12913153249393756454942) (lf 16844980246) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162411) (lf 6051225691885624573972) (lf 3162411) (lf 3162411))) (node (node (lf 12819095707) (lf 13422362664) (lf 12819095707) (lf 12819095707)) (node (lf 7822338331541218279556) (lf 7822338331533634011208) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143297191) (lf 134702523826218) (lf 131407143297191) (lf 131407143297191)) (node (lf 3277145) (lf 792723700276658212) (lf 3277145) (lf 3277145)))) (node (node (node (lf 872488965) (lf 126450682626059) (lf 872488965) (lf 872488965)) (node (lf 94569476931722) (lf 7822338316140471222316) (lf 94569476931722) (lf 94569476931722)) (node (lf 6375989319) (lf 1117015860944126048) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 5460866824533992112136) (lf 1859763) (lf 1859763))) (node (node (lf 385055) (lf 1117004866834595916) (lf 385055) (lf 385055)) (node (lf 450611) (lf 8043735279319965663286) (lf 450611) (lf 450611)) (node (lf 66526963769417) (lf 137998105182220) (lf 66526963769417) (lf 66526963769417)) (node (lf 3252619) (lf 1071931485487497224) (lf 3252619) (lf 3252619))) (node (node (lf 10256632912558071889926) (lf 9150485864056349065240) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 869299194305118384) (lf 125359358771296) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 12986944728738600517712) (lf 1130512368456482842) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3506485) (lf 7305658332095684329492) (lf 3506485) (lf 3506485))) (node (node (lf 3422904355) (lf 918844280247222312) (lf 3422904355) (lf 3422904355)) (node (lf 15503843527) (lf 1008916276150272072) (lf 15503843527) (lf 15503843527)) (node (lf 59930565173323) (lf 1130507971886301232) (lf 59930565173323) (lf 59930565173323)) (node (lf 3424613) (lf 101166210482214) (lf 3424613) (lf 3424613)))) (node (node (node (lf 11074183301) (lf 900819990092513334) (lf 11074183301) (lf 11074183301)) (node (lf 97318390243469) (lf 8412697176895033917484) (lf 97318390243469) (lf 97318390243469)) (node (lf 12396644407632502259728) (lf 1130493675550572552) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 16577781943) (lf 666607517547266056) (lf 16577781943) (lf 16577781943))) (node (node (lf 1695903) (lf 1117019160754192486) (lf 1695903) (lf 1695903)) (node (lf 11437512784544503578662) (lf 9150593966940080570422) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 122610379350219) (lf 1103478675661520916) (lf 122610379350219) (lf 122610379350219)) (node (lf 3326217) (lf 666609716570521612) (lf 3326217) (lf 3326217))) (node (node (lf 10268868744) (lf 8486511163792654336024) (lf 10268868744) (lf 10268868744)) (node (lf 14161584323) (lf 7822320312737077985344) (lf 14161584323) (lf 14161584323)) (node (lf 15504007331) (lf 1130507971080994852) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 909808493958610964) (lf 3178821) (lf 3178821))) (node (node (lf 55528357437477) (lf 1035944469373550632) (lf 55528357437477) (lf 55528357437477)) (node (lf 13490512009) (lf 8486484170782192386124) (lf 13490512009) (lf 13490512009)) (node (lf 7315497005) (lf 138002266783818) (lf 7315497005) (lf 7315497005)) (node (lf 3309935) (lf 882809992917844030) (lf 3309935) (lf 3309935)))) (node (node (node (lf 79791760533807327459983364) (lf 14630469643) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 112162400469046) (lf 7449468971) (lf 7449468971)) (node (lf 1744981) (lf 1130514566271811592) (lf 1744981) (lf 1744981)) (node (lf 2105595) (lf 7305649318299359805448) (lf 2105595) (lf 2105595))) (node (node (lf 11879456905) (lf 7822194189957278826520) (lf 11879456905) (lf 11879456905)) (node (lf 136902151184537) (lf 12885770304) (lf 136902151184537) (lf 136902151184537)) (node (lf 6510321749) (lf 1103512760522489876) (lf 6510321749) (lf 6510321749)) (node (lf 3326231) (lf 7010501415318493364236) (lf 3326231) (lf 3326231))) (node (node (lf 761883) (lf 1026915279751708712) (lf 761883) (lf 761883)) (node (lf 97926681079912863791333380) (lf 8265123235300205346880) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61029808365607) (lf 1130500274633703462) (lf 61029808365607) (lf 61029808365607)) (node (lf 3490125) (lf 6272631660065350516762) (lf 3490125) (lf 3490125))) (node (node (lf 30239724216359) (lf 136347495776296) (lf 30239724216359) (lf 30239724216359)) (node (lf 927853687049044106) (lf 981901274113589332) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 13503584176538181550126) (lf 1130525565012131902) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3391869) (lf 108857557385286) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1597573) (lf 1008889888475185176) (lf 1597573) (lf 1597573)) (node (lf 1333091880732508196) (lf 136350985551916) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 1062962225558880396) (lf 1026940570264436826) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2056437) (lf 138002265997386) (lf 2056437) (lf 2056437))) (node (node (lf 5167751181) (lf 1026930675263766600) (lf 5167751181) (lf 5167751181)) (node (lf 11215841098488869093392) (lf 8486403093894271664182) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 135254830104774) (lf 1130496974353940492) (lf 135254830104774) (lf 135254830104774)) (node (lf 14093884496544902398014) (lf 1071957875511640072) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 172037) (lf 7379562404179991855128) (lf 172037) (lf 172037)) (node (lf 105565935485086) (lf 119860995244116) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101321435) (lf 134706147213334) (lf 15101321435) (lf 15101321435)) (node (lf 3309867) (lf 7231817312605183361044) (lf 3309867) (lf 3309867))) (node (node (lf 532511) (lf 15033172008) (lf 532511) (lf 532511)) (node (lf 8412670172896167501956) (lf 9150503904843137646664) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 16711999717) (lf 1130511270018580522) (lf 16711999717) (lf 16711999717)) (node (lf 3490139) (lf 882795692287361060) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2483134469) (lf 136348770959400) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131661) (lf 8486421102795223040044) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966972619) (lf 1117018059967381604) (lf 14966972619) (lf 14966972619)) (node (lf 2007269) (lf 6493884492663606050824) (lf 2007269) (lf 2007269))) (node (node (lf 1187979) (lf 1117009265149542484) (lf 1187979) (lf 1187979)) (node (lf 100067571941522) (lf 954863183674900534) (lf 100067571941522) (lf 100067571941522)) (node (lf 12691792317210304249880) (lf 1103512759985618956) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3318163) (lf 666609712141336588) (lf 3318163) (lf 3318163))) (node (node (lf 1677910037) (lf 8412634115505134338072) (lf 1677910037) (lf 1677910037)) (node (lf 1153027620231119024) (lf 15033417824) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 140752589668572) (lf 134700509888538) (lf 140752589668572) (lf 140752589668572)) (node (lf 3424567) (lf 765693306419363860) (lf 3424567) (lf 3424567))) (node (node (lf 12013838499) (lf 109958276907048) (lf 12013838499) (lf 12013838499)) (node (lf 48933166964805) (lf 1035937873914544200) (lf 48933166964805) (lf 48933166964805)) (node (lf 58830516477995) (lf 1130514568956166192) (lf 58830516477995) (lf 58830516477995)) (node (lf 3359079) (lf 7305793449980110340134) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1105927) (lf 1035927978913873974) (lf 1105927) (lf 1105927)) (node (lf 8707709976289488486564) (lf 9150593961442522431532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5704933395) (lf 1130496974085505032) (lf 5704933395) (lf 5704933395)) (node (lf 25233924214) (lf 101164196741128) (lf 25233924214) (lf 25233924214))) (node (node (lf 1140957193) (lf 8456585227) (lf 1140957193) (lf 1140957193)) (node (lf 101717107957927) (lf 1026920779055136822) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610245066907) (lf 1130507970007253012) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326221) (lf 765688905285681164) (lf 3326221) (lf 3326221))) (node (node (lf 101165338624136) (lf 8486529178191163850776) (lf 101165338624136) (lf 101165338624136)) (node (lf 15235342531) (lf 900825487046672448) (lf 15235342531) (lf 15235342531)) (node (lf 59930162274341) (lf 1130512369127571492) (lf 59930162274341) (lf 59930162274341)) (node (lf 3211591) (lf 792723697592205334) (lf 3211591) (lf 3211591))) (node (node (lf 6778298373) (lf 1008926169741606952) (lf 6778298373) (lf 6778298373)) (node (lf 50032947060803) (lf 8412724216084984234060) (lf 50032947060803) (lf 50032947060803)) (node (lf 15906676941) (lf 16845832280) (lf 15906676941) (lf 15906676941)) (node (lf 3391859) (lf 909834889216999492) (lf 3391859) (lf 3391859)))) (node (node (node (lf 684626317392527492) (lf 15301640203) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 11879702699) (lf 125356540198966) (lf 11879702699) (lf 11879702699)) (node (lf 51133264076821) (lf 137997836812296) (lf 51133264076821) (lf 51133264076821)) (node (lf 2105589) (lf 7231871349203642138632) (lf 2105589) (lf 2105589))) (node (node (lf 1812111379) (lf 7527091320773662916632) (lf 1812111379) (lf 1812111379)) (node (lf 1116998273120780440) (lf 116561655005256) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 761941) (lf 137999715434518) (lf 761941) (lf 761941)) (node (lf 3178785) (lf 765688908372852748) (lf 3178785) (lf 3178785))) (node (node (lf 1279072873453092876) (lf 12214255656) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 117111747289283) (lf 8412724209487914467392) (lf 117111747289283) (lf 117111747289283)) (node (lf 13208400242012121219142) (lf 1103489671985922086) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3260753) (lf 855785094605422618) (lf 3260753) (lf 3260753))) (node (node (lf 56628540203047) (lf 7527091331768779194412) (lf 56628540203047) (lf 56628540203047)) (node (lf 1679437) (lf 9150593983432754987092) (lf 1679437) (lf 1679437)) (node (lf 1958065) (lf 1103492972534120516) (lf 1958065) (lf 1958065)) (lf 3506557))))))
set_option maxRecDepth 524288 in
private def p37619 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x65c6908d4502061aec86dd0db06351aee034806505920804387807f0d7604f43798132a22b0a0c319862721e30c8c18f90e5865e0baa864d08f1ae2364c0d8910501261b1411d867d0cf20a4c12f8289047200b48758d45011a432407690a4a1930a2488280930472008c85b8427215e036c0cd8e34a14b09b403280bd217a1b9419286b706361c341648200a11f441485b86c50476094c12b80531b66372c047826b214a033c0c0819b032e38d46908d45215e018c07680bd0dca1adc386908f1b26432485e90bf064a0b2418d50c98436321c03f813d21e1429688286c504ae19f433b90a5051a0c8c18f82e10681429688286c504ae372c8528c8704a636cc6c98065222a09ac047823b2182439418d8325219121364268708a14b44148628d4500a642dc8525115a18a351488286c504ae372c02990b7211e364c10d8c87214b379c034807f02a64292847c06b051a06ec847820ca227062c09951118376020c107910f8b4207b2886c6af0dda04d2872d1050d8a095c6e5821b04a636cc0da826b05924394690510b8536412c10051098fe21c22883c06900fd44166609107032e4412883c6c522060a0c86d831ea20b05d46a251038cfa19e41318267012e0a2488050b78d8a19f433c80bf0186031418f82ab216e098c1339101837a08e285bc6c50186031418f82ab1b960c9485180c7017e08ec33e86770cde028c07983f91c5a0d046438e2321820b8403080911b2609b410d90b6a1ff1fc43ae50fd8856019c0c790fb817a1b9487cc6b70ec20e9287bc7f30dc51b163628de6a1e3040c03190f0a1d342e437f50b3a16605d40498cc0a15718cc313806b05d642aa362d0e90d8a372c197831f21db030c15946c583e236cc362823d1ae208fc6608053012609ac33790c121da321c05380c3214605b416482e11a8a34846c9810321c306d487050f5820643ce05e90f18dca43be35b86f1026943b6029809301e6029a875c197213143a636281f11b66031406582831b9608f411f8d711982439e02980a6a1cb019410087090d5e1b3407490c121c205140018074a1c7054c03f50e180ca051410d81330402437e37987d50e1d43560998075216b1bb4426c7f10d991b1686a8de7065e372c42689690d8a07a46b882171b2642d41708322a1ab213485a831e909b435442650b592d21b1414682831b26372c10b81e91ae12136337884d0186065c85a50dd900a1f7286dc32f1bcd07c604b81f0a1b303bc7165031813240c286bc6bf0e21435633786310c4e066c0cb8e351a8a132c71190d3a0a212a2868c0ed0179433e024807ea19b201c865c7f90f91432685b8e2ca18f1c4405e86bf0dd107c6144823483d307a400e81f0a18b19bc861c09502d943060c28d20a17f06d410050bd853642ee05e872721731fc437050b78cde03c414d87270d5e1b8405e8429085642b285acd45216705cc0ba8cf9198242c602880a6a15f19bc21b8433215b385c8288e22a157033c0688322a1530c8c0cd90a78c62406a852c17319f1428e06190a1818a0c8a84fc06b213b0a3484dc1bb041942560348084a0f70d0418f4a718c8a41ec34e46c5a12a16a43628a6c94d3007c01881e68d8b42542d58e33146629c42ce8a690c96152c84d88090d8a1f0c2bf83c31c59426e5388667060e1a72365c8030d961fd63fa8674a13319bc84bc09502e142561838a218cce400c510509387421292801c6452005424631886270772110c251508f85c2379a846c6450cbd0c76318862709490c6e18e80d50635422e14885fb01ae0c7a833c4f120cd422632c82f105760ba23a1c641070a143424846c98d921d0a843c6410cc91b1e0e281c70c75198624387910cc21b1c3f6507ba0f6200a842c6470cb9420e3229070a1031f9483fc7f90e6141f63f386c50e9e0ca283dc6cb0fc6198283cc11505850bce329863d0d4a0bcc33250778c8a198283ad035006541ce326869e8e77201439d50718cd21a7a837c6490cbd40de40188050e5d1cce1618675206e1cca836c46f0c821414249906b822a41a615b82c2a0cf11742435065856e07ec16b478d8fd21e323cdc8050f35418e3f48732a0c30ac415480daa0bf00b4017855884630a24118505d850e08ca82dc5370fce1fa43d650598c9a0c2c16b5057803600bc1cb505580d203dc03f50538606284a80ec35b2039414604c843d06b60ff2827c127005a07b2826c29f20971c243f88726a093030c063852aa08f0c0c349504580da19541dc50438ec641063ea86f2a07f0ee42c7c5870b1e18ea81ec0cd01a600ca81dc569207319d43db90378fd21fea81ac1bf038218ea250c655094201b421e83b8a06702646419031887e0ff2817c44701b540b62858420a05718a431a84a2a05310a422a47a18fe21e82813c50b0849409603480f70105408e03483d9010540863ae901f8fe21de280ec099087a0fd280dc6270945129e253862b0941406663b84cb1905405e33a83290fee1fe43a6501589e619b41f085cf2027133c33a879b202320143fa500f851608d22e2c66d0b9e0f842e2500d8cbe158c805c7e50f6b1fe43da47238cea1c8c3ed87fca01318c431185e3200f142c34950058cda13cc1f084d4a007197c34e90018fc63ffe402880282d704440b54ffd8c921982236c46b08da00ca7fdc60d058108560e182870429) (ReplayFast.packedGroup 6 0x44fa411d199052203b48d2826d03e601940f8866f005a009c01788230186035c2fd83fd0aea065c053912703ce4624887866f12e625e485d83e322bd208e0178027005a466414880ed234a09b40f9806503e219bc18f832503ce46244b98979104642f421383e30bf60ff42ba915f1b4946963378181218646828d1c6790c0946860c2818319f5467e0c28d02a237446c8cd519d8266040c07e8cc8a3370194373870f017a17bc10451998526464a8cbc22921ef02f487b87188e2f1fc438b51938cf219dc30246b78cde36948288da08d5f019413880bd0dca1adc38686e10d5e1c9c8c95195812e0a2411a8239047606bc8525193a17e0b2418d8325054546460da857b041145068a090bea31f1f84386518d9a06335462f918b828204ca8c4c2170436315a8c3c17319a9461638091838fc21b428bbc66f18ee4144639516b80ca086c8b5511982e63342044c6b3011203b4680818522ed0226044808d011e349c6b98197223145de3598d0100c61b148be8271017a1b9435b86f122ee051c6c75177a2ee46060318134a2ff16f46c3517d8cde10d421c917b9b0e41446c1513d80c644f28bbc0fb020645da8bcc355084945de8758d26a2eb035c19151738cde45c68288e10a2df0b048b6d0810cbd45ae01c80748e631cc416051699b0e15ec70646db8fe61b6a85dd0bb053d459e16490bea02319bc6938d3b0af6414469b46cb8c3619d480887dc8d3f1b2c34f51658d96420a86ec5630c3643743d951638fe61c628a0d1410e194586032913ea2bf361c63b913f01d241328aec6e10fe21b628adc055015544ce0499132a2b300dc35f807904061b3400986af0eba0e9a8abc43508723832898c7670d8702f436186ea8d7f1c2438886af0d7e1b343b29130a2ab1b9405e5153817a1b8437286af0d6e1b343b09131a26201e28a8c7e10ec1453e38887a70ec94536396829ea29701940338d82a29306bc11c513f836a080a89cc57b224544a633e86770c66189c17583410635448e1a583aca23342641449105805a08e2868c66f086a10e4847cdbf20a236ea66dd0511c291ace847910303e21b143598cdb1b3136d6378813299b71b1484786b3051a01ac33e8677011e36d41a0831b063e0b2406181810336065c6849129227204f409f807f0096336a6f3c075000604ca6dac6c5211e36d4359d10303e20a34035866f05c20c6c8518323041a0c9406480d70302066c0cb801d006206bc0dd83fd220a1acc695817519411ace0319127221e379c359823d047e32626f3c27100c6358c69d8e211bce03b421d90d121ea04fc675510f993e05d46945105819207c48828d02a11f0a3403591190376448c88c828d0d8a19f433b908f221e06040cd819706820c6c164913ea28f450c05e511fa23e02f28a2c7e10de144fe0499117224e36d489f805300d601fc09e912984e234246968063020603b4099912922871bc48a0c7e10dc944fe8938d092273319c031827101d234b489481450206447e373911ba08204ca887c28d211e44640dd80530126445c03586c5063e036c19290c5223608ec893820f227236d40dd806b221e447c684513d817a1b9435b86f10275447e031842704e2447c89dc0bd0dd20a84396c6bf0e5944e6684818b1a5944de89a8d43032633ea89ac18b031e3472898c007074d443e8878082a24f02340478d28a23f03c40748c7aa23706ec02981e6a2330a34049911700d61b1488c831f06460c94170908f01b6431488d911f1b3234246da8d2d04ee062c046842700c642f40788ddaa23f36d488f8d52a243024c858511f847a366288ec7f10dd9446e146832305c24474024911aa233447c33e8679051a024c88b825f00d61b1406181810336065c890808f04ee44c4893820d05c24464899c049014d44c60358d4f19fe34946b680ed087643d409e813f028a333462b805100fd449e362828d0126445c88f912104ee023c0cb819b0302030c8938d2b1a0e372421d912f18c6012489890f501de370a87ac06321e944c6035813d00fd44be031803b01ce0514896c075225702f485cd0b90d99449e362828d0126445c88f912103360604035823d224603b413b808f224e1c9c35786e1225334246f18063087602f2893c277053d4496146806b22470b841065121851a01ac10682e11b31447e33e8679051a024c88b825f003a447406180a6a1a3087411e86b31bae438c63b46b384ee023c21a85bd04521c6435986e321a1447633e8679051a024c88b825f06460b8484780a6a237354c88ccdb5043a319a882c02d21d600c433780d703360ff46838cff19f6344c68e823d0b7a132c52c508f8cfa19dc061907a9ab7356c62b83c11abd379e13b808f1b7e358c710823d01da10ec85e46c58cfa19e436291050126423c35d828d1bce097c88bc1c30471379e35d90b71bcd436e2ba83aca16f0cbc170831a8d77423c6b89105216e18c43138d930d76086464380690092020c860c3d709491aee86086baa193412c14d46bba11e35c46c981b100ca441404990b70d8a43246e5828304a236cc04782730d76436c191831f05920cbc100870d0fc242ac37280db084e02f286dc6c5220a09446d98273011e01940cd8e35215e02f437286b70e1a42fc16490da8d77364c36291052192372c1288db304e6423c6b881b1216e039c6438049222a)) (q (ReplayFast.packedGroup 6 0x4d290bc4330179469606491a4a42b36dc1678d06a42709cc0da808f0dce1c3c05e82090aea17a42fd90af1c69484614191aca41f05246ef471f8f4e1c7a6a7cd4f1b2a440604b9100a3e706f48f9520d87fa36fa3adc7e10eb5482e0de8262a4131d2c3b3520384d2481c6b982772405481e0498251046948168be92038bfe364a900d15d017947fe3f991fd8dc602f280fc0bd203e11428fdc0bd08ae407e80f86e0a3f3025c8ee51f781ea0aca8fac17523be32928f9c097049a08da892c1bb224933ce68d8cf2a3e305d464e51ed82ea32428f5d1830db947360818132a13701ac84d51c5832e0a0c18f519d805a05ba88cc08f044d1cc63fc8730a22f09fc11c416d810a01bc0b691a902ad427688c85fa999303ec0b7416d810a24640a5814523523312042c16d010a314c8f58cfa810b05b488b909d199219dc33c8069009601fc06280850c0905b64d2816d213a332488b813d1a560b2467d91a100c604e437687f10d9a4714629821d043634946938057037635040f6919d0ae200f469951c582a634b288bd09d199205b433d866f0c66189c33b8631222e01a402580f7010601fc0a982e9239a0c5c8e28d43094a0ec48e5511798a6445c8d991eca3df1d841d351eda22e05b4319862719f60ba417891eb828a24628f3c2ad03cd47863a586dea3731b343f886ed0271445e6a091cd222e46e28e6c6270c620a0c8e6831ea37335048dc80610502479c8f091eb00ee052467d51eb8da21f843be85ff1a7a351421791e98a6a115a8f3c037007632548f2cd2523c703d412b82b2a3c303ac69e519d81d201dc88bc3cf1a7942768d091e11a560454696816d213a0bc451091df1a4a03d4049813d0592479469791b9050233ec88b82b300c64674694912704761bcc13a81b30faa478a8f2d1e11a560454696816d213a0bc451091df1a4a03d409e82c905c20a0c6938cfb056601940d8919d047609443798d29224e1f5413991e38e3a08a28f0c0ed0cf604540b6909d1a5a0bc409e82c90c3e18c451080930926478419381a9033e34bc1708d2719f6055c032919d00d2012407986ed010602a43f883bb07fe34f43bc8458a3c304845b851df812603d412b90e68d871b0c3c151dd83860a1c11c51db8fca42328ecc1190242252a858c66f012a42c28ebc7a70d794756140820ca3a7197c8e8c6750fca1fe43fb47158fb61c528dfc593095144a631390e38c62127a85cc0bd217201da68dc14702a2313a679cd1b028a31fa411d16d058505b66798cfb19e6223441191b115ee0c1c33e866f0cee05b40b780c30036042419e8cc502f6324415680a699e7438c33b867d104646c457b830719e62234541833d059e22244d2867b0c3e18c46938cc90502426c1068d251442048400e81db01ea2c945a180a9071a125a679ccf3104646c457b83070cfa19dc8948b4f05ee0cea894c82315060b345a890790e721d4c3f7908ca1370a0484d4cf3923233cc0a38d4099e722343379129213a24640a38cf2a13b246433d861f0c62045408e909c9047208c69790e38cde2234858c16d203718c40cc901a904726944468889104646fc33d861f0c623324090909d89262c92411c67d0cf242c469691cf1a56427469281d5042e208c693825f051a445a84ed0b1239e34ac851909d00ae349c10d90e318a5473e197831aa39b066c25150efa1de1c6a8e5c5430a5547260448d76a38f164c109479d8ff21e728dfc66f237d471631386312387144425147e78fd21f9a8e0c6e9017946fe0cb816c8f171fe43c551bd87fa37ba8ddc2391b3546c68d88b50a373349c69786330c4e33ec8dbc2ef236b0b3c54151b3865e34b28d8c30b150546be6f784351bf146ae04a91aaa35b065c19151ab846e08d401680d5213146a604a91a58cde44a28ccc0950cde00e466f9129821205ba401c8051006420a83dcd290b7a34ea66ad19910460a4c33e86770522335483d50eba032314a66ac29110460a4c313863101ae066c2fd911922513336135826d1ae5208e149882301120a4466a896921d633348d282e11a02021462d814511e502160258084a34b208c149808919aa25a48758291234207c4893866f06360c8c19280d7033617ec2c68d011ae603b46c8806304d644ec8bdc437086645ea666c2910c4e18c4666806b05c20c8c109819b2233165c25450eb85260224148819721d60c8c016801b05c2021462d81e7043a3522887c0f3226542c608490ea99ab0a4c4118089052246ac06b8197033617ec66a90a5216205d42c68d26a163163464e50a5818603248584cd58c4e18c42548597199b44646934a21944232340b98c94944305ec0ba8cc8904746644118ccd0bca0c1c5108a1e999b0bdc17a831a9047208c8d29199052207c433d861f0c62021400d804b009a013c875849701da23cc6669127042e3352666cccd027e33fa66ac1f1214a25c408d8cd4810b01a403f8085018e16942fd4823a34a46640f880ed1046006c87591272352443c852821b2312014c02b8c4702f6312a8d4d199052246a2411d1990522208c8d4d1a923570c8c178831ea3530a44313863101ae066c2fd91a78b1612a2411c1f1104643ac893919901da469488790a50436313c479814718fd457e2fd84272275443e62f8d030436051447250a5852209b403281b5214a109c2fd8575209a) (q (ReplayFast.packedGroup 6 0xb3c697808d215e37c48bd8035006e00ec01e8ca71aae37a405491df082648546f7821b04da10a4895807aa2f707cc6978103028a039c0c0806100ee443688686cca2f3035406481af036a46ea857cdf11bcf0f3c6fa4cc9864a3284164831b1afa0c2c33d86770352150c59f4ca1864a051407381f3030201841028d27011a473437686f30fe21f5436686e7194202f46648d49007601d410e8d77240647c2664c0e7018603240308cc900ea00d401b8c9d23be029c6bb8253199933260f98d27052a35dc8ef91f0994345ec6c8819b1afa0c9c9028d76840b07cc0c080d7019219ec33786791992434c6508d2b02da081469291f30bfe35148bc907a840b051407381f30302035c06a8061043206c486a8de704f61e9c6a28711040932860c090d3199205140738061011a473437686f30fe21f5436686e70e1e42bc6508d4f006e086403a50d3828a039c10d826d21a942be03081450302473437987d50e1e1bb43f886cd1992039c06b80d5215e434c86a807504f6001401d90d1040b08148cdc5750bf5434e07380610432466c869827b0bfe43428cdc0d5019206bc11c8175193d434e373808d030202f438780d701aa08242ba85fb21a217a48cd8b50a1a336cc8f98d70a15f01840a28181239a1bcc3ea871d011a030c06a81b504e60acc84ec23b044d33260a280e70302030c06a8061199202348e686ed0de61fc43ea86cd0dce1c3c38e909d043608646a792070566478c11d8d4b036a09cc2ff8229017a08242f48d709a9f060406b80d51a9e06d413980bd041243442ba85fb1b9542760a280e70302035c06a806121aa01d4136827304f6001401d8d4f040a481c2ba85fb1b6533260a280e703e6060406a8cc921aa09b41398d2b240e34a2664c1f301aa086c10c91e51a5507ce06a80c90cde06640f98cc9233a3642664c19923f23324869909d0876469485750d38cde189c318808f0122434c6d2509da3f206640cb818100c246fc6cd80e7213a46a405e509da3f2035c06a86270c6209f484e8db2a35346ac0a291a8a37f46ac0a280e7237e46ac0cb818101ae035406780c900c219bc0b7802d005e03ec1fe81330de61f543738763017a09d413b820f1bde37e42ba8597224637aa916c27504d636da8d4d1bf2356060403086e50fc21bc409c4cc9a3f246fc8d58199032e06040308df71b5e039c0478275235202f437287e10de233228d4c19901ae0324337922b23523882915c0d701aa10c421a8e151c6a48962cb85faa37f46fc0cc82c903e636448fc8daf02c205b406b80d5019e0324337820d006246941fe8e350b7a38828dfc1f301aa032433791bf233b48948ce8d72a44b07cc8bd81971afa039c0b0816d0302035c06a8061011e09d405e86e50fc21d849128d870b7a364c2fd85752246162c6c1522583e645ec06b80c900c219bc82883fd1b060d0c1aa83a5078236028bdc66f22f5486e13e8db2a4330c9c1514d5b81ae0324030806f0cde358c82883fd1abe0d0c1aa8d5b074946fe164819901aa033c3138631237e084a909c575041d46e62998456a35707cc68091f91a0605840b680d7019219bc8d28d210b7a344c8d4c3fd005e05ba8d2c0d701aa45262c685fa83e7032433791ab03e646a490d8c9090ab035406490bf0402452468141f3832e46ac685827901ce4694319862703e60bbc030867d0cee0cf4683821b064e215490c51ab81ce46ac8d2816102da06640c080d701aa01848dc821b0432484c6a751b9a34a06048dc8279028a43560308de70f4e1c44100800f000a43528d5d1a50332060406a80c900c246ac8dc827901ce48940a28de70f4e1c4485f8201229236ba6f3c0610daa1bd46f35225a35646e413c91a50302035c06a8061245a1f54373870f0402081c0058575017a17ec910c43b215d46e68d28197030201848cc80e7028a46e403a51ab82c205b40cb8219235648849128d56a427484c3ea922aa44f19bc53d522180c20864073816102da035406b8181033246940cb86330c4e07cc1779227244148b68d2922b8de60604914c061028a04e2910c67b0cee48b433d86771ada17fc6b8922b1acd46ae10c80e7234a065c319862703e60bbc9109229245e352c15691aaa45f066433d8677245b47cc6d785ff1b6636a4915c53f0d3214cc56c5229a34a05840b681990302035c06a8061244f484c3ea86f31993060406480610cde05146645221a34a05840b68199032e060406b80d5019201843378d5701ce05148f98d9b24261f543798cc9999204ca8d2c16102da06640cb818100c2488416791a51bee086c10c81f701ce05146db8d5723e6366c0479225064a17fc6fc8df1087614cc874c0bd21d206b2912d1f31b36035c06a80c90cf619bc33c91e30bfe37e42de8def22f30fe48bc83fca443065c030867d0cee342c073827924420cf490a821b064e219490cc1971a160c9c0cc8d1d24320604911c0bd0dc21fc439382a2a44346a464880c90cde486e90d816ea43f0c9490ec23b0565486e084817b198946a60cc8d1d2432065c685827901ce060403080d5243602f437087f10d9a46a46628039029601d410c91df19fd486e047808b1a06481c64852198cde10cc21b8d1320a2343a8d2c19700c20b3c8cc80e7028a01d436687f10dda46928ced19d047146960cb8145030201848d28cdf01fa) (ReplayFast.packedGroup 6 0x2f437187f30e32479437287e1247e05d40b286f1248a05cc9218cc4a48b07cc04491f9224e06049218d03192233fc852909d83664272921c0612483051409a4cab811247e48d2921b241a47940f991270302030c06a80cf00b2014464f921f195548fe04481f301aa033c0dd91df041e288402b923d8b3a07b291dc1f3011247e4893920d030201848d2921b017a1b9c3ea87470dca1f843b091e50186035406783a70aea48e610982b305920c94187521f80c202f437387d50e8e1b943f087610dc61fcc38c83c1068a0e9c2ba820f042606bc1648227243e0c3a91bc08923f207cc91ac16d246741ec6a243ed8b7a0fb290dc275243548c6288922f874244a2913c6e50fc21d841a1803100c20f0490983a6a44705d465e520da34a481621c842b1c5947ee29991faa40742dc6f141b9a3061df20dbc1b9036e175c36551f584ea0044009816707ca08b28a9c06122a50b4e89883aa859b0b4c16686caa3df414471051bd811247e46cd81f3224e035c06480610cde00ec0d9801504520d0c2de91bc9b6b1f846da51e58cee19e48d28604a37f05148e65157a2ae385c2188e22a377018401d821d00ea1b443f0872b053e486411e8d9aa3571b8405e4a0f864e283a8d4c59d03d146968d28088a34f48b41378d9aa2f702f485d86e10fe21c9c90c8d9b047a355a886d1271a5206d418850ef8b1636ea873c5ff1a55434e869827b04fa35f2869cd9304f237e266dccdb1c4142be11d829e99431b3465050a7a40e05d46594d5382ea329a42ac1a9167d16ee33786670d322cd41898b510996132426185bb0b6a361c3a2c2d105961b2a2f4c5bd1661022604490a68623431c1014089811218cc313819b05de3404188821b1a0e17fc69085e903f62a1c2f38a828bd3022468083110436341c2ff81f319f6066c685821919fe47cc6818709011a09e4073818100c221542f4874516992156690866f0c5e189c1168b490e32166c3f990510dc6344c21a80bc8e8b022468083110436341c2ff8d2103e633ec0cd8d0b043233fc8f98d03011a09e4073818101ae0324030866f0b7a17b468980bd20a20ff43728d171a1e0d0c3f083c523dd17a6337862f0c4e34842cd85bd20a2344a188c0891a02066c68586330c4e0bbc1888327236207dc68390d30e1207cc67d808d04f2039c0c080610bd21c443d386e9017a0f8c217843922e6344a2f4c27904020c2c4d443118112340438481f319f602340cd8d0b04f2039c0c080d701aa01843378311040615d42f485fb1a0e34842bd8d0f20a2344c21a80bd0dc61fcc38c90af1a0616f411645e98e1207cc67d808d01ce0604030867d0cee0a4c19e8af7199234842f48d528e13035406481af036a08e4681431180c202240cd8d0b1a02039c42a82790e121fc4393831105464852188c08901ce07cc67d808d1a02066c68582790302018438887a70dd202f438687e10e8a1c6c8578d03036a0c4411685ed21a717fc69050af83e633ec06a920723d9215613c818110aa412e8d4870c994b32941034d5384f6018407492229a9f08f465390e71aad332613680d701aa17ec2ba8203194b412c1514ca187720eec03c47df8ff21c063ef861a8a631c443d386f5027508160da909c83ef19bc913830b166907d63378aee8113328466481f5011207dc16491cf1af507de6508cc903ea066c6c881f31a4e0514073818100c2473437687f10dfe06b42998d8a811333240cd8ca103ea035c06a8d77011217ec3138631234d07d60cd814501ce07cc0c080d7019201843378205194a14c438087030fc21f5435a86d10de21b9c6a78075043607dc0fa8d2b1b92023408180bd002a10cc1a1920c9a9f05140c08061000604d2298cca5033605140738181035a14c437687f10e4e354c6a7826d0545354e0cd821b1a9f37242998dc28a6306040738145035a066c0f980611a9e350c2988d409a9f06040818134994b0814164814501ce07cc0c08061239e34b40818ca51aa644346684ca583e647d4696420583e606048698ca51a5634b41978204994b0604869814501ce018404691cd0dda1bcc0ba87f10faa081436686e70e1e33446a7832f194933460308219007601d2652cca523be354a664c14501ce07cc0c080611992334486990ef1a5e36dc8e686ed02ea1fc48578ca70d9a01dc8ef803b1aad43be0c08cc919a2434c650814501ce018413c90ef22f6473437891a98fc21d14187517b83e603540648235224e0604030816d1a5634a40da85ff1a7a351421785bd017a4044372918f041143be6688cc90cfa19dc10282ad0679334666481f319420514073818101aa01846938d7d239a45ec3788c9d02e61f846688745214a46a46b98d4984ea0c3a664c1f30c66189c1778ca1028a039c0c080d500c233246938d7d011a040c8bd8c9d02e63344852823b235235cc13a91ab23be35240d990ef044d46ae0f98d271afa35cc13a823b1af602340c080610cfa19dc6bb833d05f646ac6c9917d227546ae06b80d50b4617ea8d4c23b00c2481c1298d771a9209bc10e803b053601d48ced1830e5545ee0f981751a4d33260f982cf1a5e023407381810186032403090af1be245ec01a8037007600f46538d571bd2029c05491df0476104c90a8def043609b421490bc9943051407381f30302030c0648061064a3284164831b1992)))) (q (q (ReplayFast.packedGroup 6 0x16742d281eb243e46ec909c3c50782380a8ddcb0d0a262c0a870d17b0bf643f485384cb031e022433d86771bde386c18f923f02064384855853f0a6621f2870c08906460b246df858d04d643846c350aba0c20cbc855517b8c4e18c422284a8a14f132c0c7808d011219bc85385fb22f602648d283fd1b52366c35b802506860c7c8308d5b1b2a1634666517b811237bc70d8da5063e03ac216809723ba08d46c382ad1b7e086c8ca50a7811a033421384411bde386c6d280eb23ba08e46c381bd1ac608648ca90a71b7d43f618380890cf619bc33c90fd044a09d4909809920a211041fc83fd0bf600c4012801f06860d5406d842501ba028c07a858d0b3a07ac8bd8d5f1a1e36ec0a291baa42743f413a84cb031e0234030923f1c3603ac21680bd0dc21b8c37287f10fe61f843bc87190ec21c3490985fb0aea492470692251b0e0b3c0da8208a427386c21680eb019a034c90950fd8996063c046866f21fa48dc04c8441004a0ff2507ccb304c608fc507517b831e023403084371ab6359c6c58dc3043245ea924c42d248b01841e283aaa427031c2228e0d078a484c9228226a48f00441d2521380c206bc00981b5074e484c6c352458cf619e411d9245014e02b402a841aa48b386c216867b0cf21084659809f163a144c22852378996063c04690fd234a352e6a586b6a1fb386c6d2842d012e477411c8cc5035e06f487e522b804a036a90fd1bd1abe36ec8f2c23d19a9469604b828b047200c4337844107f943f60308e0d1c36361c6b1844501d610b413c82190bf615d41884d4b886e132c04680890cf619bc33c8cc5013211041fc83fd00620d0c1aa84251a96356c6d4828b0471356e04680eb078a43f26a5c26904de036c11c80f51b2933160308da51c36039c04b91dd051608e41e28d87037a09e46b18cab817a086401d81f38dca460c03c419da44a3842044c0e7011207cc06b80d50cde32ac0ce8d3720a2489491b419da34a3314655866f033a2cd459885ed245533d670b91570dd710bc8b9419d99ea469406a80d7011232ac0ce819b214a33148f281f323f2449c0c080c300c219bc05e86e30fe61be438c876d0dd6356c8288d4b0206059a6a5cd0b1a2647d41f64cf5a34a035406b8089195606740cd90a523f233d46a5419d811247e40ce91a501aa035c65590a50d8a09dc8f2920da16e36620ced1a501124794655920d03e6067485b86c503e602248fc91270302018405e86e30fe61db4662866f248a491c828921f0022040c1f68d12a43f07cc90f8088a48f32ac6e95245811242ce8fc8d988dd742cc11d8167001e089a34ac6eb017906de27a86670b7a13348fa8b51045608b41f48695036d48fe68e84cb1a2548ee69084351a254296852827504ee37ac9128df8a14b47e46cd8da1244a486a662ccc5234a02248fc8cab19ea02ec0b291e503e6449c0c0817302ea48ac217843522e6344c6758cb323be42946b1823b0366089c38d87e10de2490a915d0ad085238b2913c7e10d6933d635b84351b65331667a819b011247e48d28cc5213b486c9224cc583e602248fc91271989356e0b9817519ce32bc8ef90a5213a357a6a5c1f3011247e4893818100c202f437287e10de232ac06a80cf1b42340c0a291cd0592471a67ac1f3011247e48938cab241a06040308d4b033a489c3628277017a1b8c3f987190cde356c67a8e149ab707cc04491f9224e4794655920d030201846a5819d244e1b1413b80bd0dca1f8437887610dc61fcc38c866f099648ac828817302ea33ac65991df1ab64292915c1650302490c6875227a3ca02240f9819d216e32ac06b80d5244a374a906c0d701aa19bc90692211c2a48ac8f7520da44a38542168e1099eb41440b981751c4233d465e85bd214a08ec11550ad8cde42b28dec66f1bd637dc82884cb1bdd352e35b84cb1b5d32ae0f9808923f2449c0c08061234a48346558d451a52352c13b80bc995732ac8d2808923f219bc8de8b31245e066c6cd8df9244e16f46f751bda41a46940b291bd033648fc91d52459b3609dc6fc523f811247e40f9818101ae0324030866f033a1b1413b8d031b5e132c9218da50de60ff43ea834306aa1d8c1d283c11b3d489e0f9808923f2449c906818100c232ac8d28df91b3609dc05e80d701aa033c064866f07fa489c1aa8de8a47746f48f28089216e48340f9921fa3f2449c0c08061017a1b943f086f1248634228deccab241a46948f281f3011247e4893818100c2366c6fc827702e605d405e8cdf194e1b8c8ef90a50fe6355c11d86b10e3246f228ec6990a39356e11d81f3011247e48938227045606cc6b885bd1ab532ae04491a503e647e4893920d0302018490d80bd1956352e90691a5011207cc06b80d5019e0324337923707fa489c1aa8d32995707cc04491f9224e48340c08061234a486c05e86e30fe61c6437c91e50186035406780c9247e32ac5109187243e059c00780ff044e339411d8055014d32ae91f81f3011247e4893920d030201848d2921b017a1b8c3f987190df2030c0648d4b02ce05d4008800f1956089c11d80a724760f1465b4d4b83e602248fc9127241a060403091a5243602f437087f10ef21b348f280c3019236a41e28175193e477c02880a91a960ffc01d8451034a01da91fc08923f207cc89391a524364834662c18100c2) (ReplayFast.packedGroup 6 0x1848688219036208041678d208493111c1248de3851e4522124c447031a17fc18982490dd2131c6b98dad1b2a340c0a4821b19430b3c86a46e98d5e38342148e108d5f10c42158e1a862709bc13c8d76849317fc223818d011a018405e86e50fc21d8438682490d5e3684189828b23351abe223818d011a131c266cd730482340a263c28b0b1617ea189c0611b0636846dd8097051608e410d81af040509262238061198a0d2c1d683a50aea0f1c2fd828b1b59090608182cf2279058e3378163048209248288e15098e378c1898df70306132671a86e904ee10e40468061036a13342bd917b06210c4e6f1808d031a464c337905122b638d470a843904ee018405e86e10fe21b943f08761099201ac37387d50e8e1b8c3f987190ef20a0471486af1ab615d41078213035e0b2411685e706251abe04c866f06863282264ce351c2a10e40308d910af60eaa263c163048238d4337824920a2385421c8099011a36bc8ee8d9104f615ec35784c71bee063426446af848236bc07486af04fe3722264c09923ba36448ad866f20a23854264915322f7086c6e4515b8cde41448ad8e14899319bc8288e15013209fc264915b878a38a2124c2410492378e0758e28934b15ec5a4457984fe481a124c163048238d47108435049237dc2638daf0b7a15e4374cd9124061aca2bcc241099a372410d89a4899b02241418de3063d131e046808900c2025c8ee82891b2208e4191827b035e06f41648d6d0432080438887a70dd2060c05e424982c6090471a8435011a01840c6827d017a1b8c3f986f90e321db412491f9036e36ba124c163048238d421a808d031a018413e80bd0dc61fcc38c8d91049236bc2de81b5045909261208d9102c638d421a808d031a018413e80bd098e13348ad8dc9043609222bbc57b0759092604b827d017a1b943f0870d0cce42ec11d8237035e06f418882011ada15e42bb82cb04921b2a8adc0970dc61fcc35886e10fe21b64120808d00c209fc9038235047232f411d81af006e44d62dd83df02c9438e05e86e10fe21de437287e10ec2026433783c508a60ffc1d2834307f5438601d8078a14f37ac18f832f1ba537e66be8df9063d40861aa80f50849381e91583fc9bf30cbc6bd4dcb8d8a37e2120c6270cde090482890e2995701846c98e171b96382c10d803d078201e2650c3fb07fe114a357c0e901be03ac6d48dc3240e32da2ddc0370141130e3d387d70bed09060b184cb1c4648840c7808d00c2386c075824104d202f437387d50e8e16ec6d284c31bde0a341418d871b7e086c35744c38cee19e426182810c09130e26584c31c4516ee33b867904fe1812120c4cb1c3603ac0b18e232442063c046808900c209042dd8da504ee02f437287e10de21d146f783230592429a3a2ce230d32386c33d86770a7e14cc59f45bb80c2025c8ee82391b0e008c01881af037a09ec6b180bd043200ec37083110fe215d465091688483132c70d80eb02c6388c910818f011a022403080d308920e841208da504ee02f437286e70fc21f5438687470b7646f4191831f05921d146c382e11bad1d1603090bf0436375c1978dbe8b77132c7118277031e1a6418982c9238e130e0c782770b75090606681630996388c910818f011a022403091dd0472361c0d781bd04f6358c05e82190dca1f84386820105920c8c91f82cf1bdd058e33784c302c60264828844107f20ff470a83ff06860d54703803d078238a4046806101d610ac1208269050a0a3c1488dc91b2237dc10d818d03e5090621580eb0bf615d422990211ab5058e2618e21098e133404680610cce38a4075842902c609a4142828f05220a2c6e48d911bee36bc10d81b5031a02f437186e50fe61f8438c870d217608b485f82410b7e1d120b1c4c31c4238a42148cab02c636bc0c185fb0aea130c710808922b637dc19190e1226a352e21480610696352a8adc5fb0aea10a4075808d00c209d405e86e30dca1fcc3f086f90e321d848fa8d5b226b162c70a4d5b80c2352e1e283a682c7130c71480eb011a0224030809723ba08d411c8d910476008c0de80db1ada0abc10c8dc904da058c85d4cab8986388471480cd018e111470a834b078a352c6fb8d5b1b5e44d4044831f078a130c71080eb011a0184655826b1b92378e1978de2995710a465550e1859201843b187d50de6429e8df923e9ab738a4075808d00c2477411c8d91035e06f46b68219007601e436687f10d5a05960b280149a97130c2228e15078a031c066842901d60234030818d099236bc13a8cab817a1b8437187f10fe61de438c845307fe0f8420084050456381c65e823b22b5132603091dd047236440de8279195635b2261d0a7052209a406c80cb099619bc26191bd1bde37c41fe83431ab5130e853828f050a09a406c80cb09861324265818f011a01843378d4b21c241441fc83fd07fe0d0c1aa917b1b16370c7088e03043603a421b803d078207ce0f980bca2f7063c046806101d610b46ad80bd1bfa1b841e590fd8fe21de422950e180c2199c70d8dbf1b0e03ac21681b5043602f418886e10dc61b943f887f30fc21c9c38c870d053e08b410085d10a961d126a5d0a705160344265818f1a95429e87e80890cf619bc33b8679214e45ec2fd90e1013241441fc83fd0062009400f835501b6109405180f50a7e)) (q (ReplayFast.packedGroup 6 0x15d46ed4e1f8cde37e604c83fc9bb70eac0b2c75d0fe21de422b413582c619dc33c84470c0a022406c813502c6110c8538163088e19dc33c86050112036409a81651be20c7c1978dda82cb058c22386770cf205943024dd7878a018470f4165826a058c21f8df902ca37bc85b8dd682cb37e409a8163088e372c0b28277078a109c06c80d3011a01841a585bd1c4e083c0d7822d21f21c6a713c3c50b4a2c2270fc34b074937e609a816302ca10fc06c80891bf237bc18f832f1bad37e60b184470c4e110c317859b026a372c06c80890b7a2d242bd8df882cb058c22386770cf2181409a816523f248346cd4165826a058c2238dcb087e110c21380d9019a023404480610c5e189c2cd8e1f162e05942bc8d7304f644e48cf913082cb060c0b24b178cf619e404d840508422c5a70fcda51bde08d4156831e962f2c6458e85e7162d059609a8163088e372c21f8427193e327413d8164826b039c09a4e03859e363e2de8a828d5f110c70846ad80d60a0406d42499b6615e466041b78df21c643b681b6826b058c09a83dd087e1abc12486ad22e636062178de321591ab604c866f02c610fc1fe835520a237f4044852b0a5a0fe41ff8d830d5a17fc6dd9173043600f403083cb00f21b443f0877d08b11ab6337905107ba42b42178e1084931abc0b18135087e092421c842b1c5a378c04c866f087e0ff41aa83430bfe02340308d8b1b86380c0da821b007a0f0403c86cd0fe21ab400a81031a2d1abe3378163011204d421f852b0a5a02641fe835506860fe41ff9051049209d40c6808d00c202f437086e50fe21f843bc87610d5e37f48b98cff87961142375c0990cde0ff41aa802507f219e414080db01ea409a357c06124260e9209ac163011204d435786eb195745ec7064c99851e4892375c1350d5e109c21a842907c63264716828f0dd5326618386330c4e32642ff8d21236e364a64cc3070cfa18cc313867705de46c419e8af68dd717ec2c58e10899b46140d64135849209d40c6808d00c202f437186e50fe61f8437c87190eda1bc426681b71a26040c09a81491c3d1336266824904ea02340c68061017a1b943f086f102c615f43e48de319fe1bac1208d128f9301846908103026a052471946eb8cde058c044857d0a5614b41248275011a063403080bd0dca1f8437886e30fe61c6437087f10ef233fc0da822d07c209048148d168b6b01842ba8311043643ba120c18d011a09022bec443088e385a266c24904ea02340c68061017a1b943f087610dc61fcc3b687190df2058c2888667099a06dc2da857d074916d61e38e1e8afb1c640468013069a08b427a85b5202506de13a818d011a06da266c163099a15f471184471bc515f61248275011a063403080bd0dca1f843b086e30fe61c6437c91f50dd60a3c64c44cd9956092413a808d031a018405e86e50fc21c3437187f30e32058c2888667099a361c6df81b5043608b4113913f0ba2152c2e0857d0f921fe4403869b135113361248275011a063403080bd0dca1f843b086e30fe61c6437c91f5099a0e941e38e268dd7092413a808d031a018405e86e50fc21d8437187f30e321be40b191f5099a1baa655ccab0bfe388a655c24904ea02340c68061017a1b943f087610dc61fcc38c86f902c647d426686eb050a32668a983a48dd701842bb83a5075a0f1c2ba85fb1c6515de2238e2c899b01842bb4249831a058c046824907ba133464c91a5240a1bac8564c9987ba1adc2158da8899b19bc21f809907fa0d541a1803120a20c1c03084cd23ba469411c90d304fe02f437086e50fe21f843668761195632646c78d82993301841d283ad078215ec6c044cd8cde022421f852b0a5a02641fe835506860fe41ff83dd0d6e367c64c83c10eba1fc43bc84511b5109260b18089049213348bd9156899b456c13e818d011a018405e86e50fc21bc426691f91b8f340c0818135029236b2683d1f90696326603083a5078e36b22bbc3c5074913368ad827d031a13340b2857702c6063413e808d00c202f437287e10de2326467fc0611a02040c9204c99812e09f403080bd0dca1f8437886e10fe21c9c1838c9901a2363c683821b19fe42bc11b4cff8dca1f8438686e10fe21b340308031035e06f410182010aea0b3c8488cff07764382683c061242a371c68381490271363e04b86e50fc21c3437087f10e4e09f40308dbb0436363c11d8237035e08041678d0e9b1f09f414f4c99812e022433d866f0cee08d411d91350dc21fc4393827d1b76086c14f457784fa02340c68061017a1b943f0870d0ec20e842bb8d8722d236fc10d820300260eb22bbc08d00c202f437287e10ec20d2c2bb83a5078e363a2bbc34b00c202f437287e10ec215da0b2c097011a018405e8163011209fc8f98579046a08e411d81af02ca45ec64c8e0ca2f719ec3378677226b110c8e54c998dc61fcc35886e10fe21b6404680611abe32bc01d913482cb023403080bd0dc61fcc3588c99007645ec6c3834b02c945ee030857b04320c4264cc6e30fe61ac404680611ac632641a5803702c9133613e808d031a133289cc0612271456e0b18249060e18cc3138db31c46025c8ee8d9322b60f8c17791b51a41456e6d9809723ba364c18390d3031a02341208d20a2a70f1c71951498dca1f843868db3012e47746c9830721a6) (q (ReplayFast.packedGroup 6 0x17a47104519811a018426481630502147485280bd23f204d433785ff0a32341a28ec16323f2023403083c50bfe42741f645198dce1f543d28511026a14648a944c982c60a048fc80890a3a0c8c85b81830592132468d8d090d891bb603086ec9a1302340308d9904ee02f437287e10de2342490791cc9a3711146e944c98a3a058c044828106460b240c191f9011a01841e28ca70d8a48c4264843f1a3609dc05e86e50fc21d8437883a500220d2c09d8d129a37058c85b90b2899313246d74ca78c62189c1d0844709511476653851d031a2b3c2218dea8a3b329c0b191f9118604d4337851d1a0f366c6f58dcb20a217a46f7451d82c647e4461909d011a018405e86e70faa1e9465381350cde382c28e8d0716622cd42de85e7165e164c70a843f1c19341e6d784431b41329e6538cf3831a062c6854ca782c647e4461909d026a023403080bd24621b8c3f9876d19e637dc6e5843f1bde0d2c6534cf382c647e4461909d011a018405e86e70faa1d1c37287e10ec21b8c3f987190df248c4063828100d604d467981670022003c6ad82270aea08ec91c4cf3a3f236bc21f86e50fc21d848fc8d071b492b3e0c6818f1bed1bfe33d86770a6614fc37f48c3888a111c89446ff8cde2caa376d1bf1a39081637287e10ec21b8c3f986f91a96356c88a8dee82c70224319862702c60812169c533118642aa102c2051be2081409a80890cde18cc313818d05a6109c37f852b0bfe14b46798cf520a20bbc91d81f70dda45f41678acf0bda2b2a376c06f0f9238cc3768d1b0fe243c2679c4391c591bfe33785ff244238d421c843523de45ca169c2d3040a36b40c6808d00c2022409a85ff21a602f437087f10dfe19bc295852d00de18cc31382ef19e607dc0d64dad826a19bc31786270886111c2bb86af1b16166c2bd8b2e85a706340468061040a17fc86980bd0dce1f543d28e2d1c52063409a851c840b0b4c102808d00c217fc8698dda9abf1d7c66dc7f30ed9081610282d3885610bc21485ff2159081616980890cf619bc33b820523951d9e04b827f01b50fae04c83f8840b0634169808d00c2110c223843f21a602f437287e10ec208146c18dd71b0d0816046818d00c202f437187f30eda1c6437087f10db210fc22180d9019a04d43b383c50afa383410283eb07ce16f40038d5e8ecf02340c68061017a1b8c3f9876d0e321be437087f10d9a110c21f813519b63834102876707cd336e046818d00c20fb605e86e50fc21d8437187f30df204d4923816685a704d404680610cde0b4c65e83ed1bee35f46f5818f20a237bc2ff90d31b9602f437086e30fe21fcc366876d194e379c8d84cbd8cde10b42148cda87db37f416981350bfe434c1f691728a331a64299851887db19bc828808d031a018405e86e30fe61db409a8cbd079e36b47188b3507da38ca718c6e70faa1e9437187f30eda063409a808d1c6245226d6c08d031a018405e86e30fe61be409a90f8997b19bc82886e30fe61db409a808d233e32f459a915307db0fb48c24cbd8cde414403686e70faa1e9437187f30eda063409a808d0112452465e86990a3214bc8db8daca33f1b843f887790d9a467a8dbc27f012e08d48dac2af01b537f61698135011a018433784271bfa37dc6f5818f20a211146f790d31b9602f437187f30df21db487c8ca68807100c3654ca787da0f9c6cd84050af2329a8d8c66f20a237bc030867b0cf20d0c003834700f237a410c8d5707a615c402d91df08420e628c2c6991c4138c633d866f0cf232f434c8519089a0f9c5ee86b70af2108265ece211b5e0f9c2bc8405197937f61698061026a37f4213808d031a434c05e8e0b230a1b9c3ea87a523620f3c0c684270a3a38c2705c6e30fe61c6437c818d011a42b48a491f50dc61fcc3b68427018e033409a808d215a0f9c1ff8401080a382c6608055015146c6337813507622c028cfc061000e01dc0d28456a30b04d48b9c66f1c2a385c8adc699166937f60c6842701b203340468441088a38346c18279017a1b8437187f10fe61b6437c87190eda08141f3800723ea357e6d08579046a32bc11d80a0840b09e406380cd011a0ffc20084051bfa32bc2bc80551b4208140554767831a0234030800723ea01e46d0821923e6357a169c08d00c210ac1e282d30bfe434c8ad8df7031e1d9a8adc2d30bfe434c1e2842b011a01840c68767817a1b943f087610ecd32766b985791939454e33b867b0a7e04d43378e35227314cc595476787420e941d583430696387c8b48e2285a70f14215808d00c21d9c6fb8d7d031e17fc6e590d30af60b4a662cca70af2366a3b3c42b07420234030818d0ece434c22480bd0dca1f843b086e10fe21de436680cd078a10ac030866f074a0d0c00383fb00ee0ffc0d284508ecf11040c680d9019a0f14215808d00c244d405e827504f233146b9834b0af208d41d28c9d04761d9c20291e10b7544d603086e30dca1fcc3f086f90ec20e9488ac18d026a023487cc01102cd04d60738134a1e31bfc0d650ef811244520b1c28321e104d60b18089026a438633790a78a56404e33d86770a85376e6858df50206062c0a490f2994b02240308291063e0c8c2fd8325059215d42c590ef1b06086c6524165878a10ac0308ddb052205941d283430696387c6f74e2787420c726edc42b0bf6) (ReplayFast.packedGroup 6 0x224030866f01d6100c0fb81630afa47e490d85b902e200b407d8109041e1abc1ee90510d6e343c673808f028202f48ea86e5059236d2357c593089115f620181f702c617fc86986ae83ef036406680ff02da02242be917b087e07dc2de8e0c8d5f03ac21380d9019a0224030866f0b7205c401680fb021208e40fa83dd20a21adc6c18d0f19ce023c1678141223d07d621380ff02da01840fa808f017a1b943f086f10d6616f46c38d130d5e33aa359c0611a4233e43578d9283eb109c06c80cd00c201bc0fa8d731a06024416780bd228646322dcc0eb084e036406680ff02da01843378d371a8a414483d8d3b23e615e411a80911a4a325411d80bd007610148ae80a08807036406980cd0bfe03fc0b680890cde16e40b8802d021208e490d8403041e15d4917843f0d660f14075842701b20334030810503ea344c675808f0072050485c440381b20334337808902e200b411c810901f603fc0b686330c4e0bbc917843f08061ace0c88d211a261a5e2de8d028807486c075842701fe05b403086970b7e023c05e86e50fc21bc420180610af6348467c86af859e462a34bc3a10c4e18bc2cd80eb084e03640668061020a388c6c381f51a2633ac0da808f059e050488d8ae28b7f36cc2bd8d728b7303ac21380ff02da01846a2827d0b7247e4893907b087e058c87145b981fe351413e83c501d6109c0b68d270af616fc83d843f0b7116fe07f806123e615e46928c95043245622dcc0ff1a8a349c2bd83a10c4e18bc2cd827d01d6109c03081631a861a6446d85b5817a1b943f087612489132613c8d72898f32648628d3687db03fc04480eb218a34f2102d0ff0d99067607f80890cde34bc6cd8095033907de07f80890cde34dc0ce8da083eb03fc044866f1a7636940ced10502e1058e0c881951a3904d605e90fd0dc1041603080912262352a07fc0e707da058c08280ff084e04d43378dc31bc606720b3c1f703e9059619381f4820f109c8d284c70dd103fe0b1813502ca03fc0b386b3020e19bc4ce416781fe0594082808905220c8c0b3826b0592023468b8103031644f20b3c0ff05220594082808906460b2418f832500c236a404b91dd03e208e46c5823b035e086c136910a81ff0fb40828183011a01840b28163040a47e48d380bd0dc61fcc38c86f90992041409a808d0cde21e40b3800f01fe089c11d823f047a33bc65b8d671bc6015c06380a6899347e46d44403a2fe364a1f6c16323250b4e0d78237047642ea102c165020a04d4337819d833a362a0b2c10502c6370a082c163026a19bc3198627020a109c05d842b085e10a48568d81194a059416990511bde08146c342d3885604d4337819d1b0508161778d13059e29ea0cec21b13390596337908e820b058c33b8679020a1812083c21b239104160b28089020a0a4419181071bc60b8468d410782c6041c0ce8ca5199a09b42638d82833b02241488323059202340308447088a360c70a821b04da063c8ca80bd22823682083cdbb088a131c64c8ca505a63652082c16502c604d404680610cde199c0ce820523f2378c8d38447088211145678e0d1c2a37ac6d080bd0dc62cc459a87f30b7216fc34b86f90e321db48fa816707ce041c0828402840b33cc0b2819d040a058c046806107da37ac6be84c7043609b46cd81b50b6a17ec06580c5217608ec11f8d4e87db05940ce85e502c604d404680610cde199c13780bd0dc61fcc37c8b31166a059c0078107020a0fb4597854b0c9615fc3ef87c087db162c2da8d82840b04d40468061019a03642238445159e360c6f58279043602f437086e50fe21f84393870d21760a8c11d81f7046a0b2485f8da0833b17940b18135011a018433786671b6e36ec0c69051088a131c6df8c991b2a35dc18981b516622cd42da80bd0b7e2cbc371864b0fe615fc37c87c102ce1fe408381050e0105960b186770cf2181426483c5026a19bc33385e502ca0c1c14885fb0b4a168c5d89003175d05962648de3011219bc0ce818d159e14ac2968164833b0f140ce808d00c2058c91683ec833b058c0ce8205062609b46be4205833a13241e2808d00c202f435791a50516466c10246af811a018405e86e30fe61be437087f10d9a04d46b9821b00f2000c0b3419d82c606746db44c982c619dc33c8ca70c090b4e1398d76833b0f140b1808d00c20c4c89a80bc82c702240b191f905020b4c21384c90d5e06749108135011217a48bd8cf48d5f13242138431086e19bc7148e1b0dd614aa264c4270cde10ac2178429197a42b42958c990dd63832169c18305a6058c14091f9011a02240308e2709920c8c16486ed033a1b143578da88ddb02340308da90dda1abe13b80bd0dca1f843788061237e345a264ce2705a6058c14091f9026a0234030851d033a429405e86e50fc21bc46f887c90cde132228ec6af0a3a1bb46f885e9195719bc8ad46ed9c5a14762228e108a3302f466d86e289932cd434c8e2c85a7060c2648163050247e4044867b0cde19dc28c832305920b4c6f186c5239602340308daf0dda09dc8a342d38a32058c0448281063e132409a867b0cde19dc288853f05a51466264816305020234030851d214a02f437287e10de214646f187c9a3f204d4044866f0bd214ac3e486eb1a0e2cc42de8caa9a0f01846e345e98cde38546d78e3520a2))))) (q (q (q (ReplayFast.packedGroup 6 0x5d462342d38cee19ec29f80890cde43ac641913918f50b463378a8314f60f8453b4249811a02748a585ff22ae09246f78d7d1b9637ac8bc834b0af6342c08182d30b7a366c66291f31aae00fc16842d38c4e35f42ff8dcb1bd615ec317859b1691092631385ff0c5e166c31982491b0e388c8b482ef1a260b3c5404249813a17fc86986270c5e166c8ab914b011a0604337863305de092404d85790992100c2638c9d1b1616f407782d31661100e6c7840288bf022422f8c5e8993455c0468d931a4238b4167810307fb03bc89e42498c4e18bc2cd867b0cf2108412491f10cf219ec210851d09920ff2124cd931a4238b466082cf080a29da04ec089013a025c13f82390492314c2bb809d049217fc6a28d271a7634bc2bc867b0c6618bc31386790b3634dc2bd82ef19f60b3c21083fc8493027404b827f047202241248c6b0aee02741128249198a47cc6ab803f1afa01942ff91af1b9637bc046809704fe08e40d78deb069615ec685810305a3005435887f30ebe448a124c08d0bfe027404b827f046a08ec2bc91f3031a0924168457781ee14c6011801d08930f5c04142d181120b4463b4249813a025c13f82390046092400e80f701b60ec404142d18112321c21a8c5b00ca0b42124c5ff21a602742bc86330c4e455c17782491b0e344c70d8cb301ca0902124c6790cf615e4210809704fe08d411d82390c4e18bc2cd914b035e089412484490a3a05d464e451d859e345c58b8c90889315e411283fd099232742248d8a87fb19bc1fe8ac8899315ec7088caf0893101455885e715690ff657083e1155d09260468d211c5a09248688e1702060d2c01f840501ca028400a92270db90b460448c5b18f6315c6238279007e10140728163a402028204ec09d0bfe33cc1fc409da24e19ec33786770bfe0fe4224831d013a37bc6e585bd05a2472c1d091bd07f90276319862705de058c04e8d871a26388c03281b502060b3c5438a830bce14c4104409d8c66189c17781630cde117c07b809d05a2132459881710b7a0b3c6c944c988be03dc04e866f214e0f92168c44305a10f96265923f059e364204ec66f10a2214c53d8a8307c605c42de83e50206364c0da824102761bcc3ea86b90e3a00541138035013a08ec0538cc0898f0b3c6878d2102e2269222fc08918b6313c7018c86889317fc1fc86330c4e0bbc0b18d9b1b4a35cc6818db3059e10d420182410112317c07b80690cf619e46d480e5193e0124224841b07aa020a224c049012603dc05444038c5e189c6d0859b0b7e2a021fecdf70cf619bc33b853f1be214cc60a41f79c6a19ec33b853f03ee38b21fcd23301090fb607780bc85a311241d082d11bde1d1471042d18cee19ec29f842702c60b446fb8d911c6a38a42f4806501de0b4e8ff81b685a3132c28e81f78cde44e20fac0ef1c3505b604480ef18f5058e0b1827504e635f20b1c4c91b3503fe29985168113022420191a081130224862808902c6039c168840303ea07dc337905102c603fc030862f0c4e349c69b8d2b043609b40b686c50b3610e42bd910d106e46520fac089218a058c0fa808905a30a3419182e101fe34b20fac0e703e90b2e8e290e5242107d604481f5218a058c0448269063e03fc693826d236634aa0fac40303ee03fc6958d3b1a4e07d42148d3c83eb086c07f8d3b0122058c0448061017a465437281f51a521f84148870d22ce0c8a0fbd0ef02c703fc0b184031a5d06762208de282c719bc0b19051063905b6337905101fe02240308441234a387c0178355213234cc6958d371a4e449c01e83c101d2086c03c86cd0fe21b8405e842b1a79058e0b6819d02da434c0b1840301fe35140fa8d2b1a76349c048843503ee064467d41f7843603a404b80ff00c202f437287e10e1a33ec16782d3040106768fc840303e905c634b8d2082db03fc04488c302da131c0b18089218a0c4c07f8d2b1a4e03a410d8cfb1a820644167814921a905b604490c5118603fc69d8de3069610c40b180ff1a5603a4693821b1a8201841e383a50eba1fc4366815100f5058e07f816d0112018433785ff02c634bc6858dcb012a05c48cc802f0212337c0a0819d011e09dc2de8def20a20ff46f58427087e0fb46f88df7078a064c85c419d82c6067413f8d9a82c717fc044867b0cde19e40b181f723f243140fa809907f20ff481086ac83ef058c07f80890cde07dc165809920a20ff469b802f02e10b2e0fb85ff02c6022486280ff011234dc0fa806d236d07de2ff90d302c603fc04480610cde07dc1ee809907f20ff41ff8031005e0d0c1aa90991a6635146939011007a0f0421c83ad0eba1d7c3b287f10fe61e9c3ab86b10e220ddc1ba911701fe05b42e6854700c2199c8938d29036a44fc8c8801504320b44165845f21b907de04485ff21a643140fb4403811243120fbc3a122ae03fc0308d451a4e34ec0fa857b069647cc1d68d250eca06c410c87a70e22080a0fac0ff2469058e2ff81f70806058c0fa91f92436034c8fc85770cde03340448171005a03ec21391d505920fb468b8da90afb023c89e457781fe34f20fac0ff03ee100c0b180d9019a17fc044866f21a648bc69e8171005a03ec084823922e20fb40fa440381b2033407f816d011219bc2bb843f1a7a386c0b885bd005a08e46d441f7884e036406980cd0bfe) (ReplayFast.packedGroup 6 0x66c06191a1013a02440448c5b1906317c2198273036a0acc11d822902ca1c620b8c08505060cbc18f80c3019e03240b8807f8af2445c00e822b062601fa115c0890806314a0b8c08502e20fe40428d7304f60fb20b8c08505060cbc18f80c3234208ac15981710336033c18783f98b7a0fb62ff86ba87cb19f433c8265009a4154189c15314410c3e0488d291b5e10cc18790cf02a6461a187c67d0cf2099464f804d20aa038409e90f4845702241154171810a0a0c197831f0336035c8d0809d0cde340467d87091a3a48fc219830f02e22cc2187ccfb0af247b20b8c0911a0605c413985fb1a2e15d407790c704110b4e00a91d70e210216042901b218a0212168c0fd027e04ca115cc5f0bfe16f46434227805e0e720fbc08918cd02f62d782fa813b018c0328d00810b02148fc809d1a760fe407f8d3708620d2c0fb91f9224e34bc0c380ff1a6e019c69482751a5603b405e86e50fc21d84193828f00d6089c0dd90db041d089e69580ff1a6e019c14791f91a52449c692823d0b1a457a0fbc09d010a47e42ff83f883eb06ec14781b780d616341074167885210d4716409d813a464c04280ff0639027604e8def010a47e46cd85ff1b9616f40448c6b01ee01ac33d86770cf237c46a9804901060f646fa8543083637a429a840117c5027604e81f7011231dc07b80850bfe388c8fc8da5031a427414091271c3607d421780bd02ce06da0fbc0631a2506de07b82810dc61b9c3f987d50e321d1c11382d12439059e8fc8da5011231dc03581af0366083c6b1804d05a502762ff808523f2449c0b3809d03ee02cc8fc909d050201ac33786270c6243642de8b31036e1fcc3e885f30aea083c2bb84a483ef47e40778da8813b02148fc9127013a17fc0b380f7031a427403581f704560c3c221844907ae164c00f83b8861f455c05e8067110e16f470b422b81ee0a0403586e30dce1fcc3ea87190e8e0b44159823b0456089c0d781b3041e0b4c02685bd1ae10b4607b818d050201ac19282ad061e48e416482d3003a4752124c3b3094907de8fc909d050201ac6d98da9086a07dc6d085770b26083a0fbc0f700ce0d2c05e86e50fc21d841d291f900d60eec1de8083009e367a0b3c18d23f24274044866f190e317c21a85bd1662221c0db81658fe61b8c0b680bc813b02746f78df7099637dc37f8df0820f02f437387d50f4a145a04ec085013a38843a286270c6203fc24f409d959e021414091f9224e17fc28e80f723f201ac04e804d2221027608380ef08520272083c1f71c51027633b867b0a7e486c04e81f71c6a36bc2de81b3110e43dc11640ff888a326204ec66f1ada132c89c408581fe34ec04e8d2f062634ac33e8677067a464c6978d27010a041c1f18164820f0244076818700ca02f437387d50e8e1b843f88727064e486489d823b020e34a404b900e820f02246298069047e0c3c64a81fb01e616fc57a40ff820e02746f791931afa059c07f418380d201340414167888e0224635806921c2035406185fb0b7e354a07fc183011a36dc076806504da37dc21980bd0dce1f543d284cb01fe37c2083c677013a468c124828b012e08e40de823504760274189818d011a059c6c38dbf1ac6019410b832701da041c85e4167813a092404b828b047206f40d78023003a059c06180d70bf60b44169808918b603b48c48065064e3322168c023003a02241698c6282cf19e433e8097051608d411c81bd04ce06bc011823b062606340468089020e059c22380db01e616e463141678cee19f419e8313031a023433d866f05a216e407980db088a14fc8a581671b1613246c84167811a063418983ed0dca1f8438686770cfa0cf4319862705de059c26583e51ada085c10045b98112316c076918900ca0c9c85e42d18cf619bc33b8dc9099614fc89c8dc28493027412482d1011231dc06b80d50bf6030c067867d0cee0cf42df85b885a3092406b80d50bf6030c067809d0cfa18cc3138677067a0bbc16885bf0112316c6318c4f064e0b3c53942d18c66189c17782d08b7f0124169c5a50105092604e82d31b7e19f433d866f0cee0cf419382490cde2bbc57d867b0cee3884289853d15e116e66d28dbf0cfa19e450744c78dce02f2169c2d3013a35dc33e867b0cde19dc19e832715de132c1248d9085a7027416983130cfa19ec3378677067a131c12480f300ca063404685b9036a0fb437187f30e32089c11d913287db0fb46e18e2901da485a1f6c42907d916e633b867b0a7e19bc6ca8daf1b52132619384cb0a662dda263c6770cfa027419e867b0cde092433d866f0cee14fc91184cb08bf2cac0d48aee85a719ec337867705a6092622391ca813b027406480d5030209246978d3b1a4e0244032827908be0fe46a291f30af208d421a8d25192a08ec01f84c701c2058a263c4051a79117e14990e68493027422f8249011231ac06180cf0b72354a22fc249013a035406480890c66189c2ff90d308be31dc6c382ef1a260b3c26384c91b49131e6c380651c4602340c081b5150e2a0c2f685e704121c443d381f52381117e124809d01aa032422f8579047215dc263445f813a18cc31382ef0bfe092422f80c3019e0b442dcc049089114760448c8721d632ac64144c98aee08e20fbc4cb195607da168c67b0cf2108416891ed059e47c2263c0890807)) (q (ReplayFast.packedGroup 6 0x1bf61ad83b882ff1bf40bf4d438ee21f2a6a0c5d90d250e7e33486e8872b0e5400f839e9a7b1a843494d33856e1ce41604d2f8eba1bb2696c50508d2124a660c5cd198134ae30b85609a4b11a424b4d21871a125a68ec6590951346e1c48d1788ce1252689c3890931343e35585389a171a9c2a14d098a221a6a683c2b706160b622e3c6e90eaa171a681c467092534061c6857299ff04240b44cfb8cb20ba267cc619058533d632c84a289a7144c2694cf385120c7a3d6c6a90d251eae3d587ad0f161f9c243860b0cb933be2a98551006533ae23784e499cf0a9c8da4cb389e232ca66fc12102fd33363aa86e8999319d4303865c998b06f41194cc18122023c65b4cbda3a2197265bc5470b8d32ce22e84d4995f0a248d64cab8036079a653c50709d1329602a80a8993f0fac6fc8355204d327602b81ec840b0e9c1028078993318fc0f64c95807a0f041d38c91840a01da643c0490151320e01090968a83149c23784e289bf137c0b5453b8a821a0c29d4c7f81ee31ee027902298ef0644167813298e711bc281851f09c531be072804108120282635d14d0de9319e2ac863a98c709643494c5f86be0d7431d4c5b8a16106a62bc4670921314e0d88cd1109a0802627c3d30771312e216876a988f0ccc3494baf879e01dc5a4c6d70e0e115a3ffc0f700961ffa09ac42f02692cbe2868692962f066c5074acf88ce1d0a55ac53508a12abe1a283a494e315d41dc4a2186ae0e6a507c291205d2696286849291b70b0483f874d0651230e81a81ec910f4604428d0410d7107be0f7883780620e62400c76b0d2a1b349048800900b0f3c03d480180f2001c1d247ff82a6441a3fec02303cd1fee8c180788ff311143fbc35307711fce11d80a684c3062c081918084bb0984347825c8fe31de422847e9a072159a3f0c57107351f7619282fa8fb70f4c3dc435986a60e6a1abc35906ae18ea3ecd0b50dc51f5e21784528fab01d436687d1a23a46023e6c2d70f931cec397470f8e1e410409d47c7828a1b8a3e2c65905dd0bb68a2813a85cf0b9c31682ec8f87453c1d347bf820604ea0b1c08b02c50c4603283108d3f19a434f47b980da40fa082c43102091afe03386be8f6f061489744a18942128a3d8c0eb19fd1ebe21691b8848309e412047a980ce46423d3c66922c91e9603690908f3f19a4801479980ae413a168c18505a1112603684488f2f061492147918856356a2ddc08b0b751e1e02b81e68f0b19a453847838cd241ca3bbc66f20651dd6044901880f3018403c407580c201d203bc06100ed01ee030807a8b9319ac2e445c78cd6171a2e1c66b0b85170633585c089a719b426944cf8cda133a100c0650401028604580a08453023c11443a980ce0ea21d3c067074d0fa604883e8874b019c1d243ad80ce0eb21d5c06707550826032820884070194101420780ca081a09dc063027504de03181368273018c09c413380c604ca1f3c09107cd08b6047822c8d3719a434d44d58cda1352268c66d09a11a76334869c8ee71fa43e1473f8fd21cfa3b8c7e90f6d1bae3fc86ea86a31fe41a8476d8ff21dca37dc7f90df51ad63f086b48ed71fc48d547538fe21daa3a8c7530ea11ce63a987388e4b1d4c39246fd8ea61bf23b4c7b10f5d1d863d8879e8ebb1ec43c847598f621dda3aac7db0f991d2e3ed87c48e931f6c3ba47478fb61da23a2c7db0f71186e402861a8e3b20143e34719900a1efa232c74b08c91c463a587d88e1b1d2c3d447098e961e62383c74b0f051c0e3d387d68d831f5436047018faa1e9237fc7d50f2d1be63ea87028de71fcc3ac46f18fe61c1a33ac8010ce91bb63ff86748dd71fdc33a46e98ffa19d2373c7fb0ce9186e3ee861a88cb1e1c23246c18f0a11921a8c75506a1005636080148d7b1af400a46b98d72005235ac6b5002906360c68d488dcb0a2411c46e38206018c88946e181e6012488346d180d64752362c651210d1aee04b905c8463025c11843f581320fd2057c093015d02ae04980aa841b01ac10643f781320fda1fdc09907f508460358210841f01ac107421380d6084a11cc097047108ce04b8232846b025c11a4237812e08da249c6410925139633784e489cf19bc27344e98cde13a2271c66f09c50ee603683b8810301a4040408780d2021a054c0930151029e04980a6815b024c05645738c7e15ca24cc6410931125632084948923190424844978c82125a041c0690105199631e866482d702540b54169812a05a20b7c09502dd13ae33784ea80ff0f7403f46b7811245da359c04d2049085603582148d63022464346af8112320a34bc08918fd199e0448c7a8bd3022463b45bf811231ca2dcc08918dd15e60448c628aef022462f451d8112316a264c08918ad100e0448c4e87f3022462543ed8112311a1f2c08918a50de62ef8692867f1b443f0872b05450cde074916a86270c0c12f430f8bc6097a14dc26f01da0c9c14d42cb842e0a7a115c52b08de13a20b8c7a70e91059619f8685066d01fe04286330c4e0b2c0428283215218cc313807f05d502763a5877080ff0214141832f063e032406780c300fe0214141832f063e030c06780c90cf618cc31786790c6202740b28049219e478c0418153039a044c01980a906f2106a0b2c08505060cbc18f80c307ca0aca04ec2c902e20214141832f063e) (q (ReplayFast.packedGroup 6 0x15bc1e283c30896113c0348eb91d3a01ac0348e851cca190487180d301a2033c0108017217214ac32c8d2d0a0a1a4c093813d10263a8c195c32b0641204e02f82cf04f2204c6b350e381a6033c034866f0a561aba722c7310fc938e671c8e3702ea391271cc17b02e638e274bc1dd0baa15a22b7c025002e176c2b78398840b3f7474b40138026001410250e187fe0e727a5c3c507963d2a727ce51077a393a7eec3c507963f7286ec6cd21fe0e927fcc11d09193ae603680691d720f147fc50db80da0f140a28f7291b70adc46d4fab8b520e6a64ac34519293e2e7c5821d1f55436610b82191d21434e43c82c0a1a301b40348ebb0af63aba867d19d053d42e606980cf00da42e429550c78436053c7954e5d9cba050c72550c580da42fe23384a4a17b0b7406980cf00da14ac32890b988de12927b8c1451ee1397e74e81471cbd42de09f8e5e9e2705140a58f128e1f1c3c1044ea580d2399c1678ea4a1671da427d8536a15b0c2c3c190ab86521d4440650a981fa360a853c24d05653e4610d82191f21429600b802303d938863458e20a13b1b4c3b183c5074a001c03b50998cb2317a848c26d06211afe35f8202a11f0d141df83a4a10f06c483dc27b040541ce22887fb8ff61df2837c04901e6020281ed03d0771417622283b8a09f164c6df504786aa0fd281fc6c704191dbe1f485f30e061dba3dfc18b0f7d40ce0318193238140be00e8126a047138480e502184e6082280dc19102753a8616482cf06463a822a0c50707e2150280cc0f30105404611487210e2217ca77bcef70be5403e31d844106c60fda801c1190242251a7c9c06b041e00a406d4f7f8fca1ed42b04f7788ce3d8632c863a9103174c4404f478d56411a7a2c04b21293c761b78e318a8e1582442c60b0c1a38c2440c36d0ac121b62eb809f0e931ba43a4840e899f13bc28984ce844f006c11340af80aa02ba429cfa71f6a16f47de4845896e20a627d8cbc902f205c422885301960064014820d105221b40fd88850b3a22040f581d71ec2214c06580c9059e0c8c7cc486d908a02640498019012e00a47d38efd1f6a08fc1218fa91f1218040f58571083e3edc7d8840110d93be62858ef89167175c4594f1b8dd61f943314f0d9e3605d47654ef98bb63ba2777c64923a538ce1618e298e721fbc32e484f8b9e213a70dd063058538360498019012e00a40f682649c07024c04b826304ba17847054c998ac621e63a28734902f205c42288758606024c04b82ad1c3520d615b81190585205e40b88931c52032c0148853041a21d441a887d09f641bc3f286eb0cd62232124c655049121d62e8888c906b02647198e0310ea383441a8c7310f120d641a86ab105208ec00c80291df21a4c285886d013e079c0ea8093012a3b8c0b98ec2906b0064014863f193220d40908cca9c1b20a411d801900520cac0f38e0d03aa048478782cf1e4d38ce35588290476024c00c80290c82207428488791df21a4c195833303ce07547198eef1dd221b404f8edd059e3bca77cc829047602640498019005217642ed888d110207ac43681d7013e0f8477c4f038a12340a77bc70323813bd60ba8ec29c67025c04a8e331eed05fe0bf86749ddf3bdc11f8f92906b07540ee88349dd3026404984209c6b151c2b14e338126025c0ba8ef49c53032c064809906460212459c5d11165205e0148027057e0bdc40b80270032049c066802b0fb718f42338d030ca2345c252867b0fb5207604c80950a0a38a240bc2f7103a205c429481d8232048440e48179c6613fc40b4e33804e0bdc00c812705ee207405f8019220e024c04a8e33028e051472b4817804e0bdc00c8127102e0adc16187370eba38d404c8093012a38cc639887908ba051c2434e35902e069443e4e339e1a05d475f4e31890e38b616187938e721e4a714c46909d1389e01b80749c471a846f84e219932099270dc5dd04c5385e37487450ac138562a7863a9c230994705c019005207b26f1ce0b0cbd374e6e98f7e9bb7376c6f142d98c920b62706c0931bb6024c04a8de285b30b6432e8e0b8d921fba701c027003204ba268c51309a137f604c80951bef11bc2744df5806e01dc8f585ba9be319443324def82f605cc7774deb86060ab41a04de99a5e12126f3c6510d4a19926f1cf1d02f63ba26edc17302ea3b326ebc5d323a5374e0ba8f029b930a1c0e1820e9b8f0a046df49b993aa270c1b689b8839707240e5863a9b87023c13591c09b7f06ec1074c4f86a6313a6ddc435069615ec1d64db78af60eaa6dac09108661daa6d9c149027136be297851a9b5b065c0b44da98c961a726d2cf4707963d12401c8030fc53686805865e9b3f151c2b34a2180b628826cdc40508023b3a6ccd1d11ff9324664883a49b2b3b5c0a48ebe9b270be433242dd80da129a16ac2d50c1a0b726c8c4cb07cd363e02b812c9b1716f41f445f58b7a17d26c3c0970512036a081c0fd02063b026c1c06321e5360602d8d7d8ae207b26bbc05b006535ce2aa86570c750aae15583030bc6028c1314d718ae6177c2f080ae9adb0364063820f003a020a37ec43d0df9359e0c2914702710c660cb828906311eae27b87ab0a6d02ae07a80aa9ac70a0c1914d5b8a12150a6abc5450ac5354e35286929a9f142434941318a121242095c131003604aa6a4c4690921) (ReplayFast.packedGroup 6 0x3a462c5905c8d77070c35d48719f16086c4384e69803e049a310c6290c4218bc31a86c71cc70a041074e6184a2390602a80a69b770f24204804101ca10ac1a2908f0ebe4544379877d06ea12bc2284d35868a10ac63786dd18c745441d248c78ba6158245ec6470a8a3dfc32f46cb856e1b2a19bc57b20f5017e02f8337117a0f1c1e28f74917b01a473283c31cc522ee2868496906713c422e8484904306c47ac481f822a3c0a07ec18501f9206e0f38572901f446438f8dc284830b2418c405f8776090419b805f078a0f1c1e08ff31f36342a3d5c17b02e63bc2120c24100be1eac0a0811500d242f40ab882084831eac02f8337078a0f041e38115077601b47f984a70a221f846dd82408fc301b425380d3019e206a120c06b1f921f84419405f866e1eac08a806900be0f0c1df8ea9101e0eec06980cf00da009400b84a704820e5c40dcd2d0a55203e19b805f077e0f0c0348ea90f5604541dd880f1036009400b8f031f55206e08a8f03024222f2407c05f00d21eac0a1811509623c0c0ab881a848320ac85e88bb095612c4463405f866e01a402f842b1d69017e63180690f5604540ab806b1d0a017c16482cf1d4601a43d5811502ae0cdc1dd8eb5077a0904755881f1f363fb42a140fd81da360a02fc80f030a01a407e805f1a6a447c0778eb49a6b01ac0348e8504da09ec74885ff1d75318e09f87aa8adf061420cc0fd230109062968240866f1eac067806d004205cc19b81691f0d0cde01080cf0f5615bc1e5816902e6052c073806d00d216fc060806b00be005c69a832b1ef63e047ad8f830152061420b841308323e14631809108523df419b826d225521c610c8f948ffb005c3fe456f8ade1eaa120c533048115be03680691d5e15bc255806900da39840a18115019e00840ab8173103e39a479684a68adf01a4036811521ea15bc72080c1002e02a441588708adf01a4036856f02f239a287ac06d1a5a129c28f90bd117722ec25b88bca1e7033c01081689f37009400b85091f3543c631a8496a1df174465e50eb8a1a1262873c26d04e63a22254c6550951028612380a098c703440608c470566180c6314c47866a311a22ac6950e0e1152872c1b10401438e39c82c68f571eac28882dca14b42041614fed81a2033c35583209f9f03a410d826d1ca31dac6c186cd000601d23d5c3bb1ca21eac8528fed078a0f041e390e31f9e3fca871cd0b0f55436e0da8310a1a317540ee82c710f215a27f6ce510f56429435383bb00da43441e683cf1fda3fba868c06d07763fdc1e58fed1fe142ce139916098a7086462950a58f5639441dd806d00d242cc7578ead0792429475350b380d20eec8598eb5077a429475550b380d20eec1e183bf1d5242963538feca123200c8464fed8a863f3e0128017091e3e6e28583969ee7463c1014f59842e42427aac46702613cb628f9096863b01b418e4f25a2da41a2790d1e50aed01fe03f85e89abf08647cd483390663e923d5ce510f56357a465c50d18ad216e30682c28f571eac85e88c7218a232c32c908d10b63c563f28eb9a0fe41a2728ceb900da01a47288f53079e3d52776cf2102ea3b42419c21910653ae675c83c7078a3d6275eced702ea3c9275cc0691d720f0c72a4eb980d2395a759c65d0c361f8a758c76322a241048aa800923011eae29687aa9d4b151c2e685629d4318d431484a48f571eac12090bd01a2033c03580691d06398c75a84b7095622f486286591d42218274ec4e1212d3a1e18187ac8f57090474383c71b761eaa41ec5450ac11eae74383c707821eac12090bd00d6008c7f9883d0ae2327241ec83d1f4a08647e44e87a17a3a1c25b888e9d0f09040368ff69cdb41fc16347ab848201b43d58f529057143468147ab84820f041e38f4f0f5620ac73690a51e5939b60358f39043242f46dd883c905701ac79c90bd071a15c47968219107a20ac33184f920b51eae1e383bb07823d3c0358f39217a1f8479682190f5539ae0c28ebe9b77198c85987ec905f0f047f047e1804a005c3f047ab907a1eac4174d5f8042005c097432b82f605cc776424186560f3c86d82409a8318fc6a04d21828a3c52641c41718c5113e233850d1a41112e322869a84830cac1e583cf0482112c22783bb217a320a675c2cf04f2359a641c06d004a005c7f88ceb0736320c1cc4ceb80da3dcc0c2806b1f8e008c2ad85711f46086401d8cd103621b34367911d0de21e5c09c81e100120b3c11d87b71fda09cc1188fce990743141c685fd8caa16c2195c535048201a40368eae8483113c226844b07860f1419586a90bfa320c1208ceb00d601a47424ceb88de13040348d5f09c23aec6758eb09abf0344067806d00d23af4254857b0cb219541908ea510bd33ae1a58dbb1abe0f9a120c44f08960f0c1e2832b0d061aa42fe8c8319d6033c068806b00d2399474290b91cd6196412083211d45399e33185d123a1320e06980cf00d601a402f80250a563a1c7338ebd04f615bc736808d03161a549048df91b763aca195c3bd078a0f0c034832b1d5520961a583e69027062c87a456f819e320a195c025002e0eec409839b0ae2167431f83970ade0f141e190e301a6033c03580691d7239947428e9d1cf642e429586590a0e1a4c1958ea3059e217c41290d1042e17fc748432b81a2033c19548138776)))) (q (q (ReplayFast.packedGroup 6 0xb04309860d1979134622e84d0a4d749ac2e785d1147549ae5f185d714b93e563ae8f94a4c3498449b5269895a12c425a8932a4cf27040ea8a32a4cb19b43358bf6a4c719243238abca4c312bc2598bb4a4bf300425b8baaa4bb2b5c2558aa2a4b70adc32482d696af2db425b8b56a4b32ae42588a9a926f256c49b84ab1299451e27b9146a4af29a42b94ae38c8a19243238ae2a00b19b43358c24999319b43358b7a8feb1fbc664479b8fea1e6c8024a6f94de173c2e88a4494df29bc2eb8bf094db29b42e785d1148529b653685d717dd41e622d861920f142ae855869ca4ab07541605079a0f2125a613c6690cda309a929c1d523ad49462ef8572a49f0d541fd524d8c8a19245724e1b9c36181c3098e32a49747c484650d38c1a434a924c1151a5947b60ee85d523d9490e2ea9242a48f07740ed8974a487077452052418cae155c31d523f83ba076c4bd4a578ba2295a91dc50508d21244696923986aa48de02c83989c3732f4373860d1c3548d656892338c923c92918c1d513d5459e806860d22cd48be64c82c6a45b140427d8be4a45703b4410522589f64892913c4fb0a022d8a912c50117bd488e27d850117cd48862828469243f016c02b849686c717641b150178616405a90dcbf909e62f4290cc5cf0b9a2f2a89ac5d907d60fec220913506c5485e0ee9200a42b177489a507da0fa197a866c5cf2199484e2f282930c09236e18588daa26313ec8984da18b9a368471852118b9e4592866cd33219a3aca907c5d50dd525ae0ee81db12d5483681c8e309ff71ce47fd520789e213f45ee520580b60e6a759c5e70c961a6a206c2b71d65075e0eb900c82f305e42065203895a2b428e6c4ff239914e62858538a40307544ea4e2d9c5a12328ffc1db12f947d600e86d0a3e70adc327861aa3e31f9483f82c10c2e403268ec46f1a39385632c8e149a6f151c33582b70c9a475c39a872f0e8a186c23c8d36a327464c7fe51ef8256332a8f6c5451932475a8f4c2b723cb479439a82c0a3cb151c3a28562a3c3179430251dd83ba475e15b82c0a1c7438c33a51d58dd21d5469951cda39230ba40dc5cd1035298e2e68a6286c700c400f83629a67152c2f385c0918f0dcc4634a6386e6151c33586e70ee2231a520cd330ce928f651e85d50ba6290251eca630bae2fa240dc5d10b9e28f21b1c36306aa206a8e5c5730b560e5a8e4c4ad23412f2627f84fb0a022f228e3c053015147162808b60a37f14045e751bd8b9a44c28ddc4ad222946e62e68b64a36f183432f51b58bce45da8d9c619091546c62e785cd17bd46be2e785cd17d546b6323865ea30b191c7924885824222148c251ab888218128d3c1db1aad375e33486451bad46960908f24a347174c45e4cf999f2122a8d0c121222934be697848ca22b221488a519f86b610f41fb519b888217ea8ccc5cd0dd546560ed866b0a8e173481c8562a3270adc72251918a9e463632a863aa3170b0c15b8a7e92ab06a40d18954a30f0adc5415185a2b619728bfc0d70641354e1818d52914b017c452517d8c7a1a8c349517b88e200ca65bc5cd196d45e61808d50a2ef1934185869ca2e70d8c6fc517188820a2c11c80311bf144e689c8808a2d712b42588bb2a22b19743f2907f0f1644528b4c619090d459e7228662a2cb19a489851618dd61b9c3f2906310b7216c32f4da59b4a39328afc72f058145760ed915b9cda1f928acc4730c75455e02d81eca2a7144c848514f83522ff269ec63d1a79453600f81eca29318743495147895a12326a9c63d1aa5200e401865c8b93152c2f385c881a3034401951438e720b0a78acf151ff9429615b8121214a3ff28a0c391227f07942b951398fce423289ac2ad1d4544ce373906320d144c637591daa25f04841614d6780c6359a894c4ab095a2f02893c121058d448e0d28926a23704842468793058d445e06280c3047200b40b44e2f8a6a38ba2e3c66b0b9a171a88accf9090d171e2a385c682ff04840bf51138cd244463228cbc9c5f14cc71750fd85f63772839c0eb20e51dbe21a876e90db14044364f7b81d63dea710c6871c414276075909c9fdb11bc67a4daf885a36ba082c0eb0209283e0498a0e814300fc0504f1d8b9a3c727bbc6411eed36de21c8db689a713bc2694f5984ea44623d7c0ef0f5d1ea613b87a89cc307147f64deb80b63d621f3c42907cd367e0cc8e9c9a8b03d473047e19e061f8269dc6a91bd534de2e68d9e9a530c2c3c142d180c60b42224c0f7089116ee06f85ba8eef02243bb4d27811a19bc0488d3b20a234dc0478d2923f2349c8d28d450c5e189c87e46218b121882427c5d7109d40660249018a21b0bdc6f344df8332137a885c57b00254416223828b01b543f62bd859b110543e608a82c6a1ef06ec10650f58a3e14e285ec1d70baa355a842c281042541ee016801b03d940861cd882b07313fb616f82109f5706ec1084f9b801a0e927cac7ed21091afe85a8076853708f414d401380261afa7c5c4471f0f066c2954f85836a40827c1c057025d3e062848492928713d44a14f7f8cb20baa7bec37306de26da507c06901e6283a7bdc3cf23d13dd686f81389eb706c413c8200990f03cc6434f59849a3cb62b881bd03d53bc623484e482c7066467f40e581ca10bc0b14ebb8aae00ca751c6a90c090f9e1a3840107cd) (q (ReplayFast.packedGroup 6 0x2fba3f9c7f31eb107ce03081f290c31b1c108485f8b26313a20cc19308312176215908e90b310c41a583a490af064c09d4847868a0efc40ac48106e91f862828ef08d7f03a403c431d81ce0b4401c86be85bb1b4c03b40d389ee46ea067ceb9100d005e00b8863035221ea012c12120d1005e40a80170ca2196443082b710f6238433480d3019e229456782dd0fc222dc295811509f219941c488d30ba61cca00bc8150caa1964315887b01a6033c02f801711b2217c4508669159e0b74458852b09f219942828389119e174c94140178c56205400b8025018314342484025902a017c42c88a710f6187418e889b09f2009442383030182172c35492150d26179428291390a262272060c8150cb218ac42c805f10f6229c42b84f90cd24a0c06980cf0a0a14ac16e40258bae459200bc05f10b2229c334865910ae21ec30e862b10ba226c27c80172506123c3f040179136009400b83990182172c2eb8847060602a42b892c490bb0d9c02f831d071a143444f88bd0baa172c743884690b3196406980cf159e0b743f0852b022a19941b38389230a21648d1885c902b223c40a80690042005c84ec12f02ad223e43d888f00d2008400b813d097604b4690488f8ca2223a246c4ff09190b4e0d882d31eb538c6215909c8adf04fc2b745c18b9a17022e1c5cd0b8535262f191409a0317347184b518bbe3402507c19b141d028607180a08d4719a45a846658a0a3522329c6530d461992675c06519d5431e031911e9d631aac6ad47c380c63ac220fc219218d107620f868d08390cde2bd87c3066d4bbe1e5803d00ed32460a2909d078a41043cb801100063242976c08d10254bae27986e6a5d30464719516b8a3e45ac5d384b717f90a961338265054a08e2973c5130f054b9602790948847024c04c842289d3025404c84e8a5c71294970d2b30945456694f9158a5bf33d431c8cfaa5bb18ac316811281a3032c0684b598cb2129254bca9716b117e62fc8238a5b73ebc10c8e92a5b30fac04252d78aa6399293ac65924e94b5694d8604a5a7099413382a7047142de288853c9e273c4c726d0b71c9933562bc8cd507d94b2e1c6842496a319ac5a84fcd8cda2cd27c7c5d70ba22c62780c5d70ba22da2732c5d91cc93bfe04c92ca9df73bec7e68f0104863e5a77dcefb047a091c77f4efb9df608fc7c74f218af2021479084c8a5a302fc06582b2846b09fc11a4f6188de3d82273c22b09cd0d8e1b183f6a59f036496750ed81aa43b2967c0c7056533560f88cd5047e15da966c197212d32ae0168caaa5970d5401952aba5562c0c2588b20a55712b495552c98a2242428e5c3fb0aa20d542b94e65803a00c48e54d219cca348472b52c7a30200243b552c5855a099a732c13f02963992961d29b1d454b0635482ad04be1b9419e4f2183e23c8295fc5bd0451387e70f8084a4b30d841fa4a97a4b212dc54b52bd8bae271a95dd0b905b94ae67bf8cfb256f0a3410752b5852217ea959c4430771341e3268d068f93475c3e48d06952f2a5c54d84ad15454ac6226840ea55f27044ed84ab13e14ab64e089f1089a2732930c657253e18ea542ca8515f11dbe2de876e9f2349844bf4e8d9d1a39cc7c88f88843f075410f52ab896e2bfa954c19b094d4a9e4ee883313d14a9606280c3063d456632c9158a54728b42568a2aa5432b8c65e529f85764a7a52fca3314be12ac528529b818a031c2fd4e8da5363a3294fc2bd006549861858994a1170a3c1074fcfa11602125d2cfcf126212ec5d24fcf896a12b44994bff80ca3f3a5d4c30103ed24de930893717522ffa94ecb7302bd4a6e10e82171cf94a6632c8473057a18ea92fcb3d164e12ac585525da5364a6492f4b7382ae0c025acd25d15812d5e5ab8b5d16e612ac5c24b5796ae12c42568b58a5372f1460884ab18754a6625884ad176d3a367d48f911d194a5e15f8356950b0c2c54252958e7e2022949c10b021a18ea948c47106c94a3e15b8a7ca06f40dc8bb521b83f64162903c9f103f630ca89cd139089540b6903921a993f005c012806900da0e741ed447d8c8a368423e916487df40b464f83ef2061492e0ee924aa51b031406183208b83151c2e0528b85060c82944c6690cd6303a943c36711791c96392824aa50b1aa419e5283856e4a0c249479b8cd613cc3cd5283822a1cca869d0d30ac53aee32a863b0aab155475d41ef80b607ba71ac1151c69159e2ea856683af151c2e681d690071914401456783ba1b9c3b89063058e0b0408a86170ace125a71ac367093134de2e68e34948334dc52051ff8bb61092407c1b504d6203a206c6490819402e2ea85cd149d38d632e900b1c6945a63c9848a9c0f0264703478d83ba47fa257c4af023a1b9c399878d22d14a060a08f6e8acf0d9c2b351fda3fa336c1f3527f9a5240de81b91d68b87151c2e151e983b647a2332c2f50cc94836335920c8e4b1c943de527d8cda19ac52c4c1b8cda19ac60d4a3d83f61602205c52f0815206e40d8a3c85f30be46f8527b89461294221852aa4f301440964ba989722ea293bc43f07d549d6238863aa4e70f741b3841a8d371bac403869aa4e319a43358c428e3710fc1fb46b583661ad438d9118a0b7416c32e526fa4de175c2e78a4ea4df2f3c2e88a36a4db007401883969c2b18fc70a4c278cd6309a3fac7f50e72) (ReplayFast.packedGroup 6 0x1f647b886cd0dae447438381371a2a14d422c4d1f82260ab431e934d05f60b240588301027a042407387d91a3e34c468686e320821b4c99c8f709a3f0ab431e934d05f60b24180813d022603ec3ec83cd1ee21b3436b911d0e0e04dc2ff8d151a3e10bc7bd47d9855a18f49a682fb05920c0409e80b10212044c69f93771a321f647b8534d8162044c037864102ba04aa058c2ad0c7a02c4180934d1bb902c609e934d022601bc31f907b01f60ab46b4803b21fa0b240ad8d19016204cc82086d326ee01dc0758e24a6ef044c017801b0c7e19041dd839b1c0a4dd61e58e2481630b2405b80b10322314c6f982e11b1943f631e90fca69b044c03782ad0e12055c818c63d060233625d7c0eb175d044e00d811308924d1263ac709199d044e0898c7898a331f43848c4882270ab4157801b26ea320462682c90c7e41ec62a813d01f600bc31e864102260eec1cd85b10bfe06140998c6d0aea321437a83bd21ae31c42c98c5904f606c41044113855a320416482af00364dd409e80fb022604246268c51031604cc37b870718e9320631e82fb18c931d663a80ef08b214d463e4c75805e006c31f864118e9044e077863f20f63154157801b005e190464085ff190a10bc089877b08a631d61ff839d18da10240548c4482273214624802f0c4a188c11d916302f631141288c5d04ee06cc11485bd18ea40c427081129903312464087af0efa45149a65375a20e4dc29b9cdc91b8e099267dc30119f54dc631e830118c93886018801f1c414cbe02a932ea6df1a2431f8641072a016c210835507354db62128ca91bf6467c2dd84051bfd4dae320813d02560c040a58cd8a6d303ac7b892ef1ab117d613b85f4a6cf360c3e188ef80220e9226cc19909b2430a474c8ef11d126be1858a7c91df06940d189ae91d323bc0d488e8a6cb043c0b45363861629d29b0c96b13614d7e07b9297809e020a26bc0f7010d104620884d7252d46ce09091b30e654ca627f850117991e6e2e7879aa31b119c8c6485b8242216a78bc12126513af62ef8f168f571eac75e4f178a1a0e342114ef58712315a273c66f019a032404c809509cd3bb604980970d021a141324e89848608fc795440f813e103a738cef51e2d38fe8a888589c7b41fc8eb432b86563bb271dce3d1ce238ec11e8e3e9ce308fc1218e709cdf45441d34e3d9c7a39bc1238e88a2b7076c8ad908ca6bb00c401782bea1e314341c690f116a147a633585cf0a021baa8a1c5cd23d1447e6808da10f7a18348a14ca789f613fc5904475805e11d4653911f09c52db627d8b6ca6b719cc98f535989ea13ec595535789f6305a5bbc4fb09ea2dda89fc5e1072644fa9aac26526a703d405453518aa6078c5a841178572045c161534f89f61baa9a6c7090ade34628f5d1eb0b7535761e28d5ca697048448048178d161a1c04b809304c6205a398c7310c2e15929a4c3b109494cee2e988e0a64703ac0748dc0a48f19248b691d6a463491c9188a5aa42f185c1604709a6460454384815693a7274c31f8641267625c24e9c63f0c82485a384c121267a1c2430e8623094a0f5c80c89d30a6a4cfe0bd8cb48e134c8c09e934919fa15bc37b8709267e0eec25f85351ac94d2631f804d03da06f40f4934126894d1e31f804d03da06f40f4868b0d0e40643598262a68b187431184a4a68712949a0c68b0d0e0f5c224901904c54cfe80c817b192d4cf6344867f0a854cee0ed8a4a93a718fc3208bfb03b6274a991c11926452536090894ca6470484320891088cb175499140158692119400a5339879a0f3c700420384da080a3abd0ff0ead4cde209839ca66b151470b533381d64bba998c3ff044d48362e6920ca4bf4aac92f532f8c7e19041ac4847808a211a996c65705dd28f63278a3ca65704246cf532989fe1cca993cca7264b058c271532383ba2382990ce79078e3e8241bc01d106d4c169828d02a63f076c470531d8a1a0e342485159a2b200ca92cc46f24b14c6e33e867904be3c82925c6450baa492a98cc46716b14c5e320866f0a0a1a4a98ac51308954c4e2819096a6231a343488262a61f286c0ed8968a61b387c1aa8084a617119c67a53098c8a3682983cf030a124c1602c8490a09b091c071904ca607042408684e49dcf05ec7734ee582f605cc772420784f2081a885c43922154c060c380ef0d294bfe1458238a5fb13fc3754eeb82e605ec7754f199e323b1278fc1751e3d3c660ba8f189dcf05cc77352fb83b6075450348a38b7a228a7b8c03b00ed397e72f81511ee14be6109820f05ca1b1a97bc02d024d4bd60158398a5e7016409352f1887e13848235297887e411a942c1c3036d47c628b80fb0982425a8d7c5890c75461685883e4a28300dc03b50d38036434a88fc19902d1434e01783989de300c401792969d73070c143820c970f012c096495d88ce128a497c95d170e0694497495d8352068c4ae4e878c42371c2b94ab587862ad229bc43b085e14da458c06300ca0b6a189c5dd0625214616d88b100c6214261fc28f04252386470860921a523868f8865e91b30484469c4ff2229233e07490cf00f122de214845291630b5c16d81912301229e21f83f4914b0c5c0b2480b8e96202a450c5e52429227e23984a4913b13d4375489b8a024592447c303055a4a123e4c64d0f9121ee8d78c3f0ba6))) (q (ReplayFast.packedGroup 6 0x3b8211fcedd047e3d7a38bc121129d1c2e08c812111ed0e766cd8f4e845308a47ab84071da908a620484011da5044e07587fb0edd02c601881c71cca0e72011c023016219041568113059232042dd822885a314a480e4229855a18f408982c905f6336438490fc822702c4156811305a21c2c3208b8704511c2e08982d1016219040ac85bb809604ba168c023055a05749b841138b7602c430e868b0c7a188c15685dd0602044c0ab82d126e6164c25242d18c820fd2089c7ff0b760ab431e82fb05a2330c0c282e119ba0c0409e806b0162187431182af0bba128c252813908861bbc08991630332331c0ba8c8904a201243858cd3035e1fca168c7ff0c7a0ab42dd82fb05c208ec3848d19109a37cc168825104ae1bbc6d58d6922c606cc7ac45bb804616ec62c8d8d1af21ffc63a42298c7a0c0411445bb8b764d12378c42b0a6a0f0c22b45bb8b76008c31e82ad0e2e0c0409e86f1189a311404580e118f217fc642827b0fad1bc62dd87170ffe1bc262ec01f07711bc642686f118ba1c246614c5d80ca08ec0c28709191217fc63f844919ee338401a827b08120392426ccb902f633c238bc0230d12187431282af055a17741758c81194605ec66c804b0106377468583d51bb210946e7853508122aaa385c06d01261a24024901907aa00cc1ad841b190d16ee2dd82510046187431282ad05d61c5c64045bb8e1609442ff85bb004618f41568301109a1c5e38b9344909b04f46268c5d18f2023c07787d7885e359a38bc04926811c2e2ff8251004618743118c8500924d0a2ddc27304f636c2011c2ad0c7a008c18085bb00de02c432083f502ad1b8e2178bae804716ec0588641055a008c93c8229a0621c246ee402381ce008c2dd82511b2e06cc030813d0dc608646bc85ff00d637646f2842f04521b347b892ef07760f144268dce845309dc047823b0e2e1dac1148181031216f40898de1087e3752371c13d01ce008c2dd803b01620abc03a86d70e0e1c2c1ff87d71b9e1b8c6ea8dd90852114c1dd83c5109b4cbc6e847d78bfe37646f283cb0fad1c2e3448623194a02a46e7801f1bb20f2c654876f1ba916ee011803b055a16ec38580eb193601dc366911d109a328c31e82fb059232d4647484d8e1603ac2dd80230076326c03b86cf0db601bc156823b1bea31bc1ff8405109a32b41568c9b0b7608ec38580eb004600ec03b86cf0db631bc366911d016218f432082fb059205ec658812f00b2343465ac185027132c664d85bb04761c2c0758df5080a0ffc011803b00ee1b3c36d8c6f01621a243118ce119d20d546544cad8c7e19046e78dd506aa0e7402c815e909b19044264c9b855a18f49b5484d825605ec818470b8c7a0ab4385813d06023762385c5bb0162190411d86f1025e007c02c8cb501be37d41ff86890c4632a465d46f1a67e33b22ddc0230c7e18f411d83bb0bfe16c42ba884d196a38ac2dd8d890b26383c1e38e248b77037c1dd803b0c7e190410c81b1210e1c2c88486db0de21b342dd81e119a20ffc08c836d027a0e540958ce0909b18f431f83bb0b6217fc01182ad01d60f3c1e2884d193632b409e83011bb932b631e863f0b6233446c685931c25326e1e783cb077618fc320823b0d9e1b6c2dd83ff072a3812426c575196232fc656813d0b26326c10c8cd1109a421a65dce01080e3862658c63d0602328a654c3f70e360fec06b816909c9324e31e91788fb30d1c36c46e380aa18fc32087d88db310043b785bd044f1dec66d83e88047039c31f863d0bba089c01183bb0bfe16c436c82571ab235949978d5c8db31b6436ecd65079e35a236cc3bb0d1208ec126936f1c0210946ce8e09078a09dc6fd936d0b26467c36c8d7f1bfe1c5c0da92be8047089c058863f0c820a9c156823b0046359470091e3049a016c3718cb51c4243846fa4023844e02c432086dd1962008c654817b1f063382011c63f00b607b40118641049a38841ce83ff01620ab411d86e31f0637d4644803900ee1b5c3838cbb02e6324a65dc7af08a632ec2138199022532c63208d59192e05ec66588b780b204ba36ec2270c7e190412b8d5900aa1b743ecc355266d1b7611382571ab2015415687d9016219046b086dd00ee00e40978cca8dbb10a436b87071ef635a2113c2ad007a089c12b8d6507961f6403b91830dae1df436e876f1ac11b7612b8d650162190438387af1ad610fc36e83eb014a04bc6cf8ccb02e6348a36ec4e10dba348a3ecc63d0fb11b76320817319960fd6028812e844f0ab401e836701621a2432085dd084a089c65a8c97079609343718e2100ee1b5c38387af19761b74223876f19620fd42708c9302e63e0c644476f880222da36eccbf085e1c6c22984011961089e058863f0c7a0ab411d86dd07760f2c1e085b10bfe35947158e0f0aea09346d38277233e089c70c46dd807a18f43b78d6518de1b748c180770fb304f48bc476f807a190437180770d9e05ec36d8f8318de33b2371c641027a052c6c79030844f0d1c203876e822718fc34582af0bba339c3b380931c2102c631f863d055a41ec08980b102124d3418082fb027a0b241138d6919fa348c37186f720821c1c3698d6501ce18fc32083cf0a6a4da49988458844f044c07386410c7e347c113801b005e0e6c31e82ad269a0c041dd83ff05f60b2409e811301f6) (q (ReplayFast.packedGroup 6 0x35c14d8c4f1d9d0a6e6ca8ed502e23b140328181007a4bbc14d86cd03f644743b5800902663afa0d7c3bd155d063675f8ed71daa03bc75a814702e23b1465a818d035d0e9e1678f5a869f04f404342e5a16a01ea14dcd9502e23b140328181225a0234760819705350b360e582388537326c76641af859e3b320c6c181032e063475f4177832e3d5c75f417187563afc0b88edb02ee38dc0d78d95192905de75f876302ed091665f8ecc82ef05dc16481711db63afc06180d5048a3b441d38575041e00c41d6424581aa14c40e2c593041d06be75f83ab0302035471b8d9501ce3b5c6d990410da601ec03a83c700763b448278ec282e31f54061801d035e05c488341af9c6e3afc0a2829a831b040c8c0417182ee3234644815905be0b940b88c5f1ad905c60ac813d1d7e05dc1648cb50dea05c42538ed102ee0b8416483ab031a070c6e487d50aea0e9c76d418d83323b047668ec7031a06a4292899e82ef0eac0c080c301aa32346458c890426083475c90f70aea00740d781c7038a14c47638ec3220e020c768813d07763afc3d4819b03323b347608103230225fc37786f702ee463429491632412266c4ce8f5907521174122834f05991ea606a820d0a62129a1d5cebf18f61ea471b8d95075531ee06180d5041a007463d813d220e365471b4c7b81aa084c2c980d50426163476880d5041a007406183ab01063ae4763808f03023b6c21c827707763b9a3d4c7a90aea16342c98edb1da20e9c3b1c1471dad0e9e0618c7b1d9e0b2476a8439068a03bc1de8f5f074e3b343b181970336410408188571db11ea606180d5041e084c00e80310592441c09e83ad98f635b476b8ecf1da23b5465a904310b90eae06a83ab04263afc76582e10f510eae75f858d1db6164c76884391c6e0eac06a820d03763b0c76583ad0b460bea1d6ce371d960874764832f0f510eae7688edb0aea060416481390dee48241d583ad00e2003400890c704fa09dc6638ecc8fab03540db429b9c6e06040dd8ec300763fcc14d8ecd032e3afc08180e70fa90a6e0e18ec71c6e06ec7f98ec30076039c03a86d50e5a0a6c71f4ff39d86087471f4c9585923ae47638277011e035410681bb1d860074109818101863254041853107763b4421c8ee7a6ce359e0778ed4992b38dc3db84391dcd1ea671b80e71d9a060406a8061192a0b2487b8eb904263b0c76385930b1a3b4476d84391baa460c3d48f70992b38dc0738ecd01aa32346448c951d86087476485ff1db609f47af8ed10b26083c6e48ec70ffe023c76c843b1acd3d7e0c0827d08721f0c6b3808f001a3b1c1d685751b91325671b80e701aa06ec8278dbf1da215d42c68edb087232546c08ece9eaf1f1c7604f0d9d72023c7634ee78b263b42663ccc71d8d3b762ba92449d6b1bc438386f69d5710a41a383e89ccb10ac3be9151211d38fe2ff8ec88bdb3b6c21780f10aea09a41d98ebf00c606447158ec5050e3b1c6e187030be617dc2de86991da63b642f690509c57064403182cf0e1e455489e918f001e0822387c00900161c3a3dfc28d191e3b122f6c5ed0a3e3afc2ba84e11d821efc76481031a5a3b5c04782690b4624dc09e80fc8f7f09a414082831d8a3b340da82cf0412437c3df45ed9db610e421d84351da23b647698ed70766467c828882b0a3e168c92e85ed22d60a7e5e08c370956303211ec26b047a0a7a710d0b52451386621691fa9c2701b4221819b222e361a704c04d1d86085c76480f700ca013c767801f1d223b6c13d8ed51d7e0614043813d1dae03bc70483c90a6a10bc769843d0dfa19549768ec11c2211441ff902324b2128a708c77d0ef245149634e098852024407783d718f6020c7678d9b003e3a4476d8d6d1d8a019413d8ed71d7e14d41e48185203d35b61eb85931ada0ee26fdc019013202fc76980831daa0f5c6d88ed09beb01a407b80da9bcb061c137876a9bc305a47604dd5811e09d48aa4d7786ae35da6d8cce901de38fc6d3c77d0de23b5a6cec5ff1db5365e134826b04da09c47638ec5250a3b6a6b5c44708823b647698091031245548a88ce910b13576764821d01e209c46e4829f047a3b1a69fc32f1d9534c62178eda8a6314c406383d70062164c1dc4d1f81d601e267bc0f108ad33a61e18ed6859708f416547d3991e3b1407887d322a21c0c21c806719a615d46e48dbf1d8e0a346e18cdd9d9a33660c88ebe99a70f14668c439075518ae8fa80828b3709dc808436184fe47e476286350c560d8406b8441087a10fc76d8ed10b363b642bd831f1d9a1a645a6436186c211bc6fc4cc79d7232fe1708eca9977023c86d4cb1859232b67638ca986323b02647c57b087203c476b86f10786323c3be4ca381e209ec10d8311878a442a118c26d00ca0c4485d81af036a08ec1188ec6994303e40c38b171d99326e75f8d951941325e1938ecc991f45441d547a9878e3b5a19bc4390af606d4047827b00ca0cdc1d3821b0eca454476490d70f520b240739155030e473c7664c7587a63a42637cc6f1d560f147f94c6f877a0f0475a4937926e2e965d29269097a12dc4a24c4d91f224fe2eb893e988b17542e98a4491eb174c47a4b879dce3c3247bcaf3109b0c2c53f47ff8936127436347fb950a2d4a3f9cd651ab2102464b47d788de128a121c42d175d08fe11f8243047a) (ReplayFast.packedGroup 6 0x4da010c0211d8a00147688ebf036e359c0888edb0af638ac76682831d921efc76a411180423b1475f81b701f60a441458ecd1d8e0644167857c804300840598ec10222043c122402180420a0476480ed1d7e0a347668191050e3b1c0478c76804302cc7608111005e006c0108027005a3234644820d041e1624930413b805a023c2cc40b382c24b7444f80059d7e061475f800505ba3b1476582cf1d9a02cc71b8171027615d416481b701020a2411883211d9108c60db80ed02e204ec2ba80b31c6e086c65d8ec71d7e00141678ecd059208c41fe808d064a32a21fec0ed04620a8c0058f730e550a2614182891d923b1c076821b19750b762c9813a816704ec1d980b3005e006c0c68083018e411423984a282e304ec2c588571db504ee76a802f02760ee41dd8ebf01de0b7476c83fd1c6e36540b880b903163b041e98ecf25de1b5c383845307fe408c11444c7807a03bc08984531da60ffc8114171805e0ff471b8d9501de3afc07d918102e2410421786d31db64bbc63a8ece87fb00bc09d8bac85bb03bc017813b07720eec75f8063036e064c21687631c221eba0b8c02f02760ee41dd8ebf036e03ec6ca91811b06410400082dc82773afc0db80fb084e110c21e8ed91da63b540c9809101de04de6c180b38ec63afa002cebf036e03ec0028427088610f476c8ed31daa064c04883fc800b3b5401780b3077215d475f81b701de04ec76c8ed709d638dc26381371b2a0f3c76486f5208205c486b86d31d8a01dc002820889d7051c0c644c79dae06dc09b86f52082365486b83cf0da60bb45578ec4827703bc01780b3077215d42398ebf036e03ec6468c89032610b489e808d0e1e3b04762810f0b2902ce09d90410da6131c71b80b31d8a05c47648ed51b2a0bb607692ef10be3b3a0b8c02d05da0a042cb40b3898e38dc09d90410da61bd486b83bb036e2abc0b88ec901660bb2263c13b0dee1c1c1dd83d51daa3b3c76b8535098e13ac76482ed089234c20b8c3d31b2a05c476a4aaf84361bbc002820082773afc0c2813a826f3afc07d8d95026d04ee75f80fb02750bb675f8063036e03ec557828304fe3b347638191011e0bb46b39154955f3afc0db80fb005e00840138081191a322406d8df501ba38dc0a281850266431c820808d00021b4c7608077021e0444557459790ae3b6c2cb820e98ef06dc07d802d227a0b241084bad87ae0ee2557c3bb0f7125fe21f8ed28b3308e476345958b2a166431d42459912323432a91ae836f25fc134802d041a25fc0db8edb04fa09120dbc97f04d200b40db497f9d8a09cc7638269005a08e2477c3bb0a5e10b43838cf6848714bc121489980c214bc21680ef0ed61de43d884c707fe407426081068d87323464487ff1db23b5c76d81c31d8e09dc047842f01de00c400e86c30772217c1eb8ecf1c6e018475f8d95032644ac9774227885e3b4c11484c70b7a0d1c11346c39db63b1c13b808f01de031c21e83b11da616f428a80831c6d1456297842f00c20f3c5d98c7317862eb422b85150d8521760c48e1890af10bc76a47d5832205143ea8e21102703bc0c0c18100ed1f560c8806301de00040038003007604cc76186f7228a371c90485750f223b442cb8edb0f8710bc13e91548f530194763808f0d9a33743b546ef84361afa371ced107763b5c73287ae80d33b3c76883450856019c04c83bb01de020421f85ff1db60f6c03480f71bea1ab43b382831d8a3b1c766857b030e39bc6ea44eb8e1a482476784eb10ba3b42275c3bb0a6a03bc2758ed9085a06242dac45107fe14c621c901c89d73b3c29a83d709d638dc76d803d02a21b8a275c3bb0a6a03bc222806d05260f5c2c58c4f1c6e03e4767815125de1b4c36b86f90e0e131c04c8ca1162e325c0d644c781de3b4c114842908a111262228081050a37d400c844888bb051c0328091031210b429a80ef010209b434a88131b061c348f88ec08873130428b4321865e0c821d6c0e702a201da1d4c3a90757064c75f43a9878a03bc21c806704ee023c2638695208248241d483ab0af63b1484282c91d7e23bc42b43ab811e09dc21c806701de16d21d4c06701de1a549048edc86bb09dc95f42e58f860e920c6c18d05a3007c2248ec91b2e03b41ad8ed301220d4c7678ed5083a08a42148ed70a6a0f2422888990ef239ac3b5418da56606342c98ec4840f0204134827105a1063675f849b256615d40348081191a322476a818d01de161c2c58edb04f64bb471582071d823b3470480950106498485042d19bea3b22103d2b30aea3afc0c282071d9a03bc65d92ed1d8e384c760418d9daa10bc0c64207859e3dd4103418d9d223b6a040c18d1c6e02041dd8ed501863b5c94b83c91d9d06360408ed503030f3c76b4171a5de3b3a040ced702e23b1476a8081085a3b640cd8ecd1d7e0664081818d1da210a476980ef0a6a051c63b86f70e0e11641ff82d081033b540c080811d9a065c0cd8ebf02063b643b191810dee0a6e38387ae81033b5407780811d7e05c47628ed503f303bc13c8e2a82ef367476440818aea063476881771c6e0f5c0c68ed11daa05c476280d701860ee437e801f06a60d74769841d010202446cd813d1d7e33ac766819703363b042758ed909962e620bbc29b02e23b1413c81ff03f23b346ca82e502ed0a6e2ba818d1da2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x38dc030824d011e45548c78f85046200840368081044e3b4c04c80db0506095676682cf1d7d089e764818d026e3b1c1398ed501de003471b8061044e093611881371d8e06d47658ec9004201b40c6808101723374141832f01b617fc15980991db608ec76985bd0b3508c609b8ec704e6003471b8ed501de3b24010818d00c2109c221843d088a3b647698edb0756089e2de808f1ded04de0068e37026e3b2c10c8ec31daa03bc764802100da01840408767044e37ac221843d088a0cbc7678ed91da63b6c76683cb012209ec0c38e18826f3b540778ec9004201b40c6808104621d9c09b8427088610f42228ec31db23b4c76d8091210e09ec86b825484633b540778ec9004201b40c680811d8e023c13990b3231e435c126823101b6109c2218ed904ab40cc75f42319d8e026441c82311da50936763808f01de003471b8061050a0a0c76d8ecd19ba1f0a118c58b1db616f441d41379daa3b24010806d001a38dc04087671bd610f47678ed3022700f41e5811280430084768818d001a38dc0408ed501de0f1421582311da6352c8a8877d026e3b1c04b86ad1d8a17fc2298edb1b3609ec1888deb04323b0a09bced1031a3b5412a81371d8a093475f413784623b4c0108081026e1ab476d85bd111909561188ed31da2003471b8ed5078a008404082551d8a0a047c981370d5a16944518eda84ab06340068e371a961d7c8b181b504e604142ff8edb19ba0d74141921c849b10ac0068e3701de0184765832f1d9a33741678dd5231e3e12118c021010202643568ec51daa3b440068e370bfe3b6c13d831104323b0c11882ad0ffa4182118c00d1c6e17fc76d8ed504f60c4410c8ec30c02180c6468c89044e3b1c1d48ed904621a4c12a81e914d215c4212871a8463003471b827b0622086476182271d8e0ea476c8ecb078a10447678345066d089e13f90a680433b440c6800d1c6e323464482270d1a1a4411883210bfe3b6c76a824d1d8a18849b9824f0b220b94769843f1db20ea47638361004218ea172c00d1c6e03bc6a591511b4d093611d8427001a38dc13d831104323b0c1268ec7075206d41724311801a38dc077831086430ab4118424f9d72426c1324231831a17fc76d800d1c6e3b541e280ef259e109c03083211d8a093c7618ecb065e3b3411881871d7236547638f7123063752190c00d1c6e0f14213827b1d960cbc7668187020a3b4c21f8ed90f5e1a642618780849f46a46e342279da23234644824f259e1804113424f8c0208ec0c68427001a38dc6468c890bfe3b6c76a86030d26093c12a8ec71d8606cc1d482e58b363b642de897e844f311c7654207878a347a0c6ced5040e17fc76d818d1d8a15ec7688575044e1bf4769843500da003471b808101de0b9413f87670566110c1268ed91d86086401d8ed705db0f3c2978b491a3d0b9607785ff1db60634762857b1da215d411386fd1da6024413d800d1c6e3b1c2de82351d9e0d4c9598ed90a2a3b5a11ac43507961f62113c3bb031a3b142ff8edb04f60f4c76a8ecf046a020403687671d8e003471b803d1daa03bc76b818d1d8a10bc113809901b60a0c6ca87a900ed089e1138ed4840f06347628575010217fc15482ad1db63b5413d857b1da201b410383bb07a63b5c76782350ece036c7638099044f14d41134235888610f476c8ed301220b42103c0ef0102215c0068e3700c2081c37e84431da63b640488d3f1d9a1a640ca86950e2217d411a8ec685a30f4c7678ed70776003471b83ab1131081e03680db00560ee20c6c575001a0a2471b40698d8e083a006c18d1db6003476883d705a23a42006c0691d92365c76a80ef1d7e3b5c2158185028e0f0c103800d26cd06360348ec91b2e3b540778ebf030a018c217818d1da23b5c0a38e110de1081e0a383c305d9063676a842f0bca01a47648d9701de3afc0c283d71d9606347628207011e02440468ec71da63b0437e85750e1e38ac76682c9195d081e1eb8ebf040e3b642758ed6840f3b54077842f1d7e018c0348ec91b2e061434a870d0bca3b2c0c68ec50a6611541ff82070a623b4a103c0691d923b5475f845d1dad063676a8c8d1912164c6b68e610d860d7c93a821080d337ec0c680691db5063676a808108920c847688db11da501a663f8ecf01ee37ec76a806901060d3c00f8ed70a6a0f241038ed1031a35b429d83fc840f3b5476b83c9085e03bc75f8185074236c41a282e5040e129a034cc7f1d9e3b541eb8ed10dc636c476c80691da5081e769843f040d0ff64dd8e091d890c8622082851be90bb60c282e485c33b44762826d00ce03bc2138c8f1ad63b6a0e1cedb08823b4c2238ed919d20d2c048806701de109c0e18ec704d6062487d41c58d86071216ec289088632346448ec90ffe3afc6ca82ed0d9a4474108820f05920a3409c81911d990a268428ed5048b3b2c118c2c905c23afc3ea8ecc836f086c07691831b2a01ea081cecf007a0f3c10d81131da61b5c38386cd223a0f3c10d8005087a1bf46278ecf11de3b6475f8d95036e46046cf8102836f02e40c584c71d8105c675f8191193504ee76b83c7224a3b3475f8d9503224d9a09bc28f0b1a3e4a088c35318e902ce0c48db480430b7c7654005805e001476880b31d820084213843708623b6476984e11bf10086010813b1ace3afc0db80fb030a) (ReplayFast.packedGroup 6 0x308c0b48c1f13d2076c16087350e8a159409885a5176104ee43c856482630dbc09d813082e311c41da84a482d31914323859d184504ee2338bf882630d9c1b7813117f104de1aa8df8826700bc73441038d220cea05dc2ad067102d663783cb1d5d020615b92e880db119c98e406b870a43aa01ac5e10ae5004e00b92ba801f104c927400d8212425a005c0ef189500261a38d8a800b00140048ec504da09ec0bb4009800a02ec0068e3700123b341378ec91daa09140074009800a02ec0054005801a001407c8012800b001442b8d9c800b00140048ec5001732fc75f801301ba03140068e370426164c76a8c911da100260068e371b2a002400980dd00163b2401a8325067e002400980dd001a38dc03a8e6b000201aa01ac009000a3afc01a818500d7002c7648ebf001a2ffc71b40359d7e004c06e800d1c6e023c04680b51d8e3b0412090d4801700240028ebf002603740068e37030a435476582c9065e002c047808d1959002e75f8013030a03740068e3700c23942004c0051d7e004c06e800d1c6e018410d82191d923b0c765832f1daa05140c280090ed61b3400580031b05002675f8185001a38dc0a2808f011a32c4004400b8026037400681811c6d001675f801301ba031c0068e3700c23b340c8800b1d923b540a280051d8a0b3c62980351d8500160058ec9000a3b34007c00d1c6e426c761803b00263afc0a28ed5032203740308eb91d8e37548c18812801700140068e370016087410d80811d8606ec762400b802603740068e3700c23afc7668191001645548c7914500d63b141678103001e406a035c005001a38dc035803b1d8606ec00980c5041901ae75f8ecd0322003471b8061002603740058d952259002e0028ecd1d7e004c062808f0002002c763806b1d8606f4040806d0d9a442408190f71d89040e16782008103004c062800d1c6e086c1068ec480db004c06e800d1c6e365403a406b800a3afc766800d1c6e08740358ec5059e209a035cf0d000b3b34035808d1d820014040816880d70b2475f8191002603740068e3700c245548a28ebf001a38dc00280810f8e378201ac0090ed6455486386cd231e000c00792ef00ee082476783c50aea313c768400980263b5475f80dd001a38dc04780091d8e04cc6f590411d9e1b4c97740218a66146a009c0131da201ac010844307563b62010ced500263b44036800d1c6e008401a8ec5043603b404081371d9a361c76381030aea42cc88486cd1dae365440241039daa004c768800d1c6e008401a8ec5043603b476b8d95079e01ec6278102826f3364035ced500d6004c768806d004200d4762826d001a38dc10d80ed010204ec76381371d9e00f41e5810503e61b34048800b22123b4c100843d1b0e095209bc13b1d8e025c76a806b00263b440368021006a3b14136800d1c6e03b4030808106a604dc8aa80911da610f46c380db1d9a0a2c2f680131da20244769843d189d04de09d8ec7012e3b540098ed100da0084040813702e20ee46c380db1d9a0a2c2f64171801a38dc030802101da00d4762826d00263b4421e8ed30436110c76c8db50e4e0a8c192813b1d8e02040b88cf31d9905c601080351d8a09b4076800d1c6e018403580131da210f476980910d2a1c342218ed91daa111476d86991b5e3b5a09dced500d6004c7688021006a3b14136800d1c6e086c0768061011e06d465d8dc322aa15d438f9183020a3b3c1a981370dfa41747698edb0b7a08b209bc00d1c6e008401a8ec5077606da082c03d0796347a035ced500d63b6401080351d8a09b4076800d1c6e086c0b88ecd00263b44036842f08523b6c7698099162d01ae2168ed480273b541d08021006a3b14136800d1c6e086c076808119460b841e2842b1db6004c76380970516036c75f806b10220412035c191026e3b32009c0351d8a003471b8021043609b421580ed078a004c2ba8ca31db60e84170806b256a3b3209bc2910102062c760809521e6036a082c061100101ae01a8ec5011e10ac0068e37078a0084136821b01da018466c8800806b003471b802101da0414134828f1db60a1c7638ed5006a3b441e281c31d8610bc047813b1d9500d601a8ed5020a0a1c763828f1db6036401080ed001a38dc42f85931d9e1bf411a8ed2806b04141478edb00423b541438ec7011e0a347668269019603b40068e370776070c761818d077610bc076800d1c6e04dc0dd806b001a38dc0028035007a00cc767837d03d90636010810504d20a1c7638ed5011e07ac768818d038907ae0068e370b260b4416e8ed8838b00341d083da838700ec10e80790daa1cb411e418d801a38dc10e8ec30376360209bccd903e5041676a8021001a38dc0408c8d191204dc768842b031a15d42c685910b123b6c13881c3038a08747618ecb0fa6449487b85f71d9a0b7c75f86990c76064476c81051da610fc26e8e06838b03b40068e37040e00d4003803d00761e447678ec30eca15c40dd872d215e07aa0e1c00d1c6e1b3487f8cd2831b04dc76880210526003471b80811b7e3b0c01d821d040e1b543968d5d041e070c7c941378b2607142c98081088a3e4a010c00d1c6e3b2401081371d8a164c14441379daa3b24010806d010208c409b842f08523b6c76982850132036a09bcec91b3a3b240c681371d8e09cc76a80ef001a)) (q (ReplayFast.packedGroup 6 0x11bc62b8d030ebe1d9c1138337087a0ecc62740698c6e01a22a0c5a30a81146e0ed851a8a831a442d7854107e6194423783b90949128627f8b6c86631e442d7879110261a443b285290a4e147c28884a10cb20cc423784e90d0a1a3c41285cd104e44e42f286051112339a413cc39095e303a412c5ab0a221a1434788250bca181485c8ce6904b44e439248138eca147c408c3030ff91e463b2851f0942196423786910d0a1a3c38784a5102237dc37e858b0f221812408c5290a4e1964237868b0cfa4d9462f87b8900b2fec2e68bfc9003251c2e6894a8fff17345f847fd967a1f660d48af88fab30cc61b8eb318751f4e5f384af17a11ea646c8b608ecb3fb425047638242248a37acb29095e2d4a361c12102322442250c3310606128436186f50d221a1487a85a90b560adc38d912f0e721d943f78b5324ba3ff238dc1a916411bd634886730d0a2bb487a81210b5216ac57c8b5722291b0e181833109421b0c29686730dea2a3409085a90b562a4c54b91148deb0cc425081a90d871a4434290f50b522ae4090867315ae44542b7c5ab152d128637a87a90942138c3b185cd15aa06a43d444e38a3e0ff2250c7a909c61bd4348833104761f4c2e6871b0ade1a441f9833107fa12842d786c28fa70cc415b87650f8f0b0c3e1c121164915be2888d29100e202483f856e8f530c0c386caf30b9a2bda271c30309c62e3c2e68b9289c7138c2e68b4689c71bd4348833109c6147c0d48c3889c70fcc23784e307fa128461c8c0f0b5e12bc62146f58e1a2c74181870d15d61a1438686910dea06a487a8aaa8deb08ec3b286f50a2234a4404856f8e7e15ba3b2c30b0c9a1a14347872f20fe3ffc3a6869d24260ca238dc46f09c631cc288871b0ec706a4568471b9a52201c83f8595804a2c8a2b7c2b723ae341c8569059058615bc076821704da31aa198c46f0d221d8c56783311a061d9c11385a30df90cc63b1882b0e361f0c342867d0d161a443b18acf07e61ea43df865908de1d94198810b0b2a0baa3b2c7650f511c6e3b18acf0e3616c23e1c6850cfa1a2c3488763159e0fcc3d487bf06060c023dfc46f1a06005c98c822709861bf23d4c30305f61d8c34883030e361a143d4831b07e62b3c2378d03092243d425081150826058c6e987230b9a1efc3e187c7249a12dc8c38e328f8f2a1462147c3987227bc8ad8c368f7f2d6c9b18bc28f5311bc993882a8ec71c3418186910d0a1d8a3c8c46f09d2149c2948ce68ec743d43b18aea8ecf1944252476588de2d623b1c1a916251cae5b581a917c91c6e23786911dea19941c1838d1a061c6c113427584f209d47d3401788de13a468190f50d5a005c862470d8e5634b42378691044e1c3439583ff1dea12441c1871b8e36128623784a08ebf3bd4237865118ae340c1c182270b3e128495984a48e571c342d4870d0e561d7c2d5851f24bd1d7e237869109c6129c251835b087a16ac822472b8b9e1cac592867323411cae2e78b4e8e4f06a46004725a39a3012391c8f7168d1c3e00b90b88e1b1c3428f83030ba6173c61581a917151c361ff86f588de1a44378c4e3233e129a371c3d3094d1b0e5918b37095e2d12166c62d0c4a18cc31c82cc8d5b048c092803286c3192c1b04699830a48a223ac0ef0de10fce1f984748c5713fc66f443188622092310c4011d5508b6354822c835f10ac0d7460f8a5a04c22fbc0f70c5517d68818cd48bdb176c62d459b81be4502189c2ad062510660a184188b330bc445244dd8bba13722cbc467260d11f62e6847c8afb19a452045638bba4b0229cc3bd1a690a9618182a48a631774969451b8b9a479228ac6a11b2513c627f888482ff13fc0bf44eb8cde3d8226ec303258913462858542898f13c426844c385764902257c4ff239112360f481ed037a4c4222ec05720e90cc6093812b00b21992196c32d06621a4a229c28b198902d605a8c6f078e0f0c1df8ea8816b02d422983cd07923ab2229cfef079e3a9a05ac0b51fe108161028fe488930d9c08a8494859f177415682cf258908860fd8220886f04941c58494839b082c0e644358a9e2d42213c4b31ea110462a285d3207222020c6c64103190ff63538538816b02d47fb40bb86061aa405d41c1838215b464e43ab824212321d4c1dd1aad0e1610b904c86fb195425243618a96179c2c0435f8312061c401434f82422dd2125c09f0a021c8c125433f8bae4d3a13fc08f232d08fe13f823f1dbd0ce6234851f18e60d5425042e999563e0a146d35d18bd01a617482eb051a01a20a2cf63028a39f219bc4671a06124402c839906a61292190c5451056143408a8c5706ce07aa188c1db05cb1ba433a87450e720b7a170c5d503ba1ed483f82dfa42e158a16ec4f7095d0b4617a8df0859f07a40f685dd24150a262158c90850f04cc2ac905f205d09ce2c68c3e826f10fc09b4009886a002212ac25504e6272213fc09b047e3d741238f6684e726e412a836b137909567be89b8849b048408c8948848b13fc88d42418866364211ac6e70c1e1582086c10d22f508c62e985cf188108b618185dd262d089e9928df684130144054420183b648ba0f9c60b197907ae0ed813b058d0716026909483871c942b141b78bb61a9c803418d8d4e353a0c0c38f117505de307900c82d31a0c21241318c8e19143068609182e) (q (ReplayFast.packedGroup 6 0x2266009889888bb004c22e46ad80261ab2086c0130219155600985549877004c75d4c33802635da611c01324c1307e0098cee982f004c77f4c0180264a7a5ffc0131b0d2fe60098ce6962f004c58b4beb8026418206dc01301b500ce009803288db004c236485b8dd61b9c3f2906310b507ce0f98de897cb178c6a94bb1a0fe00925d6c1db0a8a0adc8f9915e972706a454d4b77a5562c2a5bac5d50b9a28c227ec37309fa48325b6c66b16112d262ed9026868b0d141ba4529856e14a2330c6070c2219825a3c1cf232502062ed88a480bf192404040138026017a4dcc21718b1004e4dc8012965f04644114b2b9e62392c10c8f2a965314048e94b1d8a0a349257dd2811e852bde72d82171cb11bbe88486cd0ddd2a1621583a4937326e454248698b9e474a02fc05f10d12bce33692ea95d70d9c3324aaf8a8a07aa542c6a709a22a12543c5e304cd2a162d58c9e94831a9c30249bd843a3a124dcc5091a1526be3238649131917e62fc85b0935b012c04141ed83da39c24c8c17502e600124bfc5bd1fa107b60bd81731dc5013602681ed010603146df81bb247902ce29980b280130ffc004494da4ea45624a4c6ad092907b602681bb0b5607b24a3c42b085e10a47fa4923885e115a48fc04d03d9219e2d1886691ef3e0c45b857291df105c65248c780a607b2220c44107ed22f604b9104816710a407780b30fe122ee2a281db0ac922963208b2e91473ff480091768ec71d8c8154881896212b451644118cd2104241cce890009209682182609023023c13591548ecf26244c884ad13091c3e2108e4108351c363868beb0bae2992386c5d50ba6290a2d6c5451101112e98e863516a1102e80a83e10815005e387870d1022112c0d4801688971c3c22586850cfa1a2c348876716422ce4090899f0b5a16a459b45ad8a8a07ac1b785af1605005e387830315e2005c1818aef11461a1433e868b0d220c0c22585ad0ece19b4387801716ee26b42d48b6f10720c422d6c303104a12ac2d688a38e1a0c0c57c482586061c343488685104a228c1688af8904b209439387938f26419a3b3c8bd05a219442338c570ece229477888ba917b119c6818c570ece229409988bb87a64aca433c5af0b52219a452c65112b922362d4900290cf19442338c570ece0cdc1bf92e090c70664861444b86061c342d18af90e1e1c342d1844a8e37119c24893190f4e4c2a2ddc1590b7600b4239810b04924ae2386c71b0e1e005c9ac870d165619b48b0870d0e1e218c59b85cd1675218e43184670e1e1c3498e8b130b9e2cea431c70f0e361c3400b93591642445495585a50b562ce459b899f22ba46b2386c1a90e1a005c38793590e360c0c8dd8aec8f4f0d4c959470d802e1c3c9ac871b06061a44345867d03522bbc336888d0e1a3c54539470d802e1c3c9ac871b0cfa1a2c348830303522bbc336888d1c36219c43188a515ea191c71987a7034a242c6818123024a33bc38648a58cfa1a2c34883030352219c431846709862264451c1a5121522662338d0326321ab41a98490911b219c4318467097612dc681849112162ba41b38acf1dea0dec5758af30d5a174c8d1928315ea130c5394889a6c62c32442cb1510bf173c5a14857895a419a42ac01925e920ee08c891e907317345b8471b8d220454681871a904f0464486471b82421c3c18186910e36209608a81211a062bb23fec2fb02b11f6662790be829b05440a681471c851f5e13680f12666086c86747bf863e4b7a2ddc1590b7605723d3c2b5056e3ddc53947918262208a3b1d2b31d411d267aa84670ca21d9c1e983530946168c95940cf8242033a393c02514e51c3e34886850a851bd60908a788c87415c45b452781be389a198c1190ec50b7608c894c802f1a1434890f506060b7419887fd0c86005c27d9164802f190c181833105ba005c32c85270ffa1954348866908de2ce453e92830a022c4c248931d06ce22f459b4643802e1964181869105ba190c29387fd150e1a3e15b8d030a5304544114527802e196432a82dd06060cc429485270cd213ec0d487d9254212b45764529802e196416e83310a4e19a49478f171641149e37a8b3e89d31c9c5ba44e582321c5a00bc303002e215457d4017802e1e42225c1a91679005e348846f0fae13942888331060619a43df801709421bac403844b0bca14a429384e90d0a1a3c3878ce70c09005e41387bf0cd21a4423787d709ca14446fb8303066213a4345867d0d0a218c27d87a725060c1c5398749097634b4248890b06aa016494f8825002d209e3df830315e1209636387c48f7f209427d869108de1f5c27285110f7e26bc84847bf8d2220942808b13194e2b3c1f9868b0cfa1a143df81a31229209619891648faf0cc43eb81630f2220948b28d2d194d20963eb816305ba2cfc69686f4902730ec0d48b948f230b74408476589f62c4a3afc4fb16791d2627d911285bb0b742a0c651087b11bc28f84a285bb0c0c198854105ba1a4421e83030e362bb216ec691087a329c16e8aeb15f62bc433487490b5b16bc57442dd8d0a1a4421e8ca70eca1ba43768f170e8a1d7430b91b30ebe0b4416e8b13118e0dac59b85ad16050b760908ca71e2e1864376875d090e0b7425585af12191d9633488548ebf3c5c0d4928e8e930dac22684ab1a5e05ec3a4443d8ca2) (ReplayFast.packedGroup 6 0xcc683f91d7039e41a408a8835004a47a447690f111d50b36262865b05fe0b34324865d0fca41fc834859d1602093445188350e2d0b36324865d0fca41fc2ec8331002e0b32198c33120d113165a386490cba1fac3a5865b05fe1674262812b1e92093447481fb06c224ba262c59d098a255c451892e898b192432e87e520fe19ac834811521e220d426285cf1241233e2e7896e908b421461f86049053086c46742cd9bbe0632157c5dd018a0abc166825e881b192432e87e520fe1034414900320d120a6324865d0fca41fc83481151e0625522aec6490cba1f943da8d010b9a41fc335855c8c3713ec78d440d8c9219743f287b51d4a340486585cd0fc61cec83f866b197a477430d840c8e3f3d541b38d011b5e375c56783388d8317442e78a228c3717347fe87e30cd6192415b861b19791ae633586491736488c4518844898b20a4492440d808e33042a3866b0c920adc83481d3081a22c41a481010d7a1ae438f86c1098a170465b8277223137c62e885cf13fd379627c8eee920719944814c4b8ba24d3a2aeceef09da15725bfcf8f143915768c983670aba312a4aac95522462dfa290c5030a4132fe2a78cbe9917176c645471d8cb61c72491c0f1124505de3038176804310b401040b1837602c22b0c0ef0ac10a260738288956b065c8614a5f8a4a14ea1f9c50707e50e1613683848db310a436c42d380ca0b4a2bec5cd0af90cde3288336838717540e14a4980c63842176c0eb05d9158e181856282ef19c40bb488181da3792005c189001500860c480208163007405842cb84d60b2a2b0c42b156915264408a5e86d30da42a4856091034a8c44084b7149133fe2ee818c8cc33c6c3309264995b14044a04227844e0fdc06b8cff1959253e25884bd129d186e2a38da108f2186a61dc66f1bfa30ea5fec4fb17f937ae27a8b349bd313d49ab4de18d463c6a55bc4ff09ea2ada6ebc4f5158d13de55d84f715a1375697e8aba9ba713ec2808be2898f05cc2634dc38a022fb26b1c6810d0a097a451c5e71145095e0cd8d628157095c05544858a0212125e3c4f5178d271628084f5138936d627f91be9b6313ec5684daf8a022ab229fc6690a7d369e56891c9157530ae60184af1855233e13688ce99a70c0c2ee8cd3062503e603e80f89b3b3b9478c4bcb89fe2f2a6cdcc05096a258a61cc66b251212b461c4c35981612b461a4d9795a612b455e46f188de1bc26cac655076642fa6c9c4710949364627d85011555362e27f850117a1361e27f91c49aef13fc27d8ab89adb140427d89c6940f35b450385cd141135b62e885d515b935ae02b8032988317446204d67a016292c2e88c029abb13fc2808aa699d313fc6744d578ba2272a6a9c4fb09fe2fea6a7c4ff024238b25cec2271a5928a65ce8a290b9e28c25cec5d10bae2e72517cb75145d352e2f188a498eb190463a4bd58d5a340a554c50109ea2aa2242c4f517a907ce24281f29a7f048400246118e5e1cec82c44858c22121269acf910d3930ee2378c3a9a63334c12f4d2f8c920adc08e84b51c6534961b58bec9a3b19ac50e4cf381ea0822677c47319a911b61c1846c99d717847a34c8d98e6467c6464ce98a02270a29fc66b13f111b62a7839308d91486290853e99cf13d42808bd699bf0bc466ec31705cd336693584ad24dd335632c92e292af068c0d48956908b21142808be0908b19cc4224cd3a38e098a663cc011eed331632c8467195132fe2a8876299770a0497c4cb58c6e4ae2658c5cf07c24752657c5030d252f2e2808bca94b7292c2578a5a995b1f8421f822788d2141411342cf86060b3a654c6410c7619ec2494ca38c8219bc234863a8beb01fc2fa446d8c8211b46114ca184622fb264fc27d04e23f5264ec01704c9326e286846b092612441bf86ac88d71434235846d0d5a0e3c24c4c97a52e055a463c25f118e098a64ac02321d9144e40d86ea89df1914277851320b5323e2cb83991ea9323628f8d1c8497175c1254c5b89f213dc5e54b978cd219ac6204b93862e036a5bbc3b326312d7e2808a94825304240944b2989fe14045cb4b01a0fe2bf68358f0290071c74585469fa16e1a7a38ec71d14ea2c344018afd16da2c145818c6b248628441168b011772454a57ec71d161a200c28486a9160a2bf487a8c5a95fb476c5b68a898dd61734584488997724b9a401cb0d10062c1457f8b7709fe32446eb8afc900729d458690770fca41fc0128afe8e3b200c5448b290e3a222428486a7259214f2594cbbb16be32343248b6d19222e842e98b28951322245528a9d15122e4c32286a70a12324429e8a950a22174c280869e9007200c5868c8f2555226e2e9889a99231a9c2684c8f8d4e2c1457f84ff22ca174c2688afc9007200c38e4c8d83522eda401c889161a41dc40187e50a222db45828aff25fa174c1fe8afc97471aac1a04ae989fe13d45d1488991122ba238ec71d15d1322e158860497730c1c4474a2f945e17445dc4c89860e0cf263dc4fb23a531de1b381151a2d1c760d48b028b871ecc38e85c298eb119c61d4b9989ea14045cc4c6f89f62a6a635c4fb1605316e27a8b009737140427d8b9a98a7314c62d840508023c1262dcfdf08123c22629cf0b1fce101c7f04c4ba0f21032621d03522ad22f607a80ac8027004c45e494d802625324a4c0131291)))) (q (q (ReplayFast.packedGroup 6 0x54324865f0fca41fc1a884a087bf40641334351802a0d444008be286a3124c1668015248e073c324865f0fca41fc83481150bc21d1c68b836712ca010c15b87e30e7604f408b8801118a2ecc60a859d13de30c40e881fb10a215341d1846107be0d42400c1a907a11d1e1c485730c6a1252249c01507a2124c3a380150c92197c3f2907f17d21c5c4e547478ba62d0a249c6490cbe1f9483f9069022a124c250c025229d124e324865f0fca41fc3da87e708ce34b468b849306ce3bbc11a8c1a87a30f4400a8649056e208c08a81211e062dc21e8c0151706196c2508b690c920b3432f82b7095e208c3f58b71022a1d1c68d8d1716b60d9c25b844d07a20bec037815e8f53185424544a1802a2da45c580150ba6140432482b71046474c08a8121199234b45b8433186d62db200ac3310942192432f87e5002a2ec403681a919222c82393c09701260992360d0191cf900561988c9106621284324865f0fca41fc2068015004a19ac77781a91009005600a8d528abb2b3c19c8f548a2719248d244a189420cc4324806d0cbe1f9483f872715d912861988c910a26128433586490cbe474c3f285cd20fe23ea289c331081b14344754331881a0cc4324855d0cbe1f943f18fff0a2624bc3d484ff0b3a1b023d4c6490cbe1f9483f866b004a2562289c6490cbe1f94335851316021ea2360d1e917a246d45e645b78a96179c51e440d8b6e1784324855d0cbe1f9483f83310d8211fc01286490cbe1f8c39d87e520fe47a45e8840d138511fe23f8f548b6f192432f87e520fe16dc3d480250cd6486477747a9802a2f2a378c5dd1c1916de2ee86490cbe1f941988f550b6e11fe927847e8d83140c28f86f08abb15746c3866b0c92474c2e791a516c11ae68cf84a88abb24bc198447f802e063423ec31b01090cc6198866b0c920b3409e865f0fca1fac3f1907f0e9611f45e4847f1dde173c92390690086167401286b888fb192432f87e30e761f9483f866b059a04f423384931dde17342e7847d17be22bc15b924720d2045c4b2804317a6271c2ce81d117c2152c8f981fb08c2214223ec1a9244e0cc4335864908fa15744348b628abb19ac25b91d30b9e2d942d58b5488fb489c335864908f911fe324865f0fca41fc335855d23623bbc00a906908fe2fea2aec66b095a4864777801518b50cc6198855d0cd619243608bc911b22562360cffd0fca41fc335864908ce124c65e85b3835249aa249c4ed20d6124a2aec6490aba19ac166813d0b662f2465e85cf1ffa1f8c3f5874b0fca41fc324924720d2010c2ce88d90d730adc39d866b115a270c5e68903022e07442a591f30b060d3442845b38cb6157417d82cd066216ac324866b12ca167435c8cbd0bc2005c7fe87e520fe491c83481cf022a472c7f485b31fd617fc1338c8702bd1576324855d0cd62f2447f8cbc8abb19ac2ae922512a636622dbd07f20d90cc691383310d8219ac6cc4331a44e20042f0866b0c92196c32e87e50fd61d2c65e85cf23260bec19887a9039e25948e5859d1fd22d9c2d985b71479259669686650706089a400c6491001256693791d292a717342e78b148d6b33042e08cb704ee1ad24a0c5cf142524d627a8c129257197c484d1e90fc91036185840c920f294c92989dc920b3a6474f85bd1d15240e5e681fb1385240680c8c7f04cd23fe46c921888d73af49a8846b263923f62808eee91f700945b748b18cd6312a400c65d0fca489c33586eb23d246e225dc66b233111f62e691d2859b0b3423e8801120e12f425a84bb15422afc56a8acf0a123d546ca8ab11dea0d9c57091a315b9200623e82cd0c9223ec495865f0fc63ffc400894b095a25644b28d290a2214ea400c64908fa23ec32f87e520fe0b3457e86490cbe1f943da87e712b212dc49a8acf100216ac4b048019282174c4a08cad15e608d4575895288fb0b3440088b111fe11f44828901096216ac47e447d9162200416688ff120211f448448ff900222c4481806d11fe173c28091651211240e40088b1120a240c3228908928b0d9c90649038b9a19ac6d091d306ce13d448148b190020b3425a88b103462a32458c2cd097612f440088b100da25142848ef5154a2d7c9088a94928b01b43358a9b1b222aac2e7894491630b3425d84bd100222c47aa836713562a749848aa493573d541b38acf1b2a2b8c32f8da10fca47a455648b18cd62b4454d88b10b9a13b44a2d1d30c8e3654569493da2ca483456f49259a5a1994490c11506ce447a458cad1153617346ca8c57250e2b4a41dc51107f9200647d8801125e192432f87e520fe009448840158c92197c3f2907f20d2491c02187e30e760adc45890cb0cd617342a38cc11b42074c97e8eef0fbe045c27a8014900323ec32482cd0cbe1f9483f883b174a0094335894509f63bbc2d588009077192432f87e50cd620ec47584ed0a1a3bbc2e781a9127920ee83f892520d247a425b8115107601ac490492f8c92197c58087e491f7192415b8b2e91d7192434742cd859a23ac48381a3152123ae166805f123123a6601871713b1228e83f871783b6475a166c2cd11f6068c38b44c58cd63c6c6d884c50c36262238bc2cd14e513162a385cd03b6459a206c64923ae41f410b925a866347a44d542cd881a0b3426286490cba1f9483f9069022a0cc49298f030e15) (ReplayFast.packedGroup 6 0x174c4b7494196fe3e3c4a0497792ee175c4e44b61a5b63e623b2c5010ec92d7e58d83e116652d6e4e6809f12f521c64388e81042e3a3a2e1c5c31d492d565b58b9107c22df25a3d03518cd02ae02980aa954b3c6c55291d2854f17741538604965f140427a8bda960304542274afd985a06a45c64afb89ea13fc4e84af3917a1812575d26f0bae17444198bd8926b13ec49a41c38a8a070a086c10d09452ba62128051014e106c063917295c332f432e85c19b6a13fc2e087e4840f00ec1034ab990723ca255bc0a701ea2a42546cc4515192a9632386491b2d2a762e985d514752a6691d8b9c95234a6c5204a8d97da175c5334a8b9a4a2eea511c5d30baa288a541c23f028238ea53cc0d922fd22ce6068c090bce30421b2c63906c911ae777846a8d3719a434d484fa6aa097a425c8b3109e212a49fc5d5127d256e0d281a3170924b64ad81a9125929ce3378cae9253255c4944a5d8cd230e2273c3f30a0e139c0194a3d8bb215ca51bc04b2049289e62f84a48f3719ec3378679010a4c343cd48019002214a474c0c306450f061e08fa0900b23a4402493d830a100a305c4b10c1624f24e5c199094d26f6292852317d507b60f68e3893570d4c822497f879a38e24b2c32b1c720f044acceeb1e3e00124a9cf4b1e9e0f047a9439d9c9e3952114c229073a3d324a1ce47042e392249ed165129d24be017839a924b12443468572924305648374905a3121472481c5d90aa615ca0f6c1ed0432367247fcfb902923d8a47dce81077e39fa474c8e91d060f347e048e9879e0f2473f48af915e436473d821b1f2d22be7d689bd1f1922b673d8fa5078a3e8a452c059073520be417821b15f520be79d81411ec901d61368074900b3a147e183cb1f91038607090e89003200410d890490033f2c4bf8fd28ecf1d9c74183c31d011d9e1e383cf1f890a8e3b38e8480eb03a410d82a3233a01d23cdc42507d51d9e7e183c11f8d1d6673b8e79077a39d20d6c0e703591c7e33385b9077a16fa102c2050e3e20bc74d47478bbe22921b2c63706c91c7e7ee83bd1d291bb606c91748d734adc175443d8cb210f2305c943097a2ba22e5cc1f198d17068f48bc68b67140451b456f8aba32322aac501162915363da90cb1a0249cc2e044e389fe13d45fa44c587e6300223fcd730aaa308a0bcc6470c8a30d200ac01502f22a0a224cd2b10450ce628f8c7308de1ae20bcc17906720054224856f1ab911260bc8339002a11246488df109890bb621682ec889311242ec81790c7e196c00b82fb08fe138c0db83fd03ee0fbc250c5ab203111fe00a833914f219ac23f84a10b9e2a5427bc4b111b111fe2d584488673005422481790a1219ac0368f031eaa3bd408a8339155245842e5847f1be11126224867302f219ac00a84f715be42343f287b50e3e375227bc01502f2112427b854d0adf138c55b454d802a05e42248d5d09ef3c0c4908f5488930054224866b0942173453f44c58cd612868b291d30c1a3c5c5614449802a05e464883510cd6102e40f916082f311242058179002a35dc1c684fb0cca124e27a8ac488c33af48788b510246049460f4449881619cc00a865b0892118427b931f0ecd118627d8db109ea249456244498ce61312205c449081600542308ab90cb615bc46c4461802a102c0d484af1519112620580150cd6196c224846b0b9a0c443b344498816005433586630fca1bac2e68da6881705e40368179002a102c2248ad1241a0d9c4654449896e11242e68acf1539102e0bc866b0cc61f9483f8f1b0b9a20ac08a918a82f300546c884610cd600540bc84a10926173c00a91d30c8e16746cb4179802a1184250854d02f22aac25b8d1b152905e6696866b0b9e1bb48e991610eb2182c68d8d1706ce102c56283e102f21e6a205c66b0b9e1bb43ac84b708162a622a6c66b022a45842e78aab096e16ac54a44a1802a19ac78d85cf151606a45554461802a36442304493954e12b4555446ba4062aea230c01506a219ac2308f1b1b4e4834188916109022612230c01506a21126335893d081b119c224916086a317342e78aac859b04845274015802a491c16681d50c920adc411835107a304844ec4351856e192441181151e060d42166c015056e19241668823022a0d4409083d086a30054324865f0fca41fc8eb81cf056e208c08a8351081a374c878802517f9103600a82cd06a2192432f87e7056e208c08a87e50eda41fc8eb81cf081a11842d990f10941118600a82cd0c92197c15b8823022a1f9483f8eef08c2494c235802513b111ae32480150cbe1f9483f82cd056e208c08a8eef08c2494c33689e5056e1924924882288c3297493e84af1a5a293a206ca27170612bc27d8b7121e22da47808af3013e2dec2828b1d1a260d9c9588b5a86a3192432f87e520fe0b3400a82b7104604541a8840d004a3c0c601440d856e192441181150cbe1f9483f8465004a0f467818a4e86a3005416682b70c92208c08a865f0fca41fc2498351004a20ac601435188ca2974257882b149d08d632f87e50fce1ed411a42cd86a2005432482cd056e0f4423587c310450f4600a82b706a2192432f88230fca41fc206812111d10d4632483d10cbe1f8c39d87e520fe005415b835108c200942ce89d9180e486c60744618c92197c3f2907f004a23a21a8c92f07a2)) (q (ReplayFast.packedGroup 6 0x167435482d902aa2e74348833d062e49ea0e6c1e10086064478185971eaa088409380270399078602181910b323ac40e8d31905c6467c5ce419183a2027c9558043013e2dfc0c881d9991a253c8b2860b16510646355819103c1056e042832f03ed038e17880e2813f167404f40e382b228dc0ae409f81c60ab40ad80e30562021c2ec809f0c7e076415484ed03ee0cb411b42a99282378211bc15b01c6010c04f86a903b214a419d41d98d52176431f832f06664c5c89a8c27010a1a4c27681d90c8a2e0a0ecc9411979056e02180e3013e0bc42ec815b0ae6240c65a415b85e20ac494b871b091e057a04fc0e3055a056c04f80430bb24b5c65a857282b7027c0218a3d0c52038c197862f0c7e18d465d863705dd027e04f80e324da08dc0ad86430bb20aa4972820f0d2e22f4021863f05ce076419642e785ce010a0adc2370c86038c158929702b508de04f864301c6010c17892e50d2e0ccc19a8043117a35040ecc50f0f56136426d8cf4813f0764355905724da190c07182b105524a5c107809f03231a442a1409f8bb20d9c45e863f14e605bc613809f1b1605640c841d9a0ae49b4321836701c6010c178832f06664b9435588bd0c7e17645399135055205bc6138085041e027c6a084ed032307647ca819083e349b448140e38b3a038a0e6d2e507260e0c32b854f1802328c9278f2108da07c415d81cc83e307c435d823703924cb216dc5e10606099c2b1801d258602a2071c04301c60b6c3548513068214a634881548a27010c2cc80e306c6103e38d850505c50d8e284871a85c7119c32c927a85b7010c17880e305b61a44021815588ce055468142db8d520cf402182db01c60c5c17186a90bb24c5c233927a85b7010c178822101c50b662ec91ab06c50886781846702ab04cc66a40e383a2010c110815525ae08dc2ec80e282ab4b5c35485d9257218dc15e857311ee2b840aa42218bb2010c17892d7046e038e19286a9015a04ac77d870b000a3cbc79f8f43036609ac07182a10e52458c88c41e185e22e8a0ecc24d222a302a0c8c1ed254d027e32290770fca1e2c4194043808616740c89263013e35745538abf0cd621a204fc015013e010c0e8d2d70ac5069e5dc925a813f1674021819124c6027c6748a050b65027e02180150d5217642ce92d7042206449379165015a27745e88a53013e302a0d0c1fb1815064602185131aba064425885ab16da216c54a85cf1541064602185131aba468208fc12122d2009204fc1fb03aa027c77940438b56010a038c0f704cd010e02f801517a6196c021859d09ba0c4c15690191d723a3417e8071023e064425b8a95153e2a8448491ac83232aac0d3892b15a9047e324852902ad01c6021801500be137418982ad20323ae4457404380e216744d7865f0fca047c25b80430ed9047e4db91e9137d010e00a805f00e216744d7865f0fca41fc08b883523ae41a402182b70fc61cec11d855b0342223c183925b05b206c40f087d10e0901c65e98989138e192432f87e523d227ba02fc07117a6017c2ce811f096e28a44fe411f8b3a01c402f8bd324d627f2038cbd300be16744d7865f0fca267c25b8b6d12d9017e08f805f13fe198c3f291e91411017e08f801500be17643548a6f147213e468e8eee80bf047c207805f17a649ac514859d0c9219743f2907f23ae07440ec8673056e1f8c39d87ed0ed21fac38a829314b2212451f81fb044220d408b925b05b601c4428827d032214dc6c1411f881e233c5e9811f0bae29da467c6491c52494a207c59d135e19743f2840f12de47a44bc440f8b3a26bc32e87e5081e1db64c191e9131d103e5e9859d135e19743f288cf20fe41a408a876d1ada26045c5866d0cd62c741b3899f13321134207405f97a626ec2ce805f147627f64fe8ad30c0e191c3248d9117492b4e32f87e520fe494c92a8d910c26474a51dc0150bb21aa402f8a3b14de2b4c51cc61b20a619b498b8a3895a728ec53784f900be28ec68e8f1a94df2f4c50c4a3b80be26ec5e9811e834f191c3248ad2823f198c8408bd880bf017c5148bd3096e49aa02fc9bb1452198c3f2907f14761fb43b487e30e7619cc2ce8bd324d629644248a3f13fe191c0fd82b71e4a475c02f8117023e496c16d81d1060e06444288c9f0a6e069c6c1485183f61f8c39d87eb0e9616141d1885094b3173c2268a090c923c9408a8d2d14b213bc5374a3b8bae494c53b4a05a2da494a4feca05096e2db45cd8eef13f928165028a3b0a0219247928eef022a19b46968a5497b307549298d910fe926ee5e9859d135e35b44dd91d30cda184c3358823022a34b44f24b1d963a27924ddc59d135e197c3f28bd3119f26ec5ec88cf12f12f66338833f1aad26ee95e897492db26ec4b6833f136d260678d8eef131212dc4c04bd39d6200525e3c5e104cd2aa632f87e520fe2aa48e94ba59dde2b4c25b8a9e971b1bac889866b17e1149e8f5852681cb09ec0724b8b96da2e6c78d4b8583aa491a579c02513f92aa68348aa895d7213c10480c5047129ce3538a7295c331fc96a9296815b02b494d8af290672b84575926f106628e42e78a58970729bc78d494f929e2eac25a893896ff28a4258926e96e31aac5394b6f8ba617544ff4b678ba617544b74b658c8a19a42aa881b23a52d8e3228669211a474c3f28977241e) (q (ReplayFast.packedGroup 6 0x25416886770d0608ac3df45b388ce130c44c4599800a20e41238f3c8ac707740ed88e4873b254c1ce455f934a0e6424a45558a8a1fa22a6cf9d1f3e0f143ac41038d06040a29bc1cb109d0d163ab834484c7025c0498262890705744d6815888db422c6e3860488bb41ec7c140d581aa035c2fd43d1846a117219dc627229108d6018914c82ef07a40bb41d7802a075c19d83d10b9a120c286846d0a6e192456c84fb046914de236848303ae0f442e68da106ce0cec28682350cca37a2236c33b090619041e881d708da178c1818b71067614342e68deb046914a62f2854c89070f44294914303ae27741e884830a5317343358529263e2612294c4ff10b5120e32485cd0cd63bbc79284831b410f460eb833b07a21434572924d0d1d0f460eb8ae50c92491c79281db07a111b60eb846d0f1a491a236c4651419075e0eb92150bca2ee43cf43f18ea61fc20ebc1d7211a1f94334924b143a28642e6934e83af0cec23685e507e242343f286450cd2075c27a920f22ca13a62e68a1c83af285c59881d7133911b619d846b907644e21f8c46d1df2142c2ed846b1d461c3c1f88bea892713ec24944c789ea13ec52a4373898e215a1a0c6690cda27a219dc3170086073c47085cd248e2ac218bc043039e4cea021c043062e074458a4317862e0d041b981d1008648948b2833a86e705dc00a804303a23c0c2b7811509d10c5e02181d117960c5c1a0c04303a2217a18bd165068108061ee86b482f305e49694043862e0804021931f1ada14da021c5cd062e0dcc0bb8042862f0c5c10083730a521ffc284823509ea15bc5ee4235846a38d426c431784020dcc18b916509ea076458843178b9a2c62100c20106e6155433983168aab42343f2878b20fe45942e68bcf0a8f0484163855f19f10dce28085d3263e08d426c8367022a345c2e9823506e645944ee4537846a31dc26c452982ee005211ac2350c12181c70b452188863e1a289cc87194a0f6a274c48509b1136e09084d9a2c2181c3098822893300bc677446d8d561482235c6a9191511263379051010a110c8098f86881b19ac658440b81de2172173c3470db10b8e1568cd285b311ac78d4231896246820bbc17705ce0744171922313ea273c29f89f905b208c4206920c85c70744171833b263e08c43ff433ba4462fb45cb8c2f0462186c77791d3096e2b7c323833b17750b8e91187d304624c7c1a0417788920b9c23686a302ee273c2e9840a82ef05dc171846c88171404205446d88920b9c100c20105b3362c4e789dd14c627e2100c2d917a22fc409085470b9a0802224c2e703a22fb41188b971b86102c1a0cb9710b6301219dcb7718790cd663e8dc5043a35a2198c917034a2cda173c2e706620cd48b2931f1ad90cd619885cd0ba62c62198c2e703a24894191c88522c90c5e98f8ce922c90b9e0bb82ad0bba1aac447830723c21e7a171c3030bba0ab418984dd031a47e464389050af10b6e06288e9067906468f0931482ef07440bb8191151a119498f897c832305dc0e8819085b3174c98f4191a496226c4b7881b263d05de0e882e314ce05dc4fa81d5151a370c0c882d905b630bc3fa84b716ee2eea16dc1d102ee0b8c6e18eb103210b660e882e31b86299c4fa8a8d187a191c32f91d30fca184c83f9254832330148d08d9b096206445dd417785b2074416d8177046e0c5c925866912ea25bc6f2896685b70b6c173831685b72d9419842d982ee074416c8317046e191484683230fca0d9c3da8b631e06155408a844885b30b644ee897d13ea273c4c9837305b621e474b42d999d22d8a0bbc2d9066a074423281db02ee2a3450688fd14890cd616c81d106632b7c5c28a66865b0dcc1b68baa8647142432286690cca126408a8aa8862f25f423289f485cf27ac4e484f916c50b66171908d0fca41fc16c931e85c707445b242db92fa47744fa42d98e2e2dba154c291064508de5b38976844f313449f88f48443140c87a41f38c7e19bc40e84690cca130c23641d18b3a00d20bcc05115d5010e5b481a917c500d602180350b560732071c5ab01c5027e233894880d32c942e78b0e806b05e496b81d10cb6027c1808043002e18fc2988093190e07dc034803503e60882034c65900d1088631f803500aa25320f9c2af194907462d58179002e178465f80351202190c0ab417983a205e432d81f30b5624da0f9cbc90442089a0e8c5d90c7e027c15485ab03e62dfc0e841f3846e198c2e081f285530c1453942378ce608da113cf1b0cd61f0c70d42219792336411b41f38cc23c6c090926482f316ac0bc41d1984e074432286471b16216c60541d18cbe17048e94179844e2f240e8817919b208820e8c09f179207441548f1b0c0e07ca154cbc9046f468493742278d4e176465f85730c862b840ab422194ba474a0f9c65d0fca32f45c683312511074633187e50f1607441d5926e83a32f2488981f309d101a631a862f00d1027e2d5809e83230bc42dd409f83220ab404f40e388ce0e0c66a409f8086196404f84670b3a038c06b8cbf094a313c51e40e38086027c07181d083c30e4c1c185ca83b32e74696866506aa089a0e6c46726164c649598cbf07062492071c09f008616741b1409f813e010c32d8b7f01c6076449b40e38086038c0c8c1910b3a0b6a0c8c191008607840e6865908ce) (ReplayFast.packedGroup 6 0x3edc08380a10e3a3e22083c3ff081211041aa8fb0820b06247db842d0702037406381050efa1e8c22883ff080a10247da8fb10872411a082c0370702460c26540b39f7a019c1c08fb701661ebc3be8779020a1e842f88020820b0e048a88cd08167022c7db83810815002e05b8fb300ce3eec1c08fb701ea3ea40058fb5012202cc7de8271081502ce7da834b01ea3ea40798e7d00ce3edc7dd83810bca02cc0828fb0816710b401e8729080241cc3be877b016608743ad8cdb04d60ddc2e18620820b3ed41a5818901ea3ea40338fb7085a0e0406e81051f4e318c408410580aa3ed407a80f31f6e041408382531e59041e73e8e8d040e3e22082c34b1f6e10b41c090dc801703d47d48fb7085a0e0406e800b0d9a1b5c87f8707020a1144491834307fe11047de400b9f6e10b41c080dd0016115a082c3811f6e10b41d2400b80ce3edc21683810efa1de48a881051f36002a082c0f51f52031c138826b1f7a3e9c08283f700624bfa082c0f51f5209ac7d382711f7a03cc73e81051f6d02de7db8fbb085a041c20d8fb506b602dc77e80f301ea39f47d4827104d6100c7de8fa70efa11048c181058146104c2298fb11d1a041205bcfbb1f6e10b405b86df0e0e100a05bcfbb020e106c7da835b017e02dc73e80f71f5209c41358fbd1f4e11041ff9051014205ec2838f891e664c0c0de8d6a816f106c7da80b71f6e10b41c080dd09421b3436b87a10e0e16d2250c0370702132a20dcfb7085a0e0420d877d0ef6460c66d84a11f5203d407b8efd1cfa00dc265c3ad1f7112867db826f04e23ebc7de83ed07ce13042658ab51ef1106e1c08fb701ba11442028efd01ea33dc7d441079f6e3eec21681071dfa03cc2018e7d1f6e0e0406e88ff00c21df43bc91830016000403b440387023edc06e845687db04447d843819f6e3ee41e783c9078639f47d88fb301ee03cc0888fa91dfa3ef429a82710702041e7dd8189020e0e1e0318f6287033edc7dc83cf1cfa03dc7d483c31f660f247d881111f7a09c4217853501e63bf404580dd01863d8c031818508aa05ec202827f9e6609960fb8fb4820f3edc216808b01ba115408383ff080a130480e8fb484a30f341e38fb1048304447d941f782ea3de40848e9c836705d47bc419d82f63cca0c7c7791ef505b63bb807e82cf048408c893081e3046447640e58f7e24a2026c1410a4d00fe04285f5224a07da007c67b0bc20134007857104a61092007c04d23f242c4693867d0cde18cc31786270c620ffc2f0823b0ffe0e1c1c08901230a132428e8065001e099c1f6807f007e45c43bb86670d62063c072400fa3f2147403280970cde0ffc00780a304a202142f486670af210a4078826d23c21ac47488b170b7e1abc1a58241031e1462026c62f1a9219f433785e1047601341328d71061e003c63f80850aee17a4264816d127a0c1c2ff81b302ce372c20185bd04ee018c13f404d8cf617842b88425009a128449e404da3be178411d866f0cf615c420d905107ba215c026914b094215e42bb866702da1adc28e842b101d01360ce804d0d61215e8ef91e090934b6434947a98eba1ea2281c5030a3e343a41ac5d70dcd200e33490168fff18fc2b986790c751e6e1dd8573016a154474847678b5616743ff8a2923a11c860908ac08e3f1c7c4ed8b5b1a7d1c7e41a88af10e207543b383c30b82085c7a042298032009c45c88bf025e0484114471d837a4bfa2dcc039175d166627088a686bb2a0c2cc8ab8841b007497b41b5a47e27cc0ea8a64813b31045334009803e00bc01580310cde02243cd871d041a1474032871f010a17a403f831b21461b9496680910af20c942bb90e7263606d411a8a690476002458b86af226e03b4219913a801308ec2bb86b106ba15c439085b9013a0024171471f8cde007c017803120a2305c38f420d8cee19e4368820d051e181238ec71d003e1e6c01888491006168c108851d14ea265c0fd8b068f37406404180c721461e6a424c5a916151c7638e8a75161a212491981cf0242209c0e8846115fd21462ce929a909342343f28e3d14e91e0e33a8ffb23a5193632682d7252a1e0a41cc78b20fe4bf42a3c4ff0a8d20d64569321079e0f0c73b48338b9e34ca125c24b16b91ffe32f908d0c8e2efa3fac1e503c600ca34dc64b0d351fc6073807a8fdb16ac2ec86810ae631fc30246818d6618121c2cbbd178a179c5e0420384da085c87241698d0205a20d8c1b1070a085c10147d392d64d840ea8a248fa30f6497247bf827a255c0d28b808f73480452547b180b60154969476d98422b340fd89e68ed3126c3dc440d89e61032294c6a70a16176c29486048eaf20dc6c04753997e4942394c42908021ec2382c82b1949107e01e80e700ed053e0a7841f02923c420a6c14d1a411b660a38f6b1eda3b846dd8f688d77177403843c59d72421412e432b803624ba038c6e100e2021a14bce390d760f141954035a1e200d2125ca33052e092a35dc9911bde3c8a35ac9590f560efc19546978bc23e0c0bc468f8bc237241078e87018a34c2152c5e1003a079405282a48cc317842a981e30ae5195e81a85368c5319bc2838be48163176474380b1041d182e23081d08b6716cc38d439187020e44600446d824230120ddc1bb08d9182609089da8b83048452845bb8ca6033406580c90132))))) (q (q (q (ReplayFast.packedGroup 6 0x283c0cd8bff10a5037680c8efc817305ec77e406f80423bf2025c04b1ef2001c0b98f328097012c03740638eb61df42b0404b80423bf47db80631f7214bc21680071e66321c1ff84131f620f2403d84510efa4514025407b81de3eda037cfbb09c2218a031cfb9000e3ccc73e80390142090c7db404b88323d8a010c007033900460038f33001b06640b98f7880174ccc0dc8728800f3d8c0058021000e3edc0778fb1021e00340848f790a5a058a006c0071f623ee41e48fb68017001c010800d1ef2002c73e804b1eaa04ba005c06f02ba002a006c00d0a760082006c09500c600447d980071f62000422181991b3e003406d8fb5098209a404881851f6e10a407791fc806f00f41d640119ec60e840038fb100420284253851f0a4a00347bc81451f6d001e7db80071f663ee4050842b078600dc3bc8f63030a004201bc0071f6611d47dc40079f72008429680a101f6001c73e83d5116e11dc7b18fb70a76037425f879514be147c88e800d0171001e7db80071dfa00dc07d8fb9004214b4050807b07fe10147da901d175e10b428f8fba80f702847dc83cf0b361b5c38380df004214b4228842d08523eec7da8d9f0365001e7dc80a100024484104841307fe3edc7da8429020e39f407583cf02521df43bd918319b63dc403b807b1f12001c8ef825307d20444400410780b200041ea808281f7028400080fb02123d8c7bc818b020e3bf41e991810dee1c1c09492971cf904a67db800104123ee4010852d01d60f3c07c4107821206ca07cc3ff0826041c22840b787fe101c6438efc80433edc7dc8535004101061e98fb2804300847d88fb91f6e03e41dd80a100820f547d98f6308560614008877908e9004687f911d074a00448c040419f6e02dc7dd80211f6201647dc80f9077639f40948efd02ba0102094c0ef01420004049912104120ffc2098fb5012210a4228877d0ef6460c66d83ad1ee2001c7c483e923be094c4298fa9162e063c7d740b78a2200847d886e301f101060208129036500867dc8fb701f20eec05b8fbb1ec60624077842d0a5e02840ba80210a2e130409c8f7904c21bdc383816482730284084810f212e11440cb877d14923ebc8a2830d027105d607787010efe05960878450816f3d8c7db8fb90a6a03bc07c83bb021e05947bc81090332367c05b909682cb3edc08780f91f7214d407783bb02c7028413086f70e0e11620a2c825035d043e00083ff0812082477e4105856e184483440f99f72010471189370002120a070ccbf0ae501060508fb71f72010406e80e101f2057449940f99f6e14d47dc40e1808200044d640dd80020f241e78fb11cfa0164041404181ba3ecc56783bb1f723edc23b80a10002082477e80411f620f6473e8e310dfe14d425f4041835e0104204834481bb2b3c1dd8fb708ee028400083d707a639f47d88665007a4ccc80e82090d9e3ed462986f3068e0dd205cc2611ef102ce70583d08017049c02880dc800302cc77e80f3028a02cc77e80f31cfa03d47d480011f763edc1c080b91f4e002c1298e8d0fe20a6c36b40b980c2023c135840a8017002c06281c9046502ce0bd8f330166030c0ba8104816702cc7bc80b901bb05d477e40b98002002c05987e11ef205cc799810b07e902ce00580c326c900060058fb700023ec405080b31cfa4ccc36686d7223a1c1c7dc8f6304c23de408785350e52367c7da40b381e63bf40bd8f3302ea058c7bc40a181c23ee2000cfb7000210bc21582411f7900067dc80010142002c3168639017e013c25283531802428a050c0011cfa3d8c7db80a10dee1c1c7bd40a1830a0e047db80dd0d321e5c164800306360c9405040019f5e02cc73e80f702ca3ee40598e7d01ee3ea4193826f030e000477e83811f6e14d405c80e1828e3d8a05cc08b01c2225c07c88188167061c0008efd01160e047db80dd00c200dc7dc80a1075a1b3488e876b061236cc7b1400187023edc06e80f301ea39f47d48327030e3ee40508001031d028629a8151099a0eb2005cfb7001602cc77e80b91f6202846bc8d7b085e10ac2148fbd1f663ed424d849d0826403a050cfb9014239f40a88fb70a6a2ebc0508e7d1f6e06b47de81bd1f660a247b141bd81720fb20d6c00300023ee40508e7d01663bf40a880f51f5209c407e8f62831f0184440818e81733ee40508e7d01663bf40a88fb70a6a03d47d48381083e1b4c36b86f90e0e100c05c81ad064a0c9c7d78f7f2519041e2148fb48167028473e80371f72002c1c08fb70a6a0eb436b870702ea3de40838fb1037a0ffc20280b2837b0e047db80dd018605ec2288f3308520992083c0a11cfa3ee401b8381075a1b5c3838fb70a6a002c061872902f609fa050cfb900160e047db80dd018603cc77e853501423ec4204817b02ea3ccc7bc81f7001a02de7da84c108520fc41f340a181423ecc00580c71af235ec1a983d50ed102860798efd1f72002c7db80b71f6202841ff84051f6a0d542cc81b281433edc7dc800b0ac21dec66d80f31dfa05ec79980c3014205d42608105801a3de205bc0f31dfa3edc2048e650ac102ce9788fb48143030c0bd843104fd002e7db8fbb001614bc7dc400b9f7602dc7d9800b1dfa022c0338fb70702102c0598fb7085a0e040828e7d01ee3ea41358fa708061df43bd91510db6028442c8fb48143) (ReplayFast.packedGroup 6 0xaec38d9319261630ec1058521265905160948b3d0cc61f940b28145166d05960878115024220ac59041638fca05160838e6c8273068c578412f82522cf458184bd166e267c0ed8b3f0c8a34dc59d41298b462c0c59b810f133e2ce4190854516420dbc09081ea821f2c0c59b899f1626174c1b68b3f03b615a43a286690eca1ba2084c109002a2cf2084cb3d14fa04245c28a1882132cf453e81fb0c92378c0d3410783b6267a07dc3010d7103e65a881d081c3143443340dd8a120cda06dceb9213e097a025c04b017f1a9c11040198052006470181e681631b94698406989e201a2056c5e70b6e202c8bb40ab86d60912025c04b0a75025e2b883650fe9012e04b804b137a167468585d90d4e1a4419e80070c09012e28880b1012e02fc2ce80ad0156012c2d48a6d165e2d2c34d8b52815b17642ce85ab152202b40c1929701c102e63fd8dda815b1a9c6ad85a9012e02fc025859d01b607442d580ad24ce02e2056c04b03a21a9c2ec86050a4617ec14785a9015a16ac06e87f90c861c7a06ec5d90f35036e291804b012e02fc2ce86a70bb216a405685ab184e14940e785711eaa32ac5348f8301f2425c1dc8296817f148c29285d917f202fc2ce8a90817f148c2928bf9002e012c2ec86a701b634c41458604812f02c402592770a22176401480970032009c0158093017e16a42d5808301ba005c64e803f031a0e5c2ce8229207a44e405a88a881bb012c2d48019005216740f381d111ae238c45c80dd11b902c605885e50bb21a9c302859d0b5217942d580bf0032020c065802b0052144402585d9041e05b407d81d123ce00549688017020e06340848300820f005c0498027005202541b18697170d03ee46b88e30bce2372058c107015603ec2d485ab0a4614945fc810f0bb216745a5804b24ee14b405881292566313c65f925682531794000857b1fca3f8c4a3812916a902c62ce804b0bb21a9c422828106c602c2094c09101de22f4783840517de22d42f5819f08a9043e2f286a701f616a417d83011ab604262ce85ab0bb21a9c24c8cbf11ee1fb40ab40fb937a041a055c5ab009649dc0e880fb01561acc01f40fb81f614942918bf881f7012c0e886b3015604242ce857114d24acc02581d10cb649dc7aa80fb05d22dca084c59d0096074453492b30d6649dc2b8810909da142417480b5145205340ab91651271042602581d10ae218fc2ec86b30156311c07d41078bca1764520407b957a275c9298a4c80970ff428585d90c7e1a9c03d859d020e29cc349833b0c6218bc319800f0ffe04dc025410787fa1674353850b002e012c2ec8107009210fc053801f044237e2083c6a707fa176411083ee80f701ec2b88b4880f7041c285825b00f5041e28585d90c7e1a9c349800f00f503ee629820514522e648b28ba081f316ac05c8b290ecd039e5af8b4e81bf2fbc5f98b6b0bce192c85540dd881a2cca066c0cb019a17ea05cc9c116da092c5cf40b7839e010a050c63f232101ee2ed85710b3a47fc0298ab680e34bec4b381dd131501be3c689f503aa299a009c5630025018e91881a90fa5012e2ed84210e1e012607a92d4808b1c246b440418c7e33aa01cc1fb000100de285917c80430714038401391f207544784011802e2f1a006c9dd03422b0a005c6c3058d001e22392b4800300040108efd00163ec400383ff1949001e0088fb701de012c7da800d0866062404880071e6602848548f628023008477e800b1f62004400981111f7a09c413b8fa91a8a3e9a009cfb71f66004c1e18fb88027012c7da834b22a22a147db4011801a3edc29980ef00963ed43be9028801700440108efd001a3edc299804b1f6a028400586c0802300347db853301de012c7da8433000e3ccc1dd80111f6201141a3840108a21df43ad88151f71004602083bb00423bf40068fb70a6603bc0258fb500020d2c0098fb1150a4544008401380963ed41a5800d1f6e14cc0778433080211443be9151150900463be80b8801b012c7da800d08523eda006c0371f7a3ee400682511cfa0374037400d806e3ef40318faf030e3ee47dd804b1f6a02440038f330002003473e803901ce02dc13a80110025003601b8fbd00c63ebc7dd80071e66000403d8387009209d4006801280933eec01b8fbd088e018c7d7818700963ed404880071e6600048e0872d00423bf4049804902e6029c7bc823b0332036c1428fa9064e0a8205bc061016d00de0378fb9006e037c07d8e7c81bf0f3c7db403780c63ebc13e81871f72012c7da8091000e3ccc01b8e7d00c200e407380b7a2560eb201bc0371f62018c7d7827d1f72001c05b8fb300ce3edc0258fb501220004077853526021c1c05cc0f9194902de1ea8920806f0e1c0258fb501223ee40318faf030e09f401b8e7d000e3ccc05b80b901bb0eec80c40b79f72018c7d7807b00963ed4048818704fa00dc73e8347000e3ccc240804522aa1d6c05b8374806f01841e680e7225600da031cfb9000e3ccc0508fb70a6a018c2dc8e7c80c7008477e8fb91f6e14d40778fbb00963ed40038f3301f6037c7d980dd1f621004031810681bb0f6406e41078802211a06ec02101b9037e0008093162e3ef40cd804b1f6a110c06f80db17fe09a41418fa71f52248c3c082e70e063ec42f9835307aa29c207dc0070776248206fc04b0002)) (q (ReplayFast.packedGroup 6 0xbdc4738477023a04ac2d485af132e0e5412a84268287168c2d485af13da27ac2d6899680a7168c02940a7824e1124949409b872a0e6c02a8a8680a716bc6f382f705e6051c08a80a70136071402981430ae2016c16781e880a7026c08a8053029e15c411a9020829f379c04d82f7038a029c08a82f30287345c1268167029e07ec402409b81360ab40a1414f82324d2a0a1cde705ee194408a818b049a0bcc35281430dc2029c0a7934b0c9e0adc0fd809b002e0cf418382d70e7a228c446409b9bce0bdc0a186e1014e0454179809b03861c2c0a7816a8387345c41580ae8137379c17b86e10136045414980f5117a3904415824d022a20ac385814d0ea6004c0e19002828704543288de705ee0bcc0a184d709ba062c0a681ec8287137405381150ca2379c17b82f30286062c0f6814f010e4254062801d046507b6385816b82d61cd4929934a828704543288de705ee062c3858efb047e050c0d6416b8e8a05aa0c5c4671a2e12943d384a282d7093485e888c814f04546f382f705e6085473082111f56084c842801d0062031406c9095014e062c3ed870b06ba06b20a3cde705ee0bcc0a38211003a083484a814d0359029e05380a9002e0c3a0a3c6511bce0bdc13782850522051c0b584a51bce0bdc328829107f218f431c8467042e379c17b865105220e740a6890c82d705ac6f382f70ca20a440a384a508de09ac07a8de706660fe461382ad0b52180469e8e4109da02d45828a2f062105ae6f382f70ca20a440a3825104a605ac4e581ec82d71294237816b03d9094e2d482ad03d109466f382f70ca20a440a3826b094e379c32882f70522364c1288571094a137c12942519bce0bdc0f4907b04a2223c9028dad04a7053413e890c842f15c4510414789ae4b948378087038a030c252846f02d6051c35a890c828f094c10b8f2f028e3c3a142c6511bce0bdc099828f050904ce099812b25662572142c14d1bce0bdc0d6427d92b225fc3d54277841a0164086426f8ca2379c17b863d04de4b9428e828506a609f413b92f284fb379c17b92e51c923cec79c83cf04f90a166f382f725ca19441488e491e763cdc1e3827d82a22432137c6511bce0bdc144827d04de24341428291a17e04aa13ec4d720de3d140e28f31000a09f41238f2685130a24147c087212a031c62e4289900a243414492b3050a2574095428982660a1672481511e75053e0a788ae84ff193c38c91f30b06116c849427d9e72001479b85391e6909de3b1929284eb41ec6c742418482434a137c2a311f60f341e38fbe833f0c04789819e84d32c5c19e414f84d6053c134814315ed09ae5958943043a086c7934269829e3972132cd5f1d35096e7468205132d094e36c8f6f027e3d0a128c82b0eae345a125c2b724fe0c2c85682170c99091655585a915a2091454d824b06da174c1ff8d910ad21ef439c82c10c2e184c3f4424b83b62622122c1d70b5e2b5a121c5cf0cd613cc66685c4848300b40138c9b065506fe15b87cd20d106b600588e70482020448e86690b52245c0d6890f0b5e243407081be8483002c2d7804b122e072400542298a16219a005c229122e247448d8919001608c602580808453247448d908d0fca19a40eb883912220904114891b123a1914334823118f615bc0404241862e243a118c91309ea136408a882b0d8508a62e6891884431f9c83191b70581082e2a2871703b63262005c20b0b9e243c10585cd122e476c83f88b111e614b400581a91215002e473800f0cb60c0c35487470442073c00542218606003c3548747055a16ac18986bb126e47e4457420b8cd644c2103c43500690766234874303b107263a481c883ef1b9417741c9921a239c0dfc91106de06f627f81210373076c16381eb0f521cda0d9c44b03a106be181800f0e8d06b62e984f90621069e3da81db0e61046e25c84b3164103c608d80f08343397c0cfce8d11cd06762ea82e4833716bc4cb419786d6353a0c7c1cf022a43c40e8418d8f2641a20a0c1410639062e7d583c482f70bd42dd417585220a9a0b9c471144d047e27f811e82db1a0c33b85b282cb012c582400f8cee003a0b1c03b0dde080a0a2cbc5176e12bc5d54139a40e2b5a097c57111de1372087cca704622c82083d06f25ca1092040c081020e16bc59e4107820e169404041079672191c040810f0b56041c59b410f8cbe1f9483f810f224e2c82087c0810b5e2cf4087812f166e058c04091ad0b4a2ce2097c5ab0101043e040810f0b562cda087c0810b5e2cf408a808100d60c5c589410980aa14c2040c1450102329c59092ab23410206087812f167a267c08481cf03aa074407c8a1908c218bc48a801701021aa409c4109825e2cf408481651672191c32e87e520fe0b1c08a810f025e2cf408481651672191c32e87e51676113c8f48b1282cb167408741098212051659e812f8b52043a084c10f160621f425e891500da119c58981d10eca0424681849102460e0c3fa8a190bae459459f4109825e043c03681d108ce21f433d8109014206fc15f802f0ae2027a084c12f0cb62ce4084899e825f043c03681d1039e119c31f887d0cb24c6465f81290cf63ddc81a9299056a0784160809f0e720ed43f791ad167104a623385710921043e43e8b37021e04a459e81d7025e24540a292ab19361904286801d005a) (q (ReplayFast.packedGroup 6 0x16c00b824f018a0ecc33280b3002a16bc17d8b4b18a6273401c8ab2818b119c21b8acf26a60a4c0508d170cca02cc62b868300b60f6c0a986c50492129c12b8103002a2d2c3fd8c5301bd02ce80e9277094d0286050888f03b22b3c92780c5016602842338437010a016c00b864101c6072c2ee884e81c7010c32880e6818b0dec1c48017018a1bc45ea40c58166119c21b8acf002e1a34427868d25a608e406288ee816702141c48467086e19044618651159e0764613805b0142073c1c480b310f6038a073c7fb05f6039c7ec40e38caa19445a58acf165e0e241b38555168902ce447801481431b8c1e992a900b60764376831b1d6214aa042c05b159e19bc33d8c57249e0214376862708ce09243ec405b88ce196405980c10142038c02d862f0f3232a202dc0a10c8202cc06080e300ae016c32c84671885016e62b8d170cf63ddc6ca828680af03040e080a101ea016c02b8d1681eb119c32080f50182196446180a081eb4c6433d8467076a0edc2488467014219ec90f867901820e647748e1f0cde03d47c384670c5e038c059865904ee32a207ac467014219ec90f80e303023c0a071c0a1018202cc98c930b0886038c07a83b5028e19dc3378e1f1f0e13446474147a6320ed432c84670c8240d4705907b1866027a07ad30b2632110c320871b077219ec84c40e3a6164c6422180a1018202cc32c84670c8209241d78b470cee19bc33d80e31c3d028698c80a107a6051a050c0f5014202cc32c801708ce190468b8491024a1a3433d8727109e05cc0e586ac828f03d40509319018220dc869885506a61ab4019804f02ad03d62338acf0bc6232c4d2838f02f1028605080f508ce051c24893050301051e05080f5159e196400b84670c821a3433d810881eb2b3c06080b30cb2005c23386411a06055468b8cc50d1a19ec1c581470e4e31d40b340a182d60284164801708ce03d433c867b092e070c0fb826718fe2ea20fbc2c9038641bc5d441c38cf208ec19282ad04be099c8fc906f0a3a13242bc820304da462407690c881eb177400b816b0386327412f80f503ee005c3018d4a83ef329468b41c3838602cc7bb858908ce190426181ed8cb207da0e1c0c1038302842d8416b8bba005c0b581c3016607047bb80c108ce190498c81ed0b1e15620f6c0b303823ddc0e185570ec5070e05981c10cb219040b941c182f2119c33d849082f3005c39380c10166196423384a519ea0d4c22192b3073205e433b866f1c3e13447c3417988ce1904017847e80b301640c04109821205e20cdc54d0eb20f2c1e0416b803a014496940c18b5602cc0608cbf1eed030633d8ef5001e19bc33b846709220e0c927808501822d641db8cf501c7150c7c340c188ce038a050c467018205ac1c183890142167c071c7a516b102860b580c10166119c05080e282d70084059865908ce19040b5819b05a205ec17a82eb0cee1b1c44c419b82d6340c233930501820606017812682d703040598659002e119c320868d0cf614342478f7706ae059c26185a70f62157a0b3c559168e042600e8536818302cc00b846718ae030468b868d0d0619ec1688f77041a07040bc40b38c6e0af408480b3227e059c62b86831a2e0b4409341678166042431b913f02ce0af40b54167830218dc08480b30bc215cc0e781671eaa0aec15a80172616345c3328511022a1674347840f19be066c41186450c8e2d320cdcb4b03362dac5c88b9516aa43320cdc2c10e5e3ffc0d487d4830316ac059416b824e345a0b3c109057a0aec0b340b382120af415d86330cb2005c23386411196345c24880b30d1a05e20b3c50d0bc6108c0b38c9b024e43aa084c10905760af40b58093006618cc0f0823506fe005c15780a882d7005c08482bb1afa14c2084c2bb002e016c0844167802e119c2f180a50302015c969415586f6345a0a1c043014d04364da81a913e103ee15e802d0cb203ec67d402f828e00ba053c95b125900be0a1802f0036009c0168659014e2294869889f021a112432c82bd0c82227c239850d0b1e0552053c63f0286006c013802d0cb2227c0868cbf014d051e32c83d3113d050e0168027005e1ab400d8659113e04341e98659113e11cc15e832b0932112470a41338aa24a4208dc20f1b7e240a079c1a9010103c600b92d281bb19d439c82c7134e075450f405381e60f6a01bc90d02ce20bc72b402180a616a46f382f711ce03741798133105603c40a185a3028e275c4c289d520d21cd43978745004225c42ea83a8804320ac6f382f3130a27544eb8545106220b432882f711ce0c9411d80170c52178c4e8866d23e609fc1a4846303fa07fc2d7899700420dc415683f90d7a00dc396811b053a3d0a0a3c1430b5e265c1b789a08287379c17b80dd0266239c41580f1028633947a881470966066a0a3c82b13aa43444b880170bc600dc08d819a8287379c17b87d111ce03740a681338ca218f4095829108ce2b3c060838f0266161c05384a281bb379c17b88e701ba050c25c819a8287168c2d48de70ca20bdc0a185af0265050e32885af11ce050c078839504aa3d420a1c18b026704cc14840dd8b52051c17980dd048a271c6f382f711ce046483487350e8a050a06ec5af1bce0bdc47382f301ba04ac0788ce9130a270c4ea839504aa174c6719132829f21e441e41479bce) (ReplayFast.packedGroup 6 0x1260248ca4802316a401b82fb002102865a5813903f606a454940118bc216742d580a90142028c9af9019002102a66e48273210a358c30240a38b56012c0e885a90b3a000409c80a300022d2c0fd8aa31566113413240a383a2012c2d48037021902862d5859d0cc2084451e85510b5200dc17d80a12032012c0e880a9000204e45a585e1014602ec302825919e64c5c06a81fb15461c846d240d5932e18246d240bb8c063a340d489b4814716ac2ce8661042228f42a885a9006e0bec050901903a202a40008b4b0eda028c3018d631d1a08944fb89cd13f6179c12140a98bfe3a4412d40a3947a012c050862f0c6a178431f860504b233cc34984950a1d02862f0866101e100de02585e10c7e21d418186a901c6035401b80a1015202f405188488153178415688511d45028e02d850e814317841568ea301c6028415580a322e213742b8841c8143035443a8037017a223a01bc5e1055a3a8c2f280d50b5616742d486a90606012c31f80d9018e1114050800f035e0a943498083025e046c05482f1126e02d401b40a9817608141838b0b0f3e0512050cd3125fe007405480a083b3406426e41cb851646ac2fd40d58bc20ab4751859d01aa0aa444740e38b561aa42f0863f060619bc349808f055a072c98880e305c5072e354863f060619bc4478175045a023c0e54037825600da0e5c6e5220207c20afd1771a5210ec18582b70ea21ce4364832923ae4164076818902bd06760ee819c806f00dc4cb41c391b2293a020c50b001e01020e0c1810fca1bac8b28fcc834312dc5904181830232440d081c1211a06640c086630672070c81681cb17422f0c27e8baa839712c45e88c0f065a48320e1c04b00b63d540f78042838306040258663211a2c142588c051e063d5498c8c91017106862d281998cbe191c8468b4c8303198c32f8607211a060402d819900da06cc0e781a1096e29845f39223044220d20d0c1990cbe191c84681a1030206640d981cf00da016c32f8607211a16840f98ba11bd2088441a8a34834316ac5df41998302016c331865f0c8e42340cc84b703421694535846518790686582846514690666617846514c10606331865f0c8e423432d925d0b4a30d20bfc5df259505e691085ca826b1e0c303861322dd022e045813482e7022c443416b811648aa0b3c08b05a5057e045882081fb022c07e415d811640ca0aac08b1b05051e04586948287022c85d4137811644ea099c08b0f6d04c6781859703010346068820e821304843c982c48207008428a40f58e5e19c413f40f3948e12bc090879081cf07a402140df982a12bc5fb40b78cbe1f9483f80b7058e2c0406240b7816e2c7a062c65f0fca2cc48f48b10816f048425782c7026245b2048c0a1123d023e2838378811b33c462481491985022e445808b01ce031405b80de8117039c062808b064a00540468091111633043e587cf0fce1dc43b0908d0cbe34041b388cb011e2304659843d0c1d023e048808f194e171a073c08b01ce234402581a91189039e06280e70f961f9c846865f11aa191c07940e781ce220c2ce887e81cf022c048808f0b92235402581a91199022e07380c501ea022c06f908d11bd03d607a80e7818a022c84680e711a903d60ed80c50116423442040e78116039c06240f38b3a220a073c59d235a220a045c86501161f9443f90cb1982222a071c59d0091022e3f2879d0df60234048808b0d521764025808101c60c0c44a84d310ee4c5c315887281c7210c02580811162222a06fcea51a863302062c895111619a4448808d0122022c04780c510fe17342e3817f0a0213ec439886b04520202062c0c510ca012c07940d78eaa0e7a062c021112102f618a8b928167176c302408580963d54019855d07fa04dc05e403380b60bec0428053006648e405980bd80b6005c23e8cfe8167014c042805b08ce02f40598015245a204c57e872b08222d2a059c0b906f900ce042803300a6016c7aa80b3024a199405e80c501ae314c39540d780b60052062d01d040a129c8248082817b2c140eb8bb503522d7205cc353246d021602d82fb1a2e014c2338033010a02e40298d1721a634b484b8b868173035c25389ab094502166968d171e0600cc029805b209202140cc8b87192e0bfa042c0531e0634b468b90d30066016c84b852b14f2005405c403380660824061805308ce02147aa86650bfa49ea042c05b04124a340638053002e48dc986835319fe129c0298a99209100ce049805300b6119c78180bd05fe34b468b8085048220dc02a904900660d4c25485b0817b3c0c643805b02be02ce05381d712a902163828d1680a70214059805300b60bf469d40a1a416099a042c017010a33fc02980a10712255405980bd00a6029a05ec05b03ad02ce05084670ca20f4c25240a18b56345c05080530f31028662b868300a6016c05082f900a62b3c7aa814301430ab400b8c570d1a2b3c341805b00a6365412f8267042a321c0d080a100420bf40d040a185f20bfa029c085159e016c00b84670c8210dc0508c571a2e19943468683016603141318053013e198406f80bd04ce04241048655009102f605e848d190e057206fc6830d1a005c06f848d05b6471a06fc01704ce0b6c10440538d1a005c1d78133046a099c0298512818b0ab42338437159e4d4c0508c570d1a)))) (q (q (ReplayFast.packedGroup 6 0x18f43208d51036a075c3dc84b11bb900a60148023192a18f417d863f03d235443e98071251601bc1858dcc80533254312802905060a043e240298c7e008c96781e925a237d499e802900c63152014c0230c460004124807f0c7e07a436e933d0c7e018a000c0010c7e187431e8623218216c2009c1b51995000601580010c7a008c31f81e919264dc4180801302a23772000c63d005618fc01181e90c82000400581b518aa052c8f74001804600a431e863f03d205dc1ff800118aa351c6b28d5100c217fc2d880eb065e35bc1dd8d5504f6020a000c023005200ac016863f00de274c011863f0056004c1648029096a022c058800119ba02b2058c0290c3a189419782ee815b008c31f8013096a05dc1928219015a44e43c2819504f2412c7ad40ad843200ec13d90e50e26442490486cd0d1218fc31e86870b623ba41dd8beb1b6e347c1d88e0e811718fc011817707fe18f462c8c6500ca0cbc2ff85b118d231e464283bb01de0d7c13c808a8107061c045402d8c7a18fc0f4864105fa31946a88001036a01c4009821903ae34bc4ea402b8c7e18f42d8863f0046020c0f4802d00521a2431e8d0b005606d46a38d651ad214d409c402b8c7e008c0eb817715c618fc32f87e520fe462c08a87090055020e016802900460a4c31f863d03d20bec64080011bb23544038803b04321f4c87e82ed215a01ba016c02900461a2431f86250c463dfc3e281e905e20a0c8fb92cf267a2d6462791ff0c7e18f402181b50fe61caa014c023005a0a0430e86231cc603dc00e80290106415410982b321124d2405e402d9b8e0a04011863f0c3a19043118213041e0b2400e802d0062128c25292b3077602b4096814d18a2004c67e8141199502b6320909c80ff02b403f8b0681571bac33a880702bd01fe05880ab132e16a45829195161100460fd88db206e01fc12587c9020a0a5414c85ef0202004205dc1db00fe07ec06387c911b602ec08240c786160adc32585451b5240dc403880903be074c83f87df0e7e1dcc2bf90690202341c1a6813f030a05ca062c6750e721bac403873d0c961514365917720d2341c40180bb820217c42f7813f01f902c633980ab016216a4582820b132d02c633980ab0b522c1453a8997234e076c3de8739058e31ac3298826815b168c055cb0b015602b40b28b6d03ae060454487e4815b2c2c05d804b01572c2c0588b05018a329c06880ab00b631ba055c0b1160a03146538b0b018e06043f2907f173602b4227811501560b1a063c0b1160a03145858a750c92197c3f2907f018d0346923818f2465031e6538b9b20d6113a062cb0b018a02c45b680c703021f9483f86eb145203442e88a1081a32c145d98a31095e265c5d381d521f2113a063cb0b160a2db453a864923a6197c51487e520fe031c9298996818f2bcc8eb90691456073c08a8206818b02c40078b0481632c2c5b681d703021f943f380b10dce2dd42e6883900b62e9a058c0b1161502ee58280b1a6b6265a056c4fb145902ae0ea8996815306a457640a38b2a1bd2050c6710269026e309866b0f8d025e0eb8ca705b1024e25881a0811f142c77440698086073c034407f975a19c4105406b92d217441d589d8806b177c21a80f90a1a00d41c68ae880ab19b444e4049a40a026a015c65d0fca41fc0158071004a01ac3dc402ba32629fa013ca07214a359a008c19302a9003e2d48037002216740258049009600dc2d4800f002215c42b681e303ca073c2d5859d004e01541ee802b169648b45a78b53163620cc2e780d680571bf41ee81cf0c7e06643f2907f0f3a020416082c70c320ad430681150eca13ac06283eb099e13540638b0d02c2471c0c18964804f009c01580c90196034418f8893011e0ad43e24055809616a40078011039e16ac2ce805b00aa0ad415e80970742023c03f8bf3178a49740cb8c1080ff2d2c16087350e9601fc1c285e711662fbc61b91290155023e722819880ff192c2bf854b169d01562ce800f002215c40f180170d1e15b40f285ab006e178431f894d0f8a19dc7e780550d0201fa02ad2a50161003e0478011039e015400785710ada078c0f2863f01420ad44a6809301321072050ce450301023e2d4801100aa003c2b681e303ca073c2d5804b0c7e2c2c040889300b64a644a68b2709ce0ad42558109166501562d480370022167402580499f560bec000801501420432008c011014600b42f0859d0092240c0548603001e18fc63f8017011e05bc01b855300aa16ac2d4804b11ee1eac94e89368153099c12e86850d2208bc302919b0841028e02480170a61015600885e10a1a4b2a024c011014a024c02a8a3d183e16ac024859d0931015600b8011071a105c2b5804901260e4401b85ab203216a4007859d0bc235043018d631b921f14372802d11ee055c0cf40498b5200dc00a87fb063616ac80c8011001e16742f0863f00924214301825919061a4c20a82fb1fb23f6c5b08fd702263a4a024c59d0bc201246e48d63108901262d48037002a00442ce8b4b009616ac00a844b0092497454b8b57255e02b414f4049915e0432008c5ab002232fc51e40118022016c96b801700aa16742f080490a6101562ce80110c06358c6e4805b25ae015451e863703d9015600885e10c061a14133805b25ae3bb433b863f0ad6015465282af1299) (q (ReplayFast.packedGroup 6 0x306409081fb0209001e016800700222df403780070b9a2dea008c02d0022013c01a40118b52010459a80130ca6004402685a318322b242e9824b10762f5a008cb35002201364f085cd13c9004600980410ca6013453d8b2d03b60042009c04d0016004c0268041001616bc0e4404586de01fa016c075005a013c59681810fca2cd4334804480ef001c577402d8082012c016407580ea075c00381810fca0b84020865b010a285a03ac04100962cb2037c5a916f101862d48ac6809f012c020404d800e068c577404590722c7a00dce5720de425404385430f56006c06193128083001c22f403d818a02aa01ac03d1839001e01a8081000e00845998b350096285c9258b2c800f00845998041000e010c0e7933b162101060208b2c800f001c41d80448083008459980070082010c0e78b350c8a02da003c035000e00845998181166a19a43f28037182620e402d8b20808b00845998b351772424201ac52d00422ccc59a8007008a0704653805b098e00d49258934808b00845998b35000e011402d8035166219cc33491bd14ad00d60108b33166a191405b81cf006a010a022c6730a5a00845998b350cd2037c8de85d1165a00dc2578a46807b1734612403b80a601fa00cd0091f01001e0038019005b075c596402b839e00a664880428033001c0108acd183a279c8a18c24800f00845998b350c8a19a401b804b0b5601fc00c82b7248e034484680f303aa001c3f2401989262b145018acb096e43ba009c5a912a1001e4b989e5009622c44ef40058e221c0c0a3815d00ca0b52001c0ed0312050a000c003000219fc3438604800700b400180010d161a1c00383df0009001e9a38002800b000c80c80030056004c0a980070032001402280070c7e18f40da40058002332c66b82470009006603f80030c7e187431e86410c46299452885c106de338402783590949004e003802b0006000431f868b0c7a190434381c520de099c16e803d0025001e32085e500761444026913909ca00ec22380010d16018400c8029000d018601d804d022a0184037802b05e2000c03e85e50a2244e43208b17069e1c240008df3064e3712037c00300fa0004345867f0c7a1ff440b826880c301343848003000218fc31e8dc50b6240649a385750b1a32e46b481b11b19013601580030d1219fc320802d00fe01340a98cf10a86024a026c0030d121a1c0e28107008500ee01d80030c3a188c1eb849e807b000c3208153025500ee01d807f0c82024c7128e2f021d00ee344867f0a7900ae015802d80060f5c9a2402b9bb200b46e8802b1bb900b66ec807f005a0ef46e7402d80061a2431f86410d0e013c1ca839b06aa4064210402b800604441eb8dcf00470f2403f40078d12187c04a8099019208aa001d345009a018428880010c7e1a2c33f863d0d0e000c2d286050bca001c0fa8dc900de3152003c00300021894345867f000e0cf43e28c80800f013433f80010d0e18142d2800700c1000e02683bb000219fc3438605264616941e980031c0a3714712803d004635a4041802d02261b5470e872d047a072c6d540238002371402685a5077618fc33f868703d206ec11d88291b19000e02683d30c7e19043848003007a008c22e8ce080071c24026800107a61694991867f0d0e18fc320802b0d9a447400181e920f606ec11d80971f0600040468cd719da1f5c667400380060134000867f0d0e18142f285a500c2144431f868b0c7a00ec0e5806f84be06d489c806e8077000c3848061199633f40a482612656348a015c04d0776000431f864100ee04f40a4808d1a0a09d4016802a800701341e9808f0e1200040269323077618fc32080750efa460c001807700f204f404682750075023e000867f0d0e03fc30240758002013499183bb0c7e01d40f4823b0006025c047804d077600046e0876f1b79025e02683bb0002025a001c001000600f46dc8e011afe37fc686842904da052407e40979b7220a46bf408f905236143b78d8880eb00040269323077618f4011803b00f21b3488e8097011e02b43b78d891a2a054434c807505921f746ec40ad809a0eec01d80790daa1cb43669109223a34446b08d85029209840b182cb074e01d469c82c91b4637b41928318812f000401d8db91c0235fc6ac8dff1a1a10a41368132809b013403f80970002187433f86870c46129430281112671025e026807f000219fc343860518f20f0c1e48c71022231b2026cc7d00c2000431f8641268a110c0568dc51c0a0e5499783530fee0ffc65c88a5240a34646788097009a35a2056d37500fd025e2c9803a809b091c026408f8002370463081131b79022e2c585b08107000419a40618c3a188c251404782422aea01dc03b008e315410d8d46808f08744dc403b800231846a682191ae900b610e86be805700046a680e900ee052467e40298c7a1a1c04780431125008e0118c6d008e3152011c03d00763562000c02b004600a4000861d0c4a0bac197932c80570004311859306f9008e01480010aea18fc31e8641004607a42d285ff00fe00ac197933d005a020c0da809300de18fc31e81b50cd20182041cd6519fa35546b78d47085e07e2030c63f0c82009c04b402d80fe18fc0f480010c7a190436885f70b260074018839b033606d40eb8a1b03aa2682015c0010b4a01fc31f802303d2) (ReplayFast.packedGroup 6 0x9c00c80290c1606b40d28080805300ac40e866f006a00646558a6902f10056003803509ea00ac00a801900da00a2015c02b006b021400c402b802a00640138ca7006a00ec0ea80a1006e06043f28ca70b5600ac03f403b8032005401b81810fca009c653865b0b5601fc2a481c30cd600ae01d86ea805300dc0c087e50d4625043754015803200a4015800f0b5601fc00a803b89ee28542e88b24802b00540c087e520fe113c2ce8115058e073c0e6402b801e2502014c01503021f9401486a30dd500a601384fb0101009e02580198032039c021803b00520064567802b004d010e00c803b22ca0154047403b80aa13ec27a8007007602fc912403b80521574040402b83021f9c02a8b97013a1b9a014c02b003200ec0f480288077329c02a91650e4900ae00c802b00aa296c2e88c2a8057324440d40198086011c01d801903021f9483f805508da00ac1634019808600ec00a86ab00aa2b7c00b8055003100ee02a8c2f00d2018425b803a80c301540348c2f172e186c6508acf00c101a602a872480c3015c013404780b6014c0134043802e177402180710052015401a81cf008e121419140478d4e42343f5871500de022411182930166179423540438102018400a82ad06061aa42ee908d0fc63ffc0c880070cde011c2838043111e1aa4851817522020b8a030d08d0fc63ffc0308307210614440468fed000d018604680070cde11bc27d916500b6025403483f3012601843e281c700fa1562049c5dd002e1bc415d8092812b01542568b228127459400b805b0cde01a428384c5008e1ec40528168811b023402a805b1645023e5a185d11435023625690770fca1e743c58372806b01544d089a90b56023c01a81810fca41fc04981cf058e04540468669089e266419f81a912d200dc4ca40938366023e04684af133502361188055134102162d5803480ab075c04981d7010a02340e7805526762c3a046c04300ab075c02a805b012e075c0c087e521960254339805511c21ed46808367011e01fc78e81df06d241fc11d8ca710de045c0464095812a025e0eb81810fca41fc02a805b013620e4592409583ae060425d87e48127016c02a408f811e2b3c0eb81810fca1ed475287c31cd9023e56781d703021f943da87e700aa178c0ed853f0126173468086e706ce329c57d808f00e1024e41c89d8811f2d2412c852880ab11942ad930f00aa156c0eb817703021f947368969034e0d9c08a812121d6285202ac1d70302015423287e51a3a13a49a7408d840217b202ac08100aa17342ea8a1c80ab023418281d703021f9402a866f00dd015602a8006811b075c0c087e520fe1ed402181cf011a174c16f408d83ae010c0e781810fca41fc3da82df0baa284a042c1810fca1e2c83f854709fe136a041c66f24ee056a03ec5890b22010203dc541000d01e605a83db00fd0006000865680ef00041464075800205b2038c00114e501be00081b680d700044304061800213aa02fc0010d8d013e000903e809b000481a404780021a4a020c0010c7500f6871913300e100d6013807f009600f400780350a9e024c3318ca7021e2364020928913b2399c4b84035804e1674013800f007a01fc02585d9008e15cc0e7809315c619743f2907f009a043c8eb8035131d01360498ae30cba043c020c8d90081011e03f8027009600f40498367021e003c3518ae30cba1f943c5804b194e2a9403580410242451a020c7e520fe01ec0208abf11622802020c7eb0e961f9483f81fb120e3c549298361059900f6013803d0082011c286844f224205fa023c027007a017a020c0150d52009c2ce85d905624b5201ec00f004d00d64588966804f009c00a402d81da050a013c0270a06075c0208027007a00d4283802d1a06045478a8adf140e36c45cb91108083009c01e81d7006a01fc25b8d2d022a157491a403d804e01fc01e8503012500f601e81d70c9219743f2907f0146462a01ec1d71576011c469402783ae01fc020804d012600f40138abb008e034a013c07f03ae0104026809309c6306c01680271b3101366488034808300d464880350a1a01fc6818041096e0202020c11503ae3c5453f403582ee00b60eb807f005a00d402181cf008212dc9238ad08083010c0e781d70082464c56f40418086073c0eb90770fca41fc27891d715a22ab455d844d045a13bc003403d83ae2b448528b20806b075c016807f006a143401e88eb15bd00f603f803d005a00d4020822d000d010625b90770fc63ffc4509314807b01fc01680350a1a075c4758ad0806b043c000809303ae1c942f18303095e2aec01e8035000d00f683b87e31ffe222201ac66f0a0e1eb2016c6ab0606075c0168adf00330adc32492471046073c08a846d0032010a016c6ab0606075c0169009006a423491987e520fe04547c080a2806b075c53f402d83ae2e5c02181cf248e2b746d783510f05004e1c1839318010046334803c800f2cd4020804b005a00d460e80130ca601842d18c190c9e27840fd86a700ee001c008830b020a14240be869e806b010403b8007002600b401a89e70ca6261c2d18b350682278c0628afb01c2271201ac035005a001c020900506223244597403583b601dc00380130082194c2d18b350cd200d456480ab24fe20ec67340358082004c3298007041629ea008cac717ea))) (q (ReplayFast.packedGroup 6 0x160c19480670059001e003800e807b011454540198032039201dc0191a6900e600c8722800f0bd400340378ca2001a01ac6a1000d00ce00c89b080630064576402f8032249a015c019136500a600c8b88804f0064547402380322e3a010c0191329007e00c8af4802304840c680208013002465384f500410026004801d1645003600385a913a9002600f8b21001a001c3298019004219b45768c9100120c442e981a31275002600389c30b5e168c00489d6801b0044006402180f6001a008c01f164200640038aed0cd200442e98c91154e22ac4e185a301762f32008c01915da19a400883111309003600386510b462b0c4ee8c0b001a1c5c2a280f50415007e00c80a8803b16a400340198042001a00bc5a3000d005602281b8802716bc003400f9c46001a004c5d30011001e00080068013012499a40078086002400c8093001e329c00380aa801f002403e804b0032028c04980070065002e15c8166801302240d4809300f2001c02180810dce012c8318015058e076c01a4007800e00ec00a4007801e011c2e88026800300240008079000e005401b88ca8013000400380170012005403c80610092000400380570029001e0098017003a3c0c227859d1a061a0c00580070d22003c000801f06ce0bec023866d004601a4042803110d9008e3368023014a07ec92987350e5e1c5439d821f01620a4c644400b803a056400f8367001e005c000801d089e3c0c009800b25ca0bf468180070cda008c0398e4c803f345c00ec01f003a04a200fc0010052003c00f40298002167405285d900f2007408a801700260e34230890300160bf400780270126041c108802900e600e4739401f822a007a011c0a10055007e049806c803b0004286800f000e19b42768115012202aa00bc5ab0b4a00040528013159e014c04b8015014601e402a8669207631dc01e40018b5e000432885a30315000600986510206007400b812508ce16a432880130bba219c07086f10cf6123c000809f00ee129200ec867003a04542d4801309da001c286866d046e00f200ec749004216a4031801d08ce194401090ed259e219c00380b70945007600e81531c4500762d481e9003a16a40f484670b5e194400f88af017e008c2528e7501c202e200fc4c908ce1944009806b009e017c06580990d5900762d78e791f4a03147cf848f10cd004e02c85a900ea00bc02c805b001600741c4838d07064b9400f80af0082004c05990b107ca02d43ba803f01063c82020c59d011a023c03780cd014a00c4039808a8027016432c8467002615ac020401f8262007602c85d908ce016c32c8059003a007c2b9854f1a2e007402c81270b56126200fccab03ce049c026867b092d007602c85ab00b20e4c00f800b005e016c2338093003a0174887805100e2125a00ec05b003a024c00f800b08ce487c0e2878700e314340038079004e02d408c802900e6009c0388e52805300a42e880aa80bb0e4c2ce85d900f2026c048808700ba0454055408b804e3adc2f38094810f135c961808680db024403c80aa805f01d40178f03014d00be02c865900b6119c036810b005e022c2a78cab0ffd022e03680fb00eb01d4091806c80eb01d402c8cbf1a2e331404e801280db4c64985844900ea016465f84670cb2010415a8093022a01e4036805b0116078449281cf0122438a045c84b0e6501d62d5805980b6016434184ed0a12001c286866d00ea0084168808b018e02b40d59231153a0b92056ca230fa602b2063c563044e0b92056c66d05c9022e03a80590d060b44010850912a901d602d80a300b2143402d8097002a001c33684ed21c631dc81d40599a0602b462b805901160b4498c83d300e902b6049807900b600542338567008d01c61f080ac80ab0154105807080fb207c01080438242010a019c07921c500260048032805700ac436802880c301f40308669033901fe1d1807e818b0f3403f407380e601fa061c4b300fd03061df807e817f0f3c03f40bd895601fa05bc4c10a5502d626083fa800f141400340b38cde001a058c64f20c9026e286817e813319540b8408ba21a05ea03cc09900f202fc04d407980f202642ae84f5000d01e627f804280af4834013404986da01fa01dc5cd004d00e60ea8039007500de4a280268063113403f40198bba1aa401880b1003200dc1568056806300240588303055a00dc35485dd009200c446385f90c09006618180370bba00640ec40578c0a022c03c40098162015c1168303016633fc01380b1111e00240038303055a0c942ee823b22061bb406d90191bf215e428e85e904da01941f180ed127a04da059c22d01620ab401b86a90bba223c30285b10b163e2c23384a8816302c415686a90bba18142228447094d02c615686a90bba18142d292b5111d005600a8b44815b005458d40ab802a0372053c015014d029600a8b4a814700540da40a1802a4ab204ec0151125026e00a8b2e813300543af4097802a1c3204ac01516a5024e00a927081230054536408f802a22e2046c0151191022600a8af8810b0054559407d802a290a038c01513f501be00a883e80d3005456b4061802a2fca02ac01515cd011e00a8a1e80870054593403b802a282a01ac015134d00ae00a89cc805300544bd4027802a2d3a00cd0190d66024200ac03500560064060802b002a) (q (ReplayFast.packedGroup 5 0x3e00780030036068c005400f80020024006800b000e006401280110e5e00f47ff800f22ed00460058003004a047c397845b1ffe005c00f8c3c801b000c005800d0022001c0d1801b802e257a008c00d0006002c0088017035230a200cc003005900460008003001a002400c80110059006605e8017192230a2006c00b002e32440008ca7001200340038005800a048400a40058002000c00489a9131a0484002400d80060062005c0010062002c0108013008a06f2005c003002e00a2001c01d0002006c00680330062002c27f8121004a1cd439b874b0eba000401880230006004c0fd864f006d006e0008035006600c4006800b003a009c0908007005e04ac020801300e6006c19840378b02161430a84870182122a019c00100120484006800b003a00cc01b800715be193c0fd8039037d00de019801d0016068c4b140338002002409084ff001600cc83f878b004a0b0c30c84870076001c01b403b803a29fa019c0030c96007400588070d3a00cc003884c806f01040d64033834606b2006c00b001a26a400e80331316001c01f88e6806700740198003019e45da006c001001a002e01581210016004c2a2804503d5002e01d88e7023a010400586730026011441e87bb0eba010c30c8488801700ec47389a9006e004c08e80030c96151402280c31ff21e3c3c487450e963ffc2b2857f0b02077c03f8e2d00161a7201dc9a90006192c33480071072201c01d4037802601140238bb10006193c2a287c1100e15fc1d0811f006e116c684849e808f01142a289a903b6011a021c0450912012471640418026030a01fc1a3006500161859069020a1cbc83f8fff0e761d348bb8d291a0e0ca4001843b04e2064c076816b000a15f42f9401f806e470c694400f802e003c0018b40801f000c4d1800f007e000c00f403f8616000c15b871703b6092c39788db08761cec0c4827101da001428d85f2805b005c56d400f8006005c5404003802600742f38003001e263c56e8001157e01140908aae80570004004400f8bce003c0008013003a001c0158961129601148ec8aae805700745a18b250a8a011408e81ea801f001c01581a311cd000e2f785f10c9619a415b803f0a8a010401b80430616003c03281fb000600b46834043807e179c01b85450cd2012c13f87b3008622ec015404b83f60082024c67308f611e40a782c2808f04ec8eb40438002004c0228030808347b401fc01d0bce2d0a016c03f0a2200b43a687df08b6128a016c02d065100fe856802d830a00b2001c6c90e7e20343a7907100060ca2007c545056e0c2c32582d70c9a062439e87410e7e41fc3a5874f0e2e) (ReplayFast.packedGroup 1 0x13003a002c001800d001e0024003802b002e0014000932880130004007800d072a04ac00484ff0242011400a88e70002002409080c31ea1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37619 : (runProg 6 (evenMask 217) (s37619,get4 s37619 0) p37619).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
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
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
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
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h29 h30 h64 h75 h78 h80 h84 h90 h93 h104 h107 h108 h116 h117 h120 h127
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s37619 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3879,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z938,Z5212,Z938,Z938⟩,⟨Z1925,(R Z5773 u127 127),Z1925,Z1925⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6610 u104 104),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨Z189,(R (R Z4400 u29 29) u93 93),Z189,Z189⟩,⟨(R u71 Z1161 71),(R (R Z5426 u29 29) u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2151,Z6018,Z2151,Z2151⟩,⟨(R u126 Z3201 126),Z6811,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4803,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1446 u84 84) u90 90),(R (R Z5524 u29 29) u93 93),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6184 u75 75),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3471,(R Z6988 u108 108),Z3471,Z3471⟩⟩,⟨⟨Z705,(R Z5090 u84 84),Z705,Z705⟩,⟨Z1744,Z5633,Z1744,Z1744⟩,⟨(R Z2635 u52 52),Z6420,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3694,(R Z7355 u28 28),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4042,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R (R Z5234 u29 29) u93 93) u127 127),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1974 u104 104),Z5830,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u121 Z2951 121),Z6664,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z270,Z4494,Z270,Z270⟩,⟨(R Z1206 u56 56),(R Z5450 u117 117),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R u107 (R Z2237 u75 75) 107) u108 108),Z6060,(R (R u107 (R Z2237 u75 75) 107) u108 108),(R (R u107 (R Z2237 u75 75) 107) u108 108)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6851 u104 104),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),Z4827,(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R Z1604 u127 127),(R (R Z5544 u29 29) u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2431,(R Z6232 u75 75),Z2431,Z2431⟩,⟨Z3525,Z7061,Z3525,Z3525⟩⟩,⟨⟨(R u16 (R u14 Z762 14) 16),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u16 (R u14 Z762 14) 16),(R u16 (R u14 Z762 14) 16)⟩,⟨Z1765,(R Z5662 u127 127),Z1765,Z1765⟩,⟨(R u116 Z2695 116),Z6468,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨Z3750,(R Z7547 u104 104),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4187 u84 84) u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1080,(R Z5264 u117 117),Z1080,Z1080⟩,⟨(R u71 Z2019 71),(R (R Z5859 u117 117) u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6724,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4587 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5471,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2295,Z6100,Z2295,Z2295⟩,⟨Z3327,Z6885,Z3327,Z3327⟩⟩,⟨⟨Z548,(R Z4855 u117 117),Z548,Z548⟩,⟨(R Z1658 u80 80),(R (R Z5572 u29 29) u93 93),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2505 u80 80) u104 104) u108 108),(R Z6280 u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108),(R (R (R Z2505 u80 80) u104 104) u108 108)⟩,⟨Z3577,(R Z7123 u104 104),Z3577,Z3577⟩⟩,⟨⟨(R u65 Z847 65),(R Z5136 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1822,(R Z5703 u117 117),Z1822,Z1822⟩,⟨Z2740,(R Z6514 u104 104),Z2740,Z2740⟩,⟨Z3786,(R Z7607 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4362,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1125,(R Z5297 u127 127),Z1125,Z1125⟩,⟨(R u57 Z2100 57),Z5986,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6757 u75 75),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R Z4730 u127 127),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1372,(R Z5499 u117 117),Z1372,Z1372⟩,⟨Z2336,Z6138,Z2336,Z2336⟩,⟨Z3382,(R Z6906 u75 75),Z3382,Z3382⟩⟩,⟨⟨Z599,(R Z4890 u117 117),Z599,Z599⟩,⟨(R u65 Z1703 65),Z5598,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6378,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3645,(R (R Z7205 u28 28) u75 75),Z3645,Z3645⟩⟩,⟨⟨Z887,(R Z5166 u84 84),Z887,Z887⟩,⟨Z1879,Z5733,Z1879,Z1879⟩,⟨(R u126 Z2816 126),(R Z6558 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3854,(R (R Z7743 u28 28) u104 104),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z943,(R Z5218 u117 117),Z943,Z943⟩,⟨Z1937,Z5781,Z1937,Z1937⟩,⟨(R u57 Z2939 57),Z6626,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z194,(R (R (R Z4406 u29 29) u93 93) u117 117),Z194,Z194⟩,⟨(R u71 Z1169 71),Z5431,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2160 u58 58),Z6030,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u126 Z3205 126),Z6818,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4812 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1558,(R (R (R Z5528 u29 29) u93 93) u117 117),Z1558,Z1558⟩,⟨(R u126 Z2386 126),(R (R Z6196 u28 28) u75 75),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3498,(R Z6995 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5095 u84 84),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1752,Z5638,Z1752,Z1752⟩,⟨(R u116 Z2643 116),(R Z6430 u104 104),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3707,(R Z7491 u28 28),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4136 u29 29) u84 84) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1046,Z5247,Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z5838,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2955 121),(R Z6680 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4512 u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u120 Z1217 120),Z5456,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6070,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,⟨(R u126 (R u120 Z3305 120) 126),(R Z6858 u104 104),(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R Z488 u78 78),Z4833,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5550 u29 29) u93 93) u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u107 Z2440 107),Z6248,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3546,Z7083,Z3546,Z3546⟩⟩,⟨⟨(R u16 (R u14 Z774 14) 16),(R (R (R (R Z5114 u29 29) u84 84) u93 93) u127 127),(R u16 (R u14 Z774 14) 16),(R u16 (R u14 Z774 14) 16)⟩,⟨(R Z1789 u43 43),Z5670,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u120 (R u116 Z2703 116) 120),(R Z6476 u104 104),(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨Z3757,(R Z7578 u28 28),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4211,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1089,Z5270,Z1089,Z1089⟩,⟨(R Z2024 u104 104),Z5958,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u57 Z3022 57),Z6735,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4668,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,Z5483,Z1341,Z1341⟩,⟨Z2308,Z6108,Z2308,Z2308⟩,⟨Z3339,Z6890,Z3339,Z3339⟩⟩,⟨⟨Z555,Z4863,Z555,Z555⟩,⟨(R u1 Z1668 1),(R (R (R Z5577 u29 29) u93 93) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u57 Z2515 57),Z6352,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3611,(R (R Z7133 u28 28) u108 108),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z854 65),(R Z5142 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1829,Z5710,Z1829,Z1829⟩,⟨Z2745,Z6524,Z2745,Z2745⟩,⟨Z3803,(R (R Z7623 u104 104) u108 108),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4374 u29 29) u93 93),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,Z5305,Z1129,Z1129⟩,⟨(R u121 Z2115 121),Z5994,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6772,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4755 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1390 u75 75),(R (R Z5509 u29 29) u93 93),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨Z2346,Z6146,Z2346,Z2346⟩,⟨Z3388,Z6923,Z3388,Z3388⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R (R Z5059 u29 29) u84 84) u93 93),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1715,(R Z5604 u117 117),Z1715,Z1715⟩,⟨(R (R Z2586 u52 52) u58 58),(R Z6386 u108 108),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3656,(R Z7240 u75 75),Z3656,Z3656⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5171 u84 84) u127 127),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1894,(R Z5739 u117 117),Z1894,Z1894⟩,⟨Z2837,Z6572,Z2837,Z2837⟩,⟨Z3861,(R (R Z7755 u28 28) u108 108),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z3903 u84 84),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u84 84),(R (R Z5223 u29 29) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1955,(R Z5788 u127 127),Z1955,Z1955⟩,⟨(R u57 Z2943 57),(R Z6636 u104 104),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4415 u29 29) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R Z5439 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2183 u108 108),(R Z6036 u75 75),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 Z3209 126),(R Z6835 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4816 u29 29) u93 93),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1577 u29 29),(R (R Z5534 u29 29) u93 93),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2401,(R Z6210 u75 75),Z2401,Z2401⟩,⟨Z3505,(R Z7040 u75 75),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z722 7),(R Z5100 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z5648 u117 117),Z1757,Z1757⟩,⟨(R u116 Z2648 116),Z6440,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨Z3713,(R Z7512 u28 28),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4151 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1070 u93 93),(R Z5254 u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1990 7),(R Z5843 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2959 121),(R Z6692 u108 108),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4534,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u120 Z1228 120),(R Z5460 u117 117),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2256,Z6078,Z2256,Z2256⟩,⟨Z3319,(R Z6870 u108 108),Z3319,Z3319⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z4839,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨Z1641,(R (R (R Z5562 u29 29) u93 93) u117 117),Z1641,Z1641⟩,⟨(R u16 Z2461 16),Z6262,(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3564,Z7096,Z3564,Z3564⟩⟩,⟨⟨(R u1 Z814 1),(R Z5121 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 Z1796 107),(R Z5686 u127 127),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6490,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨Z3763,(R Z7589 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4313 u29 29) u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,Z5275,Z1105,Z1105⟩,⟨Z2052,Z5966,Z2052,Z2052⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6741,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4679 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1359,Z5488,Z1359,Z1359⟩,⟨Z2318,Z6120,Z2318,Z2318⟩,⟨Z3353,Z6894,Z3353,Z3353⟩⟩,⟨⟨(R u16 Z564 16),Z4877,(R u16 Z564 16),(R u16 Z564 16)⟩,⟨Z1680,(R (R (R (R Z5583 u29 29) u93 93) u117 117) u127 127),Z1680,Z1680⟩,⟨(R u121 Z2541 121),(R Z6362 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R Z7148 u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u26 Z866 26),(R Z5149 u84 84),(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R Z1844 u52 52),(R Z5716 u127 127),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u62 Z2781 62),(R Z6542 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3820,(R Z7691 u28 28),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4382 u29 29) u93 93),Z160,Z160⟩,⟨(R u7 Z1139 7),(R Z5312 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6002,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 Z3181 62),Z6795,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4762 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1426,(R (R Z5514 u29 29) u93 93),Z1426,Z1426⟩,⟨(R u62 Z2354 62),(R Z6154 u108 108),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3425,(R Z6928 u108 108),Z3425,Z3425⟩⟩,⟨⟨(R Z651 u93 93),(R Z5063 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1728,(R Z5613 u117 117),Z1728,Z1728⟩,⟨(R u116 Z2602 116),Z6400,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3670,(R (R (R Z7253 u28 28) u75 75) u108 108),Z3670,Z3670⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5176 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1899,(R (R Z5749 u117 117) u127 127),Z1899,Z1899⟩,⟨Z2843,(R Z6584 u104 104),Z2843,Z2843⟩,⟨Z3866,(R Z7799 u108 108),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3997,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z973,(R (R Z5228 u29 29) u93 93),Z973,Z973⟩,⟨Z1969,Z5823,Z1969,Z1969⟩,⟨(R u57 Z2947 57),(R Z6654 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4469,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1199,Z5446,Z1199,Z1199⟩,⟨(R Z2188 u108 108),Z6048,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3231,(R Z6842 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R (R Z4822 u29 29) u93 93) u117 117),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨(R Z1600 u93 93),(R (R (R Z5538 u29 29) u93 93) u117 117),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2425,(R (R Z6218 u75 75) u108 108),Z2425,Z2425⟩,⟨Z3519,Z7055,Z3519,Z3519⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5104 u29 29) u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1761,Z5655,Z1761,Z1761⟩,⟨Z2659,(R Z6456 u28 28),Z2659,Z2659⟩,⟨Z3732,(R Z7522 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4172 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1075 u93 93) u117 117),Z5260,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u7 Z1996 7),(R (R Z5849 u117 117) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z6715,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4548,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5466,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2260,(R Z6086 u108 108),Z2260,Z2260⟩,⟨Z3323,(R Z6878 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R Z518 u43 43),(R Z4848 u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1654,(R (R Z5567 u29 29) u93 93),Z1654,Z1654⟩,⟨(R (R Z2501 u104 104) u108 108),Z6270,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3570,(R Z7102 u104 104),Z3570,Z3570⟩⟩,⟨⟨(R u1 Z830 1),(R Z5128 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1814,(R Z5694 u117 117),Z1814,Z1814⟩,⟨Z2729,Z6502,Z2729,Z2729⟩,⟨Z3780,(R (R Z7593 u28 28) u108 108),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4326,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1116,(R Z5288 u117 117),Z1116,Z1116⟩,⟨(R Z2056 u56 56),Z5978,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6750 u75 75),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4706 u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1364 u28 28),(R Z5493 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2325,(R Z6130 u28 28),Z2325,Z2325⟩,⟨Z3372,Z6898,Z3372,Z3372⟩⟩,⟨⟨(R (R (R Z595 u75 75) u80 80) u108 108),(R Z4885 u117 117),(R (R (R Z595 u75 75) u80 80) u108 108),(R (R (R Z595 u75 75) u80 80) u108 108)⟩,⟨(R u65 Z1695 65),Z5591,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2556 u117 117),Z6370,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3633,(R (R Z7163 u104 104) u108 108),Z3633,Z3633⟩⟩,⟨⟨(R u26 Z878 26),(R (R Z5153 u84 84) u117 117),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u116 Z1860 116),(R Z5728 u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R (R Z6550 u28 28) u104 104),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3825,(R Z7735 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4392 u29 29) u93 93),Z164,Z164⟩,⟨(R u7 Z1146 7),(R (R Z5421 u29 29) u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2141,(R Z6010 u104 104),Z2141,Z2141⟩,⟨(R u126 Z3197 126),(R Z6801 u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),Z4778,(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5519 u29 29) u93 93),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u62 Z2362 62),Z6168,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3443,Z6953,Z3443,Z3443⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z5069 u84 84) u117 117),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1739,Z5626,Z1739,Z1739⟩,⟨Z2631,(R Z6410 u28 28),Z2631,Z2631⟩,⟨Z3689,(R Z7322 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z924,(R (R (R Z5189 u84 84) u117 117) u127 127),Z924,Z924⟩,⟨(R Z1921 u117 117),(R Z5767 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u120 Z2858 120),Z6600,(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z3875,(R Z7827 u108 108),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3880,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z940,Z5214,Z940,Z940⟩,⟨Z1926,(R Z5775 u117 117),Z1926,Z1926⟩,⟨(R u120 (R u116 Z2922 116) 120),(R Z6612 u104 104),(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4403 u29 29) u93 93),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1163 71),(R (R (R Z5427 u29 29) u93 93) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2154,Z6020,Z2154,Z2154⟩,⟨(R u126 Z3202 126),(R Z6813 u104 104),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4805,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1541 126),(R (R Z5525 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u126 Z2377 126),(R Z6188 u75 75),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3472,(R Z6992 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u16 (R u7 Z707 7) 16),(R Z5091 u84 84),(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1746,(R Z5634 u117 117),Z1746,Z1746⟩,⟨(R Z2637 u52 52),Z6424,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3696,Z7370,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4123 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5236,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1975,(R Z5831 u127 127),Z1975,Z1975⟩,⟨(R u121 Z2952 121),Z6672,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z289,(R Z4500 u117 117),Z289,Z289⟩,⟨(R Z1207 u56 56),Z5452,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u107 (R Z2238 u75 75) 107) u108 108),(R Z6062 u28 28),(R (R u107 (R Z2238 u75 75) 107) u108 108),(R (R u107 (R Z2238 u75 75) 107) u108 108)⟩,⟨(R u126 Z3302 126),(R Z6852 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z470,Z4828,Z470,Z470⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5545 u29 29) u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u107 Z2432 107),Z6238,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3531,(R Z7063 u104 104),Z3531,Z3531⟩⟩,⟨⟨(R u16 (R u14 Z770 14) 16),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u16 (R u14 Z770 14) 16),(R u16 (R u14 Z770 14) 16)⟩,⟨Z1768,Z5664,Z1768,Z1768⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6470,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨Z3753,(R Z7548 u108 108),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4199 u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1082,Z5266,Z1082,Z1082⟩,⟨(R u71 Z2021 71),(R (R Z5871 u117 117) u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3018,(R Z6731 u75 75),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z320 71),Z4624,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5472 u127 127),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2299,(R Z6102 u75 75),Z2299,Z2299⟩,⟨Z3328,Z6887,Z3328,Z3328⟩⟩,⟨⟨Z550,Z4860,Z550,Z550⟩,⟨Z1659,(R (R (R Z5573 u29 29) u93 93) u117 117),Z1659,Z1659⟩,⟨(R (R (R Z2506 u80 80) u104 104) u108 108),Z6284,(R (R (R Z2506 u80 80) u104 104) u108 108),(R (R (R Z2506 u80 80) u104 104) u108 108)⟩,⟨Z3579,(R Z7124 u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u65 Z849 65),(R Z5138 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1823,(R (R Z5704 u117 117) u127 127),Z1823,Z1823⟩,⟨Z2741,(R Z6516 u104 104),Z2741,Z2741⟩,⟨Z3787,(R Z7608 u108 108),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4370 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1126,(R Z5299 u117 117),Z1126,Z1126⟩,⟨(R u57 Z2102 57),Z5988,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z6759 u75 75) u104 104),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4732 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1374,(R Z5502 u127 127),Z1374,Z1374⟩,⟨Z2342,Z6139,Z2342,Z2342⟩,⟨Z3384,Z6918,Z3384,Z3384⟩⟩,⟨⟨(R u14 Z603 14),(R Z4893 u127 127),(R u14 Z603 14),(R u14 Z603 14)⟩,⟨(R u65 Z1704 65),Z5601,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6380,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3647,(R (R Z7217 u28 28) u75 75),Z3647,Z3647⟩⟩,⟨⟨Z897,(R Z5167 u84 84),Z897,Z897⟩,⟨Z1885,(R Z5734 u117 117),Z1885,Z1885⟩,⟨(R u126 Z2818 126),(R Z6560 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3858,(R Z7748 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3884,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z958,Z5220,Z958,Z958⟩,⟨Z1945,(R Z5782 u127 127),Z1945,Z1945⟩,⟨(R u57 Z2940 57),Z6628,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4407 u29 29) u93 93) u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),Z5432,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2161 u58 58),Z6031,(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u126 Z3206 126),(R Z6819 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4813 u29 29) u93 93),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1560,(R (R Z5530 u29 29) u93 93),Z1560,Z1560⟩,⟨(R u126 Z2388 126),(R Z6200 u75 75),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3500,(R (R Z6996 u28 28) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z716 7),(R Z5096 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1753,(R Z5639 u117 117),Z1753,Z1753⟩,⟨(R u116 Z2645 116),(R Z6432 u104 104),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3708,Z7494,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4146 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1047 u29 29),Z5248,(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u7 Z1984 7),(R Z5839 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2956 121),(R Z6686 u104 104),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z296,Z4513,Z296,Z296⟩,⟨Z1222,Z5457,Z1222,Z1222⟩,⟨Z2253,Z6072,Z2253,Z2253⟩,⟨(R u126 Z3306 126),(R Z6859 u108 108),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z4834 u117 117),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1633,(R (R Z5559 u29 29) u93 93),Z1633,Z1633⟩,⟨(R Z2451 u127 127),Z6252,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3547,Z7084,Z3547,Z3547⟩⟩,⟨⟨(R u16 Z777 16),(R Z5116 u84 84),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R Z1790 u43 43),(R Z5671 u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u120 (R u116 Z2704 116) 120),(R Z6478 u108 108),(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨Z3759,Z7581,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4212,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1102 u30 30),Z5271,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2035,Z5960,Z2035,Z2035⟩,⟨(R u57 Z3029 57),Z6737,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4670 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1352,(R Z5484 u117 117),Z1352,Z1352⟩,⟨Z2310,Z6114,Z2310,Z2310⟩,⟨Z3341,(R Z6891 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u16 Z557 16),(R Z4864 u117 117),(R u16 Z557 16),(R u16 Z557 16)⟩,⟨(R u1 Z1672 1),(R (R Z5579 u29 29) u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2518 57),Z6356,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3613,Z7145,Z3613,Z3613⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5144 u84 84) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1831,Z5711,Z1831,Z1831⟩,⟨Z2772,Z6532,Z2772,Z2772⟩,⟨Z3805,(R Z7633 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4379 u29 29) u93 93),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1132 7),(R Z5306 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z5996,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z6775 u108 108),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4757 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1391 u75 75),(R (R Z5510 u29 29) u93 93),(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨Z2347,Z6148,Z2347,Z2347⟩,⟨Z3390,Z6924,Z3390,Z3390⟩⟩,⟨⟨(R Z647 u78 78),(R Z5060 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1723,Z5606,Z1723,Z1723⟩,⟨(R u116 Z2589 116),Z6390,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3661,(R Z7241 u75 75),Z3661,Z3661⟩⟩,⟨⟨(R Z913 u84 84),(R Z5172 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1895,Z5741,Z1895,Z1895⟩,⟨Z2838,Z6576,Z2838,Z2838⟩,⟨Z3862,(R (R Z7765 u28 28) u108 108),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3915,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u84 84),(R (R Z5224 u29 29) u93 93),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1957,Z5817,Z1957,Z1957⟩,⟨(R u57 Z2944 57),(R Z6638 u108 108),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4416 u29 29) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,Z5441,Z1182,Z1182⟩,⟨(R Z2185 u108 108),Z6038,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 Z3210 126),(R Z6839 u28 28),(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩,⟨⟨(R Z436 u75 75),(R (R Z4818 u29 29) u93 93),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨(R Z1579 u29 29),(R (R Z5535 u29 29) u93 93),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2404,(R Z6212 u75 75),Z2404,Z2404⟩,⟨Z3506,(R (R Z7043 u28 28) u75 75),Z3506,Z3506⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5101 u84 84) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,(R (R Z5649 u117 117) u127 127),Z1758,Z1758⟩,⟨(R u116 Z2649 116),Z6448,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3715,Z7513,Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4162 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1072 u117 117),Z5256,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1992 7),Z5845,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2960 121),(R Z6700 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4540 u117 117),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),Z5462,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2257,Z6080,Z2257,Z2257⟩,⟨Z3320,Z6871,Z3320,Z3320⟩⟩,⟨⟨Z514,Z4842,Z514,Z514⟩,⟨Z1643,(R (R Z5564 u29 29) u93 93),Z1643,Z1643⟩,⟨(R u16 Z2463 16),Z6264,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3566,(R Z7097 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5123 u84 84) u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u107 Z1799 107),(R Z5689 u117 117),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨Z2722,Z6492,Z2722,Z2722⟩,⟨Z3775,(R Z7590 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4316 u29 29) u93 93),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1108,(R Z5276 u127 127),Z1108,Z1108⟩,⟨(R Z2053 u56 56),Z5968,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z3048 121),Z6742,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z329 71),Z4686,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1360,Z5489,Z1360,Z1360⟩,⟨Z2319,Z6122,Z2319,Z2319⟩,⟨Z3355,Z6895,Z3355,Z3355⟩⟩,⟨⟨Z586,(R Z4879 u117 117),Z586,Z586⟩,⟨(R u65 Z1689 65),(R (R (R Z5586 u29 29) u93 93) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2542 121),(R Z6364 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z7153 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u26 Z873 26),(R Z5150 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u116 Z1847 116),Z5725,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u62 Z2789 62),(R Z6544 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3821,(R Z7696 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4383 u29 29) u93 93),Z161,Z161⟩,⟨(R u7 Z1141 7),(R (R Z5418 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6004,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 Z3191 62),(R Z6796 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4770 u29 29) u93 93),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1427,(R (R Z5515 u29 29) u93 93),Z1427,Z1427⟩,⟨(R u62 Z2356 62),(R Z6156 u108 108),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3427,Z6946,Z3427,Z3427⟩⟩,⟨⟨(R u16 (R u14 Z653 14) 16),(R Z5065 u84 84),(R u16 (R u14 Z653 14) 16),(R u16 (R u14 Z653 14) 16)⟩,⟨Z1729,Z5615,Z1729,Z1729⟩,⟨Z2611,Z6404,Z2611,Z2611⟩,⟨Z3672,(R (R Z7274 u75 75) u108 108),Z3672,Z3672⟩⟩,⟨⟨Z917,(R Z5181 u84 84),Z917,Z917⟩,⟨Z1902,(R Z5752 u127 127),Z1902,Z1902⟩,⟨(R Z2848 u56 56),(R Z6586 u108 108),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3868,(R (R Z7808 u104 104) u108 108),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4010,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z976,(R (R Z5229 u29 29) u93 93),Z976,Z976⟩,⟨(R Z1971 u104 104),(R Z5824 u117 117),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z6656 u104 104),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z247,Z4470,Z247,Z247⟩,⟨Z1203,Z5447,Z1203,Z1203⟩,⟨(R u107 Z2226 107),Z6050,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R Z3232 u64 64),(R (R Z6843 u28 28) u104 104),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4824 u29 29) u93 93),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5540 u29 29) u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R Z2426 u43 43),(R (R Z6220 u75 75) u108 108),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3521,(R Z7058 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1762,Z5656,Z1762,Z1762⟩,⟨Z2665,Z6460,Z2665,Z2665⟩,⟨Z3733,(R (R Z7526 u28 28) u104 104),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4176 u84 84) u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1076,Z5261,Z1076,Z1076⟩,⟨(R u7 Z1997 7),(R Z5852 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2964 121),Z6717,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4562,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u121 Z1276 121),Z5467,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2261,Z6090,Z2261,Z2261⟩,⟨Z3324,(R Z6880 u108 108),Z3324,Z3324⟩⟩,⟨⟨(R Z519 u43 43),Z4849,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1655 u80 80),(R (R (R Z5568 u29 29) u93 93) u117 117),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R (R (R Z2502 u80 80) u104 104) u108 108),Z6272,(R (R (R Z2502 u80 80) u104 104) u108 108),(R (R (R Z2502 u80 80) u104 104) u108 108)⟩,⟨Z3572,(R Z7103 u108 108),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z840 65),(R Z5131 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1818,(R Z5697 u127 127),Z1818,Z1818⟩,⟨Z2732,Z6508,Z2732,Z2732⟩,⟨Z3782,(R Z7594 u28 28),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4342,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1119,Z5292,Z1119,Z1119⟩,⟨Z2083,Z5980,Z2083,Z2083⟩,⟨Z3071,(R Z6751 u75 75),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z333 71),(R Z4707 u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1365 u28 28),Z5494,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2328,(R Z6132 u28 28),Z2328,Z2328⟩,⟨Z3373,Z6900,Z3373,Z3373⟩⟩,⟨⟨(R (R Z596 u75 75) u108 108),Z4887,(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,⟨(R u65 Z1698 65),(R Z5594 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2560,Z6372,Z2560,Z2560⟩,⟨Z3635,(R Z7181 u75 75),Z3635,Z3635⟩⟩,⟨⟨(R u26 Z879 26),(R Z5155 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5730,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R (R Z6552 u28 28) u104 104),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩,⟨Z3830,(R (R Z7736 u28 28) u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z166,(R (R Z4394 u29 29) u93 93),Z166,Z166⟩,⟨(R u7 Z1148 7),(R (R Z5423 u29 29) u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2143,(R Z6012 u104 104),Z2143,Z2143⟩,⟨(R u126 Z3198 126),(R Z6802 u108 108),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z387,(R (R Z4799 u29 29) u93 93),Z387,Z387⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R (R Z5520 u29 29) u93 93) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6172 u75 75),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3452,(R Z6955 u108 108),Z3452,Z3452⟩⟩,⟨⟨(R u16 (R u14 Z663 14) 16),(R Z5071 u84 84),(R u16 (R u14 Z663 14) 16),(R u16 (R u14 Z663 14) 16)⟩,⟨Z1740,(R Z5628 u117 117),Z1740,Z1740⟩,⟨Z2632,(R Z6412 u28 28),Z2632,Z2632⟩,⟨Z3690,Z7325,Z3690,Z3690⟩⟩,⟨⟨Z926,(R (R Z5192 u84 84) u127 127),Z926,Z926⟩,⟨(R Z1922 u117 117),Z5768,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6602,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3881,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z941,Z5215,Z941,Z941⟩,⟨Z1928,(R Z5778 u127 127),Z1928,Z1928⟩,⟨(R u120 (R Z2928 u104 104) 120),(R Z6614 u108 108),(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R Z191 u84 84),(R (R Z4404 u29 29) u93 93),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1165 71),(R (R Z5429 u29 29) u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2157 u58 58),Z6026,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u126 Z3203 126),(R Z6814 u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4807,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R Z5526 u29 29) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93),(R (R (R Z1547 u78 78) u90 90) u93 93)⟩,⟨(R u126 Z2380 126),(R Z6190 u75 75),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3488,(R Z6993 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u16 (R u7 Z710 7) 16),(R Z5092 u84 84),(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1749,Z5636,Z1749,Z1749⟩,⟨(R Z2638 u52 52),Z6426,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3703,Z7377,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4130 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,Z5241,Z1023,Z1023⟩,⟨(R Z1976 u104 104),(R Z5833 u117 117),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u121 Z2953 121),(R (R Z6674 u104 104) u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z292,Z4506,Z292,Z292⟩,⟨Z1210,(R Z5453 u127 127),Z1210,Z1210⟩,⟨(R (R u107 (R Z2239 u75 75) 107) u108 108),(R Z6064 u28 28),(R (R u107 (R Z2239 u75 75) 107) u108 108),(R (R u107 (R Z2239 u75 75) 107) u108 108)⟩,⟨(R u126 Z3303 126),Z6853,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z481,Z4831,Z481,Z481⟩,⟨Z1606,(R (R (R Z5547 u29 29) u93 93) u117 117),Z1606,Z1606⟩,⟨(R u107 Z2434 107),Z6240,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3534,(R Z7064 u108 108),Z3534,Z3534⟩⟩,⟨⟨(R u16 (R u14 Z771 14) 16),(R (R (R (R Z5111 u29 29) u84 84) u93 93) u117 117),(R u16 (R u14 Z771 14) 16),(R u16 (R u14 Z771 14) 16)⟩,⟨(R Z1787 u43 43),Z5665,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6472,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨Z3754,(R (R Z7557 u104 104) u108 108),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4200 u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1083,(R Z5267 u127 127),Z1083,Z1083⟩,⟨(R u71 Z2022 71),Z5954,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3019 57),Z6732,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4659 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5481,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2300,(R Z6104 u75 75),Z2300,Z2300⟩,⟨Z3333,Z6888,Z3333,Z3333⟩⟩,⟨⟨(R u16 Z551 16),Z4861,(R u16 Z551 16),(R u16 Z551 16)⟩,⟨(R u1 Z1663 1),(R (R Z5575 u29 29) u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2509 57),Z6292,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3609,(R Z7129 u28 28),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z851 65),(R Z5140 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1825,(R Z5707 u127 127),Z1825,Z1825⟩,⟨Z2743,(R Z6518 u108 108),Z2743,Z2743⟩,⟨Z3789,(R Z7613 u104 104),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4371 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1127,Z5301,Z1127,Z1127⟩,⟨(R Z2105 u43 43),(R Z5990 u28 28),(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R Z3120 u108 108),(R (R Z6760 u75 75) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4751 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1376,(R (R Z5505 u117 117) u127 127),Z1376,Z1376⟩,⟨Z2344,Z6140,Z2344,Z2344⟩,⟨Z3385,Z6919,Z3385,Z3385⟩⟩,⟨⟨(R u14 Z606 14),(R (R Z4900 u117 117) u127 127),(R u14 Z606 14),(R u14 Z606 14)⟩,⟨Z1706,Z5602,Z1706,Z1706⟩,⟨(R (R Z2584 u52 52) u58 58),(R Z6382 u104 104),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3649,(R (R Z7223 u75 75) u108 108),Z3649,Z3649⟩⟩,⟨⟨Z909,(R (R Z5168 u84 84) u117 117),Z909,Z909⟩,⟨Z1888,Z5736,Z1888,Z1888⟩,⟨Z2825,(R Z6566 u28 28),Z2825,Z2825⟩,⟨Z3859,(R (R Z7749 u28 28) u104 104),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3886,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u84 84),(R Z5221 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1949,(R Z5784 u117 117),Z1949,Z1949⟩,⟨(R u57 Z2941 57),Z6632,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4408 u29 29) u93 93) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),Z5433,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2162 u58 58),Z6032,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u126 Z3207 126),(R Z6829 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4814 u29 29) u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1571,(R (R (R Z5531 u29 29) u93 93) u127 127),Z1571,Z1571⟩,⟨(R u126 Z2391 126),(R Z6202 u75 75),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3501,(R Z7037 u75 75),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z719 7),(R Z5097 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1755,Z5641,Z1755,Z1755⟩,⟨(R u116 Z2646 116),(R Z6434 u108 108),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3710,(R Z7497 u108 108),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4149 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1049 u29 29),Z5251,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1986 7),Z5841,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),(R Z6688 u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z297 u78 78),Z4515,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u120 Z1223 120),Z5458,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2254,Z6074,Z2254,Z2254⟩,⟨Z3317,(R Z6864 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R Z490 u90 90),Z4836,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1634,(R (R Z5560 u29 29) u93 93),Z1634,Z1634⟩,⟨Z2454,(R Z6256 u28 28),Z2454,Z2454⟩,⟨Z3550,(R Z7090 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u16 Z783 16),(R Z5117 u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R Z1791 u43 43),(R Z5683 u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u116 Z2706 116),(R Z6480 u108 108),(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3760,(R Z7584 u108 108),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4224,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,Z5272,Z1103,Z1103⟩,⟨Z2041,(R Z5962 u75 75),Z2041,Z2041⟩,⟨(R u57 Z3031 57),(R Z6738 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4671 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1353,Z5486,Z1353,Z1353⟩,⟨Z2313,Z6116,Z2313,Z2313⟩,⟨Z3351,Z6892,Z3351,Z3351⟩⟩,⟨⟨(R u16 Z559 16),Z4866,(R u16 Z559 16),(R u16 Z559 16)⟩,⟨(R u1 Z1674 1),(R (R (R Z5580 u29 29) u93 93) u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2521 57),Z6358,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3615,Z7146,Z3615,Z3615⟩⟩,⟨⟨Z859,(R Z5146 u84 84),Z859,Z859⟩,⟨Z1833,Z5712,Z1833,Z1833⟩,⟨(R u62 Z2777 62),(R Z6534 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3806,(R Z7639 u108 108),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4380 u29 29) u93 93),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1135 7),(R Z5308 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z5998,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6776,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4758 u84 84),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R Z1392 u75 75),(R (R Z5511 u29 29) u93 93),(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2348,(R Z6150 u104 104),Z2348,Z2348⟩,⟨Z3422,Z6925,Z3422,Z3422⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5061 u84 84),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1724,Z5610,Z1724,Z1724⟩,⟨(R u116 Z2590 116),Z6392,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3663,(R (R Z7243 u75 75) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5173 u84 84),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1897,(R Z5742 u127 127),Z1897,Z1897⟩,⟨Z2839,Z6578,Z2839,Z2839⟩,⟨Z3863,(R Z7778 u108 108),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3994 u29 29) u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z969,(R (R Z5225 u29 29) u93 93),Z969,Z969⟩,⟨Z1959,(R Z5819 u117 117),Z1959,Z1959⟩,⟨(R u57 Z2945 57),Z6644,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4419 u29 29) u93 93) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1187,Z5443,Z1187,Z1187⟩,⟨(R Z2186 u108 108),Z6040,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3229,(R Z6840 u28 28),Z3229,Z3229⟩⟩,⟨⟨Z440,(R (R Z4819 u29 29) u93 93),Z440,Z440⟩,⟨Z1584,(R (R Z5536 u29 29) u93 93),Z1584,Z1584⟩,⟨Z2417,(R (R Z6214 u75 75) u104 104),Z2417,Z2417⟩,⟨Z3512,(R (R Z7049 u75 75) u108 108),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5102 u29 29) u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1759,(R Z5652 u127 127),Z1759,Z1759⟩,⟨Z2655,Z6452,Z2655,Z2655⟩,⟨Z3725,Z7515,Z3725,Z3725⟩⟩⟩,⟨⟨⟨Z35,(R Z4168 u84 84),Z35,Z35⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z5257 u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R u7 Z1993 7),(R Z5846 u127 127),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z6708,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4545,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1235,(R Z5463 u127 127),Z1235,Z1235⟩,⟨Z2258,(R Z6082 u104 104),Z2258,Z2258⟩,⟨Z3321,(R (R Z6874 u104 104) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R Z515 u43 43),(R Z4845 u117 117),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1650,(R (R (R Z5565 u29 29) u93 93) u127 127),Z1650,Z1650⟩,⟨(R u16 Z2472 16),Z6266,(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3568,Z7099,Z3568,Z3568⟩⟩,⟨⟨(R u1 Z823 1),(R Z5125 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u107 Z1805 107),Z5691,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2723,(R Z6496 u28 28),Z2723,Z2723⟩,⟨Z3776,(R Z7591 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4319,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,Z5285,Z1113,Z1113⟩,⟨(R Z2054 u56 56),Z5974,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6743 u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4691 u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1362 u28 28),(R Z5490 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2320,Z6124,Z2320,Z2320⟩,⟨Z3357,(R Z6896 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R (R Z593 u75 75) u80 80),Z4883,(R (R Z593 u75 75) u80 80),(R (R Z593 u75 75) u80 80)⟩,⟨(R u65 Z1692 65),Z5587,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2547 121),Z6366,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3623,(R Z7154 u108 108),Z3623,Z3623⟩⟩,⟨⟨(R u26 Z875 26),(R Z5151 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1848,Z5726,Z1848,Z1848⟩,⟨(R u62 Z2790 62),(R Z6546 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3823,(R Z7701 u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4384 u29 29) u93 93),Z162,Z162⟩,⟨(R u7 Z1143 7),(R (R Z5419 u29 29) u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2126 121),Z6006,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),Z6798,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4773,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1430,(R (R Z5516 u29 29) u93 93),Z1430,Z1430⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6160,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3428,Z6947,Z3428,Z3428⟩⟩,⟨⟨(R u16 (R u14 Z654 14) 16),(R Z5066 u84 84),(R u16 (R u14 Z654 14) 16),(R u16 (R u14 Z654 14) 16)⟩,⟨Z1734,(R Z5616 u127 127),Z1734,Z1734⟩,⟨Z2613,Z6406,Z2613,Z2613⟩,⟨Z3675,(R (R (R Z7283 u75 75) u104 104) u108 108),Z3675,Z3675⟩⟩,⟨⟨Z919,(R (R Z5182 u84 84) u127 127),Z919,Z919⟩,⟨Z1919,Z5762,Z1919,Z1919⟩,⟨(R Z2849 u56 56),(R Z6588 u108 108),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3873,Z7822,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4012,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z982,(R (R (R Z5231 u29 29) u93 93) u117 117),Z982,Z982⟩,⟨(R Z1972 u104 104),Z5826,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u121 Z2949 121),(R Z6658 u108 108),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z259,Z4482,Z259,Z259⟩,⟨(R Z1204 u56 56),Z5448,(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u107 Z2232 107),Z6052,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3233 u64 64),(R (R Z6844 u28 28) u108 108),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u26 Z456 26),(R (R (R Z4825 u29 29) u93 93) u127 127),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5541 u29 29) u93 93) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R Z2427 u43 43),(R Z6224 u75 75),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3522,Z7059,Z3522,Z3522⟩⟩,⟨⟨(R (R Z754 u75 75) u80 80),(R (R (R Z5107 u29 29) u84 84) u93 93),(R (R Z754 u75 75) u80 80),(R (R Z754 u75 75) u80 80)⟩,⟨Z1763,(R Z5659 u117 117),Z1763,Z1763⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6462,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨Z3735,Z7539,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4182 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1077,Z5262,Z1077,Z1077⟩,⟨(R u71 Z2016 71),(R Z5856 u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6719,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4582,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1277 121),Z5468,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2262,Z6092,Z2262,Z2262⟩,⟨Z3325,Z6882,Z3325,Z3325⟩⟩,⟨⟨Z546,Z4852,Z546,Z546⟩,⟨(R Z1656 u80 80),(R (R Z5570 u29 29) u93 93),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R (R Z2503 u80 80) u108 108),(R Z6276 u104 104),(R (R Z2503 u80 80) u108 108),(R (R Z2503 u80 80) u108 108)⟩,⟨Z3574,Z7107,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z843 65),(R Z5132 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1819,Z5700,Z1819,Z1819⟩,⟨Z2735,Z6510,Z2735,Z2735⟩,⟨Z3783,(R Z7596 u28 28),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z87,Z4346,Z87,Z87⟩,⟨Z1123,(R Z5294 u117 117),Z1123,Z1123⟩,⟨(R u57 Z2089 57),Z5982,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6753 u75 75),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4716 u117 117),Z334,Z334⟩,⟨(R Z1366 u28 28),(R Z5495 u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2332,Z6134,Z2332,Z2332⟩,⟨Z3375,(R Z6903 u75 75),Z3375,Z3375⟩⟩,⟨⟨(R (R (R Z597 u75 75) u80 80) u108 108),(R Z4888 u127 127),(R (R (R Z597 u75 75) u80 80) u108 108),(R (R (R Z597 u75 75) u80 80) u108 108)⟩,⟨(R u65 Z1700 65),Z5596,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2570,Z6374,Z2570,Z2570⟩,⟨Z3642,(R Z7203 u75 75),Z3642,Z3642⟩⟩,⟨⟨(R u26 Z882 26),(R (R Z5156 u84 84) u127 127),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1871,(R Z5731 u127 127),Z1871,Z1871⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6554 u28 28) u108 108),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨Z3833,(R Z7741 u28 28),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4396 u29 29) u93 93),Z185,Z185⟩,⟨(R u7 Z1149 7),(R (R Z5424 u29 29) u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2147,(R Z6014 u108 108),Z2147,Z2147⟩,⟨(R u126 Z3199 126),(R Z6808 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4801,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1444 u84 84) u90 90),(R (R Z5521 u29 29) u93 93),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u62 Z2365 62),(R Z6178 u75 75),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3458,(R Z6961 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u16 (R u14 Z665 14) 16),(R (R Z5072 u84 84) u127 127),(R u16 (R u14 Z665 14) 16),(R u16 (R u14 Z665 14) 16)⟩,⟨Z1741,Z5630,Z1741,Z1741⟩,⟨Z2633,Z6416,Z2633,Z2633⟩,⟨Z3691,Z7346,Z3691,Z3691⟩⟩,⟨⟨Z932,Z5210,Z932,Z932⟩,⟨(R Z1923 u117 117),(R Z5770 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u120 (R u116 Z2909 116) 120),Z6604,(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3882,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z942,Z5216,Z942,Z942⟩,⟨Z1931,(R Z5779 u117 117),Z1931,Z1931⟩,⟨(R u57 Z2938 57),Z6620,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R Z192 u84 84),(R (R (R Z4405 u29 29) u93 93) u117 117),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1167 71),(R (R (R Z5430 u29 29) u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u58 58),Z6028,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u126 Z3204 126),Z6815,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4809 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1553,(R (R Z5527 u29 29) u93 93),Z1553,Z1553⟩,⟨(R u126 Z2382 126),(R Z6192 u75 75),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3489,(R Z6994 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u16 (R u7 Z713 7) 16),(R Z5094 u84 84),(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1750,(R Z5637 u127 127),Z1750,Z1750⟩,⟨(R u116 Z2642 116),Z6428,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3706,(R Z7378 u104 104),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4131 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1044 u29 29),(R Z5243 u117 117),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1977,(R (R Z5834 u117 117) u127 127),Z1977,Z1977⟩,⟨(R u121 Z2954 121),(R (R Z6676 u104 104) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4510 u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u120 Z1212 120),Z5454,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u107 (R Z2240 u75 75) 107) u108 108),Z6068,(R (R u107 (R Z2240 u75 75) 107) u108 108),(R (R u107 (R Z2240 u75 75) 107) u108 108)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6856,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z4832,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u16 Z1614 16),(R (R Z5549 u29 29) u93 93),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R u107 Z2438 107),Z6244,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3545,Z7082,Z3545,Z3545⟩⟩,⟨⟨(R u16 (R u14 Z773 14) 16),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u16 (R u14 Z773 14) 16),(R u16 (R u14 Z773 14) 16)⟩,⟨Z1788,(R Z5668 u117 117),Z1788,Z1788⟩,⟨(R u116 Z2700 116),(R Z6474 u104 104),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3756,(R Z7568 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4206,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1088,Z5269,Z1088,Z1088⟩,⟨(R u71 Z2023 71),Z5956,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3020 57),Z6734,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4666,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5482,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2304,Z6106,Z2304,Z2304⟩,⟨Z3337,Z6889,Z3337,Z3337⟩⟩,⟨⟨(R u16 Z553 16),Z4862,(R u16 Z553 16),(R u16 Z553 16)⟩,⟨(R u1 Z1666 1),(R (R (R Z5576 u29 29) u93 93) u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2512 57),Z6350,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3610,(R (R Z7132 u28 28) u104 104),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z853 65),(R Z5141 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,Z5709,Z1827,Z1827⟩,⟨Z2744,(R Z6520 u108 108),Z2744,Z2744⟩,⟨Z3801,(R Z7614 u108 108),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4372 u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1128,(R Z5302 u127 127),Z1128,Z1128⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5992 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3124,(R Z6761 u75 75),Z3124,Z3124⟩⟩,⟨⟨(R u16 (R u7 Z339 7) 16),(R (R (R Z4754 u29 29) u84 84) u93 93),(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R Z1388 u75 75),(R Z5508 u127 127),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨Z2345,Z6144,Z2345,Z2345⟩,⟨Z3386,(R Z6922 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R Z625 u29 29),(R Z5058 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1712,Z5603,Z1712,Z1712⟩,⟨(R Z2585 u58 58),(R Z6384 u104 104),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3651,(R Z7227 u75 75),Z3651,Z3651⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5170 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1893,(R Z5737 u127 127),Z1893,Z1893⟩,⟨Z2836,(R Z6568 u28 28),Z2836,Z2836⟩,⟨Z3860,(R (R Z7754 u28 28) u104 104),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3895,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z966 u84 84),(R (R Z5222 u29 29) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1950,(R (R Z5785 u117 117) u127 127),Z1950,Z1950⟩,⟨(R u57 Z2942 57),(R Z6634 u104 104),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4414 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),Z5437,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2180,(R Z6034 u75 75),Z2180,Z2180⟩,⟨(R u126 Z3208 126),Z6832,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4815 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1574 u29 29),(R (R Z5532 u29 29) u93 93),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2396 u78 78),(R Z6208 u75 75),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3503,(R Z7039 u75 75),Z3503,Z3503⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5098 u84 84) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1756,(R Z5642 u127 127),Z1756,Z1756⟩,⟨(R u116 Z2647 116),(R Z6436 u108 108),(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3712,(R Z7508 u108 108),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4150 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1050,Z5252,Z1050,Z1050⟩,⟨(R u7 Z1987 7),(R Z5842 u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),(R Z6690 u108 108),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z298 u78 78),Z4527,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u120 Z1224 120),Z5459,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2255,Z6076,Z2255,Z2255⟩,⟨Z3318,(R Z6865 u108 108),Z3318,Z3318⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4837 u127 127),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1637,(R (R Z5561 u29 29) u93 93),Z1637,Z1637⟩,⟨Z2459,Z6260,Z2459,Z2459⟩,⟨Z3563,(R Z7091 u108 108),Z3563,Z3563⟩⟩,⟨⟨Z811,(R Z5120 u84 84),Z811,Z811⟩,⟨(R u107 Z1793 107),Z5685,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6484,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨Z3762,(R Z7588 u28 28),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4240 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1104,(R Z5273 u117 117),Z1104,Z1104⟩,⟨Z2048,(R Z5964 u75 75),Z2048,Z2048⟩,⟨(R u57 Z3033 57),Z6740,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4674,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1358,(R Z5487 u127 127),Z1358,Z1358⟩,⟨Z2316,Z6118,Z2316,Z2316⟩,⟨Z3352,Z6893,Z3352,Z3352⟩⟩,⟨⟨Z561,(R Z4867 u127 127),Z561,Z561⟩,⟨(R u1 Z1675 1),(R (R (R Z5582 u29 29) u93 93) u117 117),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2535 121),Z6360,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,(R Z7147 u104 104),Z3616,Z3616⟩⟩,⟨⟨Z864,(R (R Z5147 u84 84) u127 127),Z864,Z864⟩,⟨Z1836,(R Z5713 u117 117),Z1836,Z1836⟩,⟨(R u62 Z2780 62),(R Z6538 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3808,(R Z7669 u108 108),Z3808,Z3808⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4381 u29 29) u93 93),Z141,Z141⟩,⟨(R u7 Z1137 7),(R (R Z5309 u117 117) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6000,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6794,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4761 u84 84),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1393 u75 75),(R (R Z5513 u29 29) u93 93),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u62 Z2351 62),(R Z6152 u104 104),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3424,(R Z6927 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),(R Z5062 u84 84),(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1726,Z5611,Z1726,Z1726⟩,⟨(R u116 Z2598 116),Z6398,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3668,(R (R Z7244 u75 75) u108 108),Z3668,Z3668⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5174 u84 84) u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1898,(R Z5748 u117 117),Z1898,Z1898⟩,⟨Z2842,Z6580,Z2842,Z2842⟩,⟨Z3864,(R Z7798 u104 104),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3996 u29 29) u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z971,(R (R Z5227 u29 29) u93 93),Z971,Z971⟩,⟨Z1968,(R Z5822 u127 127),Z1968,Z1968⟩,⟨(R u57 Z2946 57),Z6652,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4421,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1193,Z5444,Z1193,Z1193⟩,⟨Z2187,Z6046,Z2187,Z2187⟩,⟨Z3230,(R Z6841 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z4820 u29 29) u93 93),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1585,(R (R Z5537 u29 29) u93 93),Z1585,Z1585⟩,⟨(R Z2423 u43 43),(R (R Z6216 u75 75) u104 104),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3517,Z7054,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1760,Z5653,Z1760,Z1760⟩,⟨Z2658,(R Z6454 u28 28),Z2658,Z2658⟩,⟨Z3729,(R Z7518 u108 108),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4171 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5258,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u7 Z1995 7),(R Z5848 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),Z6713,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4546,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5465,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2259,(R Z6084 u104 104),Z2259,Z2259⟩,⟨Z3322,(R Z6877 u104 104),Z3322,Z3322⟩⟩,⟨⟨(R Z517 u43 43),Z4847,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1653 u80 80),(R (R Z5566 u29 29) u93 93),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2475 u64 64),Z6268,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3569,Z7100,Z3569,Z3569⟩⟩,⟨⟨(R u1 Z828 1),(R Z5127 u84 84),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u107 Z1808 107),(R Z5692 u127 127),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2725,Z6500,Z2725,Z2725⟩,⟨Z3778,(R (R Z7592 u28 28) u104 104),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4322,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,Z5286,Z1114,Z1114⟩,⟨(R Z2055 u56 56),Z5976,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z3059 121),(R Z6744 u108 108),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4704,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1363 u28 28),Z5492,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2323,Z6126,Z2323,Z2323⟩,⟨Z3359,(R Z6897 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R (R (R Z594 u75 75) u80 80) u108 108),Z4884,(R (R (R Z594 u75 75) u80 80) u108 108),(R (R (R Z594 u75 75) u80 80) u108 108)⟩,⟨(R u65 Z1694 65),Z5588,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2548 121),Z6368,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,(R Z7158 u104 104),Z3632,Z3632⟩⟩,⟨⟨Z877,(R Z5152 u84 84),Z877,Z877⟩,⟨(R u116 Z1854 116),Z5727,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u62 Z2792 62),(R Z6548 u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3824,(R Z7733 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4391 u29 29) u93 93),Z163,Z163⟩,⟨(R u7 Z1145 7),(R (R Z5420 u29 29) u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2136,Z6008,Z2136,Z2136⟩,⟨(R u126 Z3195 126),Z6799,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z366 71),Z4774,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1439,(R (R (R Z5517 u29 29) u93 93) u117 117),Z1439,Z1439⟩,⟨(R u62 Z2360 62),Z6166,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3430,Z6950,Z3430,Z3430⟩⟩,⟨⟨(R u16 (R u14 Z656 14) 16),(R Z5067 u84 84),(R u16 (R u14 Z656 14) 16),(R u16 (R u14 Z656 14) 16)⟩,⟨Z1735,Z5625,Z1735,Z1735⟩,⟨Z2626,Z6408,Z2626,Z2626⟩,⟨Z3677,Z7308,Z3677,Z3677⟩⟩,⟨⟨Z922,(R (R Z5188 u84 84) u117 117),Z922,Z922⟩,⟨(R Z1920 u117 117),(R Z5764 u117 117),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R Z2850 u56 56),Z6592,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3874,(R (R Z7823 u104 104) u108 108),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4022,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5233 u29 29) u93 93),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1973 u104 104),(R Z5827 u127 127),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u121 Z2950 121),(R Z6660 u108 108),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u14 Z267 14),Z4490,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1205 u56 56),Z5449,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R (R u107 Z2236 107) u108 108),Z6056,(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R Z3234 u64 64),(R Z6847 u28 28),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u26 (R u14 Z457 14) 26),Z4826,(R u26 (R u14 Z457 14) 26),(R u26 (R u14 Z457 14) 26)⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R Z5543 u29 29) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u107 Z2428 107),(R Z6230 u75 75),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3524,Z7060,Z3524,Z3524⟩⟩,⟨⟨(R u16 (R u14 Z761 14) 16),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u16 (R u14 Z761 14) 16),(R u16 (R u14 Z761 14) 16)⟩,⟨Z1764,Z5661,Z1764,Z1764⟩,⟨(R u116 Z2694 116),Z6464,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3739,(R Z7541 u104 104),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4184 u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1079,Z5263,Z1079,Z1079⟩,⟨(R u71 Z2018 71),(R Z5858 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6720,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4584,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5469 u117 117),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R Z2264 u43 43),Z6098,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3326,(R Z6884 u75 75),Z3326,Z3326⟩⟩,⟨⟨(R u16 Z547 16),Z4853,(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R Z1657 u80 80),(R (R (R Z5571 u29 29) u93 93) u127 127),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R (R Z2504 u80 80) u104 104),(R Z6278 u108 108),(R (R Z2504 u80 80) u104 104),(R (R Z2504 u80 80) u104 104)⟩,⟨Z3575,(R Z7114 u108 108),Z3575,Z3575⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5134 u84 84) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1820,(R Z5701 u127 127),Z1820,Z1820⟩,⟨Z2738,Z6512,Z2738,Z2738⟩,⟨Z3784,Z7605,Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z88,Z4350,Z88,Z88⟩,⟨Z1124,Z5296,Z1124,Z1124⟩,⟨(R u57 Z2093 57),Z5984,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6754 u28 28) u75 75),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4719 u117 117) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1369,(R Z5498 u127 127),Z1369,Z1369⟩,⟨Z2334,Z6136,Z2334,Z2334⟩,⟨Z3380,(R Z6905 u75 75),Z3380,Z3380⟩⟩,⟨⟨(R (R Z598 u80 80) u108 108),Z4889,(R (R Z598 u80 80) u108 108),(R (R Z598 u80 80) u108 108)⟩,⟨(R u65 Z1701 65),(R Z5597 u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2579,Z6376,Z2579,Z2579⟩,⟨Z3644,(R Z7204 u75 75),Z3644,Z3644⟩⟩,⟨⟨(R u26 Z884 26),(R Z5165 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1876,Z5732,Z1876,Z1876⟩,⟨(R u126 Z2815 126),(R (R Z6556 u28 28) u108 108),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3835,(R Z7742 u28 28),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4399 u29 29) u93 93),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u71 Z1158 71),(R (R Z5425 u29 29) u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2149,(R Z6016 u108 108),Z2149,Z2149⟩,⟨(R u126 Z3200 126),Z6810,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4802,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1445 u84 84),(R (R Z5522 u29 29) u93 93),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6180 u75 75),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3469,(R Z6978 u108 108),Z3469,Z3469⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),(R (R (R Z5088 u29 29) u84 84) u93 93),(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1743,Z5632,Z1743,Z1743⟩,⟨(R Z2634 u52 52),Z6418,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3692,(R Z7353 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z935,Z5211,Z935,Z935⟩,⟨Z1924,Z5772,Z1924,Z1924⟩,⟨(R u120 (R u116 Z2911 116) 120),Z6606,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z3878⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37619 ok37619)
