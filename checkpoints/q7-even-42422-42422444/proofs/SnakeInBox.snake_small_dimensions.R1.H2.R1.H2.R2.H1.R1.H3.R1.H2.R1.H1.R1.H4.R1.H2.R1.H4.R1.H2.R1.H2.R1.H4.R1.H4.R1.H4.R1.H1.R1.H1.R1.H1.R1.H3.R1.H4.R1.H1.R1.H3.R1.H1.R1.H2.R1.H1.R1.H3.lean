import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s33563 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 126456723374182) (lf 90117) (lf 90117)) (node (lf 22542605918217) (lf 12885934186) (lf 22542605918217) (lf 22542605918217)) (node (lf 47834326425623) (lf 138001058676774) (lf 47834326425623) (lf 47834326425623)) (node (lf 3260685) (lf 828759099465662500) (lf 3260685) (lf 3260685))) (node (node (lf 106507) (lf 125352782102568) (lf 106507) (lf 106507)) (node (lf 105015642841239) (lf 1080983764853407834) (lf 105015642841239) (lf 105015642841239)) (node (lf 8523604047) (lf 1130514569895690302) (lf 8523604047) (lf 8523604047)) (lf 3162443)) (node (node (lf 14161191059) (lf 125356540198966) (lf 14161191059) (lf 14161191059)) (node (lf 117111747322053) (lf 1130507969470382092) (lf 117111747322053) (lf 117111747322053)) (node (lf 61030076604459) (lf 792708305905909768) (lf 61030076604459) (lf 61030076604459)) (lf 3416479)) (node (node (lf 86321998758028) (lf 16107044970) (lf 86321998758028) (lf 86321998758028)) (node (lf 990904631520952460) (lf 1130493676758532122) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 2040053) (lf 6494019607249497178132) (lf 2040053) (lf 2040053)) (lf 16643981323))) (node (node (node (lf 1138823) (lf 126454307045478) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 1035937873914544200) (lf 97318390243469) (lf 97318390243469)) (node (lf 1777753) (lf 1130500274902138922) (lf 1777753) (lf 1777753)) (node (lf 3293463) (lf 101166210400294) (lf 3293463) (lf 3293463))) (node (node (lf 112710479126669) (lf 1409130) (lf 112710479126669) (lf 112710479126669)) (node (lf 516123) (lf 1103464381204840456) (lf 516123) (lf 516123)) (node (lf 729121) (lf 134705073340486) (lf 729121) (lf 729121)) (lf 3424599)) (node (node (lf 954848892909928580) (lf 1572990) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 56630687899719) (lf 1103473178103300116) (lf 56630687899719) (lf 56630687899719)) (node (lf 69826572574823) (lf 8191327221019652587528) (lf 69826572574823) (lf 69826572574823)) (lf 1278091)) (node (node (lf 10671579287) (lf 8486403093894271664182) (lf 10671579287) (lf 10671579287)) (node (lf 14966972619) (lf 134701180551200) (lf 14966972619) (lf 14966972619)) (node (lf 16712130743) (lf 738672806958759958) (lf 16712130743) (lf 16712130743)) (lf 1080976069815566412))) (node (node (node (lf 1409392645) (lf 14227767336) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 8412679184486756958292) (lf 7449600047) (lf 7449600047)) (node (lf 136903762026697) (lf 1103486374122078256) (lf 136903762026697) (lf 136903762026697)) (node (lf 3326247) (lf 8781623050071129653290) (lf 3326247) (lf 3326247))) (node (node (lf 1302673) (lf 1117002670294368328) (lf 1302673) (lf 1302673)) (node (lf 12886466742) (lf 1103486371437723656) (lf 12886466742) (lf 12886466742)) (node (lf 15369789637) (lf 8190984947447971807240) (lf 15369789637) (lf 15369789637)) (lf 3506533)) (node (node (lf 7896026205551422750854) (lf 13691076684) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 14564270277) (lf 1130525562193559572) (lf 14564270277) (lf 14564270277)) (node (lf 131957436235982) (lf 8781316788803793485836) (lf 131957436235982) (lf 131957436235982)) (lf 1409035)) (node (node (lf 12013854883) (lf 1035927976967716918) (lf 12013854883) (lf 12013854883)) (node (lf 5704933395) (lf 138002265882656) (lf 5704933395) (lf 5704933395)) (node (lf 2007277) (lf 972859988790263830) (lf 2007277) (lf 2007277)) (lf 1080990363466727526))) (node (node (node (lf 7231862348606289805445) (lf 1080976068271767592) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131954281685136) (lf 981902373625217110) (lf 131954281685136) (lf 131954281685136)) (node (lf 122610245066907) (lf 134703329247300) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391803) (lf 118759604551750) (lf 3391803) (lf 3391803))) (node (node (lf 3288604689) (lf 126455380787302) (lf 3288604689) (lf 3288604689)) (node (lf 14161633475) (lf 1103464381473275916) (lf 14161633475) (lf 14161633475)) (node (lf 1108016365720846502) (lf 882780298318970888) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3408241)) (node (node (lf 118759605043336) (lf 136353804124246) (lf 118759605043336) (lf 118759605043336)) (node (lf 927853687049044106) (lf 1103486372377247766) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023669) (lf 8781442889593360089100) (lf 2023669) (lf 2023669)) (lf 14227767307)) (node (node (lf 1368103) (lf 963886881375436884) (lf 1368103) (lf 1368103)) (node (lf 1531272257522515988) (lf 1130507971080994852) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3350935) (lf 972874282441244704) (lf 3350935) (lf 3350935)) (lf 12215091254)))) (node (node (node (node (lf 155659) (lf 1117002669220626504) (lf 155659) (lf 155659)) (node (lf 1333091880732508168) (lf 8043699260418551283784) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 103367511432038939215151174) (lf 1130511269750145062) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3211535) (lf 972878685588357156) (lf 3211535) (lf 3211535))) (node (node (lf 1155211) (lf 136347495776296) (lf 1155211) (lf 1155211)) (node (lf 7010591510958326464662) (lf 1117018060370149476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 105785658223678075989245982) (lf 1130525565012131902) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3342667)) (node (node (lf 14161240211) (lf 136351656640566) (lf 14161240211) (lf 14161240211)) (node (lf 117111478853765) (lf 1103492968776024076) (lf 117111478853765) (lf 117111478853765)) (node (lf 1630361895557480490) (lf 101164197134344) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3441023)) (node (node (lf 120956816359564) (lf 16107159664) (lf 120956816359564) (lf 120956816359564)) (node (lf 1062970472097415308) (lf 1130500273828397082) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8523817079) (lf 8781442893991406600212) (lf 8523817079) (lf 8523817079)) (lf 105565330522123))) (node (node (node (lf 1204363) (lf 131951865348208) (lf 1204363) (lf 1204363)) (node (lf 1062946280693907596) (lf 1080973870188331080) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5973401673) (lf 1103489672254357546) (lf 5973401673) (lf 5973401673)) (node (lf 3244315) (lf 1071957877524906022) (lf 3244315) (lf 3244315))) (node (node (lf 112711552966797) (lf 900819992575541302) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228210715) (lf 134699301470216) (lf 4228210715) (lf 4228210715)) (node (lf 7181475939) (lf 1130522267282505802) (lf 7181475939) (lf 7181475939)) (lf 3440987)) (node (node (lf 1252047979033059346) (lf 119860189937736) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12027736550504854511682) (lf 1103478675661520916) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 69826438324327) (lf 666609712812425228) (lf 69826438324327) (lf 69826438324327)) (lf 11543863336)) (node (node (lf 14966579351) (lf 8043699250522946633782) (lf 14966579351) (lf 14966579351)) (node (lf 647241) (lf 134701583253536) (lf 647241) (lf 647241)) (node (lf 1117028512710705334) (lf 6494019608349008805910) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1080980467862077524))) (node (node (node (lf 4630683653) (lf 868392) (lf 4630683653) (lf 4630683653)) (node (lf 1369121227842846736) (lf 9150611997831264501844) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1117012018962530504) (lf 134701986136112) (lf 1117012018962530504) (lf 1117012018962530504)) (node (lf 3260715) (lf 882802288686039088) (lf 3260715) (lf 3260715))) (node (node (lf 1302663) (lf 1117004869317623884) (lf 1302663) (lf 1302663)) (node (lf 106115624272048) (lf 134699301781512) (lf 106115624272048) (lf 106115624272048)) (node (lf 9003074083391570215076) (lf 8191020976244990836744) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3457383)) (node (node (lf 12416376969) (lf 117661971955796) (lf 12416376969) (lf 12416376969)) (node (lf 118760746287240) (lf 134700240994326) (lf 118760746287240) (lf 118760746287240)) (node (lf 1974385) (lf 792710503452639244) (lf 1974385) (lf 1974385)) (lf 119858311290970)) (node (node (lf 8338730055520019054755) (lf 1080963974583681078) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14698586323) (lf 138003608223776) (lf 14698586323) (lf 14698586323)) (node (lf 69826438225983) (lf 882790193923620890) (lf 69826438225983) (lf 69826438225983)) (lf 131950456062064))) (node (node (node (lf 1122313) (lf 1117009263874179112) (lf 1122313) (lf 1122313)) (node (lf 12282388643) (lf 9150611998930776129622) (lf 12282388643) (lf 12282388643)) (node (lf 9224362949183415074970) (lf 134703731900490) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3350935) (lf 1071975470918910040) (lf 3350935) (lf 3350935))) (node (node (lf 11879456909) (lf 131952938975338) (lf 11879456909) (lf 11879456909)) (node (lf 55530505150531) (lf 134699569905676) (lf 55530505150531) (lf 55530505150531)) (node (lf 16712081639) (lf 999873890375434248) (lf 16712081639) (lf 16712081639)) (lf 3359091)) (node (node (lf 10404368998033136959498) (lf 14630600794) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1679437) (lf 134700241305622) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 972878683977744396) (lf 2007219) (lf 2007219)) (lf 14630469643)) (node (node (lf 10846928735012546469922) (lf 981902379396579414) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 121510599237829) (lf 1103492970386636836) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 122058139484192) (lf 3514795) (lf 3514795)) (lf 14228357204)))) (node (node (node (node (lf 548883) (lf 981902376980660310) (lf 548883) (lf 548883)) (node (lf 11544125578) (lf 9150539933640156676168) (lf 11544125578) (lf 11544125578)) (node (lf 135804653084887) (lf 1130514568285077542) (lf 135804653084887) (lf 135804653084887)) (node (lf 3326223) (lf 972867685371658276) (lf 3326223) (lf 3326223))) (node (node (lf 1155085) (lf 1573036) (lf 1155085) (lf 1155085)) (node (lf 9076653869361651826838) (lf 1117019159881777254) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1004422578034032798) (lf 1103500669115629636) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3244369)) (node (node (lf 1243039678052057092) (lf 14228652116) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 125907840311429) (lf 1130525561656688652) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 855758700689211400) (lf 15906676941) (lf 15906676941)) (lf 9060024331)) (node (node (lf 4228128799) (lf 1026926280371372086) (lf 4228128799) (lf 4228128799)) (node (lf 778319) (lf 1103489671180615706) (lf 778319) (lf 778319)) (node (lf 8523800679) (lf 7969876226739257507860) (lf 8523800679) (lf 8523800679)) (lf 109964048785480))) (node (node (node (lf 1597587) (lf 119858310889512) (lf 1597587) (lf 1597587)) (node (lf 3288719399) (lf 8043744298613848326220) (lf 3288719399) (lf 3288719399)) (node (lf 8120901717) (lf 1130514568553513002) (lf 8120901717) (lf 8120901717)) (node (lf 3244321) (lf 999890383050162214) (lf 3244321) (lf 3244321))) (node (node (lf 7527046286980775231620) (lf 1080963977670688822) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228309039) (lf 1103473177297993736) (lf 4228309039) (lf 4228309039)) (node (lf 15369789635) (lf 1103503968992739416) (lf 15369789635) (lf 15369789635)) (lf 3318163)) (node (node (lf 12282159251) (lf 131954818023496) (lf 12282159251) (lf 12282159251)) (node (lf 40136939708425) (lf 1130507970007253012) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291535) (lf 6493920523659648335884) (lf 69826438291535) (lf 69826438291535)) (lf 112159246352424)) (node (node (lf 1335331) (lf 954863185017077814) (lf 1335331) (lf 1335331)) (node (lf 925769) (lf 16443179040) (lf 925769) (lf 925769)) (node (lf 206716307161176) (lf 882806692101259286) (lf 206716307161176) (lf 206716307161176)) (lf 1035945571099918422))) (node (node (node (lf 11074084997) (lf 900819985864507432) (lf 11074084997) (lf 11074084997)) (node (lf 1369155862660448272) (lf 1035944470984310868) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 50033349713947) (lf 1103500667773452336) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211569) (lf 8781623053369664536624) (lf 3211569) (lf 3211569))) (node (node (lf 1187857) (lf 116559776301140) (lf 1187857) (lf 1187857)) (node (lf 12953518256) (lf 1103500665089097736) (lf 12953518256) (lf 12953518256)) (node (lf 61029808136231) (lf 675614715594063880) (lf 61029808136231) (lf 61029808136231)) (lf 3441003)) (node (node (lf 14563844233) (lf 131955623329876) (lf 14563844233) (lf 14563844233)) (node (lf 58829979607107) (lf 1103473178237517846) (lf 58829979607107) (lf 58829979607107)) (node (lf 132507192107185) (lf 1071933684510359564) (lf 132507192107185) (lf 132507192107185)) (lf 12214919222)) (node (node (lf 1315106069256880132) (lf 963880284305670216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14430134467) (lf 1130494776941264932) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 7969903251635556663322) (lf 3162371) (lf 3162371)) (lf 1409180))) (node (node (node (lf 1188989885118226436) (lf 117654858416168) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 34638307581975) (lf 117656200757334) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832804045) (lf 134705074077790) (lf 14832804045) (lf 14832804045)) (node (lf 3227973) (lf 999906875724578884) (lf 3227973) (lf 3227973))) (node (node (lf 1543675923) (lf 131952939090032) (lf 1543675923) (lf 1543675923)) (node (lf 55531042086981) (lf 1103473177566429196) (lf 55531042086981) (lf 55531042086981)) (node (lf 16175112393) (lf 828753600028393480) (lf 16175112393) (lf 16175112393)) (lf 3375481)) (node (node (lf 8043492070650799079562) (lf 15301689444) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1495237412451287052) (lf 1130522263792844822) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2023603) (lf 1071933684510670860) (lf 2023603) (lf 2023603)) (lf 15436144742)) (node (node (lf 10847144912193109418018) (lf 119859653197914) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 9002984002601856041108) (lf 1130525563267301412) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3211529) (lf 972885277557686304) (lf 3211529) (lf 3211529)) (lf 15436316774)))) (node (node (node (node (lf 1138821) (lf 1117012564825276506) (lf 1138821) (lf 1138821)) (node (lf 97318390292621) (lf 9150566955237920948296) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076798002144061571222) (lf 1130525563401519142) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3162391) (lf 828759099599880230) (lf 3162391) (lf 3162391))) (node (node (lf 1207006482650996746) (lf 14362706006) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 16711622839) (lf 1103458883646619656) (lf 16711622839) (lf 16711622839)) (node (lf 1004422578034032798) (lf 1130534361507938372) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3424597)) (node (node (lf 10537312389) (lf 15436611686) (lf 10537312389) (lf 10537312389)) (node (lf 8412634141899923931268) (lf 134700106776596) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856929895) (lf 8191237149027105013768) (lf 62129856929895) (lf 62129856929895)) (lf 10470088744)) (node (node (lf 6375596059) (lf 105565331111990) (lf 6375596059) (lf 6375596059)) (node (lf 7449731147) (lf 1103500666297057306) (lf 7449731147) (lf 7449731147)) (node (lf 7986798647) (lf 1071938082557181972) (lf 7986798647) (lf 7986798647)) (lf 1026930675263766600))) (node (node (node (lf 872488965) (lf 11543756840) (lf 872488965) (lf 872488965)) (node (lf 4228243499) (lf 981896877409255500) (lf 4228243499) (lf 4228243499)) (node (lf 14564384981) (lf 1103512761998884906) (lf 14564384981) (lf 14564384981)) (node (lf 3211559) (lf 792726997603581994) (lf 3211559) (lf 3211559))) (node (node (lf 647215) (lf 126456723505254) (lf 647215) (lf 647215)) (node (lf 69823216672799) (lf 1103478674856214536) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876069) (lf 1103512765488545886) (lf 1876069) (lf 1876069)) (lf 3375461)) (node (node (lf 14429905047) (lf 117661435084876) (lf 14429905047) (lf 14429905047)) (node (lf 5973286981) (lf 1103492969312894996) (lf 5973286981) (lf 5973286981)) (node (lf 110621361574202983892762670) (lf 666609715362562060) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 125353386082344)) (node (node (lf 2886000675) (lf 963870384271835190) (lf 2886000675) (lf 2886000675)) (node (lf 1728595) (lf 134703328296992) (lf 1728595) (lf 1728595)) (node (lf 1121531563521802424) (lf 855766397270605846) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 119855828156506))) (node (node (node (lf 13221601413) (lf 981894675969933352) (lf 13221601413) (lf 13221601413)) (node (lf 132504104607889) (lf 1080980467258097748) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558295504352788506) (lf 1103512762401538096) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326257) (lf 909834889216999492) (lf 3326257) (lf 3326257))) (node (node (lf 139277) (lf 1117012565899018330) (lf 139277) (lf 139277)) (node (lf 5033746499) (lf 1103512759717183496) (lf 5033746499) (lf 5033746499)) (node (lf 15504007335) (lf 738665108095631368) (lf 15504007335) (lf 15504007335)) (lf 3285391)) (node (node (lf 118757323341960) (lf 125358687682646) (lf 118757323341960) (lf 118757323341960)) (node (lf 99740291233317385788735498) (lf 1103478675795738646) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974947) (lf 6494019602851450667020) (lf 974947) (lf 974947)) (lf 13422362635)) (node (node (lf 125355869642914) (lf 1026932878112227404) (lf 125355869642914) (lf 125355869642914)) (node (lf 1744981) (lf 1130500274499485732) (lf 1744981) (lf 1744981)) (node (lf 3227907) (lf 792726996127137824) (lf 3227907) (lf 3227907)) (lf 125355869569124))) (node (node (node (lf 13490004101) (lf 1080983764853276712) (lf 13490004101) (lf 13490004101)) (node (lf 105015777091751) (lf 1026940570264436826) (lf 105015777091751) (lf 105015777091751)) (node (lf 6376087639) (lf 1103489673596534846) (lf 6376087639) (lf 6376087639)) (node (lf 3227975) (lf 999917870841004102) (lf 3227975) (lf 3227975))) (node (node (lf 1812127763) (lf 112162400469046) (lf 1812127763) (lf 1812127763)) (node (lf 125907571876035) (lf 1103478675124649996) (lf 125907571876035) (lf 125907571876035)) (node (lf 131956832239816) (lf 8191102041038283653128) (lf 131956832239816) (lf 131956832239816)) (lf 3473785)) (node (node (lf 86322065875085) (lf 15435907174) (lf 86322065875085) (lf 86322065875085)) (node (lf 121509793849485) (lf 1130534358420930582) (lf 121509793849485) (lf 121509793849485)) (node (lf 1859795) (lf 81368558338068) (lf 1859795) (lf 1859795)) (lf 1138794)) (node (node (lf 1035927981061849222) (lf 126456722964582) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 52232775721031) (lf 1130496976098770982) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326217) (lf 130849266253856) (lf 3326217) (lf 3326217)) (lf 1278078))))) (node (node (node (node (node (lf 155653) (lf 12886179946) (lf 155653) (lf 155653)) (node (lf 26940786663433) (lf 131954281267312) (lf 26940786663433) (lf 26940786663433)) (node (lf 65427317907527) (lf 1103486373450989606) (lf 65427317907527) (lf 65427317907527)) (node (lf 3293453) (lf 792723699068698660) (lf 3293453) (lf 3293453))) (node (node (lf 221195) (lf 1080990361923141672) (lf 221195) (lf 221195)) (node (lf 100617327796375) (lf 119855224012890) (lf 100617327796375) (lf 100617327796375)) (node (lf 8523603999) (lf 1103500668712976446) (lf 8523603999) (lf 8523603999)) (lf 3195211)) (node (node (lf 10403111059) (lf 126456051843126) (lf 10403111059) (lf 10403111059)) (node (lf 125907840344261) (lf 1103489670241091596) (lf 125907840344261) (lf 125907840344261)) (node (lf 58830516477995) (lf 7969786148149640167432) (lf 58830516477995) (lf 58830516477995)) (lf 3359103)) (node (node (lf 120956816408724) (lf 16643981418) (lf 120956816408724) (lf 120956816408724)) (node (lf 1062962225558880396) (lf 1103473178505953306) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2007269) (lf 8781415872393642328084) (lf 2007269) (lf 2007269)) (lf 16644137080))) (node (node (node (lf 1204359) (lf 126454307209318) (lf 1204359) (lf 1204359)) (node (lf 130304007577741) (lf 1080973869248757832) (lf 130304007577741) (lf 130304007577741)) (node (lf 5973401685) (lf 134702523826218) (lf 5973401685) (lf 5973401685)) (node (lf 3326231) (lf 909828290939273254) (lf 3326231) (lf 3326231))) (node (node (lf 112711552868493) (lf 16107536496) (lf 112711552868493) (lf 112711552868493)) (node (lf 417835) (lf 1130485978969063432) (lf 417835) (lf 417835)) (node (lf 193520355442720) (lf 138003608223814) (lf 193520355442720) (lf 193520355442720)) (lf 3490135)) (node (node (lf 1237015) (lf 112163608428616) (lf 1237015) (lf 1237015)) (node (lf 12027664488512367419458) (lf 1130494775867523092) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 62129856897071) (lf 8781623031379431981064) (lf 62129856897071) (lf 62129856897071)) (lf 112160656154700)) (node (node (lf 12819095707) (lf 900819988146356278) (lf 12819095707) (lf 12819095707)) (node (lf 16040714443) (lf 137999715434528) (lf 16040714443) (lf 16040714443)) (node (lf 16577781975) (lf 828753600967917590) (lf 16577781975) (lf 16577781975)) (lf 963886877550231636))) (node (node (node (lf 2483134469) (lf 14362001448) (lf 2483134469) (lf 2483134469)) (node (lf 1450033) (lf 8855401042256591503444) (lf 1450033) (lf 1450033)) (node (lf 14564368585) (lf 1130507971886301232) (lf 14564368585) (lf 14564368585)) (node (lf 3457321) (lf 855785096081817648) (lf 3457321) (lf 3457321))) (node (node (lf 1695889) (lf 109962706534472) (lf 1695889) (lf 1695889)) (node (lf 12886466718) (lf 1130507969201946632) (lf 12886466718) (lf 12886466718)) (node (lf 15906676933) (lf 666607513789169672) (lf 15906676933) (lf 15906676933)) (lf 3359079)) (node (node (lf 10134659209) (lf 131955086458956) (lf 10134659209) (lf 10134659209)) (node (lf 119310502109321) (lf 1103512760522489876) (lf 119310502109321) (lf 119310502109321)) (node (lf 16108085454) (lf 675616912067182604) (lf 16108085454) (lf 16108085454)) (lf 1409163)) (node (node (lf 15235080355) (lf 8855473083357955145782) (lf 15235080355) (lf 15235080355)) (node (lf 6107619411) (lf 134704670638112) (lf 6107619411) (lf 6107619411)) (node (lf 2007261) (lf 999881586957139990) (lf 2007261) (lf 2007261)) (lf 126452293746699))) (node (node (node (lf 1122439) (lf 112158642372648) (lf 1122439) (lf 1122439)) (node (lf 1466419) (lf 8855419057754612645974) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 138001864130628) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244351) (lf 122058139484230) (lf 3244351) (lf 3244351))) (node (node (lf 270353) (lf 1080990365949755494) (lf 270353) (lf 270353)) (node (lf 15235375299) (lf 1130485979237498892) (lf 15235375299) (lf 15235375299)) (node (lf 16175128805) (lf 74771488571400) (lf 16175128805) (lf 16175128805)) (lf 3441009)) (node (node (lf 1269787) (lf 14362329174) (lf 1269787) (lf 1269787)) (node (lf 981897982156300426) (lf 1130507970141470742) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056437) (lf 882806691430170636) (lf 2056437) (lf 2056437)) (lf 14228217940)) (node (node (lf 30239321546787) (lf 1026937276158738516) (lf 30239321546787) (lf 30239321546787)) (node (lf 1531272257522401300) (lf 1103489671851704356) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3416479) (lf 1071953475719790624) (lf 3416479) (lf 3416479)) (lf 1573020)))) (node (node (node (node (lf 286731) (lf 981896879422521420) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 7896161336625625464904) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151126) (lf 134701315047462) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3244303) (lf 855774093852000292) (lf 3244303) (lf 3244303))) (node (node (lf 1269899) (lf 8456585256) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651925158) (lf 1117019159479009382) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 122610245099727) (lf 1130534361105285182) (lf 122610245099727) (lf 122610245099727)) (lf 3391821)) (node (node (lf 7748434236364146507923) (lf 12214845494) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 125907571875973) (lf 1130514566540247052) (lf 125907571875973) (lf 125907571875973)) (node (lf 16175177957) (lf 972878683709308936) (lf 16175177957) (lf 16175177957)) (lf 3473791)) (node (node (lf 1302559) (lf 16644030584) (lf 1302559) (lf 1302559)) (node (lf 1695823) (lf 134702523695130) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 882806691967041556) (lf 8121147495) (lf 8121147495)) (lf 900819990092513334))) (node (node (node (lf 1335435) (lf 1409064) (lf 1335435) (lf 1335435)) (node (lf 1062944631225090188) (lf 1117002667207360584) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8120901719) (lf 1130511270018580522) (lf 8120901719) (lf 8120901719)) (node (lf 3277083) (lf 882796791127900198) (lf 3277083) (lf 3277083))) (node (node (lf 6346382602072256233604) (lf 981884785868357686) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3422904347) (lf 137997836353544) (lf 3422904347) (lf 3422904347)) (node (lf 7181492323) (lf 1130525565817438282) (lf 7181492323) (lf 7181492323)) (lf 3473755)) (node (node (lf 1252047979033116695) (lf 125357748158536) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 1646665) (lf 1130500273425743892) (lf 1646665) (lf 1646665)) (node (lf 61030076833871) (lf 6051198665889813790732) (lf 61030076833871) (lf 61030076833871)) (lf 100059182333963)) (node (node (lf 14966841503) (lf 8486421108292781178934) (lf 14966841503) (lf 14966841503)) (node (lf 925775) (lf 138000118136864) (lf 925775) (lf 925775)) (node (lf 2039929) (lf 8781415873493153955862) (lf 2039929) (lf 2039929)) (lf 1117009264881107028))) (node (node (node (lf 4630814725) (lf 16107044904) (lf 4630814725) (lf 4630814725)) (node (lf 11216124826914795094032) (lf 1026937271729553492) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 1794139) (lf 138000521019440) (lf 1794139) (lf 1794139)) (node (lf 3309867) (lf 7969876242132420296752) (lf 3309867) (lf 3309867))) (node (node (lf 1695879) (lf 112161729790028) (lf 1695879) (lf 1695879)) (node (lf 106115624272048) (lf 137997836664840) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892455) (lf 675614713043927048) (lf 1892455) (lf 1892455)) (lf 3539303)) (node (node (lf 14563860617) (lf 125358553464916) (lf 14563860617) (lf 14563860617)) (node (lf 1663051) (lf 137998775877654) (lf 1663051) (lf 1663051)) (node (lf 7584210993) (lf 101164465258508) (lf 7584210993) (lf 7584210993)) (lf 131952939163760)) (node (node (lf 1351717) (lf 1116992771602710582) (lf 1351717) (lf 1351717)) (node (lf 14295916739) (lf 134706147213344) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884563640414) (lf 84667093221402) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 11544002600))) (node (node (node (lf 40134925950981) (lf 116556688949288) (lf 40134925950981) (lf 40134925950981)) (node (lf 12282388627) (lf 1026938371241181270) (lf 12282388627) (lf 12282388627)) (node (lf 14832853205) (lf 138002266783818) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 882809985267433534) (lf 3547567) (lf 3547567))) (node (node (lf 11879456905) (lf 136350985551978) (lf 11879456905) (lf 11879456905)) (node (lf 46734412161093) (lf 137998104789004) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175128777) (lf 828752500516749320) (lf 16175128777) (lf 16175128777)) (lf 3391859)) (node (node (lf 120407194837147) (lf 131956025983066) (lf 120407194837147) (lf 120407194837147)) (node (lf 5167996997) (lf 137998776188950) (lf 5167996997) (lf 5167996997)) (node (lf 2056439) (lf 882782497476739084) (lf 2056439) (lf 2056439)) (lf 14630871130)) (node (node (lf 10847144907794660253730) (lf 1026938375670366294) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 119311307415701) (lf 1130514568150859812) (lf 119311307415701) (lf 119311307415701)) (node (lf 3547567) (lf 882809985133166624) (lf 3547567) (lf 3547567)) (lf 14362574934)))) (node (node (node (node (lf 548899) (lf 117658214187094) (lf 548899) (lf 548899)) (node (lf 94569476931722) (lf 954873080621727816) (lf 94569476931722) (lf 94569476931722)) (node (lf 122610110881943) (lf 1103500667102363686) (lf 122610110881943) (lf 122610110881943)) (node (lf 3178773) (lf 999889283538534436) (lf 3178773) (lf 3178773))) (node (node (lf 1206973497100812292) (lf 13423181896) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9076653868811560468630) (lf 1117024657037197418) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610177982622) (lf 1130522266879852612) (lf 122610177982622) (lf 122610177982622)) (lf 3342673)) (node (node (lf 10537312403) (lf 14362869846) (lf 10537312403) (lf 10537312403)) (node (lf 125908377182341) (lf 1103512759985618956) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906676909) (lf 882780298453483528) (lf 15906676909) (lf 15906676909)) (lf 1105931)) (node (node (lf 6375612447) (lf 1035933479626129462) (lf 6375612447) (lf 6375612447)) (node (lf 909391) (lf 1130511268944838682) (lf 909391) (lf 909391)) (node (lf 8523800663) (lf 909808493555925012) (lf 8523800663) (lf 8523800663)) (lf 12885934091))) (node (node (node (lf 1597603) (lf 126455380754472) (lf 1597603) (lf 1597603)) (node (lf 4228259887) (lf 8486484170782192386124) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865737) (lf 1103500667370799146) (lf 66526426865737) (lf 66526426865737)) (node (lf 3277089) (lf 8191327237512327004198) (lf 3277089) (lf 3277089))) (node (node (lf 253969) (lf 100067101884470) (lf 253969) (lf 253969)) (node (lf 8523341879) (lf 1130494775062216712) (lf 8523341879) (lf 8523341879)) (node (lf 15369789603) (lf 1130525566756962392) (lf 15369789603) (lf 15369789603)) (lf 3440993)) (node (node (lf 14429642899) (lf 136352864600136) (lf 14429642899) (lf 14429642899)) (node (lf 5973286983) (lf 1103489670777962516) (lf 5973286983) (lf 5973286983)) (node (lf 110620845065368920025317422) (lf 828743704692031500) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 116557292929064)) (node (node (lf 2617548835) (lf 8043744286519220420662) (lf 2617548835) (lf 2617548835)) (node (lf 598033) (lf 16845832224) (lf 598033) (lf 598033)) (node (lf 25233924184) (lf 101165136658454) (lf 25233924184) (lf 25233924184)) (lf 1035945568885194763))) (node (node (node (lf 13221568645) (lf 963870381587218472) (lf 13221568645) (lf 13221568645)) (node (lf 106114751766673) (lf 1080980466318524500) (lf 106114751766673) (lf 106114751766673)) (node (lf 1558297154224275530) (lf 1130522265537675312) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244337) (lf 882809992917844030) (lf 3244337) (lf 3244337))) (node (node (lf 1140957193) (lf 981902378054402134) (lf 1140957193) (lf 1140957193)) (node (lf 1597507) (lf 1130522262853320712) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 8191029983444245594120) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457387)) (node (node (lf 14564139157) (lf 136353669906516) (lf 14564139157) (lf 14564139157)) (node (lf 99739700883462732043010058) (lf 1130494776001740822) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194289) (lf 738667309400621068) (lf 16175194289) (lf 16175194289)) (lf 1572999)) (node (node (lf 125905692565667) (lf 981894682815184968) (lf 125905692565667) (lf 125905692565667)) (node (lf 14430134419) (lf 1103475378200330276) (lf 14430134419) (lf 14430134419)) (node (lf 3187075) (lf 90164651393056) (lf 3187075) (lf 3187075)) (lf 112161730035788))) (node (node (node (lf 9740205152083120300036) (lf 1117010363385823272) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 11437512784544503578662) (lf 9150666042126304673878) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14832803997) (lf 138003608961118) (lf 14832803997) (lf 14832803997)) (node (lf 3342661) (lf 1071964470836248644) (lf 3342661) (lf 3342661))) (node (node (lf 1812111379) (lf 136350985601144) (lf 1812111379) (lf 1812111379)) (node (lf 97926090784102505085681668) (lf 1130494775330652172) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 16711983305) (lf 7231871349203642138632) (lf 16711983305) (lf 16711983305)) (lf 3408249)) (node (node (lf 981871590655615114) (lf 131956697071716) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 121509793849541) (lf 1103503964563554326) (lf 121509793849541) (lf 121509793849541)) (node (lf 2056419) (lf 8191327223218675843084) (lf 2056419) (lf 2056419)) (lf 15435874315)) (node (node (lf 127005875298467) (lf 1080983770222166106) (lf 127005875298467) (lf 127005875298467)) (node (lf 9003002017000365523092) (lf 1103512761596231716) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227913) (lf 999906875724562464) (lf 3227913) (lf 3227913)) (lf 1278058)))) (node (node (node (node (lf 1204357) (lf 119857237442650) (lf 1204357) (lf 1204357)) (node (lf 130304007577771) (lf 981894678385999944) (lf 130304007577771) (lf 130304007577771)) (node (lf 1108004270019068054) (lf 1103512761730449446) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211543) (lf 7969786164642314584102) (lf 3211543) (lf 3211543))) (node (node (lf 1207006482650996740) (lf 14631141466) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 16711688377) (lf 1130480481410842632) (lf 16711688377) (lf 16711688377)) (node (lf 778329) (lf 134703730999366) (lf 778329) (lf 778329)) (lf 3473749)) (node (node (lf 14295474325) (lf 1572970) (lf 14295474325) (lf 14295474325)) (node (lf 8412670170696942895236) (lf 137998641659924) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574827) (lf 909801896486158344) (lf 69826572574827) (lf 69826572574827)) (lf 11544002699)) (node (node (lf 4228112407) (lf 7527172402059630149686) (lf 4228112407) (lf 4228112407)) (node (lf 6375989319) (lf 1130522264061280282) (lf 6375989319) (lf 6375989319)) (node (lf 7986667575) (lf 101165136347158) (lf 7986667575) (lf 7986667575)) (lf 1035937874518523976))) (node (node (node (lf 1409359877) (lf 1572904) (lf 1409359877) (lf 1409359877)) (node (lf 7449468971) (lf 8855473095452583051340) (lf 7449468971) (lf 7449468971)) (node (lf 136903762043081) (lf 1130534359763107882) (lf 136903762043081) (lf 136903762043081)) (node (lf 3227943) (lf 7969786166841337839658) (lf 3227943) (lf 3227943))) (node (node (lf 9961593105864873607178) (lf 12886311018) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 11732696719070564040734) (lf 1130500272620437512) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 195719848542276) (lf 1130534363252768862) (lf 195719848542276) (lf 195719848542276)) (lf 3391845)) (node (node (lf 100615985488019) (lf 119860458373196) (lf 100615985488019) (lf 100615985488019)) (node (lf 4899512329) (lf 1130514567077117972) (lf 4899512329) (lf 4899512329)) (node (lf 132507192058063) (lf 7453151215494289850380) (lf 132507192058063) (lf 132507192058063)) (lf 126452897726504)) (node (node (lf 11208532131) (lf 8486484158687564480566) (lf 11208532131) (lf 11208532131)) (node (lf 5839167571) (lf 138001863180320) (lf 5839167571) (lf 5839167571)) (node (lf 2056411) (lf 882787995034877974) (lf 2056411) (lf 2056411)) (lf 1035953267681312868))) (node (node (node (lf 11074183301) (lf 109958276907048) (lf 11074183301) (lf 11074183301)) (node (lf 105564995944592) (lf 1117009264277127252) (lf 105564995944592) (lf 105564995944592)) (node (lf 122610379350219) (lf 1130534360165761072) (lf 122610379350219) (lf 122610379350219)) (node (lf 3359031) (lf 972885284000301124) (lf 3359031) (lf 3359031))) (node (node (lf 2214731785) (lf 119858311184474) (lf 2214731785) (lf 2214731785)) (node (lf 13624713411) (lf 1130534357481406472) (lf 13624713411) (lf 13624713411)) (node (lf 16577847527) (lf 747672307484590088) (lf 16577847527) (lf 16577847527)) (lf 3309935)) (node (node (lf 118759605059732) (lf 126458199326806) (lf 118759605059732) (lf 118759605059732)) (node (lf 120410416455883) (lf 1130500273559961622) (lf 120410416455883) (lf 120410416455883)) (node (lf 974931) (lf 8781415867995595816972) (lf 974931) (lf 974931)) (lf 13690830859)) (node (node (lf 1026915284114751620) (lf 112163071803468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933972369477) (lf 134702523777060) (lf 48933972369477) (lf 48933972369477)) (node (lf 3252619) (lf 1071950177184858144) (lf 3252619) (lf 3252619)) (lf 131952939335792))) (node (node (node (lf 13490069641) (lf 119855223881768) (lf 13490069641) (lf 13490069641)) (node (lf 105015777091735) (lf 1035947768177016922) (lf 105015777091735) (lf 105015777091735)) (node (lf 8523604059) (lf 1130511271360757822) (lf 8523604059) (lf 8523604059)) (lf 3260743)) (node (node (lf 10134659219) (lf 116560447045686) (lf 10134659219) (lf 10134659219)) (node (lf 117111747289283) (lf 1130500272888872972) (lf 117111747289283) (lf 117111747289283)) (node (lf 136354878750920) (lf 6494019600652427411464) (lf 136354878750920) (lf 136354878750920)) (lf 3506553)) (node (node (lf 121506572230805) (lf 131956831289446) (lf 121506572230805) (lf 121506572230805)) (node (lf 130305886871693) (lf 134700509429786) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859763) (lf 738671707447132180) (lf 1859763) (lf 1859763)) (lf 16107044875)) (node (node (lf 126456052375686) (lf 1080990367291932774) (lf 126456052375686) (lf 126456052375686)) (node (lf 52232775720983) (lf 1103478676869480486) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178765) (lf 999917870841004064) (lf 3178765) (lf 3178765)) (lf 100066028142646))))) (node (node (node (node (node (lf 286725) (lf 131954281513072) (lf 286725) (lf 286725)) (node (lf 26940786647049) (lf 136352327778424) (lf 26940786647049) (lf 26940786647049)) (node (lf 52232641372183) (lf 1130507971215212582) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326221) (lf 7969786163542802956324) (lf 3326221) (lf 3326221))) (node (node (lf 352267) (lf 126452293746728) (lf 352267) (lf 352267)) (node (lf 105015642742935) (lf 1080983765792981082) (lf 105015642742935) (lf 105015642742935)) (node (lf 69825364451415) (lf 1130522266477199422) (lf 69825364451415) (lf 69825364451415)) (lf 3244363)) (node (node (lf 12013723795) (lf 12214681654) (lf 12013723795) (lf 12013723795)) (node (lf 112713432342661) (lf 134699570216972) (lf 112713432342661) (lf 112713432342661)) (node (lf 1630363545429098570) (lf 855785093397463048) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3383707)) (node (node (lf 120956816408716) (lf 1032298) (lf 120956816408716) (lf 120956816408716)) (node (lf 1062970472097464460) (lf 1130494776270176282) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 2007253) (lf 7231916391796985692180) (lf 2007253) (lf 2007253)) (lf 1106046))) (node (node (node (lf 1335431) (lf 131951865233514) (lf 1335431) (lf 1335431)) (node (lf 792728653582860428) (lf 109959619362888) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48934106603593) (lf 138001058709546) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162395) (lf 972878685722574886) (lf 3162395) (lf 3162395))) (node (node (lf 95118293049477) (lf 16644407416) (lf 95118293049477) (lf 95118293049477)) (node (lf 352283) (lf 1103466580228128776) (lf 352283) (lf 352283)) (node (lf 1859683) (lf 134706147213382) (lf 1859683) (lf 1859683)) (lf 3359067)) (node (node (lf 1252030385236402194) (lf 116561655005256) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 12027736546106405347394) (lf 1103475377126588436) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 69826572574799) (lf 5534689831825006821388) (lf 69826572574799) (lf 69826572574799)) (lf 119857237549146)) (node (node (lf 14966579355) (lf 900819989488533558) (lf 14966579355) (lf 14966579355)) (node (lf 16040845519) (lf 134701314785312) (lf 16040845519) (lf 16040845519)) (node (lf 16577781943) (lf 747680006213517334) (lf 16577781943) (lf 16577781943)) (lf 963886874261880843))) (node (node (node (lf 4630618117) (lf 15301640232) (lf 4630618117) (lf 4630618117)) (node (lf 62125695688745) (lf 9150548947436481200212) (lf 62125695688745) (lf 62125695688745)) (node (lf 16711885013) (lf 1103489672657010736) (lf 16711885013) (lf 16711885013)) (node (lf 3162411) (lf 101166881488944) (lf 3162411) (lf 3162411))) (node (node (lf 1302667) (lf 1026932876770050124) (lf 1302667) (lf 1302667)) (node (lf 12819284126) (lf 1103489669972656136) (lf 12819284126) (lf 12819284126)) (node (lf 15369543845) (lf 7231790284410349322248) (lf 15369543845) (lf 15369543845)) (lf 3408231)) (node (node (lf 12416376981) (lf 136353133035596) (lf 12416376981) (lf 12416376981)) (node (lf 13490495625) (lf 1130534358286712852) (lf 13490495625) (lf 13490495625)) (node (lf 131957436235982) (lf 6493929530858903093260) (lf 131957436235982) (lf 131957436235982)) (lf 109962706608200)) (node (node (lf 12013887651) (lf 9150620988537844842550) (lf 12013887651) (lf 12013887651)) (node (lf 5839151123) (lf 138003205521440) (lf 5839151123) (lf 5839151123)) (node (lf 1941725) (lf 8191327228716233981974) (lf 1941725) (lf 1941725)) (lf 131950455947370))) (node (node (node (lf 1237127) (lf 963886874261880872) (lf 1237127) (lf 1237127)) (node (lf 450611) (lf 9150566962934502342742) (lf 450611) (lf 450611)) (node (lf 9224371956933029675210) (lf 16443179078) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277119) (lf 130854232637510) (lf 3277119) (lf 3277119))) (node (node (lf 401425) (lf 1117019162968784998) (lf 401425) (lf 401425)) (node (lf 1017928978064244931) (lf 1103466580496564236) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16711999717) (lf 909801896485847048) (lf 16711999717) (lf 16711999717)) (lf 3457393)) (node (node (lf 6107160603) (lf 125358956118106) (lf 6107160603) (lf 6107160603)) (node (lf 981896882577490058) (lf 1103489670912180246) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007267) (lf 101164465569804) (lf 2007267) (lf 2007267)) (lf 14362402902)) (node (node (lf 30239724216359) (lf 1117009268706312276) (lf 30239724216359) (lf 30239724216359)) (node (lf 119311307530437) (lf 134701180829732) (lf 119311307530437) (lf 119311307530437)) (node (lf 3449251) (lf 107764488110112) (lf 3449251) (lf 3449251)) (lf 13423050824)))) (node (node (node (node (lf 548875) (lf 1035940074951065676) (lf 548875) (lf 548875)) (node (lf 7181033515) (lf 954873079279550536) (lf 7181033515) (lf 7181033515)) (node (lf 122610110882003) (lf 137999849930790) (lf 122610110882003) (lf 122610110882003)) (node (lf 3260687) (lf 882795691616272420) (lf 3260687) (lf 3260687))) (node (node (lf 1400971) (lf 131949851967528) (lf 1400971) (lf 1400971)) (node (lf 9076653869361651925142) (lf 9150666050922397696102) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610245099679) (lf 134703328313412) (lf 122610245099679) (lf 122610245099679)) (lf 3178833)) (node (node (lf 1220629) (lf 13423345736) (lf 1220629) (lf 1220629)) (node (lf 125908377247941) (lf 1103500665357533196) (lf 125908377247941) (lf 125908377247941)) (node (lf 16175177933) (lf 999900281473581064) (lf 16175177933) (lf 16175177933)) (lf 3506559)) (node (node (lf 2214846491) (lf 918839889314283574) (lf 2214846491) (lf 2214846491)) (node (lf 647243) (lf 138001058578458) (lf 647243) (lf 647243)) (node (lf 8121147479) (lf 101165002440724) (lf 8121147479) (lf 8121147479)) (lf 963870384875814966))) (node (node (node (lf 1597579) (lf 116559775957032) (lf 1597579) (lf 1597579)) (node (lf 1062946280693858444) (lf 954875278302806092) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426882121) (lf 134701583482922) (lf 66526426882121) (lf 66526426882121)) (node (lf 3178785) (lf 8191237165519779430438) (lf 3178785) (lf 3178785))) (node (node (lf 7526974222789667537028) (lf 1035927981396901942) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1414164371210584090) (lf 1103472077786349576) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 6913024035) (lf 1103512764146368586) (lf 6913024035) (lf 6913024035)) (lf 3490139)) (node (node (lf 10256777044239291965458) (lf 126457259802696) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 4899528773) (lf 134702523645972) (lf 4899528773) (lf 4899528773)) (node (lf 69826438324303) (lf 6124985642184786214924) (lf 69826438324303) (lf 69826438324303)) (lf 12886007848)) (node (node (lf 999903581552459926) (lf 8855355989767643299894) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 630857) (lf 134701985955872) (lf 630857) (lf 630857)) (node (lf 206716307161176) (lf 7231916392896497319958) (lf 206716307161176) (lf 206716307161176)) (lf 981902375571374166))) (node (node (node (lf 9463472261) (lf 16643981352) (lf 9463472261) (lf 9463472261)) (node (lf 1369155862660497424) (lf 1035944469642133588) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 52232909905995) (lf 1103492971191943216) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326251) (lf 1071953475719970864) (lf 3326251) (lf 3326251))) (node (node (lf 1695903) (lf 1026937274816561236) (lf 1695903) (lf 1695903)) (node (lf 12953567416) (lf 1103492968507588616) (lf 12953567416) (lf 12953567416)) (node (lf 61029808365639) (lf 6124994647185017716744) (lf 61029808365639) (lf 61029808365639)) (lf 3359083)) (node (node (lf 14564139159) (lf 126458065109076) (lf 14564139159) (lf 14564139159)) (node (lf 58829979623499) (lf 1103472078725873686) (lf 58829979623499) (lf 58829979623499)) (node (lf 202317723713584) (lf 76970511826956) (lf 202317723713584) (lf 202317723713584)) (lf 136350985674872)) (node (node (lf 1315073083908046852) (lf 918844288031883336) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 14295916691) (lf 138004682096672) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640382) (lf 828753601236353050) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1277992))) (node (node (node (lf 40134926016521) (lf 981902372551442472) (lf 40134926016521) (lf 40134926016521)) (node (lf 100067571941522) (lf 9150621006130030886998) (lf 100067571941522) (lf 100067571941522)) (node (lf 14832853197) (lf 134704671424600) (lf 14832853197) (lf 14832853197)) (node (lf 3178821) (lf 972881979022819390) (lf 3178821) (lf 3178821))) (node (node (lf 96766755176584) (lf 11543756906) (lf 96766755176584) (lf 96766755176584)) (node (lf 55530505183301) (lf 1103472078054785036) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711999689) (lf 7969732104954111623176) (lf 16711999689) (lf 16711999689)) (lf 3506547)) (node (node (lf 120407060603027) (lf 136354072559706) (lf 120407060603027) (lf 120407060603027)) (node (lf 5167996941) (lf 1130514567211335702) (lf 5167996941) (lf 5167996941)) (node (lf 2023651) (lf 7969876222341210996748) (lf 2023651) (lf 2023651)) (lf 15301927012)) (node (node (lf 10847144912192706764834) (lf 1026940574693621850) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 9003002018649834406084) (lf 1103500666968145956) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3383707) (lf 104458302767136) (lf 3383707) (lf 3383707)) (lf 14631010394)))) (node (node (node (node (lf 9518817198302440800260) (lf 1035947771532460122) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 11476942986) (lf 9150548940839411433544) (lf 11476942986) (lf 11476942986)) (node (lf 1108007568621101266) (lf 1130522264866586662) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 3195157) (lf 8191327236412815376420) (lf 3195157) (lf 3195157))) (node (node (lf 9887797105876965343236) (lf 13691617356) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 12953526455) (lf 136347898544234) (lf 12953526455) (lf 12953526455)) (node (lf 122610177917086) (lf 1103503967650562116) (lf 122610177917086) (lf 122610177917086)) (lf 3375445)) (node (node (lf 14295408787) (lf 14631305306) (lf 14295408787) (lf 14295408787)) (node (lf 8412670172896167502018) (lf 1130534357749841932) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906480301) (lf 7453367386077380771848) (lf 15906480301) (lf 15906480301)) (lf 112159246352395)) (node (node (lf 2080595991) (lf 105565330948150) (lf 2080595991) (lf 2080595991)) (node (lf 5302214727) (lf 137999044624410) (lf 5302214727) (lf 5302214727)) (node (lf 8523800631) (lf 972858889278636052) (lf 8523800631) (lf 8523800631)) (lf 954873081225707592))) (node (node (node (lf 7158066364012550996100) (lf 11543593000) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449485359) (lf 981896876067078220) (lf 7449485359) (lf 7449485359)) (node (lf 8120901705) (lf 1130522265135022122) (lf 8120901705) (lf 8120901705)) (node (lf 3195173) (lf 8781650069469870669862) (lf 3195173) (lf 3195173))) (node (node (lf 385055) (lf 117660630483030) (lf 385055) (lf 385055)) (node (lf 8523341855) (lf 1103475376321282056) (lf 8523341855) (lf 8523341855)) (node (lf 15504007363) (lf 1103512765085892696) (lf 15504007363) (lf 15504007363)) (lf 3490145)) (node (node (lf 12282224791) (lf 13422805064) (lf 12282224791) (lf 12282224791)) (node (lf 4899528713) (lf 134700107087892) (lf 4899528713) (lf 4899528713)) (node (lf 110621361578709332567638062) (lf 7010429357724455305228) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 116553870016523)) (node (node (lf 2885984291) (lf 8486466144289054965814) (lf 2885984291) (lf 2885984291)) (node (lf 925713) (lf 134702925594656) (lf 925713) (lf 925713)) (node (lf 16712130777) (lf 972878684648833046) (lf 16712130777) (lf 16712130777)) (lf 1080981567373705302))) (node (node (node (lf 10000375941) (lf 981884780365135912) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607917) (lf 116556689129556) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558297154224275482) (lf 1103503966308384816) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260721) (lf 104465953243198) (lf 3260721) (lf 3260721))) (node (node (lf 2214731789) (lf 117659287928918) (lf 2214731789) (lf 2214731789)) (node (lf 4765294659) (lf 1103503963624030216) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 7231817306008113594376) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162479)) (node (node (lf 14564139145) (lf 14228111444) (lf 14564139145) (lf 14564139145)) (node (lf 99740291179273090748661770) (lf 1103475377260806166) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175177905) (lf 828753600296828940) (lf 16175177905) (lf 16175177905)) (lf 1572875)) (node (node (lf 125905692565637) (lf 1080973874617516104) (lf 125905692565637) (lf 125905692565637)) (node (lf 14698569923) (lf 1130496975964553252) (lf 14698569923) (lf 14698569923)) (node (lf 3195139) (lf 101166210138144) (lf 3195139) (lf 3195139)) (lf 116559776546900))) (node (node (node (lf 1188989886728839172) (lf 117656200593448) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 105015777091763) (lf 1080981566769725526) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832738461) (lf 134706147819630) (lf 14832738461) (lf 14832738461)) (node (lf 3162439) (lf 8191327254005001420868) (lf 3162439) (lf 3162439))) (node (node (lf 3422724115) (lf 12886392886) (lf 3422724115) (lf 3422724115)) (node (lf 97926681079912863791333380) (lf 1103475376589717516) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16712081609) (lf 747672309632122888) (lf 16712081609) (lf 16712081609)) (lf 3424633)) (node (node (lf 981870491076804746) (lf 136354743648356) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 130305886871749) (lf 1130525562327777302) (lf 130305886871749) (lf 130305886871749)) (node (lf 2056403) (lf 693635711173345300) (lf 2056403) (lf 2056403)) (lf 1106026)) (node (node (lf 100066766635142) (lf 119859653361754) (lf 100066766635142) (lf 100066766635142)) (node (lf 9003002018649834291348) (lf 1130534359360454692) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260681) (lf 118753161953312) (lf 3260681) (lf 3260681)) (lf 16107405424)))) (node (node (node (node (lf 1335429) (lf 125354795417700) (lf 1335429) (lf 1335429)) (node (lf 95119232770189) (lf 1035937872572366920) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568621101206) (lf 1130534359494672422) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 3227927) (lf 855785095410728998) (lf 3227927) (lf 3227927))) (node (node (lf 112709673787525) (lf 15302230116) (lf 112709673787525) (lf 112709673787525)) (node (lf 136352328261814) (lf 1103463281693196296) (lf 136352328261814) (lf 136352328261814)) (node (lf 6376071201) (lf 138002265882694) (lf 6376071201) (lf 6376071201)) (lf 3490133)) (node (node (lf 14295408773) (lf 16107700336) (lf 14295408773) (lf 14295408773)) (node (lf 8412670172895966150788) (lf 1103472078591655956) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129856929871) (lf 972852292208869384) (lf 62129856929871) (lf 62129856929871)) (lf 1278087)) (node (node (lf 6375596055) (lf 8043681236124437119030) (lf 6375596055) (lf 6375596055)) (node (lf 7449731143) (lf 1130525562596212762) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 882787994900365334) (lf 16712130791) (lf 16712130791)) (lf 1080973870792310856))) (node (node (node (lf 2483101701) (lf 13422362664) (lf 2483101701) (lf 2483101701)) (node (lf 4228243495) (lf 9150666036628746534988) (lf 4228243495) (lf 4228243495)) (node (lf 14564384969) (lf 134702523875376) (lf 14564384969) (lf 14564384969)) (node (lf 3260711) (lf 1071950177185087530) (lf 3260711) (lf 3260711))) (node (node (lf 1187979) (lf 12886311038) (lf 1187979) (lf 1187979)) (node (lf 106115691372703) (lf 134702523547656) (lf 106115691372703) (lf 106115691372703)) (node (lf 195719848542244) (lf 5460866824533992112136) (lf 195719848542244) (lf 195719848542244)) (lf 3424613)) (node (node (lf 118209782145171) (lf 125358016593996) (lf 118209782145171) (lf 118209782145171)) (node (lf 48933166948361) (lf 1103500665894404116) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957436235982) (lf 7969660049559096819724) (lf 131957436235982) (lf 131957436235982)) (lf 126450682626059)) (node (node (lf 11476967587) (lf 981884781439172662) (lf 11476967587) (lf 11476967587)) (node (lf 6107603027) (lf 16442245152) (lf 6107603027) (lf 6107603027)) (node (lf 2056429) (lf 7969876227838769135638) (lf 2056429) (lf 2056429)) (lf 1080989263955099748))) (node (node (node (lf 13221666949) (lf 109959619084328) (lf 13221666949) (lf 13221666949)) (node (lf 131954281685164) (lf 8412697199984778100822) (lf 131954281685164) (lf 131954281685164)) (node (lf 122610379350171) (lf 134702926594110) (lf 122610379350171) (lf 122610379350171)) (node (lf 3408183) (lf 999906881764573252) (lf 3408183) (lf 3408183))) (node (node (lf 3288473609) (lf 1080989266438127716) (lf 3288473609) (lf 3288473609)) (node (lf 14161584323) (lf 1103463281961631756) (lf 14161584323) (lf 14161584323)) (node (lf 16040911015) (lf 792708304429383688) (lf 16040911015) (lf 16040911015)) (lf 3342703)) (node (node (lf 972878684649324680) (lf 14362165334) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 120410282221763) (lf 134702523662358) (lf 120410282221763) (lf 120410282221763)) (node (lf 811091) (lf 7231916387398939181068) (lf 811091) (lf 811091)) (lf 13691347020)) (node (node (lf 125355399856260) (lf 1080976073640771660) (lf 125355399856260) (lf 125355399856260)) (node (lf 48933972254741) (lf 138001058660388) (lf 48933972254741) (lf 48933972254741)) (node (lf 3285391) (lf 882802288551657504) (lf 3285391) (lf 3285391)) (lf 136350985846904))) (node (node (node (lf 900799099506311300) (lf 125351439925288) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 101717107859607) (lf 8855473103149164445786) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523604055) (lf 134702925660222) (lf 8523604055) (lf 8523604055)) (lf 3293511)) (node (node (lf 10403094675) (lf 117659958689846) (lf 10403094675) (lf 10403094675)) (node (lf 125907840311491) (lf 134702523580428) (lf 125907840311491) (lf 125907840311491)) (node (lf 136355549855944) (lf 828759097586614280) (lf 136355549855944) (lf 136355549855944)) (lf 3187075)) (node (node (lf 121506572230797) (lf 136354877866086) (lf 121506572230797) (lf 121506572230797)) (node (lf 121509793800333) (lf 137999044313114) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 828753600833699860) (lf 1728691) (lf 1728691)) (lf 16107266160)) (node (node (lf 1035927981061849222) (lf 126456723128422) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48934106488855) (lf 1130500274633703462) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195149) (lf 828753601907441700) (lf 3195149) (lf 3195149)) (lf 109964048957512))))) (node (node (node (node (node (lf 548869) (lf 109961632628808) (lf 548869) (lf 548869)) (node (lf 1333091880732508196) (lf 7822338331533634011208) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 65426780905495) (lf 1103489671985922086) (lf 65426780905495) (lf 65426780905495)) (node (lf 3162383) (lf 101166076182564) (lf 3162383) (lf 3162383))) (node (node (lf 614411) (lf 131948912394280) (lf 614411) (lf 614411)) (node (lf 135802505322647) (lf 1117012562812010586) (lf 135802505322647) (lf 135802505322647)) (node (lf 69825364451359) (lf 1103503967247908926) (lf 69825364451359) (lf 69825364451359)) (lf 3260747)) (node (node (lf 12013756563) (lf 131953610063926) (lf 12013756563) (lf 12013756563)) (node (lf 125908377215173) (lf 137998105100300) (lf 125908377215173) (lf 125908377215173)) (node (lf 1630363545429098538) (lf 882806691161735176) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408255)) (node (node (lf 990878240020267148) (lf 136355548954736) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 8707854107422429315212) (lf 1130496975293464602) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023543) (lf 792714902975676436) (lf 2023543) (lf 2023543)) (lf 1032203))) (node (node (node (lf 1597575) (lf 10470015082) (lf 1597575) (lf 1597575)) (node (lf 1062946280693907620) (lf 9150666034429723279432) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526426882133) (lf 1130507971483648042) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195163) (lf 999900283486847014) (lf 3195163) (lf 3195163))) (node (node (lf 112710479093893) (lf 1409150) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228276267) (lf 1130488177992351752) (lf 4228276267) (lf 4228276267)) (node (lf 6913040483) (lf 138004682096710) (lf 6913040483) (lf 6913040483)) (lf 3391835)) (node (node (lf 1252047977422446610) (lf 117661166649416) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 12027736550504854519879) (lf 1130496974890811412) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 69826572574767) (lf 5682263784414951669772) (lf 69826572574767) (lf 69826572574767)) (lf 11543052299)) (node (node (lf 12819095703) (lf 7896125297933001785398) (lf 12819095703) (lf 12819095703)) (node (lf 130856783569098) (lf 137999849668640) (lf 130856783569098) (lf 130856783569098)) (node (lf 16577650871) (lf 8191102048734865047574) (lf 16577650871) (lf 16577650871)) (lf 1026937272333533268))) (node (node (node (lf 2483200005) (lf 15435874344) (lf 2483200005) (lf 2483200005)) (node (lf 62125695639569) (lf 963886876946251860) (lf 62125695639569) (lf 62125695639569)) (node (lf 16711885001) (lf 1130511270421233712) (lf 16711885001) (lf 16711885001)) (node (lf 3195179) (lf 972878686393663536) (lf 3195179) (lf 3195179))) (node (node (lf 1695883) (lf 1080976072298594380) (lf 1695883) (lf 1695883)) (node (lf 106115691389105) (lf 1130511267736879112) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307497435301) (lf 666607516339306504) (lf 130307497435301) (lf 130307497435301)) (lf 3424615)) (node (node (lf 14563860629) (lf 13691240524) (lf 14563860629) (lf 14563860629)) (node (lf 14564270217) (lf 1130488178931875862) (lf 14564270217) (lf 14564270217)) (node (lf 16040902862) (lf 8781325796003048243212) (lf 16040902862) (lf 16040902862)) (lf 116559776374868)) (node (node (lf 15235113123) (lf 1035927978309894198) (lf 15235113123) (lf 15235113123)) (node (lf 14430150867) (lf 134705073340448) (lf 14430150867) (lf 14430150867)) (node (lf 137455329968348) (lf 8781623039076013375510) (lf 137455329968348) (lf 137455329968348)) (lf 1117024658043895920))) (node (node (node (lf 1368199) (lf 1035944469373550632) (lf 1368199) (lf 1368199)) (node (lf 3691405347) (lf 981902374967394390) (lf 3691405347) (lf 3691405347)) (node (lf 9224371956933029675162) (lf 16845832262) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309887) (lf 999917876880851032) (lf 3309887) (lf 3309887))) (node (node (lf 9731940489) (lf 126455380951142) (lf 9731940489) (lf 9731940489)) (node (lf 1613893) (lf 1130488178260787212) (lf 1613893) (lf 1613893)) (node (lf 15504023753) (lf 972852292208558088) (lf 15504023753) (lf 15504023753)) (lf 3482023)) (node (node (lf 6107127827) (lf 126458467762266) (lf 6107127827) (lf 6107127827)) (node (lf 981897982089117834) (lf 1130511268676403222) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 909828289194442764) (lf 2007251) (lf 2007251)) (lf 14362001419)) (node (node (lf 56628540153895) (lf 116561118478420) (lf 56628540153895) (lf 56628540153895)) (node (lf 121510330785989) (lf 137999715713060) (lf 121510330785989) (lf 121510330785989)) (node (lf 3482023) (lf 12348604448) (lf 3482023) (lf 3482023)) (lf 13691486284)))) (node (node (node (node (lf 286739) (lf 112160655884364) (lf 286739) (lf 286739)) (node (lf 10994736874783047434250) (lf 8855392028460266979400) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 119311441748119) (lf 1103492970520854566) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293455) (lf 909817289648947236) (lf 3293455) (lf 3293455))) (node (node (lf 1663115) (lf 12215222326) (lf 1663115) (lf 1663115)) (node (lf 9076626847213796245654) (lf 1080990362862747750) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610177982670) (lf 1103492972534120516) (lf 122610177982670) (lf 122610177982670)) (lf 3211601)) (node (node (lf 151734014066692) (lf 13691781196) (lf 151734014066692) (lf 151734014066692)) (node (lf 117111747289221) (lf 1103503963892465676) (lf 117111747289221) (lf 117111747289221)) (node (lf 16175177901) (lf 7231979435594699227144) (lf 16175177901) (lf 16175177901)) (lf 3539327)) (node (node (lf 2214846487) (lf 981890284097585206) (lf 2214846487) (lf 2214846487)) (node (lf 647239) (lf 1130507970409906202) (lf 647239) (lf 647239)) (node (lf 8121147447) (lf 882786895523250196) (lf 8121147447) (lf 8121147447)) (lf 1080963975187660854))) (node (node (node (lf 1335443) (lf 117659287601192) (lf 1335443) (lf 1335443)) (node (lf 3288719403) (lf 8855392030659290234956) (lf 3288719403) (lf 3288719403)) (node (lf 5973385289) (lf 138000118366250) (lf 5973385289) (lf 5973385289)) (node (lf 3211553) (lf 972868784883286054) (lf 3211553) (lf 3211553))) (node (node (lf 7527046280383705464964) (lf 100067101720630) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1564735) (lf 1130493675550572552) (lf 1564735) (lf 1564735)) (node (lf 15504023779) (lf 1130534361910591562) (lf 15504023779) (lf 15504023779)) (lf 3277151)) (node (node (lf 10671546515) (lf 13422641224) (lf 10671546515) (lf 10671546515)) (node (lf 48933166964805) (lf 1103486372243030036) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324271) (lf 6272559594774731063308) (lf 69826438324271) (lf 69826438324271)) (lf 109960223064104)) (node (node (lf 158331889238032) (lf 918834387998048310) (lf 158331889238032) (lf 158331889238032)) (node (lf 925773) (lf 138000520839200) (lf 925773) (lf 925773)) (node (lf 25233924214) (lf 8781442895090918227990) (lf 25233924214) (lf 25233924214)) (lf 1026938371845161046))) (node (node (node (lf 10000343173) (lf 1032232) (lf 10000343173) (lf 10000343173)) (node (lf 11216124826914795094032) (lf 8855473099850629562452) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 52232909840411) (lf 1130514568956166192) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178801) (lf 8191327243009885143088) (lf 3178801) (lf 3178801))) (node (node (lf 927828394321723526) (lf 1117009267364134996) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 12953567408) (lf 1130514566271811592) (lf 12953567408) (lf 12953567408)) (node (lf 56631493189671) (lf 7231799291609604079624) (lf 56631493189671) (lf 56631493189671)) (lf 3391851)) (node (node (lf 12416360585) (lf 14227947604) (lf 12416360585) (lf 12416360585)) (node (lf 58829979639883) (lf 1130493676490096662) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194349) (lf 999876089398689804) (lf 16175194349) (lf 16175194349)) (lf 11543830654)) (node (node (lf 10773348921001831055364) (lf 954873085050912840) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14698602707) (lf 1103473179177041956) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563509310) (lf 882806692369694746) (lf 1720444884563509310) (lf 1720444884563509310)) (lf 12886179880))) (node (node (node (lf 1188972292932182020) (lf 1026938369496236072) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 1499191) (lf 1035945570495938646) (lf 1499191) (lf 1499191)) (node (lf 14832853149) (lf 138003206307928) (lf 14832853149) (lf 14832853149)) (node (lf 3195205) (lf 972885277557702724) (lf 3195205) (lf 3195205))) (node (node (lf 1204243) (lf 1117024660526923888) (lf 1204243) (lf 1204243)) (node (lf 55531042054213) (lf 1130493675819008012) (lf 55531042054213) (lf 55531042054213)) (node (lf 16712081637) (lf 8191093033839028895752) (lf 16712081637) (lf 16712081637)) (lf 3252619)) (node (node (lf 711654513434574986) (lf 14630764634) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 5167947789) (lf 1103500666028621846) (lf 5167947789) (lf 5167947789)) (node (lf 2023635) (lf 972854491232124940) (lf 2023635) (lf 2023635)) (lf 15301640203)) (node (node (lf 10847144912193109426215) (lf 1035947773948379226) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 9003002018649834406036) (lf 1103503965503078436) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178761) (lf 107756837699616) (lf 3178761) (lf 3178761)) (lf 15302099044)))) (node (node (node (node (lf 1106053) (lf 1080983767806247002) (lf 1106053) (lf 1106053)) (node (lf 97318390292645) (lf 8855419050058031251528) (lf 97318390292645) (lf 97318390292645)) (node (lf 999917878962176150) (lf 1103503965637296166) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3227925) (lf 828755801064947750) (lf 3227925) (lf 3227925))) (node (node (lf 9887797105876965343236) (lf 14228488276) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 136902151184567) (lf 1117024657439916144) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609909481630) (lf 1103512763743715396) (lf 122609909481630) (lf 122609909481630)) (lf 3391829)) (node (node (lf 117108525670547) (lf 15302393956) (lf 117108525670547) (lf 117108525670547)) (node (lf 7822338331541218279556) (lf 1130488178797658132) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1957999) (lf 7969876220142187741192) (lf 1957999) (lf 1957999)) (lf 131950455947275)) (node (node (lf 4228112411) (lf 1116998272918945846) (lf 4228112411) (lf 4228112411)) (node (lf 6375989323) (lf 1130514567479771162) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 999880487445512212) (lf 7986798679) (lf 7986798679)) (lf 963880280480464968))) (node (node (node (lf 1089541) (lf 136350985551912) (lf 1089541) (lf 1089541)) (node (lf 3154468903) (lf 8855419052257054507084) (lf 3154468903) (lf 3154468903)) (node (lf 119311441764553) (lf 1130525563669954602) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162407) (lf 7010555475006696325162) (lf 3162407) (lf 3162407))) (node (node (lf 647199) (lf 119859653738586) (lf 647199) (lf 647199)) (node (lf 69823216672815) (lf 1130496974085505032) (lf 69823216672815) (lf 69823216672815)) (node (lf 15504007331) (lf 1130534362850115672) (lf 15504007331) (lf 15504007331)) (lf 3514795)) (node (node (lf 14429708439) (lf 116561923440716) (lf 14429708439) (lf 14429708439)) (node (lf 48933166964745) (lf 137998641971220) (lf 48933166964745) (lf 48933166964745)) (node (lf 110621361578709332299202606) (lf 7231790286609372577804) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 117656804573224)) (node (node (lf 6644080675) (lf 9150548930943806783542) (lf 6644080675) (lf 6644080675)) (node (lf 12396716463577138528272) (lf 138001460477984) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16711884985) (lf 999900282413105174) (lf 16711884985) (lf 16711884985)) (lf 1080983766665396314))) (node (node (node (lf 11074117765) (lf 119859653066792) (lf 11074117765) (lf 11074117765)) (node (lf 132503030833297) (lf 9150666041026793046100) (lf 132503030833297) (lf 132503030833297)) (node (lf 1558297154224209946) (lf 1130525564072607792) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309873) (lf 107764488126532) (lf 3309873) (lf 3309873))) (node (node (lf 3288473613) (lf 119858311020634) (lf 3288473613) (lf 3288473613)) (node (lf 5033730115) (lf 1130525561388253192) (lf 5033730115) (lf 5033730115)) (node (lf 16040911075) (lf 693629114103578632) (lf 16040911075) (lf 16040911075)) (lf 3244399)) (node (node (lf 101165137297544) (lf 119861129461846) (lf 101165137297544) (lf 101165137297544)) (node (lf 99740291233317385855918090) (lf 1130496975025029142) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 132507124990128) (lf 747674508655378444) (lf 132507124990128) (lf 132507124990128)) (lf 13422878792)) (node (node (lf 94569074278532) (lf 1117002671636545608) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698569875) (lf 1103478676735262756) (lf 14698569875) (lf 14698569875)) (node (lf 3219847) (lf 91264163037216) (lf 3219847) (lf 3219847)) (lf 119858311430234))) (node (node (node (lf 1188989886728896521) (lf 119853881704488) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 101717107957927) (lf 1117010363788755030) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 138004682702958) (lf 1826911) (lf 1826911)) (node (lf 3211591) (lf 999910174259494982) (lf 3211591) (lf 3211591))) (node (node (lf 5570207763) (lf 109963377180726) (lf 5570207763) (lf 5570207763)) (node (lf 112713432342723) (lf 1130496974353940492) (lf 112713432342723) (lf 112713432342723)) (node (lf 136355549855972) (lf 7969741112153366380552) (lf 136355549855972) (lf 136355549855972)) (lf 3449251)) (node (node (lf 981871590588432522) (lf 15301853284) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 112713566560397) (lf 1103512760656707606) (lf 112713566560397) (lf 112713566560397)) (node (lf 2056371) (lf 882786895388737556) (lf 2056371) (lf 2056371)) (lf 868363)) (node (node (lf 126455045701766) (lf 125357211500644) (lf 126455045701766) (lf 126455045701766)) (node (lf 1761367) (lf 1103475378334548006) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 122052099489824) (lf 3293449) (lf 3293449)) (lf 16644276344)))) (node (node (node (node (lf 1597573) (lf 1080989265364385892) (lf 1597573) (lf 1597573)) (node (lf 130303739125925) (lf 8855473093253559795784) (lf 130303739125925) (lf 130303739125925)) (node (lf 1108007568553951382) (lf 1103478677137915946) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3277079) (lf 882806693175001126) (lf 3277079) (lf 3277079))) (node (node (lf 95118293082253) (lf 15436447846) (lf 95118293082253) (lf 95118293082253)) (node (lf 516139) (lf 1130484879457419272) (lf 516139) (lf 516139)) (node (lf 778273) (lf 134704670638150) (lf 778273) (lf 778273)) (lf 3359063)) (node (node (lf 117108525670533) (lf 16644571256) (lf 117108525670533) (lf 117108525670533)) (node (lf 8412670172896167501956) (lf 1130493676355878932) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129856929839) (lf 999873890375745544) (lf 62129856929839) (lf 62129856929839)) (lf 1277963)) (node (node (lf 6375858207) (lf 8412616117599299239990) (lf 6375858207) (lf 6375858207)) (node (lf 7449862223) (lf 1130534358689366042) (lf 7449862223) (lf 7449862223)) (node (lf 16712130775) (lf 82468069965846) (lf 16712130775) (lf 16712130775)) (lf 109960223506504))) (node (node (node (lf 4630585349) (lf 13690830888) (lf 4630585349) (lf 4630585349)) (node (lf 7449468967) (lf 1117004866230616140) (lf 7449468967) (lf 7449468967)) (node (lf 16711885015) (lf 138001058758704) (lf 16711885015) (lf 16711885015)) (node (lf 3309863) (lf 7969903260431649685546) (lf 3309863) (lf 3309863))) (node (node (lf 1187975) (lf 1026930677746794568) (lf 1187975) (lf 1187975)) (node (lf 105565935550622) (lf 138001058430984) (lf 105565935550622) (lf 105565935550622)) (node (lf 195719848296484) (lf 630578716770140168) (lf 195719848296484) (lf 195719848296484)) (lf 3457381)) (node (node (lf 118209782210711) (lf 126457528238156) (lf 118209782210711) (lf 118209782210711)) (node (lf 5973286921) (lf 1130522263658627092) (lf 5973286921) (lf 5973286921)) (node (lf 16108085478) (lf 8191020978444014092300) (lf 16108085478) (lf 16108085478)) (lf 131950455947304)) (node (node (lf 11476983971) (lf 981884782781349942) (lf 11476983971) (lf 11476983971)) (node (lf 5704933443) (lf 16844898336) (lf 5704933443) (lf 5704933443)) (node (lf 2056413) (lf 8781532967083465801750) (lf 2056413) (lf 2056413)) (lf 126452897759334))) (node (node (node (lf 13221798021) (lf 981896874993221672) (lf 13221798021) (lf 13221798021)) (node (lf 131953275011216) (lf 8486484176279750525014) (lf 131953275011216) (lf 131953275011216)) (node (lf 122610245066955) (lf 138001461477438) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522871) (lf 1071964475802632260) (lf 3522871) (lf 3522871))) (node (node (lf 139273) (lf 125355869323364) (lf 139273) (lf 139273)) (node (lf 15235326147) (lf 1130484879725854732) (lf 15235326147) (lf 15235326147)) (node (lf 16577781927) (lf 101164196823048) (lf 16577781927) (lf 16577781927)) (lf 3375473)) (node (node (lf 118759605059720) (lf 131955757547606) (lf 118759605059720) (lf 118759605059720)) (node (lf 8043708269824413548682) (lf 138001058545686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1666396739890462770) (lf 7969786150348663422988) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 14228185172)) (node (node (lf 125355869642884) (lf 112163071967308) (lf 125355869642884) (lf 125355869642884)) (node (lf 1531272257522516036) (lf 1103486373316771876) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3318163) (lf 96761721258016) (lf 3318163) (lf 3318163)) (lf 11544002686))) (node (node (node (lf 1138699) (lf 1117018059967332392) (lf 1138699) (lf 1138699)) (node (lf 105015642841255) (lf 1035947769519194202) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376054815) (lf 138001460543550) (lf 6376054815) (lf 6376054815)) (lf 3342663)) (node (node (lf 12013707411) (lf 119858981978166) (lf 12013707411) (lf 12013707411)) (node (lf 125908377182403) (lf 138001058463756) (lf 125908377182403) (lf 125908377182403)) (node (lf 136355549839560) (lf 7231916385199915925512) (lf 136355549839560) (lf 136355549839560)) (lf 3219847)) (node (node (lf 121506572181645) (lf 15436071014) (lf 121506572181645) (lf 121506572181645)) (node (lf 1062970472097464516) (lf 1103472078994309146) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 9224480056518695862450) (lf 747678906701889556) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 16644104312)) (node (node (lf 26940786663461) (lf 131954281152618) (lf 26940786663461) (lf 26940786663461)) (node (lf 52232641470535) (lf 134702523793446) (lf 52232641470535) (lf 52232641470535)) (node (lf 3244301) (lf 7969741127546529169444) (lf 3244301) (lf 3244301)) (lf 119859653607514))))))
set_option maxRecDepth 524288 in
private def p33563 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x182c2ed863b11b209bc77f4f3f81c62f3277fceff05813cf631e85dd8bba187c0924ef59e5a30747768089054616f41218227042a00bc7848b9f01063cf477a8f3a9e7b3bb40448215004a3c941c588ef019e06ac65d4f3b84623b92796ceed054608741108c3b18b602141178f2d031606ac0d381a319762de45cf8bcd11de038478648d391a618da79cc19502493cde27381dc9e6b092474e81e89e671bf431b4f2d9dda0a8c11082c505863c2e14a82d09ddb3bb40628f349ddb2c545e680d5010216fc7968c3b1e663cd406481ab034e068c65d8b79173e061407c88ef1dda3c2c05d8237183a07d413781250c36175c313816908f608344134f3585463cd47954f3385463cac7998f359dfe0b0a799cb1505462f340178f09173e3cb461d85bd045606ec60e82370066035477680810b7603340d581a706ce32ec5bc8caf11de03e478dc44f1e353cc637f86269e5b2c541518f2b179a035477680810b76085c10a8bf5005e00cc0218f09173e024c2fd85d30c4a3cb416180cd0356069c1b38cbb16f232bc797c0f9089e05a2796c2a31dfe3cae2de8229045a3c9e0468f269e4b0a8c2de80bd01820b0c1298f2504523ca61168f27837a0852792c2a301820b0c1298c5b1186030c05e85bb0146039c1b18bcd05a22b6c6578eed04f2021c60e823104063b7a791c3a109293c8637e86749e3f0e3c0cc80bb0c16176c33c847906453c7637f86089e3705a431385d70d0f182405d462b8c561b643434f0b81f23c2a78cc0cf07163c5e0d780bb1dc218b278ac5bb1e27022c0b948eb8aee15ac0328067051e23aa788c2c31e1f030412d4f0783723c1a786c0f901763c2e304860b0bae176c313861d02d211e40934f0983463b6a783c203024a3c160f4861f1e071b6431e4efd824a01bc77bc61911a71bf42f747298dfe1852151cef718ee0b1c62d88d30e520a8c0ec8bf503fe307413c82c49def0b0c469c8d31dee3bf2469c5bb0aea15ac0d581a719762de4653841f080a234a780c7050dd13bf62ba856b0356069c65d8b791dfa329a77fc2c718ed3bf620f840511a93bee04682109d27023c7494ef98bbe18fa394c5bb107220c43948ef7835611ec65d47298e520b0a77ac0e117993bce38386cf8e021b3a394cc77106a1ca41088c3b041a1c9c77782c71dbe316a778c63f0176177c3074ee78b763b9a777ceed179907660ec801d03bd3bb60c585bb031a063c5cf8b791dd7022c7734ee9816a23660dc81e885470a8c47588d89dcf040c0bb4ee584923b8e05d864f1dc31bf43034edf81ca092432785d30c0e02ec1c78ca69dbb038c05d48ef8736329a475c0c90589236615182c1058a06ac65d88d915b6239463b82c718b6080c1028c1d0e9a2fd2472c5bb107211ec41848d998ee2f3465d8155093a32da461c0c105891d3e033874d837607d22f2c0631db90a8e2f282a30b6e31da2f6c067037607da2f2c2a3055e17b447985e5068e13c42738adb18ee23bc472883704f2164460e85cd04061b96385854d0bcf179c37245e58bda23cc47582a3055e23043a68adb0e9e138c47284ab0b22230c36385e50e121732461c33509a51d3e1d888ee8e9b1d343a78edc8bdb0a8c21082af119e23642f6858b11ce138c4614edd80fa055406080eb1daf0b4416148c39dae23c23a7c5bd0ae6158c0288053099117b615782a30842233c46c88c311da1d3c2de85ad0de217b43618edd11e2138c47384ab09a60cd456d832d0aae3264075805300f93b761518421055e233c46c8ed78762230a76ac27905a123664768421068e13c42738adb11e2239c41c858b095616b437886f50bda179436186e309aa080c2a648cf8b123b1c2e642a3854615ac2b182990b71178e00f803303ad0a8e76a82af0546230465b8333194d0a8e2dd8edd09e6139c46788eb11e6236447283bd0b2212ac2e687070bc61b3c37585070546157a76aced51dad3b762df85750ac60c1c1f64edb8b763b6604581769daf0abc5bc8cb70aea15ac74088ed1dae230c27388e70956162c2d786f10bda1b0c26983fd0836235276bccb7085a10cc46a88d11d721f7a740c5891d013b5613d8c769da716242d74ed18e0617b437885ae9d9f033416145eb8b0a0c0423883ec838717ac32f41c18382070c2bf4eab88ea3aaa2f4c3e10d3a16c42f486fa9d8f3b1c3814ecd82720a3a765c58b0b593b262c485ce9d8f17b437885b09d8b165c19084089d8706ac1614ec18b42160414b85b89d7f16242d84ebd8b2a173a32dc7050cb53aee08d81829d7316141e3843908e6046c1f74eb7877a0f8275ac46d0b8d1a6637b86988d4b1c143524eb38d4a1c143784eb18d2a1a7e382869e9d5f0b3c756c259019d3aae05081849d5315cc2b28e889d4f11c4288830d06fd1ace37a86f70d653a962128ea387760f7a750c01b00620c5a74fc24b1d3b18dc37e864e9d3719ec74cc6d90c3d3a5e06380cb00693a560478ad71d270e841b34e91874a033a747c06301d601f2746c063068a01f220ec6750dfa1a3220bc41d0ade105a249cacf089e2b5a247c493019a123a745c5750ace3a2623a85c69d0f16bc25e8e858de61aee38086ba9d0715f42b781a103460a32740c5af0b9a1bc473fc7050e05290e2158431148539f61e583cd0069147e28e851f017539ee23c83c308a52746215843513a1) (ReplayFast.packedGroup 6 0x3ef60668f8d89ba151a3efc1bb03ad1c9e15785bf1f7a145c393814f10623efc0d181830fbe3a043ee483185360a6416047279df61c9c00d8f091daa3ef47e088308e4f3bec7de8fc10e4e3c2476a88319f7e3e840d5883104062aac24f8ad6906306ac77d883111ca30da41ac53f0a8e15241c58f1a906308c479d838b0a8e150c26585491d3e3dba393c031005200bc7de8fa11f8208c40f08efb0b76075c7d78831106a1c9c772838b069e151c2a18367099615247c68c309f83062c7dfc2c5052a0b0a7dec24311420a8c0f085730ad616f4453851b0a5213842ab88e29f772f040c78b6c9f3f3e7c5a3818d16953ee60c58bab031a063c5c3862b16ad17762ee85309f6f049407c80f1162d14c6306863d017614c40f84f1d841e02ec78e86468c8b1bf43224fb5837213440f84f579eae23627d9c6ef0c753ec60928b569f5f07fc1018aae9f3b18c47b4c6ef0be5176e1018f9c80ff0a8c11a85d707263e9403f85db034e18ac5c28ba7031a3c5a2edc5d700fe3e945a985db031e2e9a03fc07f010602145c28bf903463da27d2c0e1174d176e2eb8b5305460e4c11a80bb0c16176c30e8fa50b76049c1fb848f183210146064fad8a0230427b1c5db1ec53eae05d8f5902593e9607780f91f493ea62dd83f7080a126460c4fa785b60e227d2cf0917093e8e06682c49f43038406e8aaa93f327e44fd852114013e7e0c7819516f93e7601d806e9f3730442688c9c9f331bfc2fe4ee39dc6092a7cbcb851f2b13445ca4f01897a157c78086b89f27015c0554f918dfe191a7abcf570c753e3e28d8a7e9f1b30445678f6f01ba3a7a7c5c0bb012a181c37e85fa9f13035c1254f87811201340554f858a36208a7c1c1430305174e01c85df00e607ac2f780130ba619d41924f4187320e7464e45e18cfe02ec2f086108bbf18dc31f85d30bbe17bc33e8f409f03176c7bfc60b01753df607282350b763b545c38c2f156e0e742a58a7d02ca3dee05d86070c16174c2ed85ef0cf23d067a080729ef302ec192860b1eef1bbc33c4f75843a08427b9c085046a16ec1c9854b14fa092c32785d30c0e18dc05d8f6f02ca2e127b8c1b104293dbe0dc81ea9edb0b6420283289ed713441924f699db63d9e01782149ecb07a446c81b1042a3082773c39d18951f5e28082d9089e0d62315c08b1dcd175e3158f2b1df60a8c2eb87d718493d8e30e81249e8703bc07c8f09170d1f5e151862b0bae02143eb82d105820b0c1378285031606ac0d18f429ebb03e47aa4f5380de000c0924f5181ca0e4c7a94f1b9ea202ea786c0930492235e2fe86ff0ca11f5e151862b187e175e7958efb00ce16fc2dd8279058a07d406280cd031606ac0d18033036206141b388d70bae2e2462b87d7189d175e76a8f1b0bae08d45e08b971e1a32aa78dc5bf030a16ec5c38c31186e1f5e22787d691af069c0628efb1e362d5a315c0670c5606ec46b82a31dae062c0d581a703460b44160826f1eb93d867ac80ba9eab3d5405d4f5f8dde18724fdca0313fe14a44fd4f5d81123c9476a8f43187d3d6e2028b5e9e8708d45af8bb3171a03e407081251e863d6630e8f578dde182a7aac5dd0c193d4e05d854b1ea3183c12686578bbe195a7a6cf4b173a06745a34f4b832a06645ba4f41800e0c9276ac083010a2e1a315c62b1da93cfe294889e90671bf430c462b8c5616f40448f25044e019c15180c1031606ac0d381a31066021411d8f4b1e7e07d40fb82791e82013403e84eb1e993d3e0718bae9e9b229c450851b11453d2e5ec8b4f17022e8c5f88f0d81c20e7c7864f3f85460224792862b106608ec04281a3034e06ac0c58f3f175e2e245ad8c57073e038c7864f49807a036c7a3c06f01763b8677085ee9e7f0a8c0448f250c5620cc0d5818b00ce235c0728f3e9e8b10140964f3f8476021479f864f0ba6181c7a1cc73073e02ea79fc23b1ddb152c1254c7780ce235e13c81f49067019c0fa8279184918ae2de80891e4a089c15185bf0b76007401780331e1220cc76a80c1019a062c0d580af01560d9c0c183690c56069c776462b805e3c240d885bd1e4a089c042823b1e7e31dc46b8b8918ae313c07c839f089e14041ab862b02d1235e10285d718d6053c56745d7847602142dd83990a02235c10786470bae182405d80e116fa113c5e44c7797b22e045d18bf117d603e40708c769dab0b0c76a82c49e8330fc1028abe9e7f16f479282271e360b1413c828516bd3c6e0178f09006616ec06681ab034e0d9c5a38b6d16ea140422788d69ddb3bb45ab48338b7a0224792822705463c6c0f988329e5b030476b4833906a20e429488329e3700bc784803301123c942dd82c5019a062c0d581a706ce3c6c5ad8b5716962dd411a80851e593c6e2de82271dda3c6c11d8085189e2f046558f2d81c20e7c7724f1b8a0220d2776cbab18422e1c61b8c3101c208d404180f918ef0e7c78d42a38b7a0a8c77680891e5a32dc63b82271e4b06fc10a4c77996e31dc77ac2c71ddf09e41604cb79e5a2fd47768f25183a3bbc1008adb00c6013403e8347179a128465b4eef9dde3bd277fc26f1e693bd67968bf5183a06cc77680891e4a0a8c77a8c5b043230ec04282371e7e3bfc16282c304de0b1c0f4863b0dde23ac30580cf071602ea77fc2a31dda086461d8237010a06ac65d88ef0176)) (q (ReplayFast.packedGroup 6 0x36c04282391e2d1e26803826f03fa058c7f680c90f1214040fd84cb1eda30ba3a6c0c90e991e2613781fd019207ec2658f6d1f7a329a0fec66302c63fb40d281a30c56062c5a98b4b16c62dd480380db20622d5c04282390176182c37786790f1209bc0fe8b6d0a0240820fec0cd019203142dd836716d600cc16982db03fa2d9c265903586620c92814c4cb03ed40867de8b788f1318ac0d28b752062068c5b1866316a6401c5ab82391696036c0c580850176183436c86651f7a412c5bc46638cc640a43c44f71818a23640f48f7116ad1e2631581a30cc62d8c11e8b4b01b640dc2bb856b03c20a4c1678b5b04061e2481a466380d2198c81080db1f422eba810c663206e058c7f681a503160334810820304022ebc5ec90270db218cc8215021a06e062c822823d10a93cf606288d903d23bf67b88baa90ab3d4c358863f03d2003c0028efc8cc740dc0d2818b018a198c822823d1e7a21547a986b10c7e23640f48f71186d3d4e2fb86211ea53cf63319045047a40dc0c580db01a62bac45b901716362eac0788f3d11b121563319045047a40dc0c580cd10aa1b64306863d03d207bc005902093330e7c4774855a06e266433190370c56068c2bb856b03c20a4c2dd8854a08b40dc31581a30aee15ac0f08293034a062c2dd88bd176e322406d806f0bde17d437e86d90c322664095847d137d41062a98bcc9333187c0c584790255198e060866304c2080406f90370c56068c2bb856b03c20a4c0d28999208241145d1904917e217242a98bf48cc7080406f9037034a062c06680c5208208f48228ba320922f545f88fc5202e085412a8aef0362150c040866317ea412e2e482baa09306948019047893e30da5d1cbab20062e8a822c23d206e058c7f681a50316033481386d90c66199415d90431792172480a8bcca087062c0d75041a06e058c7f681a50346062c0668bb717c2036c8018c27207f409c81ec6d90c6606ba81bc1a5034640dc138903b976e40e624f8c889f4f0d8c7d38366a06f068c3158b4b16c6036c11e9029059e40ac101903505661e4a81ac62b034a2dd4818818b1dc940ce31681aea05318ac0d28b752062068c5b1823d1696036c0c590330176181c37e862d205140ce042808116ae405c571503187362daa817c1a3034a32240c5902f166203c4093840518fd40be0d18bb701b60694644818b116e2c04040902d872202ea815cc4304e22d6a814c62b031606bc5a55027846e06e4042860d0c7a02ec0f884cb0a56151c4778cbaa04b3d7c31450238d62192a793c5530a7d2f665ec8f271841199e13d866a8cc7198c33386ef0d6218ec30781f1204302ec265839f0a8e23ba80fd01f173d400e0de9002a03f0aa461d501d86ce313a338c6ef0ce1406e0de82288cff19a433f50198aa6098280bc0890432084280ac5530a85404e02b821d037a075a30ac03b01b601c430a810ea023036c5d3500f81e603c45c2862b16a53ede2dd8fb7024a022c0778174a01b062c78a8f9ea0173084804c2a91885401e0468f24a00b03a412d5003811a085c10950019f3a06ba7ffc1bb18ed3ff602d87de9ff7034c7fd4b1f807200ec58f8adf1f262caa7fdc09300e23fe67b485fe9fef03e40924ff5878611e422a4ff383460b0a7f8c3bd07bd3fbe76d80fd03113f6e04585bf0b76006c02d80571fb53fb658b82ad00d23fac14a891a9fd718ac2bb856b02ae1c9c1464fe581b6063c0d781251ebe18c27ebc5bb091d2c5e7eb8fe5162e054c5c64fe997023f9e074822104b53f962df810d03062e34156829510053f8e0a48aa69f27022407482211f25190e37386429fc30cd4770c0bb1dc201c27efc01b009a3f6e0c48174855b241415682b313093f660a782cc9faf2e6c2508b7c8e1f11ec22a470385360b32353c1ff17c119ae16382c08cc33f5c76942ad920a246c15682c5055a26140d181ab1fbe2e72156c2ad130a16ec5c7866b188605cc0d28fdd191105ce04585bb02ee05cc2df802f003603f433081d68cd7090c16746618442062203fc07f17f9197e38086a6855b26147ec8983055a16ec4b485950cbe19ac3878fda855b099438187050d7216ec4b48595109216f413981e712f213942768971125e3f7c75e87070e02198435382ad0416115445087f30456157405484bb05da25027efc5bb1fbb11ec4b447038b7625a42ca87031fb711ec2e74fd98b2a16ec4b485af1faf1bc4382870308f63b22359c4a30d6616c237ac6f70de93f5630780ba9fa72e3c3158b629fa318ac5c646978e021a5a7e7c215184d3f361638b8c932b26541598a009f97152429f4fc98b2611f42e74fc799020e646454fc58116084276bc1a3058918ae0d0862a916f022c2dd88b6917b022c2dd803900762c0459888b781fa05e40ba48b58e0a1c0c76446158c2a1bfc2f84485970e14045cb41df83be090c2428ed68927124c553448782ca121c5ce448583be090c2b58575034e06ac168841f0b7622f445b88b5090a31ca7e1c22f04622fe27a1cc37185e3d0c7a2c19d1e893f0616c801491cb0e6c6064831834e09ec162482d840a2f42393c0fd1e11077e39385bf10623efc0d181ab0fa2060c08d81530232077c416883711ca10c465941df829e090c03f8fbf019a151c0ef820509ba2aca0efcfbf019a150c2a38fc117a2138c0ef4fc19f7e) (ReplayFast.packedGroup 6 0x193c301902b059e093c4ca85490a3e150c5bc46038352078c0fe8b4703562d8c31f86b10c06195442fc2a916ad19560fe81a9168e020c5a580db202e1e24571463d810608f40c580cd018a16ec7b8863f0d62183c05d82a916ae08540198367071a2db20f1c1e30caa18f442f4e9f85522eaa31ec63d1e7907be74f81ee9e7b07f45be485f83c6217c5db4efd819a40524fcc23f01ba02ec303860b0dfa1bbc327863b049e07ac2a48519099627e25b3c231019a151c2a184cb0a923a7c0f5485f83c63c0c5e4865503fa03345be8b6710be3bf41188237047e2ebc5d58bcd1df609542a14efd83fa2df4041818b019a03145d982c7175e037479e8bcd0a8e150c2658549049e194c377863b03d63dbc77e4f5d842a2eaa79ecbaf073e3cea5b3c1fd16fa020c0c580c1040608045d98baf174619ac1638b669e0706ac5db4b6784de098406f823720820e7c7ae46eb8e021bac2af485f81f219540f185bf0b7616f4160826f16ce2f042278f03046208dc5d78bab202e2bac1c2836d10bd3c0e0c58f3d0c7e1ac43108ff696cf062c06680c50b760d9c5df8033080a08540968bab0c3e08dc78188d8931f06f4116463d84e208f40c58ff70c3e1b6431e8f3d040608045d782a9174519560f18ba68a5716ec4c782b313e9078e29581ab03c618ce24f8c1883c706ac06d81fd0316033406285bb16ce409c82786310c661bbc36c85d90be618743068655205a01bc10181e503c62e2462b808301f202ec00a839705a64072816c0db031600040018127207e080c0f2902d18ad40fe81f8c57080a312a81fc0db207d413e06d9042a07f08c4124502f893e315a813cb6704de06ac3358fa7893e31ca5b3c1ab01b607f40c580cd0c923fa47f68b6717122e04801903f170d270e100803d00dd14ae0fe8fa70a563fa45c7452b83163e9c813864901b608f42958fe903fa03141088ed5031603045c48b8704be06e42a98b9f072602ec7cb860b1f6607c2295d02703163e9c06d823d10aa080432481230aee15ac14981fd019a16fc2b98fe91fda2e245c08221030a14ac12a8543173e3e5c27089c70a36270a813cfa703fa2e147f4c0f91fc93e9e7d38fe918094046066854709d2150a807cf690ca53fa67f48af303fa2e1406d818b018a06bc31982b105521b645fc8655042a405c0de8bfd17a208141244fe983fa2e1404180db031606bc31986d90c021e227d3c12303fa06b406d818b0b7609c45c780f9035e3e9c3184fcf818a06c40dc8fce9f4f1bbc30e8f53824e2f561fb848e8f1300e4049452b83fa062c06680c1018a16fc2dd85bd0f1219242958b891fda2d9c5c0900304c2154c5cf8fa709092d9e06d81fd0316033410081b310aa3d4c11f86b1173e18fc5ea452b831619243c480db01063fdc30c861f0dfa1b642f7860d0c7a14ac57d8b6700720804037464981b6080c11888548a57062c7fb861f0db218f430c86fd0bde17ec3c480db019a1924295885500de08fc002803d16462f560f685318996151a295c0db0182080413085310a5608fc2a98b228a63020c06281b1000a08540498af68a571834041818b017618f406681f10996151c591852b0a62209a591cc3b20062fd2324c18b1fee187c36c86490c7a183404180db019a06e411b80bb03e2132c2a3820f204e14ac15481ab19151e2606d818b01821e240418ff70c32187c37e86d90bde183431e86491646080c1008b67202e09847f38bd5037208dc2a9820f017607c42958bf496cf062c0668bd9037208dc05d81f11dce132c2a38c5a9647036c0c580cd10aa01bc1188237047e001401e8bd903da405c265854718751e2606d81fd03161e2442a8231046e2e2480b8b868f1307f410182011fd22e22331c3350bfb00fc03841fd8316033406285bb034a198c0fe87890bfa30645d3902f17f2085401983671822021c8189011035e3f94319900f0db22c8c30088b711cb024c57945fda00e23948268b670bf94136042904a8bfb23942fe90072097127c5d545fd81be1e240fe81a3031617f400188bd2093049411c8f60a08b08e41178c428bfb23940d1818b0bfa037c82280bb0472127c5db50458f1207f40c586070c161bf4377862d0c3a0494078904315d622dc58d45fd81a623943c481fd0346062c04985ff0bfa1bbc37f861d0c1204ac05d8405047231fa472d007034a068c0c58c89179230dc06d80850472239405d86070dfa18b482148e5834a0e3c65147898f12069413786631832401c61b81631fda033406480c50b7607d40198fbd06ce32ec2808caa8f13198c0d1818b019a03142dd8789202230145d388e5206240bc5fc8215006606f41b38bd11822021c82286ff0bfa024c579901717fa08cc1028ee4a08b18bc0d7502f8cc623940fe81a3180a40440b18fed0316033404282390176182c3778679205e30442808c1d0a8e132c7b68c0ca06300e401d8af3116e2c8a817c66311ca07f406680c50b760d9c60682d305b61014191833118111e263c48b67873e3ef44774789a00e07f40d187890cf219ec37786d90c16187c5b38c27205e08ec7de8c8a96cf1e2433c86ef0c16401c0c590311756036c5b380871f7a02ec81bc241187540c63c486790dde182c0c580850472408606f80ba8f131e245b3d00704de068c0c580cd019203142dd81f500660d9c5e08c811862))) (q (q (ReplayFast.packedGroup 6 0x3a47965069990220c46355065889e0aa48328c2f193a419e0468215006616ec1d18366a0cb0aa40b2839b089e020c0d685bf0b7616f483290639862023479280df20c5419604783a306c60d9c01982d305b60e248328f1f8106037c19a8f1ea0cb08cc067821501d23082831c215066a30440de823d17d6418605d8201007a14be3058f6900e506b606f81ac83fb32ec2028b7883c715d42b5841f0b76309c5ab8c37187610142e48a66835b07f42978b9503c606b282fc00700e1417677a8c24a09f401c61250438c2202ea7a9cb75089e2db20f1c1ab0a5e078c4cad0070faf1f5c61745d98dde176228ed02d20bd06b64ca851d03c607f40d68ef50a5e319a4cac1e30a5e401c61781a70faf0aa463f47938722328a297c1fd03c6401c76a818b132a0e3c2978b9f170e413c11d80ba8a5f1f5c821838f132a07f40f190071daa062c7a98793017641842dd856b0aea107c0d6852f05451e4e3eb90430a3a07f40f190071daa062c30486ff0c4e05a407c879316c53d4e3eb9043071e26540fe81e3200e3b540c581671ea602ec82e90618356417e613823b191541760f1900703fa062c06680c50b7606b4151823b16ae30dc202844f024e30c430f83670db20b4c16d867b06460cc46154f53a086062c2dd860b0dde187482e847703563d4c7ca505d8c0e1bf431687d70a3a078c0fe818b035a3bd40d78bb28faf410c1c7899503fa078c8038ed50316048c0d38f95184e322c11d80bb0c121bfc341905d0fae320282ec1fd03c6401c76a838f0316410c4ca8c8b184e08ec05d80cd019203142dd902986ce40a416d8c7a8a5f08ec5ab8c37080a29842978a66a0870e3c4ca81fd03c6401c76a818b205a02ec821904e8913407c1548b57186e17242028488a09f0e3c4ca81e303fa033406480c50b76413c1b3902905b62e4a821c1fd03c6401c76a838f0316265481680bb0c0e1bf431682a920862eaa82dc36906c5416601e8070a0af0cd40385055819a030406285bb06c602b4585844f1621414e00e81f6a0a310145b6504f83c6401c0fe903f9fda40de2428b9ea06b14041ac502d847240da814c60b0dde19e41698033066240a419246638cc62e4a813c26f03e940761b38c309e073c0c5e44fbd9dea31ca3c9cef516bd14760f1851d0f26310c7de85d69407101409389ff9d360c9a3c9c1fd0a3a2e240f190070552308228ec1e31f7a14740f185d7176e078c803851d03fa3a7c5be474d807a0814037452d880a3eaa28ed01d03c603342a185d7059e14b4803851f03fa1d3480f81fd03c6401c76a818b0a3a3c5a3a6c1fd03c6401c76a818b171e322c28e80bb0e9a3b9228ec51d0a4a2802296c1e3200e033480e85430bae147c16781fd03163b5478d8a0313fe14b480f8c8a8e9b08143058be10f261bbc3a68b630c3a09bc7fb501d8b7a26542ab4f419e82329c1ca8cae9f2b32240d48b629e7b181c05d4ba389c607623c9c79317c126567de81e28f27317c13e874c8a3f41141198c2683c7147c0f186338c662e9a0f1c7930a3e03140f18bc901b62e8c77e8c5716ce06c40dc89949747078c3c9851f04063bf462b4995842a30da0f1c1e3019a1e4c2a384cb03fa062c06285bb174626545be80db1e7a3dc410a803303620d9c42f8087172d3dc676a8b871ebb06e442f4f3d87362e524cacba303c603343c985470996062c04189951e7a037c42f839b177d3cf606281b103723d724cac0db01062e8c0f180cd0f26150c2a4818b1dfa3cf477189949e7b03141cd8c4b16ce06c40dc8215185d2e8e10189958f26145c0668543093e26524fccefd171126568208bae83c71e4c0f181a7132a08f41188efd188526563c981e3034e30141198efd17f91e4e0f181a70f2623be477823f04823012477cc1d047a322a3c9c0df03c6069c28f81fd031603143c98c1d173e322c65d88ef010602ec30386fd0bde265461d8215037a270c5fa499583fa0aa45cf479381be078c0d3851f03fa1e4c60c8c89173a26544fac2a9186d26560fe8b9d0106062c06680c50b76085401981b1037a0d9c5f88cab04020e6442f84d119451e4e06f81e3034e062c2dd839f17460b3c79e8793010602ec30586ef0cf226544fc8c05182217244fa49f99ee227e4101820117b13dc60d382cf018a16ec0d88fcf042a172461889f5889e27d24fcc39f0316020c0d382cf10be134463f85c901060e7c2dd89f513f2113c627479383c6069c167839f03fa062c0628b85171e2e245c385c9040608543c981b113f13cf60f181a717460b3c1cf81fd031602141528b85171206e410189f897470e7c06f81fd0316033406285bb17463fb45c28f3d1daa121405d83670c163e5c5ca82d305b61bbc5c9867920693cf60fe818b018a085480b900303622b9c5c0808104023e5442f4ba3873e037c0c580830176181c37e85ef054a127c5d389c31745265606680c50b760d9c01982d305b608546158bf9185e134481a41e383c6147c5ba849f1695217e77881ea8a3f078c0fe81ab03522d8c5a38b530a3e080c1008b5b169e400c42f46558ae618f62b584e08a3f078c0d48b530c0606ac5b1823d019a147c0f584cb0a8e2de42688b6a8c0703140d881b9042a2d5a28fc1e3035206ac5b181fd168e2d4c5a580db0c7a020c11e85770ad60a4c0c580cd0c7e18dc35886fd0c1e) (ReplayFast.packedGroup 6 0x42a40a0814d051542a60cb808301de05a2853c19701060b6415490628143037c05048838b7a155c2b9856b181a312c27082030a96220a852c5bb0929428e05d8f59024d42861188c0c83df06b416285430a8e09bc2a484cb1896303410181eea13f02ec303860b0dfa1bbc2f78679212701c40038322a0bb058c0c68f9f176e3e0614282c49e4703a484e488d8b761e26047836681431e242dd80a1110f06b424a47899e4602842b9856b0b7a0e94645878918fe3e0462585570bae152c60684e10406220e44188870a5222327c0c1ad1e461e247c04f73989e30447cd82031ee51e2615280a1074a3c8c3c4905d200e175c613505d81420e942de87890aae0cd47918c8b07420e2c0b185730ad6138457b81650e9b3df4041874c9efb08d411f8bfc95ef01a46108bf9040613447be47899e461e24803905d184d1e2679180a10716020c0d68165213e424c3c49017184e0b0c1638c248f133c8c05083a519160e2c57b878915e5427e79180a1074a322c1d0838b186230443c4c23f0f11424e01c82d906da02542ff86ef0cf2424a791c0df1e45427603380cea1370e4c7c68ca699270cdc1988c929047065c0418822a1330e946534f2385523c8a84bc3a51f193c961d284949e4702847918f249eeb0e3c6174f238b7606b47914f259e4a0e4c7928241032e028404180bb0c161bbc33c8f75200e30c4617909585b2424e2dd833521232f541914f759e4a09040cb908f0f123dd40cb8083181a090405d86070dfa193c625820304823bb27bac2410106065c3a6c0bb0c161bbc31d86070dfa17bc3a68c111f36313c10181eb000a01ba3a6c083017623945fe808d0c0e1bf42f78215037a1d345e848e58176182c37786791ee91e2604680830176400c80b821503621e2430386fd0bf6020c5f38b07007a024a3c4c0830176181c37e85fb0f1200f44728aef89a2080442f47898c0e1bf42fd80830f122bba847c2410106065c05d860b0dde19e46188bf9185e3dd626890729e4b02848408caf071a30ec0468f25183a0abc4778197010602ec30386fd0bde2c8c62d8203194e2c5619a808d00e600e401e8b151eea2fd2591c6070dfa17bc61d808d1e4a30744e18b22a1030e947c6907f210e4224840508d8406422e1388854a1130e3c1c68c9ca10f08cc11e8bfca10341fc1d28197010602ec30586ef0cf218ec84090858a62420e6068c2f1896023410a8203036207aa840c5bb035a0e9424c83f720c60b6419a8322a0ff0e9480a482381f2121e1388faa814302844118ca3090e037c1548c8920ea3ef665d8fbd04760e7404181b920da1344840885ea0fb417c19244878142208c65d848719460e740418c3701be41fc644819720f942061018c56a0fb328c047833520c1121e06f80a1104632ec655839920fa322483f8c370a02121c7decc191f7a175a243c8230106058c8368c570406222c2438f3aa0db06b483682c2a0ff020c0d6808d1e4a306410a82c5047e06c40de826f17e208040f4863f0d62183c83a80baa0fb208c83e900713e941f641189f5104630640508cbb0732020c0cb8241017641f462b82030a960904771507d8c0e1bf42fd88230106405c3c48b10a0f311ec2a58535203b023c2dd833502ce14641db847906d20c8c16983649e3f02ec30586ef0cf23c7a7f4c0c304c1208e15288229f0331fc16182c718cd266616d80e90711201e4038366904706b41508823200e309c162826f050a2d5c7f48baa90473e0405082a1191640740d680df104623bc11a823f05862ff41638c00904716ec047821500660d941b481bd042215ac2b984e11332066404180bb0c0e1bf42fd882920f20ddc80b847b104541ee28d85211041322e1518c8a9f030a8405089990332020c61d8bf9184e08fc06f8f810c3a06b4162826f1e862d5c4188c24904716fc2de88230711326660e8ca718b63264101803f066201ca414c039012d208e05485571052209c28c8822a0f32bcc5838aef20ef0cd426882011ef5236646c820318d60b1c627441d871e037c2a185470a92132c1db841d20e141d60c68bc89d3b080c1278e9d11b141ce1c682d920e30cd4192463791b218dc2ef906f8dfa132c3278fc10a7d41b61638c72a0c33c9410a8c19037a08f48308bf08a5f14bc05d50698dfa419634683b6a03b113c24f8bc09e0f06b4162826f189e13741178f0718213cb675682c711d53c7e1c88167866a11e419340a182ca059c78f80a116ea06b47968c89058a09bc7f28bc89f8315241274807804e033a050c5bd203a023c2dd83a306c616fc1b382db07120b4c01390671f823c7c0b38165035a150c2a380cf0996028c07480a109d6280c4038c7f03be312a501cc2f16ae0e6c19a8a02a03b3f042278f1f02ce06b47a98c81058a09bc7f28bc09f83113c2dd82a920ca009401080270196085480e4f1f82ce059478f8f2d191220c46394f2d81060aa461b808d1e4a419c10a8c19195606c40de823d17e200f406f838d0176182437f85d51f82328a78fc06520ca3c7c63f81ad058620c42279069011e0e8c067854304b23cb278fc44f00ca419483685bd089e41a404785bb07460d8c2df836705b60e241698065035a150c0678547014213ac403c3351e3e0834403506d80ca06b42df85bb0b7a41a404783a306c6419c1b38c2705b620c41c480cf20d7)) (q (ReplayFast.packedGroup 6 0x12ac283847d0d9a286c38284f50de216b454347d7874607f4041904501762c7c265853f0a920aa46028c4304063b8a313c3a303fa028404181ad1842309c11980bb0c1242c437f83f7080a0fe43138b57215630d20fec1ad15fe07f23a4c0bb160e18220fec1fd035a1d240cb905c8e932f9c0fe81ad058a0a1413782c31dea0abc3eb9007014216ec7ad8c8b0a863cb412a874897cf1f5c5f38fbd035a16ec24a8ca2a053140464e4fbd97ce3ef463f4be78fae06b42dd8be720521254644502983fa401c0d685bb092a27d25f3c7d703fa401c03380a1010616ec5f3851d0176182437f86831f7a309c64590351902023c8144fbd83fa401c154904a97cf40543ebc1fd0fae3bd45f38c669eb7020c612823b0176182c377861d1fee2d7a5f3c7d703fa06b4162828504de0abc82e8ef5200e020c2dd833517ce0a8c7ad8fbd0742413c11d80bb0c161bbc33c861d17aa04b281ac2d9206904b6191801105b204b45b6504f83fa3bd48274fbd9f7a30da7adc3350142020c2b5857508ee412c20f823b0176182c37786791eb616ec8364be78fae07f477a83a518e615d43eb81fd035a0b14142856b074a107c157905d200e028404185bb20962f9c05d820d150611f45304be787461f5c0fe81ad058a0a14157905d0c161bbc30e8be716da03e4829c405024d2f9e30586ef0cf2182437f8683066a1f5c0fe81ad058a0a1416180c3018e019c050808305b241cc1918353099610141b4836d0a7e414c5718255015d2c8e0cb8c7e8faf1f5c63f81fd200e42bc3ebc7d703fa028404181ad066a41d40cb81951ef6322c5b183a119020b645f386850dde19e4591507583fa401c3eb851d0142020c05d90750c121bfc341908f1912322c1d08c8105b22f9a847c1fd200e1f5c28e8083017641d41549007186e0e8430586ef0cf2401c84a8c30a0eb0cd43eb81fd0142020c0d680bb0c161bbc33c82a1191641d4591cb2318bd41d623b85bb0ad615d420f8b63080a41b653083270a52299a591c06704fa07d40fd802f099605041fb83268faf07f480383a51ef62c8c3eb4f7b832e06646444b23964607f48038c250552317a591c3a3074a07f4803808316463dec05d8bb704722eaa7bdcb2303fa0cd40338b1f099607ec13e8bb717922d2c20290b0964707f48038083164602ec24f8c89047230da591c1fd00ce182c377861d163e132c0fd826f04fa127c7fb8b74963f182c377867920e641c48538c8083fb06b40fe8aff87160e3c852879286af140461241fd86ae07f40d690a515fe127c8364aff835a0b0c1638bb286af07f40d682c3058e0d5c0c68bb286af0d5c0fe82a3035a0b0c1638c01035a07f416182c7010608fc05d86070dfa40cc5d9435783fa0e9444381ad05860b1c1ab8c66910f066483a435783fa06b416182c718020e940fe81ad05860b1c63981fd074606b416182c701060d5c11b90ad18d60b6483981ad05860b1c05080830cee1bfc341835306da309480b8afe86af06b4162826f0176182c37786790c760d5c838801303e10d5e28b84cb0a7e127c82041fd910e0d5c60281fd035a16ec24a80a101060e941d08c7f1916320426882d920e62f9c33b8b078dfe1a0a1abc357110f0e2c1c78393202a329a1abc1fd06ae221a577c08d019d221e2dd888690f7023c1b147b9866a2bba1abc19703fa020c1d283a111de02ec30586ef0cf20d5c606909518210d5e04181970176182437f86830c0e1bf42fd83a101421ee419a9099193a42cc1ab83530a02001c58347b98106065c05d86090dfe1a0c30386fd0bde0e941d080a10f7232748598b1f06a51ee61548083032e02ec30586ef0cf22c8c84784d120063dec839820117d507f60fe8c7f10f607f405081ad202a16ec2b9856b1946329c27085c914fe2a0c3dc851905522a1485b8c2ea17302ec30386fd0bde01cc002885ea16f023410890b584ae033a43dc1fd10f631fa5f3d03506a6309c1b69017160121ee0fe80a1216a02842dd8ca3181a329c2e482a9185e400c5f3820110f542d60cb838b01060e8c64e8c0d047a02ec30386090dfa1bfc2fd868321660d4c00382a9160f30bc80b8097160d42ce1b68b07202e42be1548c2e963f001c1548073185e08048018be683fb028404185bb0ae615ac1c7833503fa405447784e1163e32246028c8b0332134405d8a7f0c161bbc33c847d15dd2c7e0fe901511de0e3c0418197163e02ea854cbf9202e2bca5a7c5c914fd2c7e80a860b0dde19e430386fd0bde2c7c19a838f20be41c42688632963f32ec24f8bcc95df0c8c19382d305b222347cd8cae83fb0cd41c780a1010616ec2b9856b03fa3224602819915de322c47784e109a202ec53f860b0dde19e423e832695df0e3c05080830746320416c86af215a41ca357c6770cf21bfc37786830c160d4c05d836d046e12265809017184d07f619a838f0486020c0cb90af11de02ec30386090dfa1bfc2f7862721660fdc0fe80cb0142058c0d685bf0aee15ac8548141051605140388183007a2c7a0fec083032e02ec30686d90d5e031c0508163091207f48309003042a10145a781b115de2d4a859c60b0dde19e430386fd0bde0cd41c79092a163182c3778679214e0c8a857c197071e020c85780bb047a18ca857c3a3071e182c3778679214e41c4856c4cb1e4d42ae06585770ad6) (q (ReplayFast.packedGroup 6 0x3f400a803b166d2c5603f83a50f6e0e8c1c580c7035a16ec3418b9719563044296c62b02ee2db407782710a59265603f81ad0b7e16ec06f8995200e2e1c57f808b1e2a05dc07e8b15213a2c7e0748188962b01fc5c3862b16ae16ec04581ad02ee03f4593803b1fda0e8c1d28883186e27d457bc35115030cd42028a7d80e2286e1918a199e4217ba3dcc07f035a16ec5c78c2701161ee24cad01501be01fc06383a3074a26544fa88830f6e08f41c5868293eb01fc0d685bb172a1ee4617499580fe06b42dd8b850f722fe2441c07f035a16ec5cb8c310f733d9c0bb468380fe3fb41a686828f6f066c0cf8b750c562e72341c087066a189c05d84cb0c0e14fc37e854920c9189e04385e120e501fe06f807e8be7301464585bb0ae615ac2708c7f09a229ea29ecee718b507f68339088825b080c2f940a19f5a307203fc1fd00fe0e2c05c838f0726329c84d81ef07260e3c1c68ca718fe327483382a91ee901fe03f81fd025a02842eb8883196d028603f80a118fe401c03f90ae814314f40fe85bd025a155c03f80a10c4d194e2dd854b0b922a12313c5730ad6329c27086528a7b07f403f8c4a825b01fc0d6812d058a14f413c8c668a7b07f4625853d214207ba29ec083074a3034651820303323cea096c07f132a01fc591807f18fe0aa409642518dd61b12096c1fd010601fc09682330176182c377863b210a07f404183a51ef6303463f823d040602ec30586ef0c760944265853f0a923b8a128cc0d1ede420a096c1fd189501fe0fe80a10b7615cc2b585bd025a155c03f85d7196e1384329874d17fa13447c78a7a80ff01fc0d685bb04a204b429e90070a3a02840fe85bd0aae402c03f8335010616ec05d86070c121bf437f868d0d06189c6458c270a9640d43db83b720b63202313c12d0a7a401c05081fd0b7a155c805807f035a0aa42dd8c3b0a962a142e48495186d14f60fe85bd025a155c03f80a1010615cc2b588ef09c214f405d81971916194c621453d8ad615cc27085bd0aae0cd40d685bb0c0e182c37e86ef0bde19e43dc83f70932189c29e86538a961d3229ec53d1839189e2b5857309c216ec6218bfd18b6315c2e484d114fd04b603f8335014216ec28b812d055e150c2a384eb09d2286c7408a18825b01fc7c681ad0b7604b4128c4951ef504b619a81fd010604b482280bb0c0e1bf42f782510552301429ec20300ed09460fe9008825b07f40968251210e08c46024251825a01fc19a8083017609448338531163d094604180bb0c0e1bf43278bf9040642e42658fc10a7904b60fe8c431842419c8408be718ad01fe0fe80a10b7616f403f9007025a175c2ab900b04a2065c7bd8c8b184e0e842a58c810a022a02128c0a103fa01fc803812d0bae147404180bb0c161bbc33c82a50b7a155c2dd8c27184230ec2a58a85150217242948c3720e60e84618412d80fe06b41d2812d1ef63e047a5412d87460e9403f9007066a07f405081ad0b7615ac2ba8251058a09bc13c8285083e189c096822f11b20834530412d866a07f404180bb0c161bbc33c861d025a2364639865320a1236662b840516b5189e61b8c3116ae0b647a184050c4619fc191425187460e9419a81fd0106189c82280bb0c0e2c7c37e84cb0d1a14fc2a483b704a20aa464442518c161bbc33c8335014216ec24d82a9190a320416c836b0646094463d462787460e9403f9007066a07f405080830b76309c61b8c21186208cc16c80bb0c1242c437f83f90d0630d41a9836b1856094623e8341143501fe19a81fd0142058c2dd85730ad616f4128855709c218dc03f81970332322c3a6854b18862ff462b862709a20e8453d85011ee51d362dd8a85150214a453e462797fa2f644fa84d10402177a03fc1fd04a218dc04181ad0176189c30586ef0c761d341628cb704de3ed403f474d83fa094431b862704160cd4804874d055230123a6c08302c6080c85c84d1203e322a31bc8ef1efa32da313c5bd03fa031c0b1833504a218dc1088215037a08b401980830176181c37e85ef0d1a189c46c874d183a080c58a48d9866a16ec1b2836906ee0edc2a58c988c6f15ac2b984e10b7a155c57b8c3a8c4f2ff45ec907718b5094619a81fd035a0e9412880b503323dec60c8c57058a080c13785f30c6e30da2f9c0c7042a06c479a4251874a07f404181ad0c4e0b1413782511832315c101823101763d5c77a425183fa094410585f30faf3f0c11b8bfc8be709440d68627058a09bc16183a3066a07f404180bb0c161bbc33c863b0be6194c46c8c108ca7020c05d860b0dde19e483984cb106917ce62782d9064630fc202883116b5094631383a3018e0cd40fe80830fae08540d881bd1dea3cb41188c1117a200f410280730bde17cc37e86ef0cea194c839825109963f2a796c1fd01062ff46278bd905b200f410080730bde1bf433a85d10646005420283f901e62d6c629814716553bd61d180bb0c161bbc33c863b13ea20d477284cb040641cc60849f5835a0b1413780c717fa2f641008f648faf30845fc8231040602ec85c906f0c0d189e1d280c7066a020c3138c8920c227d2313c3a3018e0cd40fe80830fae189c10a81bd17ce30146218be10462080c01e852e97cf145c19a81fd0142020c2dd908720c602ec16c8609163e42c437f84cb08060fe4341853f06b2) (ReplayFast.packedGroup 6 0xd447c68167074e078c3158859210e312c60689990c4f42345b543a786a23e341a883a70c56059c2bb856b0526189a58acc11211a2db24ccc19b03222d2a42cc0db01ba2eba429cb531f52049a313c5bb011606b40bb80230c56151c06784cb01a21254843807f0ad615d43db841f083a313c6088b6d1956080c202827110a510761ca8626874f0d4403f8b971f1a059c03f8b8900fe2e1410182d900fe3fb42dd85470a8613ac19a841d069a21621a8c16700fe06b42dd80c701960e2c1d280df0f6e0d443158177005e03bc07e82150a3e0e9c6258c9d16d62cdc04380bb0c0e182c37e86ef0bde18742ed8125204e30321d3c167018e16ec0d6835102ee00bc06583a7117b13740fb451fa08a147c61047c381be2c9c01d9056874f059c843807f074a1edc06f80c70b7606b41a88177005e085431580ef074e02142bb856b05262c54167852a86a301fc1d287b701be0e2c5c48b97173a2e541198087066a0b6405d860b0dde19e4191849b080a2e6c5a3814d1719059e03f8fed035a16ec1a88167171e3f4c645808b02ee22f401887c3010a08ec2808c8106ce31fc1c583a101be322419a819d1dc11f0e3dc816786a206b42df85bb0b7a059c3e19007132a27d4047836306ce266484e47c38f86059c0d6899503c52c7e2dd808b035a05dc077862b00fe3fb404383990a022fe45ab8271024a187c36c860d0176036c5d547c382ce16ec0d684950ad60d442b984e111de059c03f81ad0b761edc58f808f06ce00c416982db1db62e4c5cf8b9d1f2e0cc41ce85c9064a1f0c33c86ef0c16408258fc35100fe1edc4778167035a265406f8f4100fe2e7c5c28b9709a2189a4cac5bf0b7626524fac07f207d220e5ab8fe51755059e1c580cb018e0d4403f81ad0b76037c0b389f50f6e220c803902d03c618ac0bb802f01de30bc5b5808515ef02ec501c1f50c1609bc7b1488380fe059c4fa87b706a223bc44149f5818e01fc7f69099074240a44fa488381be0e2c06381ad0b76078c3158177005e03bc10a8c2f181a2dac04282711ea912161c5807f1fda0e9c04280bb0c161bbc30e84850a0230442e98b6c890b2de42e98c1c874f0e2c063888317f22d5c043827101763d647d841e380fe2e520b3c0cb018e0d4403f8fed035a16ec242862b02ee00bc07e8215205a02840fb84cb02ce0e842ee833501be0e2c063862711062cec042803b1dc1059e1a884850c56028406585bb018e06b40bb802f03ee07d413784cb042a40b419a80df071601fc3db816703c6021405d86070c161bf437785ef0cf241f20b3c07f0f6e031c2dd81ad090a05dc0178215205a03bc31580df07160e9c04280bb0c161bbc33c861d02ce04945ba43a7818e16ec0d6848502ee00bc10a807f0f6e18ac0778a03186d028606385bb035a05dc017821501de18ac03f8fed0aee15ac14983a7074202842eec19b16f22db4243c50116ad028681680df071601fc7f684871502021405d860b0dde187405084d116f2174e1388124890f15ac2b984e101be0e2c0638627195e30444418b6d037202142e943a78c5615dc2b582930ae6138406385bb035a05dc0178215205a03bc018833501be0e2c03f8fed0aea1edc1d3841f06ca0da42ee848703c6021405d86070dfa1a341db849f15ee14645e64af78b7629fc52fc47d14bd177603f87b70ad615cc270902d197630dc60c8b75010a13440dc85d384e217744e34487a05a037c03f8fed0ba62a0404280bb0c0e182c37e86ef0d1a19e480e847916f2121c60e4a81987613445fc45d38ad615cc270902d01be174c0428f1e8ba730ec5fc8b570b9209c44e3448580fe1214803852d853e2e1a242c07f173e090419a80df07163fb42dd85730ad613845c284d10ba612141d08b9d0a5a2d3a2e9c07f2006405c5c08ae70402174a296c07f173e2e14268856b0ae6138412080df07161edc5ce85c90f863c7a1a8c07f035a16fc2dd80df06a22e3c0458f1502ee008c07e868300fe3f4c5c788bd07160e8c1d28c81191231fc16c8a8086a340541a8807f074a1edc1c580cb018e037c0d685bb13ea2e5404282390c5605dc05d8b6b01de182c377861d024a2c8c1388c0c86a301fc1d287b707460e2c063835101be06b42dd856b0aea14b44418b971956021411c862b02ee2db420f80ef080a299c1598faa8a5b14b4803807f074a1edc1c580cb018e037c0d685bb15ee18ac0bb802f01de07dc26590730c4e19ec11c86d9186e2d5c30f905295ef14b4803807f074a1edc1c580df170e08e457b452d80fe0e943db83a30716031c06f81ad0b762c7c6088883172e32ac11e80850a592c7e03f83a50f6e0e2c06381ad0b762c7c0bb802f042a2f4411c8bd9847a2fe25e8c0df15ed2c7e03f83a50f6e0e2c06f8b85047a2bde856862686a3037c03f81ad0b7e16ec1a88b8f01163c540bb802301fa1a0c03f8fd3171e22f47f6838b07460e946408c8915ee31fa4cac08b1e2a05dc01180fd0d072c7c067435181be405403f83a50f6e0e8c1c580cb018e265411c80850176182c377861d06a21a0c591c07f035a16ec5ca862b02ee2dac01780ef204e0492341c07f035a16ec3418b97195618ac0bb8b6d01de414a1a8c995010a08e403f83a50f6e0e2c05d86090dfe17541d180c7162a021403f8fed035a16ec5ca8c0d193a05dc0dc835101de))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc0d682c5050a401c0f18f4d212e27d203fc0a1035a16ec0f7808f00fe05dc018836707420b14137835080ff07bc047816703c602cc05a80a100fe06b42dd8b8517120e9c5c382c5042a09bc019812d06cd0e9e0b3807f17122e1410181ef172a078c05b80b3016a028431382a31f2e0e9c7b7462783c602cc05a80a1035a0e8c162854304de152474e41ef835a16ec0f7808b02ee00bc10a81ef0c56028431382a30c7f078c03f8fed1f7214047dd4627814206b42dd82c504de3c941a8c5bb011606b40bb80ef0c56078c1a88fe5033a2f221a8cb4b03262dd20f7c16703c602cc05a80a100fe06b45c28b89040607bc0468215058a06c477f41ef840601fc5cb81e3016602d405081ad13ea2e1c162826f1d3a3ba42a4863f0a7e1ac4265867d20e62e520f1c0a103c6037c1a881ef06c712142eb41ef8142078c06f8351035a0b14142826f200e023c2dd81ef02ee194c4ca80ef0746220c11d82a283df06b405080df03de0d460f1808f035a16ec0b3835102ee00c41b3838b074618dc1b1435183c6059c050807f0ae615ac5c28b951712080c1188351054613841ce84d10e7a3cea0f1c0df0142078c0d682c504f2401c3138663035a028416280691fd5198e03f8fed041a2e1a313c0a103c606b416282790586189c16886538b76022c0d6817701de00bc05082c5050a09bc8038067132a220c061838b010a3c6405d8a031695189e05081e3035a07be162827900fe2e320f1c0a10aee15ac0f181ef0c5621642e9cff31dae0b1c14741ef81b601fc5be41e3814206b42dd85770ad6078c16182c504de07bc045862b02ee0a3c01780ef058e08543eb888283df02840d682c300fe2e141188fcd1711078e0d685bb03c6022c0bb802f042a174c05081ef07260a8a0f7c5d3071616ec0f1808b035a05dc07780a10c56059c2a382c504de220c0f783951e0e2db22e9c1e306c716ec04581ad02ee03bc017862b01420b1410a826f1106021405d86070c161bf4377862d0c3a06bc0928b4a83c7059c03f8b89172e2e141c6820300fe2e5c0438f3a82cf028403f81ad0aee15ac16182c5058e3f4414740a180fe06b42dd816701422e3c6218fd3011605dc42c802f0062078c640836706ca31fc1c583a307420da43dc82150a3a322c6448085033a20b405d41e380fe02847e98b8f0b76022c0d6817701de008c017816710b23fb404381e3180a401c613851f0a02322c1b18af7033a425c6444363872a31fa0f1c07f01423f4c0f1818f176d078e0b380a1188601fc7e98b8f0b76022c0d6817701fa2cc442c85db0bde1bf430c86070462021c07780bb024e0e2c1cb83f709323222050c16700fe06b42dd81e3011e0284803851f090a174c05980b70f6e0e8424c888d06c626641fb82d305b60da4315841317122e545cf8c9306461f0c33a45d38b76023c03f81ad0ad616f42ba85d3194e312c5ca862b02ee00c41b383a10aae328c20f854b0ca617242eec47914e9174e2dd808f035a15ac2ba85dd0ba63c540bb8859006203f41b3836507160e841b4841f0c4e198c41680bb010a413461b482d8c0e1f0e37e868d066a152c1db46639876214c5a2462798ae23645958c2118b6172401d8085066a3fec46a80a915f5174e03f81ad0b762e245a38ed5173e03741ce80bb0c0e182c30786fd0dde1ac434686790db6174c44682d305b62e4c198832307ee101424c8b9c8bbb01fc3158b891daa2e7c06e839d0176181c305860f0dfa1bbc35885ef0d1a19e436d85d3111a0b6c33145d380fe2e7c1ce8b8901ba16f41d08557173a41e4329448587463e32050c5bb03c6059c03f81ad014202cc05b87b707421264446899907ee0b4c16d862b08262e4c5c48b95170a324c01f8203143601ca050c167210e01fc0508c4b172a303406e862b0c4d02860b381e3210e0d442dd808f035a12140bb803101420d9a242d08706a201fc5cf8b89170a3e5c1ce80dd04063dc403f8b9f073a3e5c5918b8486a301fc0d683a320ce223401882db1db62e4c5c48b95170a3b5401f833101ba080c03985ef0dfa181c1c780ba83c7121464e835103c6121403f8fed200e329c2808c2e83c712140f1862b1332059c1a8848511de078c42c862b0ba62c5462545d386a223bc0b3848503c617741c68fc5010e16ec04581ad02ee03bc42c862b0176181c30586fd0dde17ec2f7861d0ba61f0c818809315e601bc10e882c8f87021c59345d396b6174c5fe45dd963e329a242c35102ce01fc7f68485200e27d431588590bba27d42dd808b035a05dc07e902d1e821f0c6188b3b10a7021401d8fe08f8740b404380bb0c0e1bf431685ef00fe3fb42dd808b035a05dc07e87c30a0206bc5e64487890e2de23d9cc4f1842140462d448586a2059c47788e50c5626640b3835111de23942dd808b035a05dc077802f0c562164242849506a223bc0b388e5011618ac42c85bb035a05dc01780ef090a3d043d980bb0c161bbc30e885306a2059c47788e50c561ecc2dd808b035a05dc07788591e822c9c54747b38aea15ac20f857309c2021c6578b6d19563e6c20287b2964f080c7724a8f989e40ac5ad88d9010e3eaa242c215090923962b5857309c23d0403f85bd173e2e245cb8b8509a223942ab854b056a2a3a472c08700fe2e2406e88e49647023410a81b103d60e9e19a85de86a3) (ReplayFast.packedGroup 6 0x176683f809a86c7038c06c8aea813740ec04d809683c70e543c940a1a00e038c74f409ba00e028204bc09b172e025c5c7908717120b3c5be83630bb22e7c0f18b888bb32e3c1c680870bb203840c88f1a8bb30e942a4854286c7026c096cb9d093e2df204dc12d012e32040418bb7031a026c7e38c43176e038460282311916152c1b1808d042a06f43538ee286c7038411880bb0c121bfc3238c2703721404107409ba0760e946218bb701c20634602823100fe2b0c03180830a5a181c37e85fb214a03042a385430e7a1abc580803706da026a108c51914fd07f62808cba825b025c0969087032e020c0fe8c4f1ea232ba0fec097059e04b40fe85d906c6421c1088c1d03c715cc2b585bd0aae13840f14211832e020c7a8819701060234108821d1dbe07fc5fa45d9a10e065c041807f15762ff429e8c5b06c60134073807f1576018c625852d05b2134430586ef0cf201f4195832486c702342de8f29042107f604b82cf025a15cc2b585bd2016155c27082a91876078e2a589fa825b04b40468215037a025c84381970106078c6088c4f17d62f040ff80e103fa3b920f1c097025a023410a81bd0362009400e81e3018203342a3854306c61abc03f8ab31f423ebc5b34363804a007403f86af1575078e2de808d042208540de822d036200948438197010601fc0fe81e3074a033c073863f1575078e843819701060d8c31f86330106065c843852d0c161bbc31d82cf0aee15ac2ec82930a56113c0f18bf103fe07a22ecc083032e421c296860b0dde18ec30386fd0c9e1edc265853f0a921ee422781490bb11ee65e48bf101c207fc12747b783d607fc0a48bdc8c7f01fc5598fa11f5e3b921b1d02f175d04b633a812d019a150c2a380c10192025c31f82a90352421c1b1463f812e0b3c2f9863f0e7b0134357c4eb00f919d61548c308cc7183405d465382920a4a31fc5bf030a0aa42dd8c37089e1ffa2f9c07f05522ada2ecc5770ad60a2c165852a8a5b0e3405d80e51e9d04b62dd8f2501430aa40504097812e062c0968b8f172e2e14043823d0a5a189c5cf9003202e0e645c08ae700860db47c580d516f914b612189f8891332042df85bd16020e140c2836d101d0d8e2dd8bab17f22d5c1c680e317aa208a096c083012e062c06690151e8223bc1508c81180a322c63f8fcf05b213440968b6301f20d8c2808c270912400c5f08043002a175437f86090cee02ec7b680d51e050d8e2b58c05019a40546458c7f09a201fc561857309c216fc4108c5f030f053c0c1412d980a033480a8c8b18fe13442b5857309c216fc2dd81231f2a113c2f98501184e405c0c28814812f04b40c38097173e2e145cb8b8f202e16fc2bb85730ad616f42708b9509a214b41498b4704e20e141b1452d830e01fc55381491719061e096820b054212248018be10086025c7e38c81010623bc0468215036231fc16c818716c603e40ca80150baa1bfc30480d90175061e6028097191631fc268856b0ae6138403f8ac3025a082c2448c81202e16fc2de838502860db40c3880c86c716ec4dd89c1069a26aa1a8cc1509422e9a04bc12d011a085480b807f0b7e15dc2b585bd0aea0e141a883a5012e2e745ca8b8f172e2a9c5c28ae706c60db41498b47083e09c420289a6812f04b41a883a50b7a16fc80b8385011a0854105807f0b7615ac2ba8097158632042448c8918fe0d8c1b6844f16c6107c2028a3086a3023410a8025216e150a04bc08306a204b40468215202e400c83f90890a5a0d8c04b8c1116da32745858cab047a09c407c840501b23eaa04bc57520fe15ac20f85770526405406180830b7a16fc80b8385011a08540d88025003a400c10585bb0c7e03e404b844f0a5601f42ec8fd9068a09c40c38c0921520dbc40545d98b7626fc23e89b2812f328c5f88b1105b2010c1b680d9012e00542ec85fe8c7f16f42df83850b763d4c571836d14720acc4d4452d80fe14b45674363805e00942bb856b0aea05241458363028114b603f8ab3155e2a6c11e804306da03647c5412d825a0d4431381971902309c645850102ca17ca1a8c351171e41fc3db4351a0fe3dea0f1c44f1ea609c460c412d86a2078c313856b025a01fc2ba852d1586320464585010be6113c6448c5f02aa106c7eb452d83c60d44154862686a3078c31382a1184d078e0f1852d171d078e09681e30aee15ac1498ed50b7615d480a907f0716107c1548c81180a31fc6448b6305b2101422789b310da079c19483510d5d078e2bb856b0526309c6188bf916ae09c45ab85bb0ad615d483f8c2f083e30dc202844f136504b60f1812d0c4e15ac2b984e1074e16fc1548c81180a31fc64584d10a023e0c4104627a06e2c5a1d3c07f05522b0a096c12d20290d9e0718bc086c7052c20a435181c62eda0f7c07f01c62aaa0f1c1e31daa2eac6188c3b0732059c76e8c3b073201fc55b860b0dde19e461782d915020c94199814b1869078e5d5907f208d059e0b38239046e30120b3cbd9184d04b61d280a1025a059a0d6c44f18e5059e0619018825b01fc1668fe300fe0aa40a48ac28143412c61b407f835a02840f1807f058a09bc142812d02ce3e7c1a883a11329059e096807f06c60282096c0a100fe06b4162827905860b4409680a100fe06b4162828504de401c4ca863f06a20e94151412d8142)) (q (ReplayFast.packedGroup 6 0x7d20bbc0970f86018c0b9862b0b7e16f40bb80c100fa0aec45b81e302b50aee2df85bd070905de04b87c300c605cc315808b0b7e16ec2de8f1502ee03f40c4815b01ce01f40f1c34306fd05ce03f81730142025c03f81e3159e313c5e0814f01c20554654862b16da2cec0788bc11f7606bc31886ef0c3a049c1fb83fb1fae32aa0f1c0a10576401c28f80970a62053c0aa851d03360d9c0d281e30a6a2c6c5e28bc901e20fec2964535833614d407080871e2d14d6629849d18ad0d9e04b80a1200e147c28e819b011616ec0bb80ef071a0d9c29a852d8a5a049a29acbc507ee0fec7eb8bc886cf0284803851f0a6214740cd808706ce025c2df8f150312039c2dd808b02ee03bc01780870142401c28f862b02c62cac29a87b3055a09bc0b3852d8c3e1b64306852c8a6b019c06781f518960e9413788d901c63eaa28ec0870142401c28f80970c5614741ca8b6a8a6301fc14f8ab6857701fc0b9807f05762b3c5e081550a610aee04b80a10c5615dc2b58293059e14ac0b182ad069e0aec0a78155210e021c28e819b0a5a181c0d2853501e22cfc24d8b408c0f022c2dd817701de14d2296c0870a5914d60cd86070c161bf4377862d0c3a04941388bfd174e3e940d7451d8c562d2c5ad819106cf038478b42bb8a56058c156834f010e421c315807f15763e845518aab03363c5a0b3c0f1024902860b380a082e72b0c0aa8c8509422eda0b3c16700ce025c31585770ad605cc14681f5005e3b6c0d28fa7176505ce04b816700ce05cc0fa802f1db606940b182ad057605540c58367178232a424e8caa86cf401c0c3851d0a6a0e3404380e31e2d0aee0b3900700fe2b3c55b81870a022b6a0b9c167200e025c315826f02e6053c15d8fbb18622db459d823901e2049430f86d90c1a18ac8038c31010a3eec1b380bb07222bfc0d28caa8a6b2eac2808bcc8577021c0b3817301d6025c3e18067052a09842a4814f02aa09bc803862b0b7615ac2ba82bb0a3a0e3435781f708361e4c0d8848f0336183c358864b0db618241078c3b186e172429a460983fa127c5d58501208107f60fe8c368577061c0b3417382ce025c03f8acf030e2b6c03f9007156e0e6411c8aab0322021c0f780bb0c1a1b6433286090dfe175411c807f15560644043826f011616ec15d85c915ae06940bb8173159603bc07e8aaf05b22a7c0da80470029188603f8abe82cf059c050cbb718be01fc561815501410d4631d852a82cf025c31585770ad60a4c31387c302ce23bc075806302c60ab404585bf0b7601f41958621202e0854017817503123f640a782610a920d446354621812e18ac2bb856b0526189c0b388ef0f6e0b3431085730aee072403180eb0f8601f4315808b0ae615d41a3834502b60b9407e80348f87013c3e146218c4e03ac0b182ad0c5616fc2de80511d1a0dfc3108c6a8f87022c2df85bb1fbd18862958487069a18844c647b78c4e053c07580630f861edc026807d0fae0a7427a82608faf03ac031804d00fa022c2df85bd05361f5c12a834506fe02ba3dbc5bf03121edc78a47d7809a03ac031807d0ac615cc2b585bd068a138426484f68f87189c0288e8f029e03ac0b987b70442097c27881d88f6f06940c58163055a18ac04585bf0b760d8c0c4817501de1edc6088caf16da32ac13885c90ff51ede0438487071a02ec30586ef0c3a0494310c27117f2140460e460f8c1e188405d812501e2038c58d4167812e18ac2bb856b0526189c0b182ad011616fc2dd85bd02ce405c10a8385005e05d40c48fd9029e14ac635863b869a2d7c3e1898c86a3021c3db4167812e18ac2bb856b0526189c07581670c760d4416690188f8709c460043518c4e03ac80c862702aa0d445e08531894232a21a8c62701d614c41a887b98aa6097a1a8c0eb00c6013403e815502c60ab431582550a86033478a834501521e4c1a8834d0f7209c41b58c088f7316ec47f435191f209c41a84793969612845b845318b7e189c0a780eb0a620214031862b02c60ab404585bb0b7a08ac0c4825f02ea152400d807d065616ec3c988db056622aa31dc63b012d1ede1b1852b069e0d345af819b0d4d1e4e1a7834d06c616fc0c4900d0d4f02ec83486068c773bf40b945318c5630c45fc8bab1f722d5c0438271071a038c05d860b0dde187431d812501de003c76d81f1019a14c2313c163055a18ac045807f0b762acc5678aab154608f4043819104e2026c56d83990a022adc8019017042a2abc54d802f01aa010c7c58edb069a06944df85c915ad026e043807f03de0e3405d860b0dde18ec85681f1036206e410a8ab6812f025c803809b0c4e1a9c8038b8f16fa06445c38239171203845c490071daa137441a46a78136025c80381870c4d19e60dd867580ce22f2327c0330639061e26e8f2681370a846408097200e309c04d864f19161404621807f158616fc2de85570a96317c0c388248c9f2edc7c683a5207117660dd81dc891304c4085409b8136320404b9007184e1764645850100fe2b0c0758bb700ce1224026807d068e02862508c848137026c04b90070ce9026e04b80a1013517ce09c841a8137025c8038ed5013617642f981970552401c28e8c3b073230bc07585bb05b202ec30586ef0cf24244803806706560cb403e8053185517ce80385f28c7f1bfc30481ef0175) (ReplayFast.packedGroup 6 0x160c0ee4331807e0cc41928a1900e1209e02680ac8917122c1e78464904b0684081816e904714541c348218186150a40cc0eb102f014c7464815898a0c6418e834108d60fba36dc0d9008a1b6a407c051101b0d1c03e480b807a01ca401c391071e39da3ffc4710ff716142e347d788e6171a04dc2711e0a026a3e1c6b5062d1ede1de84528f6706cc4e188d303d11e4e03281a7019d1d3601c833b0e7b0dbc392c0710e373fe404a470586de0eda380c2c7057d1bfe1a3815a8dfb08ec7bf46f784be02bc2868e888ddf06ac74846ed886e0f1c2f546e985aa0c8a373c0fb028118be7cc862e8dbb1ad418d46db86de025236cc03303b91b562c085c68da70f7408846cd824e40940b446c9804a075a363c26f1f551b0e23885c68d7f0b5419246bd898a0c6a35bc6290abd1ab604986ad0bfd1ad616f82dd0afd1ac603786af9dee176a356cf6900dd1a8e23981848523035c02186a285130a242b882908d47020478646a181023e2a34ec18f1e911a4e04390348c2b03cc30a468b81023fea0b3c18f02cd1a26031873c8d03018c3574673831e049a324c18f0c9119be1c790708cd30204414449380fe124a333c05b03ad19962dd8e94841f02141074169810605a2049c08101250d56043835486a7021c1a94095810202521acc08706b1195637b86c68c971bdc35046478dee1af231fc7010d15185e37786168c771bf479e45d18dfa174231ac6fd0da918ce37e86808c631adc35a462d8d6e1ab2314c6b70d45189e35b869c8c4b1b9c369461f8dce1b2230ec6e70d7d175638285d48c331c1436646118e0a1b0a307c6690db9183633486928c1719a433946098d621b6a00ac6ff0029181e37f866e8c071bfc31a455f8dda157a2eac6e90abd00562ea80148ba3174400a45db81f23ce21afc08f06bd02c604480b0815f022405741f580ce07d21b0c08f06c10d96047836483f3019c0fc41f780ce07da0fdc06703f5084e046821287df16141f744678b76119a234c5bb08d111962dd8464828301940a040ad811202b2055c089015513262c184c887eb16141fa43f18b0a0fc21f6c58507d90fce2c283f280fb018c03e45b98b0216e20b8c08b02e105be045816e82eb022c0ba40998696026210ac08d0429174e0288e8e8a6b01fc56d453180fe2b5a296c07f15a514ae03f8ace8a3b01fc565448780fe2b1a1b3c07f15750d8e03f8ab686af01fc559435180fe2aba1a7c07f15550bde03f8aa2859701fc54f42bb80fe2a6a156c07f154d084603f8ac283fb18c40d741e381ba176a0d6c5110b8d05de28a8226825b08cc0708248814314541bf409b832e09c47fb4099812e15dc2b580990c56174a04cc0970b7e026416282c1019a026c80b8efb030a09542a182a30caa05dc04b8099058a0334160809b1df609542a18655054616ec0f1809701320b140d5866b03f9026e04c80a10136025c16285bb137a06ac43b812d0caa29ec0f386328137028458b80970132026a050c097013219ac050812d812e3bf416240a186ae0a8a04dc2c5035619ac0d64099812e0abc2df85630aee15ac04c828f034e0b0c050809b202e3bec0c28255029604e42dc8fd70fe604b40fec1ad171904b62dd881b102e206405dc51b1d01026e05080990176026c0964177904e41ec412412d8b7e06143f940bb81d6025c2b58577051e23ac2df80bb1f063e1a05dc0eb011201342df85770ae615d4110814300fa07240c18131006a02b417b82e48137025c2b585bf0b7615cc2de8185013641fc27082a30a022fe461784d1102a0d341c2880c813704b404b856b0aee026414781a7058602ec2df81850b76026c22787248137031c04d81fc8177025c44380a101d615ac2bb8099051e069c4758087019e0e2c0bb8ba717922eac5758237089e0d8c5df80bb06da0b643088353041b19a43444177910e05da0f1c74d0a3608420bbc0970ad615dc04c828f034e23ac05080eb010e30941b1820d1e31028604c86208137150c12a871a813309bc04b85bf058e026404d90170141026e1378099012e0b1c16180c10192031433385bf0aee15cc2de8575013605dc0268fe700fa053c0e48183021600d405682f706fd05de04b82c70b7e02860c28802813709bc04c8097058e0b0c0d586671f3e021c03f8ab315ae2adc1cb82370372083c31f86468133028404b82c7058606ac06286671f3e021c15785bf0136400c80b8215030a00740bb82bb029e3edc30c861d0dfa1bbc2fd862901322df47978f028133021c0f18ae706da02620f1c08701f205a482a834d0133035404c417780fe2a9c5558493155e2a6c07c804301aa024c0b485fb02e71bf4312409b812e0b1c16186671f3e031404d81ab019a05cc2809015196d05ce5d58c3702aa127461a409b80fe2acc55b82370a02026c56d40a1812e0b1c16181ab019a199c7cf85bb16a62d1c5a5860316ea3d4c1cb8173014227c20b9c0970cce0b1c16181ab168e3d4c2df85bb202e06143ff40a1810e2d5c24382370a8e132c0718ef103e1025e0b98c6b012e02840b9862102c615dc2b5862b051a0ab4165817718be0d440f190070a3d078e04b80a102e618840bb87c300c6058c2bb856b0c560a3415682cb011616fc2dd85bd0a560d3c1a8900703c63b6c0ba80c1034a07d40dd8227015e06240a8851d0a6a2eca0f1c063005e))) (q (q (ReplayFast.packedGroup 6 0x1cdc67b8ced03fe340c13084e909ea154c613879a8e6f02fc0338017004a077439b8dff040a386c61b82608e6f02fc10082031c0a1e2c13047338ed6019c0328063002e00946908dc51c6639e419a87330402399c70a82990f1e0772399c0630e6e1cbc200834909ea13cc27682e70e7e1ce439d83af094e1cc425d83010d822dac399476b80ce01943a98ec10ed60a6c60a8e270b72398c6db859d07fa1e323c7c4e509de30c41d8878f03ce1f02198c2d5066130de27a8756986b13cc3c8478b89d213d43c54c3189ca13cc3c54c2f8ea2079c3b84c2b83fe08046814c2780c6348c2688d1c9833032c0648065092e306424a4c2580ca0f1c20d4c218c0e0bca60ec06500c6348466983fd1a3d1e363d8878d03ce1cda60cc3cf0835305606580c9167e125a608c21704b5303623785c6981333ac0ff8cfc980b080c1008e008f171e2c0f3879a97f3018c68482031c891b0e28686c297eb145475a4bf18bea19ec19a909297d708c442f45df8bbe07aa5f3c46f03110cbe16a832f06452f860d98bd9847e07aa5eac01f004e00b40198e7d07e12f461c6836b06a60bcc5e6c6710d092f260618546978b0b6c1af446188c23b625e0c2e30afd07c611b81f0891711b41ad848a8d9b065407c86cc976f039c03e460f8c1e14ca5d9c29505992eae032806302b12e9e03381f70056033a2f5c6f30d7612ea220c4410bd52e761778b9b895212ea5c9c2ed097518b623d862d0aba156c5c7c5051de6172a5c6c53f054518b623d862d0d712e0617789fa96fb169c20a431f8a3612a418f85048d7311ec229461989521ae430c850496f31454054822896eb090c2a646478c8e1b8a5b8c69f08152db616282cc8abf157c5b5c62707bd2d9e313855e96c70d3473d4b5f88ea0e1220cc43d08312d5e0448019011a00ac0ee822a8d47022404586a296a7163c2d74b4f8b46106a5a5c5370c123f525a3c2b31d012d16047808907092d0625484bc9677023c045846b079211a226bc4d70afd221e414822a8ed70a6c59f476384561d7600c802b03b91c862e982d0804300843904725811e022c1e78468818f00e43924021968200a40628b3b02823ae406380210112022c443818508de1d8c3ae876b08621de4047808d01160d3471f82a51ba12d0601480c516760504044808b030205143c18b3f8b3e16e259dc0890116051c0c04b378b3e10fc2dc4b31837e07da595cef70249071e02c80ae838b07140e3857e964f06cc2e84b2389a20c9a58fc0f921452c6e04383970c752c5e11e819f1efd2c5610081b303992c46588849b094237ca588ce75093e37c2585c0e9043202ba580c1a302dd2bfe2c885cc916b22d43784afb89523a1a57bce850b5d2bce032841695d70db41b58d3691cb23942834ae78a9a179c37c4853871e0cd4429832695c70cd41934adb889e0d4a56bc60f0c992b4e28083548da701243694acf81e203e46934acb80be2b1e26281dc9587017c01a4abf8b4a15fa058c4c90a22144c0584a9f845e06d4107470d8342040c0a046ab831e3d8409542bf83460afa316c62d0e1a1aac312851b0a0a15642e548fd88ea02a40c446e58b421b94561859f0b3a15842b58a9f12261f8c47a889105663f2438386970cbe23f42e3850f0a2a2474555c3af121d23f6239847508de244448788fd12292a7e14d8a9f157e1f4254fc29b15862a7c3f887eb0fc20acc7e4870b0bce0b44121825515561fd2561c921114e2a7c3fc4abf859a0b1406081a3034e060c0c0815708ea01340574abb9c522ade1d28544955714842a649039dae060a47ec3bb08460f7c1b58e7a8dcb240c2d0859f0b0e1b9408d84450fa21fe43f587e1056609947e487070d7623f423584710fda1f9c1e186eb094e1fbc27783af0fe923f62b0856b0ade171c1f6851305ce1fcc3f784ab09751b964818ab7053604342d0859f059a0b4415782c5019a06ac37288fb12162a8c47e46e58b3e0abc55582650dc92aae44c88971546229a372c243055e16842cf859d0b0e09542a281fb1556258c372895e9557161c5558abb09562afa372c5210dca173255fcaa313092aae4aa8951108211f45554abb8776175434a8aae956f04342d0859f11ea1f8c49089130566046c55189109567129c25e4aaf8776108c1f04aab83ce148471a4aa7894e3c02481c5a10b3e1674086897f12b61fc4481811b05662534551c3bb08463f241f086990e112a7e14d82cd05a2094c16281a3034e06040ad8157014a111c03e4a9b879e119a547c0fd02dd2a0628d85cc94f715ac2e34a75879217aa51cc3c907d91b4614d85b8863f12ec32386d0862b0c5400f831e946315cc2e34a1b80b20ddc16d8316940711ac1e483ee93f71a5c35d84bb0aba0f7a4fcc3bb0d2e0f7a4fac5830b8d27c61e483f2938304e42d3841e937f0c3426449bd8b4e04e4146445788f6115a4ddc6fb0b6126ce37985b09357047c1f949a9896612c401a49a788620f7c1738388933315842e3499582360fba47fc255059d23be0a9818291d709542ab48bd810e021445e48e58dea1b4246ccff511ab1aa437a85b0917b12a42844459877a1162455c01b03ad221e23a8eab019e02240c2488388da11a2128c25109a918be0d7862f012521de02c80ac90db3e6433b4859864a214e50c8072906b010406a8093105b059c41985fa9053) (ReplayFast.packedGroup 6 0x4340ab400f808e019400783c11b85003e007832b0e5a0ecc1d68047077e1c5c38a84490752032c06485cf0f16365c1f28491089601ac008800301f235d42318d9306a61a141068f690c0a1ccc04a8d3880d735e40c780671afe009c00b802503ca34e43a389c30e6635ec03584c503b6205447e87188e8f063c800473380ce35fc00b802500de270c1018d7b1b0e131411081da83cb020401c80950bfe17ec7b48f5f0c7601bc0f281248b9f003c195872d07660eb402383bf0e2e1c5422483d901e20f046fb818f007604440fec61703f90f061df800f06561cb41d883ad008e1c5c38a84490b0a0cec19f87950196032424883c908d60fcc2e7830d0781173e01380170b9e0c6238ac33b067e0cac3ca80cb0192327c3998e6f09221c54501846d0e6e171a38bc00f019603241df833f02a61ccc248832b07620eb4023833b1cde1c542368c9f0f2a1cb438b83c18782171a38bc0cb0192124423687950b9d1c560338e2f004e005c18c84c51c2208043984711906604922e7c5830b8e144428587a0878314343a587c70f7a12a42f585b2801f0fdc1df833b008e0ea41d683b30656019c0328027002e00941e08711001e0c6c3c58dbb1c5603c46f786730c363a647cc85f51386078c7068e490b9e076a388c06500c610e40ac400f8e220cac0138017001e0c5a388c3f70676019c0328017004a1e2c6dd8e2b01e237bc339861b1d323e642fa89c303c6383472481d70b9f08843348d6a801f0cac288858307ee1e54396806700ca2eac0078da51bae35fc07886730c363e643348d5704eb0df42e3400f898a13042c18065004600940078d9f1b863684208840d0402270c2bf85ef0b9e36e413a826c8b9f064411e87110c75003e2c184b907ee1c5400789c31c26374c6bd8411081a03c40f1857f0ce6380c30d8f990cd21c5c6a98e0b1436173c0438e0e8e2f09d4163829c801f17bc2f888330c06049c09580090006003c078863b1af607940e747158046009405a818f1ba637dc1008411081a1ecc2bf86cd84de09b22f0c5890b950f061df833b067e011c1d9832b0e5a0f022e7c271047a1aaa1e0c027002e054c73785cf06360f0418c45cf80ce38bc25c84c51c22080401e89c3036617c430181ce8783309418685a309f50efe0238063077e128467143bf8f2a0ec41d6804700c6347c1df83a90766032c0648d1d02a6331c67183c107ee125a1e0c06300ca33440c780f100ce33d406490a3047a08c46888d01058e0b0a1dfc0631592021c04187150e2e346c66b850d08c61e620d6c51501520e22023c3a907660ec43968333066a0cb402387c70b661bcc37886fb0d2e39fc31881ad0f523a941ef84a30ab60f041df86cd0e2e019c0328063199a1f242e785cb032208f426885e106511b36195818f024e188c33f8329099613f20d6c3b1008e0eb43d0832b0e5a11c42c28795035a13fa023c32d066a0ccc1d483ad0e5a032c0648063008e345c6838d190d9a1d1c21c84908e8f0f24235815307e51b36031832d00ca0cd466783331a2e0cac224815307ee33843c5818f01e2049c30d8b070e8e112c3668cd508c634543cdc2d906a51d1e06580c90929011e19a83ad07660cac3a380470f351e760ca8b1e8f3303240118e8902e1011e396844907ee009c00b831b098a160c18b873b0f2a019403187991a1a33bc669815319d233240c7804701e2049c30d8f990b8e018c1be809519811e6601380170636160c18b873b0f2a032c06487988f37009c00b832b0e8e0c6c2c183170e760ccc3ca80cb01921ccc3ccceb509291d1e195873b06661e543a387330b0a1e5406580c9092a1e5e23585c68f2b032c06480630b761254298474786561cec1f487fa8e77009c00b850d09860c62397c50d06c11cb6396873b0b6e1d1c222832b017e019c0318027002e1e546848e210e7e0c6c277872f04c22fe23cac32b017e019c0318027002e0cd41968cf11a0e0c6c277872f098a098460447918e7e34223c7c013000a21623a5c50d0f891d1e39d872d088e1e4239dc29b0e5a111439d4745807e01c417a86070be11cee3c7810d0e5a111c3a38795087e1e5c3a5873b0e891d2e033806505121e7c1578aa28e771cb421f80cb0192019c39d84971c4d1d1e3a284ef09ca1e3c086872d087e1d1c1d887a88e8f1cb421083b10f811d163968447182a009c00b831b0b02032c0648063087e1d14274879d0f521ef41d682ef0f42121c3a585150b8e11b42488d19066a39c23a2c72d087e1e3c086844708421d143cc87bb0f5e1e6c3d347458e5a111c60a87470f3a309c3a247478f1e1cb421f810d182a1ec43d48c270e8d1ec6396842105de0f8c34d86950c3a1a7c3d884a709751efe1dd8ec48f631efc3d84c2784aa0b423dfc72d08420eec7628b9d0f7d3056396844707621d5a3e0c7c10f6a1e6e1dd8ec51d622aba3c7c06500c6055a3c5c78b0f1b0cd419d8d8e8f17018c3b5ccc7065a331239fc3350676395a39dc78f0e5d1ce643680948e6f009c00b84c306351cce0318d21066a39e2396c76b0e661cb457947338ed61ccc396cc1505360a6439b872c8e5f13cc277872f07621cfa39bc067002e009439b8739066a38bc3c7820103ba384239cc0bf00ce018c00b802519ee1e3c0ee8ced03fe340c13084e9185d1cde05f806700c6005c0128c3503ba)) (q (ReplayFast.packedGroup 6 0x337a664c5910a42172a529cab30a9a07fc26a406180f20182526ca530a42293250fc51b0a52287a527c51b0a52293a663c51b0a5225ea505c42b086a282a65bc9151222247c49083bd0d72162465b4cc587be0cb42044cc387a615fa099c133083d33061578718997f27ec37946a781ca1a9a65dc01f03b932de75985ae995f0e8c2ab46e78dce057a655c51914a122d645a85b0904f209c5114ca986061322653c51b119d328e02f8388860b0c141c44311862232760ea84c899331bd47694aff8a422bfa649c31107111d5e00787569913056c1a18156990b03f40904a15885e10c42118a1498d731ac640c49b09422f1a63fc5890b1e242a63dc43108462582635cbc3093e32c2633c29d18d9313e21784311265024e0708092910f170444347a78b221e9a5f8c0df17e12f4616b8bd090a7037c429409b847a026a20ec0df08392e7e02180948c5b146c3164b15807a2c52591c39d16452e5e0208092972b03643a64693872a1a4a5c3c23b1f691a2e01c868a83b7017c0ed4353871a0d4a3a5c1a50e9526ee0d289ba8f9301043e44b8588ea06b23d6c1a71f011a2607386888cd3034c334466580fe1992363c083010e2e5c5ca8085170e401c5c29067173e15cc2b58c4e8d7b16ec0ba80311e2603343c481a3012d009e01282150046032476d8ed500ca018c17b82ad01f2147401385bb01961e2429583950d7a019c1ab82310f5a14c424c83f7032a025c7d086c7058911860d284608e6f136439b4bb7809a2eda59bc29b166d317e43d836107920b6c1f94c5b89561422629c4d10bbd313e26884e10ee530fe1e4877b82360fca3adc6f50b5d1d0661f877b0e820ebc3ad47418a2a1d0246ac8d51cf510de21b83ec987f143c3a04c3b9da61e1a61bc77309ca1dba61ac43d082d30c6017801b03b930be84f8001001a29f2612c0dd0bbd30562be828e98133bdc03847df80a21f7a373c6e702c11e3e1d185408bbf1e3c2ef4bf9874a2fae0d5849483e306e40f84bd980b60482593c5970b1a164c5484a1d904e288428c8a24904f148428d8a1c8fb303ac13046ad80721ab2323c4bf0c8e1532230c10908c11f5607388268f7b1f4c3ec82f10fa9076e10b84c5037a076a3dac3c908cd1ece06c83930d411ea625b803483cb16240f2435385ae0dac1a947a3837e084a356c0d30d591e8613d8ed68f3f13740fd474b8742118c24a473b84b6143c13047378ada15942b985790e6307040fb47299eee0c8a2f5c58b094e17ac2d74717886210ac3d143e587ca16ba0f1c4d117b1003e0328063001e078c3de833519951c5623a81888def11c41f9454f8ace158420f43758196153c2a141e59d8e172a023c1b30e2d003e3a587a901e2078c195806700c6009c00b86f70e620dd439480810082036400783e9062e011c1b487bd012a336c6728cd90bf60b64593400f8f52078c3a5879f0dee0dd4398872901b20e3c3d9832b0e2a018c0f283ad0f7a3374007819d17d51ca63cf874b0dee1cc41ba87b30e7610e43de832b0e6e1c540318cbf0e52171a39dc1e30f3e1d2c37b873106ea1ecc195871500c61ef465f8729001e0ec4202873b0f690dd6013837501960d821bac731004e032c446837306ea0cac3d0873097d70104031806719b608c435049bb88c605c23e0c1d709911ece0648fbf012d18be06a862e8e631bdc3de87b28e53009c00b837d13751bde19a81e28b9f067482941e38f821ea403387bd1bae078c6ef87290dee173c1108dd304020eb439845cf8dee088c5de80630a3a171c1be85ce8def2ef4031851d017e005c37b80aa963f171c2aa825e8e5300ec6a680d30e5217fc04947299a9a034c0328d9f01e2019c6eb803b06563da430b89c30222374c1ec80470b9f0cec6f741e38f521ef43e080651b3e03c40338dd703c617c43018729007604441ec80671bae080c1958027002e0cec2e780470636374c25c81b3039d07962db81e493770fa418b485988da0e1240ac4090c5226ea364c0170d911fee04281b900291f2606a80948f8f169c14947c58af20fca3e0c06319c61ef624f800e8f771e2475347b380c633841968ce28f6308c43d847ad88ee032c064806500c6009c01185750ad616ec17b888d1db6107c20284930f591ec611b8cfa8f5f33d41968cf28c9309c432447a98f3e1d2c0a9800f0f52018c19a849f19851ea600787a9093e35e23d4c79f02a61d2a3d3c52109a51e8638a85c68f3f003c3cf8335093e379a3cfc063093e337a3c5c58d0b611d2e007878b0e960cfc24f8df48f170ccc19a878a8f33037410182310c76428c2f7800300dd1e5619a833b19191e2e031849f19cd1d2e0318ce30942347239dc73b0b8d1d1e11b8f6e8e6708043d94719916a3b4a38bc1ff17d51af603186bd06cd1c5601380170b0a160c18d46cd817e098235ec0cb00ce018c013888d0d0b026429545cf866a37ba208c32d1a0d103668e833b1cdd0f962ea86f0878319ec7bb8e991efe002409343bf8af215b420d41e583ca171a1d9c4ff09fa12bc26441e5817e155427f851304bd01ae11e908a808f009c00b86bc801f0cac3ca872d00ce019403180270046005c01283b3008e003c6328d091c4236cc731833f0e7e39840358d8d07d6112418d83f7082210346f384c1098a063c2bf8e07138617bc41986cd025501ae007806500c6) (q (ReplayFast.packedGroup 6 0x2edc2c185c70ae618842648a1b012e0b1c1b388b9030605142b5857502a6194245cca1b012e3c2475080a903bd1fee280820e849b13145db850b0b0609340bf81790b8e18842b5857502a63a44328c52d0597106c505424d89c604cc5db824d08ea0b2c12a82cf0a16309c14a82c5019a151c47542cb8a1622e2126d01300ae142c2a485830b8e16ec243862106c60b2c0248efd03ae02a412a82e306ce025c295822f1ffe0b5c1ab81831f423c2412680ef0ff6194277ec183198700cc01785bb1db23c240668a31911a025a45cc057117104ce09984731986142c2c18a311dfa15dc2e34a3188e6142c2c18a3109913bf609984731986022402b8efd03a630fc796817907e60f3473e80c91db13bf602b81331986075c01781bb187e3cb42398bb702f23b641f983f5034606842b78efd02ad3cb679381329e5315d42e34f2788e63aea6e8c4731ba130fe2398c3e9dfb3bf414e48c1875a2302781cd0b1c8e080c7124efd829a0a4a684c1f713ad33960bc8160826704cc2858cb78b063032099c13308ea330c2858cb706960dfa3cec4050f3904ce09980571e06138c28588b9815e1f060748efc82673bd423a85830a16330c26485730af615b479380a71e0612cc3e084e30ada15ec2bc837f19ca3a4c0668e9703ee0b0c6848133053a282c22488b894cb11ec5324f2797820dfa3e0cf031986142c3e04ef788de3bda606c5bb18193bde1eb816d1dee3c9672b84689def11bc77b846706c205b474b4f1f82d6119a78ccd531d013c56657887a9c5f38bc23d852912cd330e2718cc29e271694783857e99fb00ec0384ceb831e428a602ccfd19d630146fe4f0d81820b0a77ecbc90aad342677e829302063a42661cf03200a3c32479c5a71985236e47988ed11a2236c47388b304ca3422786cf030a16160c7868a1b05b60ddc0e380c3111a1f5a783c2691e0d3c362858f0d0aad22e645388b91cd122ee0d4815e917322e445d4f0d9e06142c2c18059179202bc23a8547019a0b0c04b85c69d9b0f3c77b4cfd9d9a33f2783c26b0069265e159899694cb11f45324f0582da11a2781c0a91de93c0606f87329a37346c48d4ecd840a07fc6784a2b82d6060a509c4731cfa00d408b83ee93cb28ac2188a1293af169c76646ad9a161ab46b449cf8afa0a2a4e0c9c1089110be4e789d7085e27924e7c431139d28ae515842f14b533f670c8c0519f92d7e0548b5e820303fc080857e8b2b16242ca4eff88e6062277ec26b0515208e23a88229def11bc2324edf9c6a3b7a77ac90d075a243a779c935075a251a774c3d708cd3b9e2c58a6e9dc316bc769897e9dbf250c6ddc3ad126128261d88a171411326664c85e0999f333c19a8dba9dbb24345c9c4a917251426105834b0a113b5625485049da30e8c4034a63877a0eec5314ae78a362b9c75f45958b2616544db4a4188562902763cead05a11ea61c9823b0cc512d62d1857f096a1ea245ac58911691bd637a8fc896e32dc437848d988562362762c2e70eb53b0628683889d6703942a582351dc53a162d68e8516813ac60538714900f023c4034db988ea36e2755c47b08fa298a45cc52911713a9625485069d3f0ef434d4e9d8956166428c8e9583ce1352748c14503053a3e180875a89230e842484bc187462f043c44e8d8186125a46cc58d11b13a1e1d0887a9cf30f442bf4e778a36382a73ac3af075a2752737c3af075a283a733c5891da2383272bc3a106c139161758ea49c7f058c0c149bd852a26f23e3c1390f8d324e00e8033062d2afe2c184af157d1c3e1de870e91cb23942d745cd8b2a1732627c4750a22029c6494a13886a284a4bfc58b12fd29165228933085e254a522cc4f086a24924e7c435139d28565db815694230d6c1bf4a0b942a282c52284291421271e2c4858f0b16271a3e0c033003e12c43e04e35875e0ec44914e2f9fba2612709c4ab0a32141a4abc95712de11e44b1495788fa11ec4ab4e118186097a707c2db06c1383628d85e08c5b0d343164e0388e6380a50bc3af075a285a511c3af075a288a3adc4730236110c1fa46e38eb61b8a705cae71da5381e23e842b03c9380e2228dd09c0314447444dd785b60d926e9c0550155374608d83f49b73143436a4a5d88f629723bdc4730ef536862bc856f1b41369623880a7061e0e226d0c1f309c1367e74285ac9b2f110c1f74d9381c2011a171c50b10f60d941d188eb05c5361e28788ea95ef2bdc5cd48d5885623525b5c2ef173a1b065b586c09aff07d42704d7b885e0bbc1ef4d7580be0c6a6abc5290b22172a662c2f113f51a6e6ab869b07bd18a600e81f48c23184437846278c52189c2c983bb08fa331268dcd1b124135ae79f88a69aaf18745cd4d538a2e155a5e0c2e117810b8e019801f05c5348e25585290a0926664cc84e085c70b8c16d87c09a43132427883169a3b015c05646f58dea1c2268dc529123134561788ea29a130ef41f24d078b3a1382681c0c30f1133ee2d184e094bb11f452e49ab88e20c3c4d54cf5805e0852679c3bd0152269a677c1391869269e21889a70b6533a623a86d499cb0b8c3c449a788ea1bcc34b89a699c3168c20a43e58956162c1f24cdd8c4e1b0266dc3a3042a00cc3c44c9999321c2237ac6f51d7d33662738cd7876224ba66ac3a30a85334e37985ae999b1bcc2d94ccb8b6e) (ReplayFast.packedGroup 6 0x16043c146838b861a0a1fdc3fd07f632827a5c5a505253a562cc8e9491cb12ac28c88e49e93090c30e47d78b0a1f5a7a0c2e108be1e2279fc9fb136509fe2bf84e1038209fc0fa4f3d88e20c341f648f391e600d279dc46d08c916a60f385a89e6316f411381de9c9f0e3c1c98e4c852308cc1484e31878e17ce2d385f28f2f16142dd87969c5b11ec2f04bcd85ae0d545e682f48ca301343284a3194620b6c04b4e158b122bda5cecb9d0866367a6fdc3a50a851e3e2a9878e8c7318e40e6c603039910de1e3843693fb170c0c149cf8ade273a4c9c9fd0566264a6e2c1bb050a07d2629c39d18a5370e0c880e32085369e23883f4978b0e845e24d978b5613fa6b9c6bd055933e611e863a984b0b641ca8324807300e40384c1d834a05ba604c28504fa0b22305c60b0c092eae0df81f496e31cdc2f684c8968f143c11344818a4a12042e54af38272057a557c38d076d1bd621586f493f3162c29485ca905b16ec23786d48f830e841af47b58a422d1a3d5c51b15ee0dac76a4771857a0b22385c61f0e1518961e9841a8a0f146c2558ed31d021bcc367829f0a0d1876254861d0c4a3cc425e476d8a361f0416782431c151d9621389f88ebf08c4612465981ca092c1db860d0cb118be01d80f301b605a43178070865f0e3c1fe832e8e5b0e5416c83228e3b03cc0c681688e2f20b43e4471388d61ed2324c191035d032e06e8072801f032c0648497001e2bcc3b2878508421e2c3788e7f1f9211f40f282410eae1c4c34f86f30d2e1634033806308861d7c1dd8aaf1d461acc2058409078a063c071838f1efe3d547b48b710ed9005e06d816700763022007cbab0f0a043406580c9092e019c0328017004a1c743b2847d183a1cb438b8e331b8a003c6fd80db0f561dc411e86490e66393c70a81d704421a2c6b947ab88fa22d455187aa8ea7036c617471d82361c722cfc59f0ea50f1607883c50815265623989948ee3019c0328e3304e237123a8c4730236365a2d4c26504e5167e79e859f0eca10ac06580c9092e1e1423e85a900ce38c40328dc3116a398c13882950ea116a62cf87650f0a11f406580c9092e3cf421585ab00ce1dc471981e5073a019c0328da700c633e43b287571e760d0414a8e2d0b52037c26583308ee3161c79f87710b4a1d445b883bb08023d043af4f438a2e07927a0c0651b8a110c3ab4f3f89a207925b8c8b504e22dc43c54f3d8b3e2bce3bf87650e5a11f43c241af81b606bc7ce80708edb17f467c45458aa615122cfc59f0efe3cf42d180cb01921dc421c8af3092a0e0c1738757060e17ac3b64f3d8b4e167c79e8af308ee1d443bf87850ebe10c415988b48d6710c43594f3d887a1d5a5bac5e716e91b8e371854c9e77019c71084051c4d3ce62028a7c9e6b1aec3678ab31e633a940e5820b044d27e675f89f90de5294e25387070e121c2c35d86550bce294a717c5130f8a13223a2c2d50e892fc625c84f68e2f0fdc38b84230f55024e020809282ff11dc0bf48238152208a188c515062126fe28889be81af035c5cf4b9781aa2e5a51cc46f1c5d0e0e2358a3887030e0c2e2838085c7063c17145fd867617f253ecbf1066a3a643398011000629f2797c253019d3cb602e8316941b10c421a8a0c9e1308541154efd88f63af275dc0cd0a850e1e044808f070d23ce78388f2950729c423c8a829c1304c4147465181ce02ba317cf310be1142e02081910c5d0f361e483cd1db10d961b28096826704cc2858ebb08ea0e2432881331d76131423a850b0b063bf4013c0270b8d342e066887b012d200e25988028d5b20646858e090d5a08047124efd8a1608ac2648ee78966085273cc5a71cf112260898488964f2c9c7734ef5886a20f2774c2ff07960fca401c50b100534860478d208ca3194444841df86ce077c04b4ebb8ca23bd2750c0bd04b538be0b68ee896fb171c7f7818491b727045be47c1855e3a02333c0c304b51946099850b0b06194423985c711b6142c23985830b8e15cc013866709911946099850b0b0619443e085c70cce236e12a8f2a8ccf06140c48cc30ccd1f0632881330f82142c12a822903a608523e0ca450f8123060d18ed88f8311d423784e30f820b3415788c08f8311bc14a87c111b522ae01788aa8ca304cc28585830ca2171c2b984c9004f009c0c281890116330c07e872700ba025c690c2db006923261b284b105b61322328c47508de142c099824d09c6194416682af148a230645388c11d7e233c3788e7f1c5e3b22328c1330ca2142c12688a68ca30a5432848b99f46151a401c01d006634823e0c46f08ea22e2328c50b02660934237847509c622e2171c0f1024d093612a822c82ff0e5c40141338266160c285817f08e6171c2dd8573049a26fc17181330b06142c23985c7012e15cc2648059137e1944613906b015d194609985830a1611cc2e38bb70a56021c04b84e30a920b1c1b38fa103be089c7488b31198620c41ab8f9f0462422478d424d8b06142c0bf84730b8e3aec2ba847302f213141f9417f8266142c12684e30ca211bc23a817f1192016418b80331d22142c3e081c69193142c2718bb7099215ec2598e9111920b3439b81610892275c0ab813705893a4612a8215044d23ae14a82c491930a5446d88b9917223047408e2f0e31230646088c891730acc44746518a16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cf4574410b8b06161400e864e8167160c12b850f216a2bbc04487628137160c61880b30136054c0858f6717d9042e3b980df0b0a160c097801b00620c6c059858104aa026c195829d04de03ec3b980ef0252042a097c77304aa160404d829d04de02cc07e80fb01be042c0978b9116ca176c74c85f5067e4162097c2550b02026c14e826f016603ec3b980ef02160cf4094d0590bde20cc7d5812909422d22085c2550b02026c14e826f0166054c07e80fb0ee62e647d78b6f0d5e416204dc77301be02cc07d8b5d0ee6160c6188bdb0136008c01490b5176201a40778031003616042c2815f02ba0c6c63085fd0bde20cc33983f70891026e05980fb16ba03f45c5858318622f6c3b9802f013606ac6388bb101b63ce4632409b96ba15842b4828d18ba07d45ff82010366026a059c1cf0ad2159c097810b04aa16043b9806902ae0a740d280b30b0a270401781cf0ad2159c097810b0346158412a85810ee601a40ab829d052613ac0fb41cf81661dcc2c18c31005e073c098814d020607d44fe8bdb17fe08043e641cf81de160c61887730166008c01490b501be0e2c018801b0b0a15240e78b1d169a00ec174832b00e22f942f785f9106618342e783b717de0da41d0831d17d20dac5f142e98716160c2b085810b0a159c18d8be3067617f42fc860d076e0dac5f484490742107a0e7c0ef0b061dcc0118029216a037c7d48031003600bc2c2815d06360e2c2c185810aa613ec0e782e90bde416439ac5fd0c6b0cd464642e98b02160c27d838b106618d417484cb0aca15842a48d7f04de049405a819d033614dc45a87950b0224ca174c4cb192e0cc465241cf89961e820aec773007a0e2c0778031003600bc2c185850a920cac03885ef0be217e44198f330c1a0edc1b4831d0aa613ac0fb815d16ee2da45a884d10f4105760ae8c0b180e173c1b58c170742303a0aec603007a161410081b3039e057464682f105d21cd400a415d8b9e078c64b8cb906d60e8465640b39f521dcc0348583186203bc12a8bed007a319c137813102ba2dbc05981251d3217d47d780df00e13ebe3b980310036160c2c2832b06360cec64840b384de02d4059819b0e66320c13c8c1298cf16046334f9d965a3d3e7d580208ee7006c0118029005e095c12a8f4f00fa154c275834703ee3e7485a838b0ee63eb65d884a118d91dce0778581053a053c0a4826f1f52327c5b78cb518262f0c268823f01c6063c3b98f549f533ea47d5c5810b0a108c21589529f5300842508b189f3b15842b485810ace04bc7d3829d029e3e741494fa78ac2159c20d8c7518da2d746328bff07fa13444ad4f9d8346042a1fdcb69193e2cd41fd80209e9f006c2c180310b0a3d3c195831b158a0cb45644f4f95523e747a74fa58b020a7455e4f9d89422b440a98abc9e9f2aa4071858318622ab412b801b0062008c01485850a923e742a98ad907263e9434783b706d20c74562836b06de2b3454c83a11e9e02b27d2cad9153a00c401180290ad2159c7c88f99172e2a6410c8ab5047606d41078501159a0e8474980cf08c604bc0854f9d95523e6e24f8ad49f2f2cc42f6822a910f00cc00f88869f2b170c2c18585062a017c1c282db06353e3e85183c11f1b00441914f3987223ce2083c10702dd180681e86009f17014c03e445b887e123a1b9c37308b62f127c3c03306352d5e2878b569f0702f4044808d04c208a27c0c3bb084e0f827bec51108e20c341c34e898a2a3a227bdc033006209b24dfc50f0da91f16238830d0f8a26fa60ec03107aa220c60e84649b3f367c5cd4f2b8152145412a8f2b1d110c7e1c4838505ce0d2c18f498f823623f20b6c0a90a2a05b40b580351ef6263c5bc4f7b8a2a3cbc1ad83849eeb144c4fa4c9d8a260c4c64e4f73845603a40564f718966074c4df48fb91f6254a7b7c33517c93b262c1858109fd30a62e0808d011208a43a14bad92be0ec449348fb85e225123d0cb6916ca1b6606f8330859700ac04680190112221c3a141ed836608040f6402191f6108408682cb02b2160436c88fb086210842c08585148a0b2c0868161053a23ec01087a10656213420a8201040a12845d68ba504aa07ec4c384cb0942037c1d58bbd20b2286419347a18b0210c4452402191f6043421082cb02b2160c3d080211edd1e862c086d9827231ea324c05f0db20c6a010c421021a0b2c0ac8161004223ea20ac4a1155100861ee8581004210c43fb40218042160414e810d0b86160c2c2818913fa23f404f80a50e1a105401d8ac5155a1b6418e441580ca10842c185610ace10543248be317722b1464690130442077406d8c29059e31140dd8337045e1bbc6038ec9192d19262c18585063a0c54019832b03ba1e843244f6f83b23d9a7b6ccfb09ed19265568ba10c922f7a764c20318a523ee210810d059605647648585129204e447d4ec9884215842c085850ace25244a984150b1e11dc2d786f11cfe25541598ec89ecf12845d04f658b06160427b4f6381b601c2165cf6307ba128421085610b0216142b38bb1177205241a282ca9ec710842b085671ec612845d8814908353d8e2c289489ec3160c02881dd037a07642e08bb70ba608a27adc1b31eb308c40f54f57943201d2336cf210cd93d4e1bb831c8e730364396836d0e713d4606f85fc9e9f033c0d289fc8f07) (ReplayFast.packedGroup 6 0x2a6410c8ab50c8a0aa41c58391154a02cc0d28ad4813715842b4864f04aa02dc3448fa506be054c1468aa10c36019c04d82570a1e2b241c7874d1f2e07cc39e805b10511cf630d850f0e791d360c780e30b0a022410c815d02f22ad4552808501f23d5411d8ad90dde3e6a344c61b0d120d7c12b850f101a013439ed00704551a2602885d88c9f0d7c05b814b0e6918d6562812915990d7e1af86890c6a050c7ce8c6c8c6b0d7c344861b013615842b4858504aa056c02781210c6a0864327828d0ce71284633464f82b605e42a98ec316ba31946118b8b18e231d4071839b010a08ec3ce463584ae143c3408f9686bf02dc327814f06be3ea459e435f829e160412a861b053a09e413e8067067a2dbc31a8c83031e03c410c8c3305522e64071849f0c8a0d7c65845d98b06176230dc0b70c362ac43398c1317fe053c0a48b2116a200841fe8c0a8ce705545ff461b816e186c33986890e6b053455e4689816e193a339c61b02860524596861b029605247a78c6c8c37186c33986890e6a05545ae883502a20554596473582aa2bf2344c6730c36095425086888d5f063c1fe812a8d1315842b48c670c6a053c14746738c3602dc2b0856904aa3e945508a99051e20d454e81530c9f12845684635961a2dbc41a8b3c8c37186c2a980b70ac215a412a828f1f4a2edc34483471f4d186e30d82190aa619cc05b864f103218d2327caa1156a1abc04280e30726054c3558fab15a118d633985830aca15842c084e109f618d435783471f52193a357caa1156a2a740c7808501c60e4c334c0f11ea9193e6198c9f16de02145c3838f01c6063c7784635829e054c1a4461b8aa602dc56c8bb70d120d1c65a8fa7067b053c7d440b78136160412a80b7067a086431a829d04de186c13c827b0c9e036c2a986690e6619ce11b823f187119a606d8bf716a219a460d8085031e3a643d446698b0a2d440b385db16422e0c0bc815c8c9f18d412a8581053a186c13c826f067a086405b8ba9174a08dc780461b8c6a160412a864f029a186c5a48153163203c45da819b0cd20a74137855301be2f2c1c986448c3719a404286350c9e053405b803d01b6186c5b081910472154c5bb83931efe3da4038833516d1186e06d80b70cd206d431a864f02a60cf40c7861b165e08e4042855316860e4c3438f7f1f223da410785fd0a022ccc0948b388c37036c05b8669036a02142b4856104aa160431a829d0c9e0534149806704de0cf4044803d0136160c07881670c363a6400a85f505a601c419584fb03e600d402c87348cd309542c08635053a193c0a6815304de0cf410c80b7007a2d545928ba902ce036c74c85f500e20cd4616464f867a08643278c3309422ea2327c33d00d2160412a8635016e086414e864f0cd205642c2809b02ba05e43398bb505522dea339c33d0b02095431a80b704320a7432786690ce612846414673867a01a40ac8585013605740bc84a105522e62334c26f028a09f458c8b25165e2c8406d82390e65193e12a85810c6a0a74137833d043202dc034810d02b209f47a78bc31866304c06d82370e65191604290488c6b2ec406d80b7067a086461181b50c6a08045ff855300ce31d41c986450bde18bc82c464584760214322863b041e062c0c98501016631c41d08c688c6b2ec406d80b7067a086461181b5007a01bc0e685f08c5f0cd4632433d816e00f412a833d01be01c42f788330c6a2bf42c0829d0c5e09bc56e864f029a2ba40b38ae08c9f18bc56e8f4f161918be2c0829d04de054c0a28b0d15c218bc5744635867a1a2a317cfab031e04aa19ec32b0a1e02dc0e5822b04aa037c19d833f066a2c1419e85830b0a270c3178bab193e3234632826f062a09f40a9836916d22cd438b8bbc8c5f16045ff8c13053a054c0a6826f16422d4441a8ba4867b0cd419d832b0b0616142f88f990cd20da418a8c8c863b417c337416980be0c72063c0d3018d057602a8120825301642c1858502d102de12a80b701b6034c5d08fe715d102de2878129016e05741108f6e82bb3dbc1958f950c6902de094815d067a02dc3458b02816f085c44385c30b061614287805f063a0da41c280b7018e2ba205bc58300be07740dd80250b0a085c443831d06d2026c2a4867317b2031c56e803b00e217e4306849f076e193c58780b715ca3a4c225862e8ce7160c2c28887063a0da42e1858104aa06143458af515e2193c3488fb315fa154c14e8b13160a09bc5c3464f8a92127c1db8b0f06bf0e2c0d280b2867b1a2c57642e980ba04820aec1290b0616141108be300b205740b4c2db1ea50576094822117c601645d0809b0b0616142a48be902ba01c401d8b1d024202a418a84a106822fb20aec38d0b0616142fc860d09420edc5f6836906820c52094c2550a920b9c01f812902ba088419d80711ed217e43488169039e2fa20b4c22104322f4c04d85490c1a127c5f783a102d221ec1b48b85076e26ec1c98b7f17e62fe41548bde82d3112c2318b7f031a01c431785ef163a05cc250816917da03e40a38b4c82bb0954094803f05ce026c2e185850a1e15241c4874d15da0cec10b888700e217e4306849f161e05741d281cf16120d7c225846315ca06140c6862f17b22b720e7c36b155d057658983931cae0edc1b58b08825f17c47cc86da825300fc5d08fe70676)) (q (ReplayFast.packedGroup 6 0x198e1c982411efd150669a81911a5114e61ce8f6a89b7080c06544618c823ccc33f85ef064a001c03a432f955e0cd409d839d04760214331863b20863a642f7867f065e11842688d2d0bda07ec695826f007a01cc56b8d25080a3e347a24461810a08ec1ce813b208619fc31d85ef066a0c72197c13b208619fc31d85ef066a132c18e42b584be145c39b838f15be2b741d0832f1a7641cc33b867d1f222c1c30484db09be1504697823b0a021a4c20e8539056a059469a8d2704ff118413f4541842e06fc10d8f0889b72cc40fb8d2f03620f0611d87fa865f132c1978d2d03f6098412f8f970a2613dc14b8d32865f132c2688ab71a81069e1e08322805700ac69c413b81c634a2096c32d0dd100ae0158d251a5206a4064c49f1a7d00ae1c7802b1a5a062c69480e30192101469f81ab034a34d46938acf047a09c459940c99a520e3c0718a7d0f5103160e2821480db0384694402b805601b465e862909b501b6062802b1a52036c0d48d3f034e34d4036818b00de3da40648bab1a5e0e4411c40c98c5200aa062c02b0192031456f8add007a00fc6958d37037607dc0fa85a5050604ec4e1402b825a00aa194c9971a6900ae692802b1a5104b63b98328805732f403680db065e350433a81bb1a5600f403785ef0bee20cc32b802b1a6a04b42a0402b8316068c0158acf024d0cbe65e8393065e00f45658d2a865f01b434e80db03160cbc037800916550cbe036818b01b61a743588f471a4e09040d18d348653056c69e8d251a520ca469c84db04f21aac0df8b310cea132c1978d408d5706946938b391a69136e5d58d2f09b606ac0d28d350552349a26dcd3302aa34f46948329893a34fa036c3291a4a136c03643298d560ca403646ab83f6137469c81f5003a0304036807d175634bc042818b1a820e7411d832b1a520d1c5a18d3c86530ca426584dd1a8234e4197c0c1102e34dc1378d29073a0b54071832d0d560c9469a867b034606ac74c8acf1e8a34fa194c0c103ee07ec00e826f00fa34a41a388171a7a34dc69c86af1d360cba036ccbd00da17b40fd8d2b13fa34946998279065101b665e84cb09ba137c6a08d39073a01b469281a7034234d46938d2901b60cc469b89bb17562ce61548d2e937703240628adf15ba07cc4fe82830276270c695406d89ba350469c839d197a26ec0368d3f03560ca24ddccbd018207d40dd8d2b040a34c469989bb04c213a414e49bb997a34cc1028d31058e0ca659c8d2880db34e42028d410996062c137812b0c4619fc5a8832900da00340088f55048208ec4dd8d3496ab3a6c09545418a8234c25a8c405064d1a761378bab1a5e08ec04281f5037634ac00e818b018234cc34e807d02aa0cac69c8d3d073a2d0e1fe80e31f1d1a7665e869d073a34e259cccbd01b634d40c58b3904de1d3c5d581fb1a5634bc26e8d391a820e7411c8f69066a416259cccbd01b634d45658d2b040a34c42a08d410d5634e22a0c0cd0aa613742a046ab831609041ce86ab080a34fc0d28d27159e2cce0418f548d570f043558085001a34bc19484cb16612b2e65e80db037617b469c84cb09ba35041ce8331159634da592cbab010a34ba58cc26f03e92c3e06f852e961334942028d3f03e62c0e0d582c495871dcc65e402b8056009469c84051a7e1bbc56180ec95eb08bc5618d3095d3069c0a049bb937634ba572cbab1a5d2b861d08d3e958f06ec5634ad78bda07ec4fe8d2a86ab0e3416b83548d4f152c3534285850a34d2469c8d300e52b0e5028d391a5203ac65e80d10186030453e840507ee125c69f46d787ee101436b4aaf832634a22a2c4cb0a892a9603180eb019d2a760c882330c7508e604282391efd28161c78d3893fb08044e7cd3304fa34b24e1c6b51585264e118838f01ca0e941d18d3f1a76021c69481931efe3ddc4c9879586661e524c9c72d080a0fe4692814b1a792216698820501ca08d4776473d858e34ca36bc1411a491a264068d2d0dae3ddc23f84cb0bd918a613e8d3288ff0cd41ce866f20e60c9c3448d3b08fe1cf469f45338c5201f2107c23b041e2b5c29942e184b615f410b90071a5a34ac39d85790ade0b8406683a30742350469c84e11a7e13441618d350b92264c44289cf052608040a48cbc85c30b8456f8add06c23ad43c449c187423d024ddcbab132f09e46994991810a3d72443c26f057f0afc693480d8ec61ea665e87a19a6605543cecd3d094234a23cacd3d0ee70554699476381ca08fc101874d866a314a3a5cadf15ba171a39ec74b1a4e06346944689846a152c3444705966234ba344c00d01ca0e3c78d46739a52062c0c882c51a69193e3358d3489b7052469944d789b6135a322c09f0311186e1f78995151d0d7e19683351a2d095e1598990816f265c50240b388de3c7a04dc47506fd019e05b80671552026c03380b302aa052458c8bc3169200841fe8bbc8167019c5d8409b80ce053c5d84067816e0954033826f1f4a026c0a88672813709542c0806704de0a74596809b15fa02dc7d2854901662d740a5867281672e5c302860d0bfe3d7c06a8581053a161417184a107ee319c224834306563194630838f0e09026e12a858100ce09bc14e8b2d016e3e9412b804d1e9e20346334067816e095430d80670c9e1a247d28aa101c6063c04d8157153a09e441a80f11582) (ReplayFast.packedGroup 6 0x168c05f8d3d081e07040fa8171139d02fe06480250f4232f40b88d2d1322168c2f780d1017e02f40118adf15ba0cfc38085fd1a5634dc3a781bb0506270a0b8c5ef004a01cc06483f701a21e8465e8171040234ac699814d1a7a0cfc2fe8d3703b634bc11b8d39071e30bc55b854082e3009406887a1197a050669c833500ed0326039802300560504064827b1a6903260128d39004600ac0a08a0504de030c0648d2d02e213442a28d4082e3009406887a1197a08f43998d2b1a5206441988d3703b6086c69740c9804600ac314814080eb10ac21889e080e734c43d08025048603b2012c0251a7101b601f833b00e900960648d2d0f4232f4012820304620e3c03683350bbe132c3b18d4100e6151a09dc45d02e1032601287a1197a00ac56f8add1a720e3c06484cb09ba137c26c8d41046a152c09d81f1040a34ac69986891ffe1d3c13e85371a6a09dc69285c90afe066c69f841d1a760e8422f880683e301b43d08cbd0f2a001c337867d0cae092a09dc7a1197a17bc790847e819334e401282430f4232f401585ed1a5600f410287950bee195c44281f7050a2e9a012cd31019234e436b87a1197a00ac09d8335071e009469d90731eee1a440f88d2f011a2bbc84e8d2d041e0ad42a48553076e3504575823f0e76076c1008d2a841f019469287a1197a1fec20e823d0e7907c669c86d70f4232f40128d3b20e619f477c820f1a5a08dc0f8841d04de19ca107cd390dae1e8465e80251a7641cc33b8b07019200ac327909d1a82022c11d86931a4e059420e4025841e009413042b580561b345774025819200ac047909d1a5a34e436b80cf004a019469289bb071e04ec69982c71a6a1504138821b84723ecc0f8420f819200ac047909d1a5a34e43d08cbd0aa6350411f873b040234ac10782550d923ab2107c5531a82155456f8add0b8e1e8465e823f0e7608046958c111a5e0cbc69f838f02761b5c1b983311a6d032669c86d70f4232f456f8add0716086c2e280c9056a40641308d410a92083c69687371f2e100c26f84eb09c60fa469d83a11a7e0cbc69782e1065215fa1f4c7a1197a0cd409d90731eee1a440e783b71a6e0da418a83e90f39083e1c587a1197a08fc39d82011a56085c697832f0372083a15ac0c907161b5c3d08cbd056a34b469480db0a5e35041d283a30e0a34fc69d8f77010e2c5c39ec73d1a6914be3d08cbd047e1cec1008d2b1a66085c1638d2f0a820cbc20e852e8e771e8465e813b0e991c163d08cbd07462c6215ac0c904aa17147cb84dd056a3502201cbab0e9e08aa15ac7a1197a0ad469f832f1a5e217c5d540c98dae1ee412f8d410f4232f419a813b0cce0e2c0648d2d080634ac69982c71a5234d43828191175634bc82c8f69047103263d08cbd047e34cc1638d291a6a064420e8d3b07420322201cba30bd9086e56f8add163e008c015874b0e76086c6978d33058e062469a82a90805083e1078d3f0a022b2a3cac33500e91b5e36b8d2d0f2a154c40b8d408f2b1b5c69684cb1a72134429f8d408daf132c3d08991197907b60f6803d11a51afe11a8f7e8a5f2b8469d43ff871e063c19983fd07fe00347c743ff86660ffa281c3a31549100e0b78d2687ff063c1fe81a682130e3c19686be80e734e469680731a560ffc0844073846204ec1c580c3004600ac4068d4107460e9469d8d3f010e0b643ca8aaf1faa18ec7bf8ef90bde3ddc19186d707f209bc69e8073101e32f21ffc231074634ec1d28d3f0f2a021c09d838b132632f401e8aaf0a5d0a166a083a31a760e9469f879505b2021c09d838b004600ac0f081bb037e34ac697822f155e3f547bf90231eee2a7c19183250a061b5c20183ff080a094469282a7050926460fd885f9a661c16137827d04f234943828d348e0300f47b18d288c9f13745d3432984ee34ca011cd39071e34a456b813b004627f4692832901de33aa011c13b13fa34943fd8022821320346a04023821227f469280231a5a2cac699826f0c9e34d469c83fd1a7a0ca40158f7f1ed22b0c42f870104062b3a42fc0231a5a0ca44c8885f1a5e06cc69590031dca34c2561c1e7064201dc561464f93fa34940118d2d065203bc138864e965727f4692832901de193e7aa8109965634fc3278d270062021c69d83a108c61e22011c64f1a4e0424018801b004600a40178adf15ba07d40fb84d91e252cae4fe8d25033a34e4202832901de04ec8518ad7805e02144dd464f8c9e2b5a567c1551979193e5678d2d13fa34940ca80831a720ca4077813b071e34cc7aa826f04e2193a56bc9fd1a4a2b3c6968ad704e234d4137802b05892b5e698806d140a2b5a58cd0731a752b3e01781f7027613745678d391a820e7456bc9fd1a4a020c0ca80ef06523d52380c7011a6101ce039800503d12b3e0178b1893fb27f469a802b058a09ee13d8d3295970e8469d4ab784f619ca4fec1031a4e00bc10a8b3893770854697481789a234e2194c817005e07d440b89bb1a8209041944795866a1e5465e49bb902e00bc33a48179a5a08dc67a8d2e8ff7063c69447a983363da409d82391a5e17bc004863b047a34b426e8b308e0b066c09d86ab0ee617bc7b48f21106604940088d39071e19bc11c84cb0e091dce09d86af80e20cd469c46ab8336001c001803d024a34ac31185ed0cfe132c34ec66f1a71))) (q (q (ReplayFast.packedGroup 6 0x102c2d885e912e22e0466645e98b6217a43798ecb09c625e22f4c5ab075a25042d8832b0bd2253c5c0897102661fca2f4c8a10b0a3cac3f945b1886a102e59b898283fb0eec2c684310b621acc37986f10d2e1a7c7c08ea308160f14024818f021e038c0fe4429813e03b20e6c477130a16240e64409885610a44c184f5125d0ea62868796839b07341fb848f130a1ddc1d489810bfa24bc2f4898308561bd43c581e50de2149429085270d3e183c22184088c1f10ac3c586f10d3e079429385210a4a1bd43bb83af128229d4204c94f07761d9435984091b86182e33f81088bd317f449783a9130226142cec447123616742798979109217a44b845fd87520ec44c043a9839a0fdc24787f30bfa24bc2dd846f075226fc45045fd930a13d44c1842b0c16246a2f5c3c90ea10ea64c1842b0f161bec4c28549065604cc4b88627129e0f243bd82e70eee17ac1d44309823a0c241f841cd92ba07342fe8983166e246a2fec91b130a17f464c460b83ca17f628b8d8711410ea621a8ebf0df618c445a81e504820ea4251860f1b8507364ae8985130207344b885fd1306182c66c89788c1714840f284210862253c0a083af128117f64c084f319ad07364ae8981039a25e42fe8544839307cc0e445fd930226141d8892f075e25042fe84ed13063afc45086f313f60b9c5c287f28bfb10c42768982881f1bb44a741cd930a332429085e9094e103c383870907561aec32a8ab309761354025812d0366073433b45f78b2217a62908a531991177e1de8eb708aa043471f459d8b3a1b422e5c4a71d2915562db8c268aa30bc468a8cdd097515164a78eb90fe515062a08a8d0a522a4a2a0c51b0a422a2a297ca91152e146454a449183fe06cc0218638891b12ac29484d48327064c0c888b488ff1234059445d89e204ca207c4a719921c2c3d343e988e20fb21e3c0851e390dd6398828e83d7129c0f54373871e0eda194c04505e6182c04a42bf86860c52045c3a5057e06ac0c28ec3065237ec04588eb1d8d0ca60d582bf030a062439382af074a0ca424b82c50b4e306421085170f0a233c3bf432f877616342f44329857e0dd436a42e1871e29f215fc46f17f10ad62a885c6850b05bc0ba81a508c9000e1cc800284f724ac13bc92305e22492125c0590db9092628d8ea4847308f41008b0e846f0e5c56d421b8a1e1e5a10bc0550159084e21e841a841f3d0c27041f19412285c51b41eb85e212ea0f4c3d10835076e28a822c83833aac54241bf834a12420b8c56f0afa0a320a0c3c71e7903261808da6817f144c2644073863201640c4406f884e3452035c2e7170900ae2b08a7a804b06ac24b40238a2a2d7a005ca650b9500261bb8dd6800f038435f400385ae2b4a000c00304de001c69680731a4a00040128af515c9000e3d0802501da00040398d25004a000c57a8d2e8007002c69a80071a5a000c0398d250f4232f401280d1004600ac0df80091a4e1ac401b803d1a56085c0eb400b804a001c696800300e634943d08cbd000202e405a80d104821aac6a0806f0bde1ea438840099602084c76c846f0c89001e69980731a4a1e8465e802501a2001c695803d000208f469a82311a620b1c00180230056002413786b11a4e2c045f38ed880130a742db8158800f000411e8d35046234c416382371a5e08fc0038d40800700043d08cbd000634b4118823f047a08dc1008d311a8234d46978d2b1a660b1c003c553042e0972001c00101721e8465e80031a6a217c0354003800202e40014001940a002c0008d2d0007265c0398d25004a03443d08cbd03ea07ec6948d39161229f2000c003004a03440038d31000217dc32b82488003000c01280d10f4232f403780bf0002002205fc0730ff63492004c0071a62000c0398d25004a03443d08cbd0c763dfc7a387990bde3ecc002807703d60c8469c40078006002c0398d25004a03443d08cbd1a52063c42a8d3304de0b1c0038083057d001e0398d25004a34a40c780d10f4232f431d85ef0281000e00580731a4a009406887a1197a080c1008d311a5634cc1638d29031e002431d8f7f0bde3ddc05f800700063d540f3869c801301cc6928d29031e020c4438008817f009406887a10d5e32f2005c0731a4a009406887a1197a34d40cd800b1a62032469682710e6602fc69540c9819234d4035c7a1197a1d3c695803d004a01cc692819b01a22eac69782391ed21dca005c0c90f4232f400582050406076c69581bb1a59002e01280d10f4232f40398d251a6a066c005806b1a59002e06487a1197a002c01e874f1a55002e0398d251a6a066c3d08cbd004a03447a380c91a6a01cc69280850002002c69781711a5606f40ed81c10bde3ccc0f4874f1a5907a613881e883b71e8465e820303ea34b20e0c02501a21e840378cbc82e303240398d251a6a1e8465e820502e234b4138872a82e32c94064c0c91a5a1e8442f8cbc819309bc0398d251a6a066c01280d10f4232f40358733040634ac69880bf801218ec7aa85ef00061aba004c02500e6349406887a1197a02140048d2f024a076c74c8d370bea17f2039c07302e234b2039cd39017e3c8403980c907ee1e8465e8335071e2c8c39683271a8234ec265878e82e302fc79080c907ee1e8465e8991099634e45028ae2817f03243d08cbd15be2b740b88d2d1322) (ReplayFast.packedGroup 6 0x3e6404a415b894202e60ad80b9029e054473040b982b61abc5db80b91ade05546b240b982b602e405a80510d5e01f42f681bb03ea13642d2826f01a2176404081671af237e45df80f107263d540ca819b033a372c6f6827f1bed059e0ad80b900a21abc5db81bb03ea01f456380b504de03440c781671b32363c1c9836f008a1a820b3c18f010203c438b8f5507261b720adc051158e02e405a80510d5e01f42f681bb03ea132c13780d10ba62edc0ad82c9064e0cb408481a70cf619f474c860902ce053c0a88d6882cf132c13781dd0002139427180f102ce04946a8819b0a9614dc45a8a26864f0b243578bb71ada05546b142c983761abc02881f500fa03442f684cb016a02e41c784d90b4a09bc2ec808109320b240a88155064e2eec6bb80f11eaa06540cd819d1b9237ac13f8df2864f0e3c0c78f5501e2362a164c38f04de37c40c78f5501e236440a78e5a82b701440ad81511ca237846af8e4b031e020410fc32d0da1056e13781dd0972056c0008d491aba0c9c0b3415b871e02041648ddd1b0a063c33440b980a21abc2f681bb0996174c5db80b9043e056c6a281dd098a36b424cc6db10da04220adc0510d5e17b40dd80b9043e132c5db81dd097213140ad8d471b7e0b261b78045065a0b54084866d05e9056e05c80510d5e17b40dd815b03ba13142718155043e174c2a58499059227541968db08933014435785e482b7087c02886af0bda06ec0fa8dc70a96056c0a78db482b706ec0ee815b098a138c14a8dbd065a275210fc0510d5e01f42f684d9037607d42d280c3018202f42e985d900c605240a58283181204e40ee86b1098a138c24c8e471cd2152c4ea832d162102e605c8dc102aa36ca05cc6af176e37140a1814b1b2a35bc736850b1be902d635785d3016a1bd43ef821f01710c9e305862281732edc35f40b5a00e1abc0dd81f504de174c5db80b50df602e41938149029639a237dc6fb047608d46ec8d591c7620d40a88d808df71bec1178e411ab6376c0a888351b051bee7288d611bc6054441a8d88864f1abc2e980b90df502d635785ed037607d426585d3016a02e419386fb9b5608bc6d7432780a21abc03e85ed09b206ec0fa85a5017a174c2ec80631b8a0a0c09c851f03ba15fc2728e7d141502e635785d3048208ec11a8da91b8a38da05ac0b9016a09bc1fe812b0c4619fc19983268deb1bd4726823b1c711bd611782351c790e6e1fe86aa834f06742028b55073500367c7800d034d1b76739836f1ae11b365348a4915462a2229bc393046a152c29b400386d2000a1dfc5a708360efc2ba857d0d9918a62c686288daf39f41f946d185aa1b22366ce7911e51b261ce8f788d5f06ec35781f68d8704541f846af80a21aba35fd00704511ac62dd857f07ab0f5c1ea80348d5f06ec79b46ab873a27fc09546a780a2077234fcbd905d2132234ec58b11c91a4e02b81dc8d23290c539842314ad1a26096886d0db519ce19a875e8a0b0dac282464587261a9a0c0c18117ce06822a0c085045e3dfa297c5410a5d032622180c887a7110c53a40ff887a04e40ad8645005e0f4c07f85a31a11035e06b88d71f11195e2188eb68cab0a740ad464f8062007c09046458272056c579804f024118e613082248c6315ec1ba41078346041a12bc25713ed03162b885690aee15f40624105820a2ba2142c28508d118a62c785891371189e2c286c28c1f16542cd89ca8bfb16341e18479102917a65328a86822b045408e8034891b164424645a38b46084a1cdc39b16a10ffe07183fe86bb0d7460e45c981aa2e7a252c02f094916c61ca879a86ab0dac1aa430988860c22096c38f025914ce07585328a07023c281459d81123c8a01cc0d30071164e12a8b468a8b10e471844538b56114a126c50f049906860d08eea8a4f143c74844bd87263aca252c01b1ded128e08d8efe88a71624593430588de28aa04ec09d060906fe23181be86330ddc50d8eb90fa905ee02c82db06ee0c6209dc1a501fa05ec09d440f8ade3052206c19f0b922d2a1afc40d06660d7a206c40d06720cfc689440b868a2e12204c2f108623cfa04dc4530696026a1daccbf0b6505b60b6891a839b143c3eb416d82da25741da842b039a260a1dac409130226140e6898302da257423e81e50b2616b437d86310a4a149c3bb84a3076a064c78b41cd82da25744c2859308fa10244c083b10b3a24ba0b6c54502da10c4205416d8812260459b898302da16ec4c281cd12d211ec65983b10a620d1c497416d8bd2228459b8983039a1fcc20489810b62261475f86f30d2e197c2078969079e02cc766835d08ea119c24586bb0eea1de428a80a91e5e05b45bc822d0a86401c0e581d519f625c425284bc881f11d423d83b1125e177c20745e9966e10243f985b108ea228428a85c70b0613da2d4c5990b5116c64a08409075e2602204c8a111fe10243f945558536309a204c5b112ba10244b4855508fa26122aac8a10a1e20b44c1821b129e16c40fe895c88130abc2d8895d0812228422584791b0e309c28b8bf90bd2260c2748555052e21243cf89791c66079c48245e9919e26122d8c5e9125e16c42a245e989ea260c2f484310a8917a6450825509e225c43f984f51306143c27589791d96129c37986bb156612ec0e582e7045a02a44a08cc5129e10de23984368b63)) (q (ReplayFast.packedGroup 6 0x50428a81db09ce10bc14e86ac84db163c037815b04ca12942d7842104da23f2252c141122109960ad806b04ca163c48b88050a2a16bc40686f884cb01bc0ad82650fd10f6e2548af7094a2d020edc515123a076c67989ee84cb163c2d786f30d9e099448b84a915ee156c1ed86ea80d7224403585ab08ba1f8a035c06f02b61f8c2c78eb90d5e14342d786f300d627b467989e280d71aec0358b9a8d5f11fc5ab848b0d5e01940e5858f0b5e1bcc35d8b41122d183e25585291d291576273893482b7056c3f144b5886224da0adc15b00de3ae4218891082b7224425a87e702b60eb43fe44378a261e5a0adc4b50b1e16b437c861f086e139c278815a896b163c2d686f30d2e1bc421b806f0fd209941f08915077a3fc42ea84ab1232139c48682eb121d0f862898cb684db1be430f86f30d2e160c086811302320f8c1f08eb705ce0ee42ae89150b7611bc39286f5017e074c13684b50c1e24623f4ceb9122110de037858f102a10dc48b87e90cda1f9a21bc9170b1e16b437986bb086d20560378eb90fc51ab6356880f898a2e12356c0a900ca2e1420186ac900316ac22e47cf976e206411647138ef204ca2f5c43108562522187cf7d1ee20c3c79e43e5861a09fa037c06f0fc5056e3e788051d3a2002039c2b3194d01be039806f0b5604cc48e83b1121901ce03780731222244c27383bb123209941f2406f8b1e01cc0378075112216b437986cf0ab602a428a89e313d60eec4d3406f80e601d448b858f0b5a1bcc34b806e80e7163c03989d102b6334a0d6c3c91e4a1c4a0adc75b05ce17ac35d865f1736203a039c58f0b5a1bcc32f811b035a280c0ad82e71b3e01cc407ce8f0ef227644f58b6313d906b6221807388e616142d580730266203c18685111e521dea039c073035a245a039c5ab00e5203e40783ad07622772407ce75139906b62c785ad0de61aec2398af717260b9c44881ad121d045e08f81170de91a761018e428c8b2e1436e8022886f2e6c173858f0c8a10dc48784091221191676e890e80df244c487806f1221183e41d8d1b1d29156e74284a91b3e12960e582e70a11076e34e855b03b50c8619084a4897710c425d45fd8b1a183a252c42b0bf90b8606d82e086bb11b41ae428180621292082c2810209013e0c68b89031e18ac5ad404d8b7e01340278188847300f411c4601846a19120cbc1970c0103860708a9c83db08040f6461b879a186a38bc5ab0e2d142630585091045203630487f8900f2bec0b6415f9da6182437c40fb82be03ec57447fb886221023efc94d084e256a1efca6307bd03ee0b080fb02bd14de6f48d4b1bca379c29b8d9a8eef10c43bb47758a1e1dd42c947d7886229023cdc58b0f351ee623d8a5e8f5310c45284137826e168a3d3c43113611e8606080c3058a1ac2206c39f08191e7e22183828f3b0bc44ef479b8b1a163c4da47959d760b123c7cff112d51e2e0a982cc8f0b015c02d81888eff030412f42fb88620bea3bcc3070eb51dde2158a468eeb34741144141887205022f6cb310bda089a398c1710e6111fe1e7847e8ee70a1407e84688ca7030474644658b0a16ec1e4857e87eb161434486fa87df11942e1857e8517194c14542fb8856219208ac471061e0fbc1f682fb02290c3e23883cb0d12045418783f48ecb125c0d284688ec7089c349822884970dfc12583848ebf019c78747578356033a0fec47d03f91d361358e088e970af4067473d87a212d239dce6f140d1cde49987178fca01ce48687170e6e1cec210811b132a01cc2ba86268e7724d475f86f11cfe1cec1598efd1252086c449473b8e76086c454473b9d7e1bc473f899d1c5a145c6c388a88e6f291438b890d11ee24d415988cf0a2e361c449473388de2a6a393c0a908ea061238bc9330fca23dc3938893126a24c438b842102361caa38bc2b30e2d1cae03980a91dfd1c9e4998935126223dc1598a450e2f329c0b646098a361822388c71106da0dac6b147119cb20dbc6b3407388e60fbc1fa83cb00e51c2635f828e8e0b089c115870181d2098236bc1a30305003e00786d687ab003c1ea46c3801e1b0a08ac00f022912d600784b48df7003c78946f5801e26a2341c00f0d051bbe0078f2e8dbb003c69046c1801e284a35fc00f1e0d1ac60078eae8d5f003c85a46a1801e1bba067c00f019d00d600780348d13003c73e467d8d8a3a522adc20b04862de22acc5150da912ee17884090ab2156c36084ba8cf71be45ba82ce8cdb33144d9460b8a2a02a411546098bce3d242a645df84f22eaa2cfc2fb07d114de20286888a170b54179400f801e1d5a24cc38f06610efe0ff8ab0864f337c24f8d0c859311ec2ef427f88d627c213dc5130fad076e2c585190dc5019605481da801f167c032800f087a306461a41a7840a33da0adc47307e904c621888968173013c03e40b584f6252c175893c80c719e40dd80510d5e07d403e85ed0996030c06080bd176e176403180b5158e02e42108131077e056c0d3827f0942367213fc4990942350a0d3c33304de0ffc0d38421092e353c24c8b1082b71abc05c8bb702b612846a641958a1a155a098c42100a21abc0dd81f500fa17b456380bd00c6050c098813903ba00d42728bd51415056e05c80510d5e174c03e8ac701a2056c6fc8ddf1bde0e4c2a5833906de01140b3c3b70d1e) (q (ReplayFast.packedGroup 6 0x71405e817d084201d418582f90d7e0bea0bec20b0342076c0e280ff00e609b4030c0bf017a15cc7ba80bf096615ec2bc851300c21bd4244817d1e1109b60ed81a104160b9c13642fb8272105c76187c684db0f8419085b2841713c40e2413d827a0dd2030c0a5023201820edc0ff112107160d085ab08ba13f20d0c7e301ff068427381a1038a1de407f41c580e603fc0d081db0766144c13682af038a090c1f0820b07be0b9c29384530b5a1bcc37c86f10d2e179c73f82fa87bf144c14a84c916e215b4259874d1e12022430742fb88a60f9c7f88ea307be299c5408a6084170a542c1843d0b4e04e40d383130611071603983b30a26076c14a81a1038a089c10580c5200e275c1a2834108a6156c60282fa8ab716b478186f310921b3c4238e131095149e521877702da141c3ef43e7907215344a843b38d86076e27881a081ff068427381a101fe01cc14a81db0a261f420edc443060e160c0ed84c90ada0c4c0a18348838b144c0e28226862715e42b9863086130d1426440ff8a4e090c03981a1061213c407f84530fea1b8c3f98839084e19b2184c7d10342139c293825504860c242c4897e861316b437c87f30fea179c2ad854c84db2ecc03941c59dce02fa07fc29501fd06860d0842100e616ac29383e7026609b4289825307663e2c184831305fe071404482190d8200bc42f426d834210841f385ab026601cc1b885ab04da28343b689e486e30a5408d84a30ca205820d0c3e70a4e01cc2d5813306e21a7c289825307663e2c31f81a090bf183c01a81c909f9071628983b304a63e2c0e284fc83430a5408d8f270342055a31fc51307660bfc18985830b760a0459d83c90c1e1bec27e411f88e6047c0c44465812e0b1c31043718b560f9c09985270486160c34f851307660b9c6498f09012230347798ebf0de618fc34b846506e11a7e2d583e70266149c12188a3114e1196573816c87cf149c039885f095e1f4412980bf10ee3e2c34f81c58a2608ac04684af017e16942c18c9d05fe1afc784900708ca232434283e703891a7e3e8851310be12bc05f852704a621dc134822a8203040434f485f8a4e16ac3e8825509f9200e1b383510a560d3c1ab808705ee0e346c94269992608520e4c26903911f4e24b83a50aad1b0e3e988a28b270ec444945279e1601ca1f3c3e70b8d0c262108a0b034f0a54579407380e6164c184890680e7069c2d585270d861c4c039884a8d8701ac44285270d8601ce03984e710051b0e361884a86e309b442f837114460d340f8407382da213c77a80729007211c3da884e86431bcc34b880306412216293882a90c31db4453411788e602fc08b8e2e90bf217c51b480189ce07c2307c51309661bd40528f088b2720040d3452782da149c2c9852702da0ebc2c785af0df2187c30784e71b75164e4a186110b2638d2401c3af0f1f1e3c4a8460f9312183c4bd47d3875e2252293c1a70b561c4c03588030a4e138c3e5c16d1dc21be4453889f0c3e183a361c8030a4d069e3f181a70d86200c29387d08d871fd41d787e68b27139c49f44b1875e20fa190c9371fe224ea184c3af11f1069e0d383070642144c05f8579096212cc18488610b250c8644781a709ce13c419087ca8b27110c361432182da1f6c308889e834f069c47c83ad11ed069e3f187d30b1e16bc37986cf034e22a419084e30b26086c443820b110a05b41a68c5a864338d445941a7916a1f8c3e98edf09c609342c9825504362edc5d581a70872234c491893f12760c8449c48d3875a1f9245ac83d075a20fa3e9c7e5075a1f4a459c435126122a621a8922910f10d44964885886a24a23d9c23f0f6521b61a084488e0b2cc438246398c2222ca05ec08d011202f431c4861811a20da411c3af145918465a986111d3919f62548f350cf90f961f289b70b2e27121f2c5990b3629b202bc3e500ad05be066816e8d5f208c35747738ee60d8472b80cd151e119a413c8271479217e7f88a2e89ab129c26a485587622f32383cd570a523cd438346e791761b9a3dcc2b3131902be0c480af01823b6228cc1c10f72146457f8a82907320e45278a4c907329646558a54906f3dcc113482f88f229e2413c2f114ad1ee63dc8a7f08f229ba2f4ca650bd211e453b45718ae215f420c47918b7e16ec2de809714621e4217bc18d031e0ab431582f6901b209c19d880c904f343c19a8e6a90470cec19a8e48902f00c418d4815875a0ec4430480d865a34423f4c7e919e11776667833b065a33421f4c3e91efa1a22252c5dd0949201641b882f1c0e20e23f4c3351c411f1668c832d1a3d069e0d38c2b19da080c70241a79c36069c6ff47bb80ba0c6a3d7c40505c11c9639287ae81f703ec1664791871221ea39fc36f018d186630c8b408e4b0cec19a8e2a8d5f33fc1968d008bbb28742ee46ad890e0cb428e441188221e42336c51b0a3229ba2eeca1f1451156e28c8f8483833aac2ee81c088231cfc20844a5904e2892217c2d1059a1dfc16243f19996339a136c431086a283a02bc7c51efa0c3423885111dd20e2402b800f1ee202ac06187ba80df01bc717406b80d623d2132cbb70459076e2218307099215e41f8406b80d605b20adc4270cd905063e2830d1ee201be0ea800e80d722443f1815b08ea099403585bb1ee901ae136806f02b601ac13284a50b56) (ReplayFast.packedGroup 6 0xab41558aa70c3211444ce4211803e124401981f906ae16ec01884a314420acc108821511820d8c15282ac8947079c42d885d0a520acc64588b9042112465db807d0186230c3c843f389de04cc40443cd8b561c5c1e681330fc90f36498806b126a0ea63b6816c86e7072c03a42b5856616a20efc1d503a600d20e4c087072a3dfa0d9c36f02c70cb4302860d0bfe19c47bb82d502120dcc17a84cb0a922fc2059c1b3092207fc7ac400f86b6169400740a580be0164784400f8166046c0e484b903be10842d986f30d76003c05282e702c5029623983f3079a060a007c0b302360d6c0e480a50972077c21085b30de61aec37c8b5708e6033436b8c5f012e0ad40b182e707e6368400742b58a1e11cc2c28517056a18740b641df89d61caa0e4c4b903b201d44484163973605b2059c3a90166183c4d5850d08e612e45a2835b0392058c31384a309d6025c01185e50c42077c13c868489471dec00484a2839300cc0f981c90f1214ec270460f8a1a11cc2c284b90aea15f46d28b4506b61a240f9860f0c372f04270460f8a1a36942398b450d1207260118efb03b207222cfc5e90056167c52e8a6a8c1314446544373865a0dca2fec4471429167e52e882e8af70304130455b8036205a296c5a10b710e7e1cf839d1cc513f61d284e080df13f4239811b00dd149e37f8156879711ec1e5413d8b4e1afc09e80348a0b1f1419a833b1ce113f628984b303a6132204dc2e7013512fe028814b0e1112de74183cc896b16842c08731051104fe15e813f0511122e3c6876a89130bbc49b447f877610945b5441798f6254a178ca3f05e2296a206c47106fd102e663816c87d30234044822887bf2edc03e80530711047e5db8388814b029408f4019803200b418d8386876703342a3435b805601aa154c0530635029e23a80a71945058e17f86c0817711d438a818502262302015c3b302c600ac4c780bb00563ae41d940bb855200ac0b183b30176143431387971d16025c08d84a300121bda05dc16301760aa40b688a71146146c33d42a98766058c23a802b0236060c36b8629079a186c1f9842105ce367c0b6416b869213fa05dced30b6616bc2c783de80570ecc0b1802b017615942b98e8881770ecc0b1802b0152145405d85ab097205ac2f584031eda3354011416b815213fc205832b02d614b40ac8e8882d70d045c2415995a21a2c58640bb815211d40c28ed711fd00ae1d98163005602cc0b68861114502ce2868ea8805700ac0b688a301660abc05d88a6816700ac451816d026216cc33d851b114d01ce50880ce805700ac15780730a2e3a044534073876605640b1850d1d1600ac0d580b308ea0334039821b097213ac15484750a1a0d6a015c3b302c614340ac8efb019a01cc10d82cf02d6154c1d984750a1a00ac25c84eb09c20aa60fa80330f120c6c1bf416b8766303423f830502d617ac3c58b9919060aa461941598766058c03984b90e861e84162821b0a1a3a2c23a85ab059a1ac429d84eb0d021c5c0ac835b03ea00bc0198ed9063623bc1af435b8c7a26620acc35b09162164441870d089205e40ac421b82323ac20b1c3e9084201d40e583b318fe16bc37986bb097e0b9c6e8821b07d2058c1d784b487df00cc65d43e980ea0dc60e583e90b65086e1d984b906e201d41f08c3104aa086c16788c11e4d0dc603a81cb06e23b4c1f4c6f30d760f9e5a0816c87c3076403a43df8f4e10d421589a50dda26e21d9c7e30ff21f4476986f9076614543f986090fea0ecc28a81da879711f440842fb80620bea1d9c7e10b1e0dd40e5880686eb01d43f1437192aa12ec4a34321861a0fa20d6c46b0359068610181a0839312dc0e4430b87ee17f217fc3cb0b3d0bee016873c85f30904206429f84aa1dd2105c5bb07dd06861c7867282fb06140c480fd1181058e0be8942822f2d043f9409f875e254203ac09f00ea01844bb8947022e12ec4aa8f271d72058c4b188d912de086c1d78988822f027c3fc40ff91860b3a04fc09f00ea3b4c37986bb0d9e045c105816d17362d0402581a107b203fc4a18e670a3611ec1d88bd11da903fe76986f30d762e6c17386cf09522e4c07f826d8eb624c20d0ced30de61bc473f86cf0b1206844a1826984920a7c540420b80ea095428782cf055e3c6208bced30de605b410587e70d7605b45cd84a9022d082e76986f90a1e076e12a8d530c3907166a98e2c83430ebc0bec4bb12a1045e36787f501ff146c282409f80ea027c030893d01fe02f612a8f0a813f018449e806100ea027c05e80ff875e25ca05ec9011da61bc473f8255059e0abc76b87191dfa3f2423b89650e66256204fc0610fdd01d64538075013e22541d688930fa2110c1b84075817a01d204fc89500c2027c3e884731d72046c251865103061c340ac8443075a1c5a04fc061013e237c46584bb11a1027e0308073013e02f62c488970812225204fc8c5075e23741d684eb117d01d6030889c80e720ac3e5888e80c301cc07f806103b612bc05f851309ce027c64e82ff0b0601d446484cb03421f3c13d80970c4214ac77780991005027e03084af03b602fc28984e709c603fc6498f0900b209a441b8227013e098203ac5bb16760f2437d4061834207140ed8061060e1a8c08b40618342076c0e280ff00e6082c03081db0a26082c07f80730e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x101c0c780e3010603e42ed801504ce12b437582510cba198c13940b99baa02e40b38187028e368c0c78175087e00340a88cf101fa387c01f8421021a30040cc8f51124e17bc2f888330c0e069402a8dd3042e0574642836901de373409280830b3606bc71183790ab106be31982d706aa0d4c17a82f30ba212a41de8eb704ce2d9a0d2c1a51c3d061e05c815119e203f470f8187034b2e546aa4187833205e46e6818d02a233c401f81ae82eb02e40b3844902a237546788187025b127c71340b99c4a059c52280fd1c3e00340968b3f0172123c2258cf11ea217bc31983531c460e8445d8496825b389c712849d1ba903f6006805d1c4203f40ba8e25034a389c1fc812c834b05d40b380fd1c4a282c7108333124e07bc29686e682eb05d41b4816701fa37540a38da3031e054467880db089238843f4838f05c2101471381b70f760b7416f82db08b6388c22588830b62069431984970d1a0e941db8e291a0e28720dbce2101b611242778931098a13946fe90590bde17c47b48f211f3206dc7118a1b0b9235520dbc1c9184a148c29f8e2882eb0544678816701fa375406d81471b4611242108e2100ba0b9c0868bff18023cb418a82d305b6388c04383950fd20b842028407080213bc39d83e30d2a1a940ba85b51bfa1f0c01e905904c617bc2f8855f1e4218cc0db866f002a12ac07c845506b103f671083f7042a0544678814701fa3752096c927066e04b20b3c21503c60da40b341e387d6387c0cc83d902a233c401f8f510be2181c2858e2083330cec0a88cf082cf38841f58e1f07b2003419682d50236054410b8cf11aaa00fc7a8836f184217c2096c07d19e1041606c816681630dbc194400d801a0382040c191031e38740828da2801b194c1fb800d1c3e02046788f510bde3c840968e20810338840068e1f01ce3554022836f07ee04b433b8f9903c5003610883f7033238942098da3001a33c40c38dd4801b388404080d101d60d0c70c8dd5031e003411a80b0830f061c710421583323892108c38f1c4107fe5ff8c010b8d07e62508e2483df0ff40a18da283c7039c6aa80d1012906662508dd4816302c4714418787ee104c07ec2e11b4503860b28e2681030204712809386663882040c32b01a21fa471080eb01ce0e3c1968e191aaa375470f808101263e640588e29046a0602058c0eb1c320e3c6ea80e71aaa020404985fb01c238743198f990162059471380fd1c4616c42258bf881fb03ac70c8dd501ce355404080d117fe300407e8e17045e0606343818f02ef052c6d14165893e375207ec0c51382135c5e440b181860da41b68e0f1c45024e02980b106d20db471182db01260c5c1f58d7c81631f240a88d7c81470604412408d81520c7a027c5831c01010e1ea8f050069009e21287be801316fc28980270012131410e83888013009c80380230d7a1b1c2dd85770ae615ac2ba83690a26078c18182fd0f9e35cc1a88357001208b415d86850086336c332853503321eca004d00706ae02342dd83690012028c10c80970a560d9c1c680e503fe08c402785350d42147429882d9046e06643a4404f8a2e152c25e855702ca21e2013c573062216ec0118513004e08ac05881770012206404b868506c614ac1a881ef041a0abc0c381b5071a322c280823b078d009e2df8513098a0e2405180231f26009c2bb856b0a26013c16780fd041a2edc031828b09ce13c4279821500d614ba07ec0231f26144c01380a3009e0b3c2df84c506fe03f40fc8211042b15dc2b58bb70516139c27884f300d614fc05b8c8a842335cc1d3836283f31214031853481fb3e4c28f84c50d7a1b1c07e851706ce312c5d78c470a7a310c03182d5065a370c5fe867f0a71013e2df84c506fe3e4c35e86c703f20a8c2eb86370422312c5d7804f188e2ff426880e3043d08461518f930d7a03f47cf820d02920b443f1420d85ee0d3a0fcc5bb1da103f626286bd0d8e0da407e8bb70656180207ec6ad0c01009e28985bf098a16ec066802700621e241bf40278316144c2df84c5070e008c35e86c70b7615ac2ba836903be009c7c987e305a20b3c41882af057a06ac20f80030656139c27884f3171a14bc4e385af0de239fc28c860118ad009e26285bf0a260e22011c80f004611d42c180a90a2623f439380fd04361bd401384c88047023c01141e38b0613242de857e83af16642c889ca82eb131418a40af88c61f02009c0af02e900161ce84d108c2078c00980051eae0c92042c0850df9022e3508089011506e6225848e80ff1e140eb4003803e00c401680330b7601fc24881f9042215240fa8357055a025c29586850582230c7d182151182021c1b383630f623cc40dc83ef0bc6000c35087930a623d347d083971e35000e1b1853507821314277864d090e04cc1068003053d08460fc801f092200c401982110f2a0a92108c2ab03f2007c248803100660e6410886848733007c24882ab06ae14d411f81f900660d9c156852b042a0e641b1834f1f4206e428082f7078d0ab600f803100660842155c03303e90a9604b82118dba1ab20fcc01f092200cc0fc81f50b7608443ca8ebb10423b4404b42118ae615ac29a84e1094907e61e6801f092216ec018803307e61cdc27481f906ae08444cf8851134626944d085290b2214d42a99011042a0d9c76d836303fe) (ReplayFast.packedGroup 6 0x1d841e184791af6009c61b41978106021c22c8e7b0f4906363c085810e82061e606871e8303406c116417b8fee0d6c3f7417784aa13fa0bac0b90fc505ce21e85f282cf16541858a7682cb06cc36d415d83761a4a093c47d024d047614d811c82830134248412d86c20a1208ec6e50b7103ce35082ce810317ac21580f280af11c417f8057061a144408e8383010103ce21a892701e61de40a040f381e60d6c4ac40f3884204b414a815d028211cc079899482bb046c0a0c42b0fd504b62158912824f11e440d4125893e36da088c2970c41043e15985cc820b11d40c18715176e33942fe843f0e1903de2b680f6820716345ce40e19efa038207ec79b07c902c601d898680ff158c35e85bd0b7e330c03f822116fa068c2dd8fdb03ba02c468540f9884e0cba07bc56506250116022810481eb16ec001836481e712dc0c140e188e2050206cc36906e9034e1b98b40819f2eac3a78226817313bc22e40b180123dd2057c69d1a0902ae6ab870b0919025658e802117d9023623a8515011902164d783af139100ee451808513123b4c3788e7f007638b44b5408593123b4c3798697012a02144a8803b0816139c49884330f1e0bac4a180230fe900ee04289510862025401d8061114616cc37986cf0efa074c0ea83d502da16ec2c185ab0fea0a040ef898903fa257c05584771d9a0d2c691897b09ce0bec46d8f7a815702144a884310b661bc473f816d0076250c04a89f9075a02ac4bd40ad88da14442dd89f4812b02144a8843112e612ec2d989430de61b3c04a80ad05ce05b425488a30a121fd2056c08512a210c41da8972812b02144a8843106e225ca042c7f5131202144b980950076250c70383ad081602ae2738930810b021404aceb912bd021601d8943010a0b9c176826c810b163457b816c80771fd401d898881030e240558d03081901062c688d506963a9a01dced30de61b3c35d858902da00ec4b983db114500ee01188a2802b097c16840118b16075a003cdd5093e001c0fc400d836a0f02003ce27015e001c00887e9176e3552003c0151afa389c05c8cf10076036c03885f90c1a17bc4198f69012a01047118e21072a021c0088d5500b200346d180f1031e049431d800703560ac470e400d9c4e02540088d5500b2022405780b1124e38840208e23072a0b6400a8d7d017233c401d80db00e217bc79083250b2e17e43068f690842021c0068bff180206a4003818d010206446e68e1d02061c3435082871c521ad426680350362174407a80f70d6e0f12003c0890082388c1ca82d91e420c94043800d0c76001c0678e19074a38a404285231c2e02b41db40b9812a02bc0068f8a812b01047118e21072a0b640588e1f012a1a3c2f880b9064a021c7a880e3039e33c40c085490996148c55d40b9816219dc04ac0411c462c1c04a40b19c4201047118015016235f2057ce210082388c00a8d7d06560d0405780b187ee104c39680b11b4502be70f80411c460d1c6788f510bde18cc04ac1b906a5024e3b2848e808302540208dd501260e8409640939baa024c70f8215002a35f407080af07ee104c7108da3071e0cb437480b19d360b8a057c0af19e21f540708015037e060c237887a815f02bc0708dd5002a35f40df86151b9902be0498e1f065a3882056c3691615028e196838f0b9e1014311867f0dd1024e049809580223552049c215068201640068377015a071c16d8c01062e09ec0bd404186f60de40ff4011802a35f400880f11b4603cc6e68091014500460588e25012600443458cf0802300440588e2501a600546be8041012a0da405c81110c2605cc057849b1c4d02be16d80151afa02bc07e40b9812a0da4008805301a60b6c1ec8345062d025600880b11c4a034c04980d9002a35f402080950bfe185c08883d908460d1405c892681a702c4712801101b200546be8041001a388c1b680950bfe185c08880d319e203e41958f8a81f300546be80411c4a388c21187391c41034e19f80d2816302c467887e90d1502c600880151afa0d0c6ea80b11c4603e4047812701b2127c71383a1037e373408783ad02770ebc498410f802a35f4020800d012a065c3ab8e1c81630364020836d012a17fc30b810e802300546be80411c3e2e5436d8cf10bfe185c00883390161004670f86db0bfe185c5ca8cf1002a35f402080110163389408780151afa03c40bb40118db617fc30b80d907ba1b4c00880b0824f049c10a4105871e0412093ce210a9200546be8041071e049c70f810586de0cb40824127824e00341a18f8a824f00546be804119e22e5470f87e90072034c2f7836906da05cc71180f902ca389c0df80fd978a3734225871d1ba903e61a080f919e210e405c40f99c420fdc07c8da30826038207cc2e11ba902e650d8d5501f20b6c710838f07ee014c18b8369042a00546be814b1baa368c3e4818f017217ea07cc2db07ee388400a8d7d06560ccc3f48e2500a60c6421c83171aaa37540a583690f92368c2ff8f5f05c5034e01c80d30e3503be2f58416802b005410a40b99e4220cc1918011024d005671080b906820052003c00d000e08cc71486a11c3900560a38da31baa054467882e1080a389c1c780e3017210f40068e1f007e3d4416a83310bde17c47b48833172a355400a8dcd02f204ec0df8dd30142085a00ac2e10802)) (q (ReplayFast.packedGroup 6 0x9f413c8039169a2f7c7b4818f0421051644880670b02160c27b8fe90aca15842a184e0826f16042c280ee8227170c2b382cd0356068c0898c7082570a5408582530e960b32089c46700e1024e2c0891e80e3160c2c0859e802b024c09c801480d3160c3ae86ef03b100560348093022600542b08569051e0b1c7a54069812604e400a80930226159c5a7806900e20a5455e40718b86160c2c08819068e05dc27f8bb7114a3b041f040698226024c2c185810ace01a4038829502e6055c5ed81771ff901c6038809302260a545d840718126044c038829516b901c606d803d0a9e11dc049811304de0fdc2c185690b02063c0958e990bea01c41958177114a229c66089bc821716044524093828e0b2c049877f1c222a942c18093028a051c089801507ee16042c2856702162294447802b0b123b4c46686f11d9239fc1958ce108ee3af42f084310d660adc15c8393193e1d4c5684095812a2f6a085c5830b0210f427f4093802a095c08583f70ace168c21e80928217095c0d982cb028e160c2c085c1087a04dc0fa840302d6042c05487f684af044c2c1858102ed08562e185c107bd06ce08985830b0205dc08981b300ea0b2c00a8147005605142c18567087a04dc6708bab08ee182c64c881d0a36207a0d9c1130056051400a85830aca1d3c67d85171d020acc480414582260514015858312ed04de08980150aca15842b38137036505162c0898a812b0fdc2c185810ace13fc2d1843d028a02520f4c5830056237a0a3c0150aca019c2758553028e07a467d42138b86160c2c288cd04260b243e842138b0625920f4c113058e02642c1858503ea14cc00e8033063620340acc88f0566229a0a3c01509d602642a985650ac213846328533066a2af2089c14702260b020a3c5810226050614e8c5d0b0602de05b835b04ad044e089875f0af5044e08980671d42199c5528567002a04e42d181410ace3a8433385610fa21a0c0a9841a828302643178abc8227159c0b98ec8802b160c2c084f7002a0fdc2c185610b02159c27d83470836024e0a181490331005603380150126160445280670056044a08cc58303b231b45f68c1315a232d406f8393058e223c10088a7007a08fc10a82b91905044e2c1889c802b024c00a80670b0616040ec829d1f4a001c5ed82011075024e00a80670ad2275c3e382951e2100560498015087a02ae2c1858109f5024e2b0856703ee03ac00e807d03f604e4109401580ce07ec00a8af2806b046408980670fb2170c2b085c10ace3e0c3808fe91f2e07cc01a80ab02a605140f4813b013205641a486dd0126320209dc32b1d9102ae2b08569051a2af457e81470d160cfc636409984ee0264486829b09d22cdc493893508fa3b7c055848f18e604ec23a87e4827709ec36a8276815709dc13d8581181a1f9204cc92d0fca02ac04c88930276309c486413b853209da055c4cb112613e40118ede8133132c04c853f094a02ac0a08534815709ec13b8ce9013204ec4914099926a09ec13b882d0156267423d827704f6224c41680ab133a24d40b68529099613bc49584a703f616445c78707069a02646dc899a815724d40b6852904ee224c41e84ef125609ec41681e70cfa02ac12a847b13a509ee44982770b7a17144df85151dbd09de49a87e504ee24cc1ad80870de61aec0b68b9b05ce1624367889307b6248c0d787ab12621dec2ba81cc84ef1f94449892b004624340708ede81370ef423d809b1fe1099e13387b684e7245c136c9110976243a133c3ab10a9098e40a883c84bf0ec43f241ad8b26228a0b7c22100e904b623583c90bc622ac096816f035908ee1e48583181a131c3bd40f58c4219ac07a4127824e0f2c40941dd833a07720fec155097d069e070817482c324240f3884c81c3095478580e0823f2edc12640f9995e151a070c51304aa155c27183b3058a23fa037c4c500dd005614a88908013139c11d8e35095e005404386f11cfe3df42388511061a047c2c98c9d1ee2008c070800906420fd40a9835d02da255c2478e0d1cba343419d8934802b139c2d584af034e138c0fe80f9002a0b4207cc4e70b56112427181fd02c2043401d8bad076203e449241fd852a069e0d384e709c62244011803b07621ff20d3c0870de61a5c0d381fd0477138c01d41fd84760ebc0fe893684770ebc49c41a792c625544a38e450ab9021e0438545047604e414a85b3084216bc2c585871da616ac4f287a9169e33bc31283cf07a205c42078beb03e63a5c03c81a684a30f442f9423b9da62482080c5830201009e0138cf88473009c3344237804e1b4210fc0270d91086601382f8842f009c11c4215804e3d1a108c0270cc507fe0138b0e83f3009c30041ef804e370a023c027008d078e013879883bb009c85141d7804e18ea0e7c0271efd07260138ee28333066463641c7874a00920dfc153082106de27b808309f1005627f80eb1f16174c05f8014836b27dc3ce89e6836710f437784fd19c106be13b82ed09110696222811c83330084596419783021a9a0c6d00f00ed04b62f188ab0259061e30480608107111c08e4027804e020c61d4087810216ca041c0830de606343b740838b061bcc3a0865f0106021c3c38457030e1da20c6c6cf117a05b2013c755031a1e043b4811d088a111c59b81970d52192c34c87670eb2) (ReplayFast.packedGroup 6 0x2c0ec800d09ba005426585830b0213fc195803f194a325c5f98109143200d201fc581007d002e00685810016012e26e8ad9007f152c058400b801a160c2c0803f09ba13fc652832b0a96212c1028c6517ca012c0ae8fff001632345828c7d16d20dbc0cd81f8807f137400684cb0b06160427f832b00aa016c64b803f021219dc33f8f990bf21b6c01a8b1302ba2fca02dc38f01be0034265805b0662318202dc0050b82033c1c7827904fa016c1988b6480b70e3c0a3854b046a066c10c81f9043e08dc20e8c9506d20b4c72b8c8e80ab00142e0804b045a089c094805517e632b401e8035143241ca02acbab046a152c425820517d22f6c20e85df04fa2f7c0cd8b4c801b132c00285c11572137406f8c4918b20cd402d805d15f200341138bab187a177c13e8c4116b209040cd8237083a0154622400d800a132c55c8c4909ba316402e8af901be016c5eb8e4f0db231140948c4d20e61e8c33b8c1f1f22003202ec00501be016c19a85810b8202441168891114a01d41b480c680b700142c18581009617640ae8c45006e059457c405582523132025c05f0bb100d610280ca802f00146248c7d05222c1200ac017158a012c556400b800a160c2e081bb04fa2eac3b181d8800b00142c1858109fe019c00580eb042a024c12d400b8016001404c80150b02161401a833f0892327a01ac005004f0cd404c4017807e00f45f1400b800a160404c80150b0a2b24199844915a1001616580150b0616042c28035000a002c14a82cd17621eb41578527021a009c02a801700ea1b3200bc29506560da400b83470682038c6328abd0e8a318202ac00b006a0a5400282cd0f5a149c01382bd17620cac00a85c30b82015402d8075002e04dc1a38341093e05ac1bf8c710742167202dc00b006a0a545d88005059a1eb45ae818f0a4e09bc19580150b86160c2b285c10ace04ac0858067036e132c26e81f318ea3194355839b080a31b463883410742123c1bf82e500861dca02ac0270b8616042c285c1003a015402e807903ee19d41c48afd18c22af426584eb18ca31d403a882705e203542928330804f016c2ec400b800a00542c0858517561d3c005802712a625840b680ef07761a6c47d88a50c1616043fb4027813a002e0058243000a078400a8629010216b437c8643040e082401e8035005607d40d8832b01be41642f8860303a1002e00281fb09d600d400a82431096002c314858300561b8c440851b10f9002e2c0884c800b009c00580350656160c0db80670aa607640348295000901a601a800b004e160c0db806703b2154c1958069000b2af40038c6518ea2f6c100800480d30054005858101fa00d401385c30b0606dc034858510da108403381d904b217040a9810b005616b403a86f30d2e197c453821300e60c143e840698b0606dc0338553002a005c09b8118804f002c01a80150b060d1c0db8067002e009c2c18035001606dc0338347002a160406d88a7026e22940c98bc2804f160c2c2810b18da00ac3eb4017852a04dc636400b806a00542b285610ad2002c1668017068e13840e38027051e31b46328c7102860fe40cc4027802a0b340e385650ac215a42b3811318e2140c1058070802f002c2658035065600542e185830b0216142e080170182030c06880e904a601a401380fb10da0e24049c3e10215009e1378007157a07b45ed4017802a002c01a82cd0996005c3c9838b1f5a16042c2886d17622af46308c6501c60cc200bc2cd0aca158427081c717622af46328b5d0f5e31c2005c00b031600d416384cb002a036c049814506560d243c5814d002e2aa45dc8bbd01be126200bc02715922cd45b48c0b18fa09c400b402781c60e3c0a38027180e0cc4558414795820cc463c4027871e038c11e802703de17bc33f8109064a417c5624145865616042c2886d15a22f0c6098c83193e037c11e838f03de075c33f85ef0639036e01a82c702920d1c0a7809301b32dbc5e18c131906327c59e827101c608f41c78238801700d41638295002a15942b085690ace002c0a48347154a053c27083a3074a082c1fd8071178e305c6438cb116e608f41ff400b806a0a542758015048615942b0809309c2145c00586290b5a1bcc34b80d90dde07a4705803a81b300ac2c285650ac2138426585830ad2159c1c583a3074a082c038820f178e2b54650896f1496036c1988ff08017002c04ec5810b0625d2005c035058e0a5419580150aca15842b485810ace138400588a50dde0e2c1d183a5041601c45e38c1715aa321c0c88216801715942b084e10a2e00d4163829509d6005412185690b02159c0b3809d0c8e153417386e10dbe0d2435d8e7f0f162d0406c83a3074a082c0058a9481b3160437786830fb902762c080b08127005409b403989c206da01ac1450b020cac2e185830b0a17040a387d909ee0984448870109ba034420180350072176404e8273012500d62c0858309ee17044488701080607cc3ec80150b0a072c09b822b006a036443681b302ee2bf20d9c26f18ee09f40a98b2f176a2b0400b8b6082ef2af439f8c6081b3320c2ef8c6c806b00540e58581055e00d406c87f682d7170c2c085850b820da40b540d98b8616042c285c101b20dd40b5c38910da2c340638ad0806b170c01a8188828f019c448403997422f6c5568aed17e6))) (q (q (ReplayFast.packedGroup 6 0xdc00682950a2e11dc64c8920806f002c03d800d0292055400285810caa30a4079402180660264010800d001600142c1858102aa314427d8bb71ec2132c26e8b0d17da02cc6094021885a0082019c00d0016052400b800d00662cf400c84770b0a145c2b085671932106c3bb4017802e003201ac14f167900ce0a7800a80330034635801782aa002a006c00d002b002c1a38fac801b319404c800d065a3182006c00b0b86160c2c285c100a60c5418d82db176e0e12005c015001606ac1628567006605cc006400b800a00646208017180608c456080dd007a0034195800b0a92063412740198066005c2b487c7000a0b3c00c4033801600142e08557002a071c00a800b000a170400b85610ad216043e982cf03520a4c0a040198b06160405b4017801a005423b800b000a17042ab84eb0cf2145c59882270b02229464c88a6801b003404c833f001a02641998ac8801b005c5648099001a0cb4562400d802e2b4400687351541003605585830b0a0c5400b800d00321924002800b006a13740ca400d8996160c2c280051572002c2e080590252155c18d8acd09ba00341c683ef15622ab40338046803316142c1831506d2005c3248a99000a2ae400585490b822ab411680d7046208bc55887a31569005e04c8017067602642c18585062a00da00bc099002e0cec01b8098802f009c64f8005189216142c185c10b86006400a800b0b02155c22483f708262da400b8385193601641c6831b006619d460581e3031e2ef200bc585001600142e085571892026400a858305b604a46ba8f6f01da1a841028016807b001460182031881005600a803d16e6127c5a4403d98d60534638849f176100de646833515890056091854f1902002c00285c10aae160c00a81d90cf200dc01e858112c100f62c189590246145c01e88cf06b6021c00285c10df21874538403d8ac215a4157829306b500de002800b0b82155c00a86791902145c2a485810b0a00dc56a8c551942305c1188335071e080c0d086590096133c01e855110d1012e2c185850b1a16b437986bb193221ac0f58880806f0674202800b0a9200146248ac9181600341c882310406072200acc81001600142e085570a2e160400a8037006a137459882270096229445381e5080a31241028ac880972fbc2028be4806f160442680050b82155c28b8123006e00f42c284530b5a1be430f804b10ce21ac25381e5080a134a025c005024600dc22985c10aae145c01e815b00960dd400284530b5a1bcc34b85c10aae145c2e18581100a3a8c17380f90141012e00285c10aae145c2c0880500ca381c431403d8b06160401e4037800a17042ab85170b06160427584dd013200dc01ec87f1c0e220201bc5810b0a00dc434847f111100de2b085690b0a0d6c14982af119e21ac081888a802b002c00285c10aae160c2c08585002a13ac26e8099006a21bc439886510e221d41778e14802b210c00285c1006a2cc41138898801b001406f80e51571002e00580050b0616047b284cb002a00dc0068ab9183e2fec06f80550e8d003601b80151eca002c006803d0095015679985ef00aa01da01ec0df027602642e080050b0607643b181b1003a08a41f78c31099601dc2f78f331eb200f2025c0150b8200142c1800d03b21d8c0d882290b0200dc7b284cb00162ac47ac864109fe19fc195804a806f00547b284cb0016160c2c08035006e016c55e8ab509fe017456482e701ca0e3c08483491eee05342a08aa100cf063c554405d958a0d0420a8ad080b71704002858303b21d8c00e822907de30c42c080df040613fc01ec32b099600f46038f510bde3c840848c0a807b160c2c2812902d2302c60780a920e6048433f803d164100de00a85c1000a160c005803503b21d8c00e822907de30c47b284cb0b02161455c80df09fe0cac01b8c45189204a40b48c4d015241cc090867f165200f62fc8cfc806f132c0028499189100560028015037a404c414805f006e2ae457c8b95188900de01e8015037a20a402f9013001600dc1018af1172a301a01bc015202603940de882900be00dc2c0805c807b005480981bd1052017c01b8f650016160401e80e500b6017654c8ac50db60dbc0b18ac880b7132c02d8c070342323202dc4cb00da17bc2f88f211f32042436d8b04807b001455c8af9188a04bc0364015800a00345eb800b17f62ae406f8581006a160c27f832b101617c43018b14801b160400580351eca132c00285830b82005401e8ab11eb6190427f800d0cfe0cac116804b959230940848634807b3d942c0800b006a005426580050b06170406f803d09fe0034195822d1816202c2f78f2120e604246078129180d00f67b2800b006a005401e84cb1eb63ccc2f7813b09b50056265800b002900d601a804b155a080c5e7404b840a0efa01ac00515722f5c1008bfa801b3d9426585830b0213fc195800b000a212c0068ab917ae2fec06f81ed101622942c785ef0dc63ccc5f0400d8996152c0068015955a2f3c0d08be4801b03942c088a5114e3a0464c82330722067c0238ab1007a07fa005c5830b0213dc0068581009604ec005800d006a005202ac32b09fd00d626e80990b02160c0ec84cb068200d42a58bf3196a081401e88a500aa3294213885280ab16144204035909608145f680950b02161434840158b06) (ReplayFast.packedGroup 6 0x21c37c85e7075e15344a38521127d01ee01e84e701320ec4035803a80ef01dc03cc3af128d01de2c48481081616241d886e31932381c12382450906399439481ce80e725444aa83af104601c6283893e80df229c451889f0a0e05b2035c05b007a038405c87d080b7016c0ba803c80b700f4448891d0fc6008c555404f809e02b401e404f88d616ec01e8f75007a16ac0278713187e0c1c0d6404f807a04b4030403d807a003c3f7403d82da00f400785ab01620ebc02d403d80de013c05e803c809f143c007806b04aa013c00a82cf12ee0abc330406f801e227201ec00f122d00662d58019007a1f34389884b00de010400b406f807a00642d587cd0e2612c4425403d801e211200cc00f108a00f441f8019075e212a00cc84f0ff63afc3788e7f0f9a20ec00c882a807b1f34011882a805713c401e400f86b6021c37986bb00de003c0388374801f05b41ad80870de61aec015800f17262e6c762809880e3072c08b402b80e201cc015407580720732007c00f06b501c6037890e801f01c400780870de239fc37986cf00de01cc03a85890812276c13489dc80eb01cc500807300de021c37986bb097206d45cd407382da021c37986bb00de034a038c07100de24da038c09f001f01bc13680bd001d01be1ad80870df2003c28a816d00de076c1ad816d001e145401d815f010e05b400786f30d762e6c17383e703961b3c25485090ff101be1ad80870de61aec1f381cb0d9e05b400784a917360b9c28487e2801f22844538071002a224401580870de601bc3788e7f0cbe1f4471686611ad60a84007870f112d01c603788910056021c37986bb1682072c03a850d009e1f42037c8910056021c3788e7f0de61b3c35d803b114212a45a081cb00ea229c2c4851b1cce09245408ed508ee0a9c1a585d50772113479d8014809b0054236804c80db11d4026406984de1ee44ef406584d6342201cc5bb0b7e0054037803900ca3c2c16782d11f463b5c5f5887b0306053c249403980de01c40548039069e01b424f8530807301bc0388bb70b7e00e40c1814f0106054479381430ad615d4637841b01dd00e60378071015209542b985bd0aea22dc3158073176e020c3a8830900720a545ee8c8900d2318a01cccc30ae615ac0fa8ed7012e335401c40738c5622dc2dd856b0aea01b40ab8531052a0a6c0b780f5083217a2038c5bf0b7a3c24661818480df16fc03785bf0b763c2c1678fa30e9e05f45f580a9043a21ec038834f041a0d9c298852b1f423f0c58d903280e316fc1678f0b05a2053c481406f844201fc0c2406d8b763a1c2324069839601d447d897480cf1434026405d8a1e013a02dc93d113a1fbc02d82431cee25da02dc0a90a2a060411680a718621912023c4d909be011a02cce5d1cb2113c6e7405786be0d2404c4005800a09d202ac0050279014e002824a809f0014606404b800a3a22023c0050afd010602083011c06010422085750ffe14543e840418dda0f4c00a8e8f00960104023404b9d1e1fda023ce8f008e05ea020c0410fd5011e180875b0fa2110c180875b009611c41f682ff01921e7c28a804706fe0d243c4814f028603340b8804f184e0b0a027c1b70585011e002830108861e7c2388515070e04541f6857d0af215d42b781f30c360dfa01ac0050b762fd2009c047006a01442e9801300fa013c39087e2809f16ac07f829c80970c3c02b4035808e00d4262804a809b00142e3404b8132012c21c835e809700f404c804b091e14141d881c0809702641c181bf04fd004e01a804700261a8c0374013809611cc023803502361e140c188ab0476004a025c04b0069011e01a8061008e012e011803d0359011e04c83b1007a1fd201fc46d002900f601a803d0b5604cc3e8403d834e00d61ad8917005602646cb800512ee3b4c3788e7f113a095428781c5002a16ec2e3846d075a24f200cc00504aa143c0e28c0d002b245400a801900430eb404c4015806a24ec00a87ed0042006414d8703020a02ec21781790e4d00de2088098806b005414d8c27113500863f68015003224540198021009e13bc0f840218032026401080150fda245401984cb09f236e41d6893a8043005401084e912cd0086010896a80670a5c08e8111009a17941664021802e006600a80190876047448a4019802a13cc00c896f002a020c27a89e909da215c4f9847d0bee27ba00cc015010627b200bc3b10131005648a889b002e25b400a802b017a25aa00ac965002a226a00bc96d075225ba00ac96d12de00543f6802301c2005c51a8507100228ca00bc3af002b03844b5400d85de0262005c4e7013100160028017084215842b38032800b001400581490029001600680050b82006200bc00d000a17042ab800d002e32d4002803f18a100662ab8ec8801b002c0068021029205540a78019068a0fec01b803516de324465880f1014500de6408019801600342e080190b0607640288829029e00140c0814901ce1d7403180210ac215a43508293006d0066006800b02aa00f47a78019007a1e0c0868021001a002c00285810b820d1464f8c91114a08b4073814917862dbc0c780f1014632c435080d909ba17b201ec00d007a00d60058155006900f6006833d001500ce20d81368043002c00285c10066099401040339ec2002a010c10b00330064019810d0042)) (q (ReplayFast.packedGroup 6 0x402b8055176e054438a80328003015c02a8edf002a01e402b8055011a2edc001814b1f1601f400e81f7000e01d40a8826f0a9202040c580010a6e038c011855300820e7c11f82390249005601d805700aa2edc001814b01ee01e47c5807d003a00c403981f7051e103c00f808d00ea054400d85c5031213e4083850f0e5e00543de80588063015c02a8091099202fc28880308077015c02a8003008a00ec0a5807d00c601e4144403b8086015c02a803a808b017c02880208087000c02b83ef00e61d7400780550036010a017c1f71809008602b8055006d004e02580828007000c008806b00ae015400b400380ae015400980210122015c001801b0629000e0018036804301140fd80068027004c0198475000600ba009c0130066000c0fd86210096001c038805b02b202ba001c057003600cc02a815100d202445db8715062a0084038800280d32edc0fd80070e2a01160108017109628ec0f389ac806300840224003800600c2022c017118d00066c68001008a362a033c2e9006d00c672980311ca9015e03b8056805f188403340238a8e155a001c003010a26ba004c02f0046009c00440298c9e00a43dd402b8a1a144427c400980560022017c02f0011000e0018068812313bc004408d80063b3a045c0031fd1021e25a8008810b000c3dc408380062242040c003058501fe00187d880f7000c333407980063c3203bc6e5001101d60018ec280e71684004407180060b02037c003123101ae001891c80cb000c48b40618006248202ec00311e9016e001825c80af16e40044055888e0022027c4f30011012614c8008804b000c41d401b888a002200ac01500360e8401240438c9200da01dc4c5006d00e621f80088067000c3f1402989820402001c0090106000c76f80090536000c0108c271129004e00b884a801b06bc05a40038006015400b4003801201540068013000600cc01440038012003410d870300aa004c23a8003005336e4451400380120a6c08e85bd0006179401d40138072012a006c0090106005c3e8800d002625cc2aa80088027002427787f4801b002402a8057001a047421080290fa215640b68e9f002500a6004829b00aa015c0068049007e06e402180291cb9010e02a804f0972010c324837d049a1f4202bc04f0012010c14d8c27112d01560418008809f002404180170012010c024811d0842257c4a883bb001a1a6c0b64049966e0022021c1a5001100ee00486d51f462c0c01d8013111a124a020ce5f0062399201ec4e5001100ee0d18b6c806b13b4004402988f211ec4b14009801200a2017c3f1005e338a005c3150c920df418a85151e12002c7c34031865a0262017c3330131008e19f8098802b119c00a401b88d2005200cc45f0029004e2dd801480170074052400584460012004c009001602c2004c013002a0064004816c80270ebc01a801a801318b400d80090046004a004c0090c5a006c04680128057379c2db8df4801700ac005802880230044274802880230044274800a802313a4015400b84aa004c168850f00223c2c16780cf01c200ec01c804b062a017400580990aae10a402b808b0892054c0a683f70916177478a86af0e4a141407880e5046205fc0ee400b81c2143c005811e802305b46c384eb04aa0b4414a80e10012145c287802f1e6a1b14008803109a900ee03a8012801300244ba403180120582017c00912f900ae004891e80530024452401b8012251200cc0091315004e00487f6801f018c0fe400b976e174c0cb4009801600f4009800f0a8a0022009c00b009e00f400580130b561c4c00a800f007a004c04386f11cfe0064011801a8033229c2058e2c8027004c005803d086e004c01e8019015a018200cc00b007a02b409640138ff21f44007800b00b600f40708545024e102c64c400f8016016c01e801900260104007802901c200ea014c03d0016004c3bc800f007a002c00984f10051003e01e800b09ce004a005c03d005616ac02d80e10162002c007402b8056003c01e800b8762002a015c03d001e138c451400f801e00f4017803100563b8437888e111ce39fc471851b021e22b2018c02f008600f401187f0805f010c007805b007a006401780e100461fd401887f2805f00ac77086f10cb6012401788b1056a23c2024c8e911da1ed44574043801e00f400c802b007716ac058816d075e24fc2838611010900c62838611121500be28386388053229c44f87f30a0e1f6a007c03d00d6003c2d580b102da1fe428387f109ce097a007c05b052a003a00dc5ab016205b41d78071128d003e00784210102006c1e785f2803700f4007801b189e01840ea8130803700f4007802901021084128801a805310d404c84b3030e074c098401b801e020401e84350132139c00d805b03ee3a5c09f84950272169c2b8828e803700bc032400f80d6016c01e806f001e09ac018801b005200bc2dd846f14720a041eb80430742008c55f8055092e1dfc3b8400f80de01ac04386f30d2e00f400a807b00ee008c01d80730cae3fc4024800f00f101de00a80870de6197c34b803d112e229c45580610a22026a037c06b007a006403d807700dd003e04386f30d2e3fc41de86f11cfe197c007803b0d7211ec1b58e0d04cd01de29f80870de239fc289802300c200ec03f824307d2077c169807680ff) (q (ReplayFast.packedGroup 4 0x1c000806f00220014035400180ca0094001800100ba172c36581c30569001e048806b009e005a002c035002d000e294816c8003012400387cd000601cc004874d0002015c02a8005007a00e400d80070022019c01081570c9204d4602808b00190026000800300ae0154002803d0072006c003862100e600842ad83150fa20ba428a800b02ae0a0c004804700a606e400c400d892e0022003c05700aa001401b805700aa0014000801b007a18840098314800b000402b8007006a00f400d814b02a22edc38a82bf001a0012003c05700aa000401e80570036001c0168089011e0aa438883810e45001e0008011001e01fc12f8006801f000c039805707de003a003c00100222edc02b814b1146001c112400180ae00e40004007800601cc80380c5051d0016001826f1b62362c6b188351bc9000602b8007000604d402a80010c4200ec00d8037003a00540dc80050122130c045804d003d00161d0831509f200ac01f87d3070a001403d401f80ae006c02a8c93005e098a00ec003000e04d424b80158002002602b8055001200540138326802b127c731400780ae01540008007006e015c02a801b062a024476f400780ae015400080370006015c02a80010056188400d807302ae01b401440018006015c0a5807300020a342bb80868003) (ReplayFast.packedGroup 0 0xc2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33563 : (runProg 6 (evenMask 217) (s33563,get4 s33563 0) p33563).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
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
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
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
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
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
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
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
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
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
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h3 h28 h29 h30 h40 h48 h64 h76 h80 h84 h87 h90 h93 h99 h104 h116 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u112 := (R u48 Z2454 48)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u32 := (R u62 (R u30 (R u29 Z1504 29) 30) 62)
  have u26 := (R u62 (R u30 (R u29 Z1507 29) 30) 62)
  have u22 := (R u62 (R u30 (R u29 Z1509 29) 30) 62)
  have u14 := (R u62 (R u30 (R u29 Z1510 29) 30) 62)
  have good : Claims4 f s33563 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4986 u14 14) u32 32),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z973,(R (R (R Z5649 u32 32) u117 117) u127 127),Z973,Z973⟩,⟨Z2204,(R Z6412 u28 28),Z2204,Z2204⟩,⟨Z3376,(R Z7512 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5182 u84 84) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1379,(R Z5832 u117 117),Z1379,Z1379⟩,⟨(R u48 Z2409 48),Z6580,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3661⟩,⟨⟨(R u65 Z422 65),(R (R Z5321 u26 26) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1749,Z6068,Z1749,Z1749⟩,⟨Z2735,(R Z6832 u99 99),Z2735,Z2735⟩,Z3875⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R (R (R Z5412 u26 26) u90 90) u117 117),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R Z1972 u104 104),Z6240,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7107,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4307 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z5047 u14 14) u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1114,(R Z5701 u127 127),Z1114,Z1114⟩,⟨Z2242,Z6452,Z2242,Z2242⟩,⟨Z3428,(R (R Z7590 u28 28) u99 99),Z3428,Z3428⟩⟩,⟨⟨Z288,(R (R (R (R Z5204 u22 22) u26 26) u90 90) u117 117),Z288,Z288⟩,⟨(R u30 (R u29 Z1450 29) 30),Z5962,(R u30 (R u29 Z1450 29) 30),(R u30 (R u29 Z1450 29) 30)⟩,⟨(R u48 (R u40 Z2472 40) 48),(R Z6642 u99 99),(R u48 (R u40 Z2472 40) 48),(R u48 (R u40 Z2472 40) 48)⟩,Z3719⟩,⟨⟨(R Z491 u90 90),(R (R (R (R Z5351 u26 26) u32 32) u90 90) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1773,Z6118,Z1773,Z1773⟩,⟨Z2830,Z6878,Z2830,Z2830⟩,(R (R (R Z4060 u14 14) u26 26) u90 90)⟩,⟨⟨(R u71 Z742 71),Z5449,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u71 Z2018 71),(R Z6294 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z3048 121),(R Z7208 u99 99),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4542⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5078 u26 26) u84 84) u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),Z5755,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2282,Z6498,Z2282,Z2282⟩,⟨Z3506,Z7684,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z320 71),(R Z5256 u22 22),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5994,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R u116 Z2589 116),Z6728,(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3782⟩,⟨⟨Z545,(R (R (R Z5369 u26 26) u90 90) u117 117),Z545,Z545⟩,⟨(R u116 Z1858 116),Z6160,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6900,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩,(R (R (R Z4191 u22 22) u26 26) u90 90)⟩,⟨⟨(R u65 Z851 65),(R Z5499 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u57 Z2093 57),(R Z6328 u80 80),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3204 126),(R Z7274 u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩,Z4698⟩⟩,⟨⟨⟨Z87,(R Z5145 u84 84),Z87,Z87⟩,⟨(R (R Z1233 u84 84) u87 87),(R Z5792 u117 117),(R (R Z1233 u84 84) u87 87),(R (R Z1233 u84 84) u87 87)⟩,⟨Z2334,(R Z6538 u28 28),Z2334,Z2334⟩,⟨Z3591,(R (R Z7750 u28 28) u99 99),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5303 u22 22) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u65 Z1703 65),Z6034,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2665 u99 99),(R Z6785 u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3827⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5388 u26 26) u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R Z1920 u117 117),Z6198,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2949 121),Z6991,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4275 u26 26) u90 90)⟩,⟨⟨Z917,(R Z5608 u32 32),Z917,Z917⟩,⟨(R (R Z2159 u46 46) u58 58),Z6368,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3328,(R Z7440 u80 80),Z3328,Z3328⟩,(R (R (R Z4937 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5000 u14 14),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z5655,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2210,Z6420,Z2210,Z2210⟩,⟨Z3384,(R Z7527 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5188 u84 84) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1388,(R Z5862 u127 127),Z1388,Z1388⟩,⟨Z2427,Z6592,Z2427,Z2427⟩,Z3670⟩,⟨⟨(R u65 Z431 65),(R (R Z5325 u26 26) u90 90),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1753,Z6078,Z1753,Z1753⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6841 u28 28) u99 99),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3883⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R (R (R Z5416 u26 26) u90 90) u127 127),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R Z1976 u104 104),Z6252,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u57 Z3019 57),Z7127,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4319 u32 32)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5055 u14 14) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1126 u94 94),(R Z5706 u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u48 Z2247 48),Z6462,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3445,(R Z7596 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z293,(R Z5210 u22 22),Z293,Z293⟩,⟨(R u29 Z1461 29),(R Z5970 u80 80),(R u29 Z1461 29),(R u29 Z1461 29)⟩,⟨(R u57 Z2512 57),Z6660,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3737⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z5355 u26 26) u90 90),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R Z1791 u3 3),Z6126,(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨Z2836,(R Z6886 u80 80),Z2836,Z2836⟩,(R (R Z4124 u22 22) u84 84)⟩,⟨⟨(R u71 Z749 71),Z5456,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z6302 u80 80),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R Z3069 u127 127),Z7227,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4578⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1203 u22 22) u32 32),Z5777,(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨(R Z2289 u112 112),(R Z6506 u99 99),(R Z2289 u112 112),(R Z2289 u112 112)⟩,⟨Z3522,(R Z7705 u99 99),Z3522,Z3522⟩⟩,⟨⟨(R u71 Z327 71),(R Z5266 u22 22),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1653 u80 80) u94 94),(R Z6002 u99 99),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨Z2611,Z6745,Z2611,Z2611⟩,Z3789⟩,⟨⟨(R u76 Z580 76),(R (R Z5373 u26 26) u90 90),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6174 u80 80),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨Z2878,(R Z6935 u80 80),Z2878,Z2878⟩,(R Z4224 u22 22)⟩,⟨⟨Z859,(R Z5507 u127 127),Z859,Z859⟩,⟨(R u121 Z2115 121),(R Z6340 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3231,(R Z7299 u80 80),Z3231,Z3231⟩,(R Z4726 u127 127)⟩⟩,⟨⟨⟨Z141,(R Z5155 u84 84),Z141,Z141⟩,⟨(R u121 Z1276 121),Z5805,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2346,(R Z6546 u28 28),Z2346,Z2346⟩,⟨Z3613,(R Z7765 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z5307 u22 22) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1718,(R Z6042 u80 80),Z1718,Z1718⟩,⟨(R u116 Z2697 116),(R Z6790 u80 80),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3833⟩,⟨⟨(R Z621 u14 14),(R (R (R Z5393 u26 26) u90 90) u117 117),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1924,(R Z6206 u99 99),Z1924,Z1924⟩,⟨(R u121 Z2953 121),(R Z6997 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4283 u26 26) u90 90)⟩,⟨⟨(R Z938 u3 3),(R Z5617 u32 32),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨Z2173,Z6378,Z2173,Z2173⟩,⟨Z3337,(R (R Z7450 u28 28) u80 80),Z3337,Z3337⟩,(R (R (R Z4942 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5021 u14 14),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5670,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2221,Z6428,Z2221,Z2221⟩,⟨Z3390,(R Z7548 u99 99),Z3390,Z3390⟩⟩,⟨⟨Z247,(R (R (R (R Z5195 u22 22) u26 26) u32 32) u90 90),Z247,Z247⟩,⟨Z1392,(R Z5868 u127 127),Z1392,Z1392⟩,⟨(R Z2449 u112 112),Z6614,(R Z2449 u112 112),(R Z2449 u112 112)⟩,Z3691⟩,⟨⟨(R (R Z462 u12 12) u14 14),(R (R (R Z5342 u26 26) u32 32) u90 90),(R (R Z462 u12 12) u14 14),(R (R Z462 u12 12) u14 14)⟩,⟨Z1757,Z6092,Z1757,Z1757⟩,⟨(R u126 Z2815 126),(R Z6849 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z3903 u84 84)⟩,⟨⟨(R u7 Z713 7),(R Z5437 u32 32),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6262,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u57 Z3029 57),Z7148,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4422 u32 32)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5065 u22 22) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1135 7),Z5717,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2254 48),Z6472,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3471,(R Z7615 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z298,(R Z5219 u22 22),Z298,Z298⟩,⟨(R u29 Z1564 29),Z5978,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u121 Z2541 121),Z6690,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3756⟩,⟨⟨(R u76 Z522 76),(R (R Z5360 u26 26) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1822,Z6136,Z1822,Z1822⟩,⟨Z2842,Z6890,Z2842,Z2842⟩,(R Z4146 u84 84)⟩,⟨⟨Z811,(R Z5472 u127 127),Z811,Z811⟩,⟨(R u48 (R u40 Z2047 40) 48),(R (R Z6310 u28 28) u80 80),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7249 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4602⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5090 u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1208 u22 22) u32 32),(R Z5782 u127 127),(R (R Z1208 u22 22) u32 32),(R (R Z1208 u22 22) u32 32)⟩,⟨Z2313,Z6518,Z2313,Z2313⟩,⟨Z3546,Z7729,Z3546,Z3546⟩⟩,⟨⟨Z334,(R (R Z5276 u22 22) u127 127),Z334,Z334⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z6014,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,⟨Z2632,(R Z6757 u99 99),Z2632,Z2632⟩,Z3805⟩,⟨⟨(R u76 Z587 76),(R (R Z5379 u26 26) u90 90),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1888,Z6182,Z1888,Z1888⟩,⟨Z2908,(R Z6945 u80 80),Z2908,Z2908⟩,(R (R Z4254 u26 26) u90 90)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5589 u32 32),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u121 Z2123 121),Z6352,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,Z7384,Z3317,Z3317⟩,(R (R (R (R Z4921 u14 14) u22 22) u26 26) u90 90)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5161 u84 84) u117 117),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨Z1358,(R (R Z5813 u117 117) u127 127),Z1358,Z1358⟩,⟨(R u126 Z2391 126),(R Z6558 u28 28),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3635,(R Z7800 u99 99),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5311 u22 22) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1729,Z6050,Z1729,Z1729⟩,⟨(R u116 Z2704 116),(R Z6808 u28 28),(R u116 Z2704 116),(R u116 Z2704 116)⟩,Z3858⟩,⟨⟨Z647,(R (R (R Z5404 u26 26) u90 90) u117 117),Z647,Z647⟩,⟨(R (R Z1949 u46 46) u54 54),Z6220,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2957 121),(R Z7021 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4294 u26 26) u90 90)⟩,⟨⟨(R Z943 u3 3),(R (R Z5628 u32 32) u117 117),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨Z2186,Z6392,Z2186,Z2186⟩,⟨Z3352,(R Z7464 u80 80),Z3352,Z3352⟩,(R (R (R Z4947 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z5034 u14 14),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1105,Z5685,Z1105,Z1105⟩,⟨Z2238,Z6440,Z2238,Z2238⟩,⟨Z3422,(R Z7578 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R (R Z5199 u22 22) u26 26) u90 90),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u76 Z1430 76),Z5954,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2453 u127 127),Z6628,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3710⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5347 u26 26) u32 32) u90 90),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1761,(R Z6110 u80 80),Z1761,Z1761⟩,⟨Z2826,Z6860,Z2826,Z2826⟩,(R (R Z4050 u14 14) u84 84)⟩,⟨⟨(R u7 Z720 7),(R (R Z5442 u32 32) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u7 Z1993 7),Z6278,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3033 57),(R Z7157 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4490⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5072 u22 22) u84 84) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1143 7),(R Z5731 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u76 Z2272 76),Z6490,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3500,(R Z7636 u99 99),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z5242 u22 22) u32 32),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1572,Z5986,Z1572,Z1572⟩,⟨Z2560,Z6706,Z2560,Z2560⟩,Z3775⟩,⟨⟨(R u76 Z529 76),(R (R Z5364 u26 26) u90 90),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u40 Z1829 40),Z6146,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨Z2851,(R Z6894 u99 99),Z2851,Z2851⟩,(R Z4166 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5480 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2083,(R Z6318 u80 80),Z2083,Z2083⟩,⟨(R Z3120 u128 128),(R Z7258 u99 99),(R Z3120 u128 128),(R Z3120 u128 128)⟩,(R Z4646 u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5130 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1228,(R Z5787 u127 127),Z1228,Z1228⟩,⟨(R (R Z2320 u46 46) u61 61),Z6530,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3551,(R Z7742 u28 28),Z3551,Z3551⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R Z5290 u22 22),(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u1 Z1672 1),Z6026,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2643 116),(R Z6779 u80 80),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3823⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R Z5384 u26 26) u90 90),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1897,Z6190,Z1897,Z1897⟩,⟨(R u57 Z2939 57),Z6971,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4267 u26 26) u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5602 u32 32),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2136,Z6360,Z2136,Z2136⟩,⟨Z3321,(R Z7423 u80 80),Z3321,Z3321⟩,(R (R Z4931 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z5169 u84 84),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1372,(R Z5827 u127 127),Z1372,Z1372⟩,⟨(R u48 Z2402 48),Z6570,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3645,(R Z7827 u99 99),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5316 u26 26) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1741,Z6058,Z1741,Z1741⟩,⟨(R u116 (R Z2715 u84 84) 116),Z6815,(R u116 (R Z2715 u84 84) 116),(R u116 (R Z2715 u84 84) 116)⟩,Z3862⟩,⟨⟨Z683,(R (R (R Z5408 u26 26) u90 90) u117 117),Z683,Z683⟩,⟨Z1959,Z6232,Z1959,Z1959⟩,⟨(R u121 Z2961 121),(R (R Z7075 u80 80) u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R (R Z4300 u26 26) u90 90) u117 117)⟩,⟨⟨(R Z967 u84 84),(R (R Z5643 u32 32) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2194,Z6404,Z2194,Z2194⟩,⟨Z3359,(R (R Z7473 u80 80) u99 99),Z3359,Z3359⟩,(R (R (R (R Z4951 u14 14) u26 26) u90 90) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4987 u14 14) u32 32) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z976,(R (R Z5651 u32 32) u127 127),Z976,Z976⟩,⟨Z2206,Z6414,Z2206,Z2206⟩,⟨Z3378,(R Z7515 u99 99),Z3378,Z3378⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5184 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1381,(R (R Z5834 u117 117) u127 127),Z1381,Z1381⟩,⟨(R u48 Z2411 48),Z6586,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3663⟩,⟨⟨(R u65 Z424 65),(R (R Z5322 u26 26) u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1750,Z6070,Z1750,Z1750⟩,⟨Z2738,Z6835,Z2738,Z2738⟩,Z3880⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R (R Z5413 u26 26) u90 90) u117 117),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R Z1973 u104 104),Z6242,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7117,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R Z4308 u26 26) u90 90)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z5050 u14 14) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1118,(R Z5702 u117 117),Z1118,Z1118⟩,⟨(R u48 Z2243 48),(R Z6454 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3430,(R Z7591 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z289,(R (R (R Z5205 u22 22) u26 26) u90 90),Z289,Z289⟩,⟨(R u30 (R u29 Z1452 29) 30),Z5964,(R u30 (R u29 Z1452 29) 30),(R u30 (R u29 Z1452 29) 30)⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6644 u99 99),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,Z3722⟩,⟨⟨Z493,(R (R Z5352 u26 26) u90 90),Z493,Z493⟩,⟨(R Z1787 u3 3),Z6120,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2832,Z6880,Z2832,Z2832⟩,(R Z4080 u14 14)⟩,⟨⟨(R u71 Z745 71),(R Z5450 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u71 Z2019 71),(R Z6296 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3058 121),(R Z7217 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4554⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5079 u26 26) u84 84) u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1182,Z5758,Z1182,Z1182⟩,⟨(R u76 Z2283 76),Z6500,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3512,(R Z7688 u28 28),Z3512,Z3512⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5257 u22 22) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5996,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R u116 Z2598 116),(R Z6733 u80 80),(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z3784⟩,⟨⟨(R u76 Z574 76),(R (R Z5370 u26 26) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1859,Z6166,Z1859,Z1859⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6902 u80 80),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩,(R (R (R Z4192 u22 22) u26 26) u90 90)⟩,⟨⟨(R u65 Z853 65),Z5500,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u57 Z2095 57),(R Z6334 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3205 126),(R Z7275 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5147 u84 84) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1235,Z5793,Z1235,Z1235⟩,⟨Z2336,(R Z6540 u28 28),Z2336,Z2336⟩,⟨Z3609,(R (R Z7751 u28 28) u99 99),Z3609,Z3609⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R Z5304 u22 22),(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,⟨(R u65 Z1704 65),Z6036,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2693 116),(R (R Z6786 u80 80) u99 99),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3828⟩,⟨⟨Z599,(R (R (R Z5389 u26 26) u90 90) u127 127),Z599,Z599⟩,⟨(R Z1921 u117 117),Z6200,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2950 121),(R Z6993 u28 28),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4276 u26 26) u90 90)⟩,⟨⟨Z919,(R Z5611 u32 32),Z919,Z919⟩,⟨(R (R Z2162 u46 46) u58 58),Z6370,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3331,(R Z7443 u80 80),Z3331,Z3331⟩,(R (R (R (R Z4939 u14 14) u26 26) u32 32) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5004 u14 14),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,Z5663,Z1023,Z1023⟩,⟨Z2212,(R Z6422 u99 99),Z2212,Z2212⟩,⟨Z3385,(R Z7532 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1389,(R Z5864 u117 117),Z1389,Z1389⟩,⟨Z2438,Z6600,Z2438,Z2438⟩,Z3672⟩,⟨⟨Z436,(R (R (R Z5326 u26 26) u90 90) u127 127),Z436,Z436⟩,⟨Z1754,Z6080,Z1754,Z1754⟩,⟨(R u126 Z2809 126),(R Z6844 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3884⟩,⟨⟨Z705,(R (R (R Z5417 u26 26) u90 90) u127 127),Z705,Z705⟩,⟨Z1977,(R Z6254 u28 28),Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z7129 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R (R Z5057 u22 22) u26 26) u84 84) u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1127 u94 94),(R Z5707 u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u48 Z2248 48),Z6464,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3446,(R Z7605 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z294,(R Z5214 u22 22),Z294,Z294⟩,⟨(R u29 Z1464 29),(R Z5972 u80 80),(R u29 Z1464 29),(R u29 Z1464 29)⟩,⟨(R u57 Z2518 57),Z6664,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3738⟩,⟨⟨(R (R Z518 u3 3) u12 12),(R (R Z5357 u26 26) u90 90),(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨Z1818,Z6128,Z1818,Z1818⟩,⟨Z2837,Z6887,Z2837,Z2837⟩,(R Z4131 u84 84)⟩,⟨⟨(R u71 Z751 71),Z5459,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z6304 u80 80),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z3071,Z7237,Z3071,Z3071⟩,Z4582⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5085 u26 26) u84 84) u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1205 u22 22),(R Z5778 u127 127),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2295,(R Z6508 u99 99),Z2295,Z2295⟩,⟨Z3524,Z7708,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z5267 u22 22) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z6004 u99 99),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2613,(R Z6749 u80 80),Z2613,Z2613⟩,Z3792⟩,⟨⟨(R u76 Z581 76),(R (R Z5376 u26 26) u90 90),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1871,(R Z6176 u80 80),Z1871,Z1871⟩,⟨(R u40 Z2888 40),(R (R Z6936 u28 28) u80 80),(R u40 Z2888 40),(R u40 Z2888 40)⟩,(R Z4242 u22 22)⟩,⟨⟨Z864,(R Z5508 u127 127),Z864,Z864⟩,⟨(R u121 Z2117 121),(R Z6346 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u61 61) u64 64),(R (R Z7300 u80 80) u99 99),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R (R (R Z4904 u14 14) u22 22) u84 84)⟩⟩,⟨⟨⟨Z157,(R (R Z5156 u84 84) u127 127),Z157,Z157⟩,⟨(R u121 Z1277 121),(R Z5806 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2380 126),(R Z6548 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3620,(R Z7769 u99 99),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5308 u22 22) u117 117),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1723,(R Z6044 u80 80),Z1723,Z1723⟩,⟨(R u116 Z2698 116),(R Z6796 u28 28),(R u116 Z2698 116),(R u116 Z2698 116)⟩,Z3835⟩,⟨⟨Z629,(R (R Z5394 u26 26) u90 90),Z629,Z629⟩,⟨(R u40 Z1925 40),(R Z6208 u99 99),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2954 121),(R Z7009 u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4284 u26 26) u90 90)⟩,⟨⟨(R Z940 u3 3),(R Z5619 u32 32),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2177,Z6380,Z2177,Z2177⟩,⟨Z3339,(R Z7453 u80 80),Z3339,Z3339⟩,(R (R (R Z4943 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5028 u14 14) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5671 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2222,Z6434,Z2222,Z2222⟩,⟨Z3412,(R Z7549 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R (R Z5196 u22 22) u26 26) u90 90),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1393,(R Z5869 u117 117),Z1393,Z1393⟩,⟨(R (R Z2450 u112 112) u127 127),Z6616,(R (R Z2450 u112 112) u127 127),(R (R Z2450 u112 112) u127 127)⟩,Z3696⟩,⟨⟨(R u76 Z467 76),(R (R (R Z5343 u26 26) u32 32) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1758,Z6098,Z1758,Z1758⟩,⟨(R u126 Z2816 126),(R Z6856 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R (R Z3911 u26 26) u90 90)⟩,⟨⟨(R u7 Z714 7),(R Z5438 u32 32),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6264,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨(R u57 Z3030 57),(R Z7152 u99 99),(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4467 u32 32) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z5068 u22 22) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1137 7),Z5727,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2256,Z6478,Z2256,Z2256⟩,⟨Z3472,Z7627,Z3472,Z3472⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z5221 u22 22) u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u29 Z1566 29),Z5980,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u121 Z2542 121),Z6692,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3760⟩,⟨⟨(R u76 Z523 76),(R (R Z5361 u26 26) u90 90),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u40 Z1823 40),Z6138,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2848,(R Z6891 u28 28),Z2848,Z2848⟩,(R Z4150 u84 84)⟩,⟨⟨(R u1 Z814 1),Z5473,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u48 (R u40 Z2048 40) 48),(R (R Z6312 u28 28) u80 80),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7250 u28 28) u99 99),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,Z4603⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5093 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1222,(R Z5783 u117 117),Z1222,Z1222⟩,⟨(R (R Z2316 u46 46) u61 61),Z6520,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3547,(R Z7733 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z335 7),(R Z5277 u22 22),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1659,Z6016,Z1659,Z1659⟩,⟨(R Z2634 u52 52),Z6761,(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3806⟩,⟨⟨(R u76 Z588 76),(R (R Z5380 u26 26) u90 90),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1893,Z6184,Z1893,Z1893⟩,⟨(R u116 Z2911 116),(R Z6952 u99 99),(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R (R Z4262 u26 26) u32 32) u90 90)⟩,⟨⟨Z897,(R Z5590 u32 32),Z897,Z897⟩,⟨(R u121 Z2125 121),Z6354,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3318,(R (R Z7404 u80 80) u99 99),Z3318,Z3318⟩,(R (R Z4926 u14 14) u22 22)⟩⟩,⟨⟨⟨(R Z164 u3 3),(R Z5163 u84 84),(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R Z1363 u28 28),Z5814,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u126 Z2393 126),(R Z6560 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3641,(R Z7802 u99 99),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5312 u22 22) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1734,Z6052,Z1734,Z1734⟩,⟨(R u116 Z2706 116),Z6810,(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3859⟩,⟨⟨(R Z649 u93 93),(R (R Z5405 u26 26) u90 90),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1955,Z6222,Z1955,Z1955⟩,⟨(R u121 Z2958 121),Z7031,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4295 u26 26) u90 90)⟩,⟨⟨Z958,(R Z5629 u32 32),Z958,Z958⟩,⟨Z2187,Z6398,Z2187,Z2187⟩,⟨Z3353,(R Z7465 u80 80),Z3353,Z3353⟩,(R (R (R (R Z4948 u14 14) u26 26) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5035 u14 14) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1106,(R Z5686 u127 127),Z1106,Z1106⟩,⟨(R Z2239 u99 99),Z6446,(R Z2239 u99 99),(R Z2239 u99 99)⟩,⟨Z3424,Z7584,Z3424,Z3424⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R (R Z5200 u22 22) u26 26) u90 90),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u76 Z1439 76),Z5956,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u48 (R u40 Z2459 40) 48),(R Z6630 u99 99),(R u48 (R u40 Z2459 40) 48),(R u48 (R u40 Z2459 40) 48)⟩,Z3712⟩,⟨⟨(R u76 Z479 76),(R (R (R (R Z5348 u26 26) u32 32) u90 90) u117 117),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1762,(R Z6112 u80 80),Z1762,Z1762⟩,⟨Z2827,(R Z6863 u99 99),Z2827,Z2827⟩,(R (R Z4056 u14 14) u22 22)⟩,⟨⟨(R u7 Z722 7),Z5443,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u7 Z1995 7),Z6280,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3034 57),(R (R Z7192 u28 28) u80 80),(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4494⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R (R Z5075 u26 26) u32 32) u84 84) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1145 7),Z5744,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2276,Z6492,Z2276,Z2276⟩,⟨Z3501,Z7639,Z3501,Z3501⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z5243 u22 22) u32 32) u117 117),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨(R Z1578 u32 32),Z5988,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6708,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z3776⟩,⟨⟨Z531,(R (R Z5365 u26 26) u90 90),Z531,Z531⟩,⟨(R u40 Z1831 40),Z6148,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2857,Z6895,Z2857,Z2857⟩,(R Z4170 u84 84)⟩,⟨⟨(R u65 Z840 65),Z5483,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u57 Z2086 57),(R Z6320 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7265 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4674⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5134 u84 84) u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1229 u84 84) u87 87),(R Z5788 u127 127),(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2323,Z6532,Z2323,Z2323⟩,⟨Z3572,(R Z7744 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5291 u22 22) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u65 Z1692 65),Z6028,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2644 116),(R Z6780 u80 80),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3824⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R (R Z5385 u26 26) u90 90),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1899,Z6192,Z1899,Z1899⟩,⟨(R u57 Z2940 57),Z6981,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4271 u26 26) u90 90)⟩,⟨⟨(R Z913 u84 84),(R (R Z5604 u32 32) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2138,(R Z6362 u28 28),Z2138,Z2138⟩,⟨Z3322,(R Z7433 u80 80),Z3322,Z3322⟩,(R (R Z4934 u14 14) u22 22)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5171 u84 84) u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1373,(R Z5828 u117 117),Z1373,Z1373⟩,⟨(R u48 Z2404 48),Z6572,(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3647⟩,⟨⟨(R u65 Z415 65),(R (R Z5317 u26 26) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1743,Z6060,Z1743,Z1743⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6818,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3863⟩,⟨⟨Z685,(R (R Z5409 u26 26) u90 90),Z685,Z685⟩,⟨Z1960,(R Z6234 u80 80),Z1960,Z1960⟩,⟨(R u121 Z2962 121),(R Z7088 u99 99),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4303 u26 26) u90 90)⟩,⟨⟨(R (R Z968 u84 84) u87 87),(R Z5644 u32 32),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z2196,Z6406,Z2196,Z2196⟩,⟨Z3372,(R Z7483 u80 80),Z3372,Z3372⟩,(R (R Z4965 u14 14) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4988 u14 14) u32 32),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z982,(R (R Z5652 u32 32) u127 127),Z982,Z982⟩,⟨Z2207,Z6416,Z2207,Z2207⟩,⟨Z3380,Z7518,Z3380,Z3380⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5186 u84 84) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1384,(R Z5836 u127 127),Z1384,Z1384⟩,⟨Z2413,Z6588,Z2413,Z2413⟩,Z3665⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5323 u26 26) u90 90) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1751,(R Z6074 u99 99),Z1751,Z1751⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6839 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3881⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R Z1974 u104 104),Z6244,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7120,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4310 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5051 u14 14) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1123 u94 94),(R (R Z5704 u117 117) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2244,(R Z6456 u28 28),Z2244,Z2244⟩,⟨Z3441,(R Z7593 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z290,(R (R (R Z5206 u22 22) u26 26) u90 90),Z290,Z290⟩,⟨(R u30 (R u29 Z1455 29) 30),Z5966,(R u30 (R u29 Z1455 29) 30),(R u30 (R u29 Z1455 29) 30)⟩,⟨Z2507,(R Z6650 u99 99),Z2507,Z2507⟩,Z3733⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R (R Z5353 u26 26) u90 90),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R Z1788 u3 3),Z6122,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2833,Z6884,Z2833,Z2833⟩,(R Z4092 u14 14)⟩,⟨⟨(R u71 Z746 71),(R Z5453 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u71 Z2023 71),(R Z6298 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3059 121),(R Z7220 u99 99),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4555⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1189,Z5759,Z1189,Z1189⟩,⟨(R u76 Z2284 76),Z6502,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3517,(R (R Z7690 u28 28) u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u71 Z324 71),(R Z5262 u22 22),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),Z5998,(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u116 Z2602 116),Z6740,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3786⟩,⟨⟨(R u76 Z575 76),(R (R Z5371 u26 26) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u116 Z1860 116),Z6168,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6906,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,(R Z4206 u22 22)⟩,⟨⟨(R u65 Z854 65),Z5501,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u57 Z2099 57),(R Z6336 u80 80),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3207 126),Z7287,(R u126 Z3207 126),(R u126 Z3207 126)⟩,(R Z4710 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5148 u84 84),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5794,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2342,(R (R Z6542 u28 28) u99 99),Z2342,Z2342⟩,⟨Z3610,(R (R Z7753 u28 28) u99 99),Z3610,Z3610⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R Z5305 u22 22),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R Z1706 u99 99),Z6038,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 Z2694 116),(R Z6787 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3829⟩,⟨⟨(R u29 Z615 29),(R (R Z5391 u26 26) u90 90),(R u29 Z615 29),(R u29 Z615 29)⟩,⟨(R Z1922 u117 117),Z6202,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2951 121),(R (R Z6994 u28 28) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4278 u26 26) u90 90)⟩,⟨⟨Z922,(R Z5615 u32 32),Z922,Z922⟩,⟨Z2164,(R Z6374 u99 99),Z2164,Z2164⟩,⟨Z3333,(R (R Z7445 u28 28) u80 80),Z3333,Z3333⟩,(R (R (R Z4940 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z5007 u14 14),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u29 Z1038 29),(R Z5668 u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨Z2216,(R Z6424 u99 99),Z2216,Z2216⟩,⟨Z3386,(R Z7539 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5191 u84 84) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1390,Z5866,Z1390,Z1390⟩,⟨Z2440,(R Z6602 u99 99),Z2440,Z2440⟩,Z3689⟩,⟨⟨Z440,(R (R (R Z5340 u26 26) u32 32) u90 90),Z440,Z440⟩,⟨Z1755,Z6086,Z1755,Z1755⟩,⟨(R u126 Z2812 126),(R Z6845 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3885⟩,⟨⟨(R u7 Z707 7),(R Z5432 u32 32),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z6256 u28 28),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u57 Z3021 57),(R (R Z7130 u28 28) u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5063 u22 22) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1128 u94 94),(R Z5713 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2250,(R Z6466 u99 99),Z2250,Z2250⟩,⟨Z3469,Z7609,Z3469,Z3469⟩⟩,⟨⟨Z295,(R Z5217 u22 22),Z295,Z295⟩,⟨(R (R u29 Z1473 29) u61 61),Z5974,(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨(R u57 Z2522 57),Z6670,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3739⟩,⟨⟨(R Z519 u3 3),(R (R Z5358 u26 26) u90 90),(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u40 Z1819 40),(R Z6130 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2839,Z6888,Z2839,Z2839⟩,(R (R Z4138 u32 32) u84 84)⟩,⟨⟨(R Z754 u80 80),Z5461,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z6306 u80 80),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7240,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,Z4590⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1206 u22 22) u32 32),(R Z5779 u117 117),(R (R Z1206 u22 22) u32 32),(R (R Z1206 u22 22) u32 32)⟩,⟨Z2306,Z6510,Z2306,Z2306⟩,⟨Z3525,(R Z7717 u99 99),Z3525,Z3525⟩⟩,⟨⟨(R u71 Z331 71),(R Z5271 u22 22),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),Z6006,(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,⟨Z2625,Z6751,Z2625,Z2625⟩,Z3801⟩,⟨⟨(R u76 Z582 76),(R (R Z5377 u26 26) u90 90),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1879,Z6178,Z1879,Z1879⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z6939 u80 80) u99 99),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4246 u22 22)⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5587 u32 32),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R u121 Z2119 121),(R Z6348 u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7322 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,(R (R (R (R Z4905 u14 14) u26 26) u84 84) u90 90)⟩⟩,⟨⟨⟨Z160,(R Z5157 u84 84),Z160,Z160⟩,⟨(R (R Z1282 u90 90) u93 93),Z5809,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u126 Z2382 126),(R Z6554 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3632,(R Z7778 u99 99),Z3632,Z3632⟩⟩,⟨⟨(R (R Z386 u80 80) u104 104),(R (R (R Z5309 u22 22) u117 117) u127 127),(R (R Z386 u80 80) u104 104),(R (R Z386 u80 80) u104 104)⟩,⟨Z1724,Z6046,Z1724,Z1724⟩,⟨(R u116 Z2700 116),Z6802,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3840⟩,⟨⟨Z632,(R (R Z5395 u26 26) u90 90),Z632,Z632⟩,⟨(R u40 Z1928 40),Z6212,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2955 121),Z7012,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4290 u26 26) u90 90)⟩,⟨⟨(R Z941 u3 3),(R Z5626 u32 32),(R Z941 u3 3),(R Z941 u3 3)⟩,⟨Z2183,Z6386,Z2183,Z2183⟩,⟨Z3341,(R (R Z7454 u80 80) u99 99),Z3341,Z3341⟩,(R (R (R Z4944 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R Z5031 u14 14),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),Z5678,(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R Z2236 u99 99),Z6436,(R Z2236 u99 99),(R Z2236 u99 99)⟩,⟨Z3413,Z7561,Z3413,Z3413⟩⟩,⟨⟨(R Z269 u14 14),(R (R (R Z5197 u22 22) u26 26) u90 90),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u76 Z1426 76),(R (R Z5871 u117 117) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6618,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3707⟩,⟨⟨(R u76 Z470 76),(R (R (R Z5344 u26 26) u32 32) u90 90),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1759,Z6100,Z1759,Z1759⟩,⟨(R u126 Z2818 126),Z6857,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3931⟩,⟨⟨(R u7 Z716 7),(R (R Z5439 u32 32) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u7 Z1990 7),(R Z6268 u99 99),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3031 57),(R Z7154 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4474⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5069 u22 22) u84 84) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1139 7),(R Z5728 u117 117),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u48 Z2259 48),Z6480,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3489,Z7631,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z5238 u22 22) u32 32),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u29 Z1569 29),Z5982,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u121 Z2547 121),Z6698,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3762⟩,⟨⟨(R u76 Z525 76),(R (R (R Z5362 u26 26) u90 90) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u40 Z1825 40),(R Z6142 u99 99),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2849,Z6892,Z2849,Z2849⟩,(R Z4151 u84 84)⟩,⟨⟨(R u1 Z817 1),Z5476,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u48 (R u40 Z2050 40) 48),(R Z6314 u80 80),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u116 Z3105 116),(R Z7253 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩,Z4610⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5094 u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1223,(R (R Z5785 u117 117) u127 127),Z1223,Z1223⟩,⟨(R (R Z2318 u46 46) u61 61),Z6522,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3548,(R (R Z7734 u28 28) u99 99),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5284 u22 22) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u1 Z1663 1),Z6018,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),Z6771,(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3818⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5381 u26 26) u90 90) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1894,Z6186,Z1894,Z1894⟩,⟨(R u116 Z2917 116),(R Z6961 u28 28),(R u116 Z2917 116),(R u116 Z2917 116)⟩,(R (R (R Z4263 u26 26) u32 32) u90 90)⟩,⟨⟨Z909,(R Z5595 u32 32),Z909,Z909⟩,⟨(R u121 Z2126 121),Z6356,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3319,(R (R Z7413 u28 28) u80 80),Z3319,Z3319⟩,(R (R Z4927 u14 14) u22 22)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u12 12),(R (R Z5164 u84 84) u127 127),(R (R Z165 u3 3) u12 12),(R (R Z165 u3 3) u12 12)⟩,⟨Z1368,(R Z5815 u127 127),Z1368,Z1368⟩,⟨(R u126 Z2394 126),(R Z6566 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3642,Z7812,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z395 1),(R (R (R Z5314 u26 26) u32 32) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1735,Z6054,Z1735,Z1735⟩,⟨(R u116 Z2709 116),(R Z6811 u99 99),(R u116 Z2709 116),(R u116 Z2709 116)⟩,Z3860⟩,⟨⟨(R Z650 u93 93),(R (R Z5406 u26 26) u90 90),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1956,Z6224,Z1956,Z1956⟩,⟨(R u121 Z2959 121),(R Z7061 u99 99),(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R (R Z4298 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z964 u84 84) u87 87),(R (R Z5631 u32 32) u127 127),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z2188,Z6400,Z2188,Z2188⟩,⟨Z3355,(R (R Z7470 u80 80) u99 99),Z3355,Z3355⟩,(R (R (R Z4949 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5043 u14 14) u117 117),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1108,(R Z5698 u117 117),Z1108,Z1108⟩,⟨(R Z2240 u99 99),Z6448,(R Z2240 u99 99),(R Z2240 u99 99)⟩,⟨Z3425,(R Z7588 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z286,(R (R (R Z5202 u22 22) u26 26) u90 90),Z286,Z286⟩,⟨(R (R Z1442 u84 84) u90 90),Z5958,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u48 Z2461 48),(R Z6632 u99 99),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3713⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5349 u26 26) u32 32) u90 90),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1763,Z6114,Z1763,Z1763⟩,⟨Z2828,(R Z6865 u99 99),Z2828,Z2828⟩,(R (R (R Z4058 u14 14) u26 26) u90 90)⟩,⟨⟨(R u7 Z723 7),Z5446,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u7 Z1996 7),Z6284,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),(R Z7194 u80 80),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4502⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5076 u26 26) u84 84) u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1146 7),Z5750,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u76 Z2277 76),(R Z6494 u28 28),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3503,(R Z7672 u99 99),Z3503,Z3503⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5246 u22 22) u32 32) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1585,(R Z5990 u28 28),Z1585,Z1585⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6713,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z3778⟩,⟨⟨Z535,(R (R Z5367 u26 26) u90 90),Z535,Z535⟩,⟨Z1833,Z6154,Z1833,Z1833⟩,⟨(R (R Z2872 u117 117) u127 127),Z6897,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4171 u84 84)⟩,⟨⟨(R u65 Z843 65),(R Z5484 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u57 Z2089 57),(R (R Z6322 u80 80) u99 99),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3197 126),Z7268,(R u126 Z3197 126),(R u126 Z3197 126)⟩,Z4682⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5137 u84 84) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1230 u84 84) u87 87),Z5790,(R (R Z1230 u84 84) u87 87),(R (R Z1230 u84 84) u87 87)⟩,⟨Z2325,(R Z6534 u28 28),Z2325,Z2325⟩,⟨Z3574,(R Z7745 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u7 Z340 7),(R Z5300 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u65 Z1694 65),Z6030,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2646 116),(R Z6782 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3825⟩,⟨⟨(R u76 Z596 76),(R (R (R Z5386 u26 26) u90 90) u117 117),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1902,(R Z6194 u28 28),Z1902,Z1902⟩,⟨(R u57 Z2945 57),Z6984,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4272 u26 26) u90 90)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5605 u32 32),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z2151,(R Z6364 u28 28),Z2151,Z2151⟩,⟨Z3324,(R Z7436 u80 80),Z3324,Z3324⟩,(R (R Z4935 u14 14) u22 22)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5179 u84 84) u117 117),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1375,Z5829,Z1375,Z1375⟩,⟨(R u48 Z2407 48),(R Z6574 u99 99),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3649⟩,⟨⟨(R u65 Z418 65),(R (R Z5318 u26 26) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1744,(R Z6062 u28 28),Z1744,Z1744⟩,⟨(R u116 (R Z2717 u84 84) 116),(R Z6829 u28 28),(R u116 (R Z2717 u84 84) 116),(R u116 (R Z2717 u84 84) 116)⟩,Z3866⟩,⟨⟨Z687,(R (R Z5410 u26 26) u90 90),Z687,Z687⟩,⟨Z1968,(R Z6236 u80 80),Z1968,Z1968⟩,⟨(R u121 Z2963 121),(R Z7097 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4304 u26 26) u90 90)⟩,⟨⟨(R Z969 u87 87),(R (R Z5646 u32 32) u127 127),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2198,Z6408,Z2198,Z2198⟩,⟨Z3373,(R Z7491 u28 28),Z3373,Z3373⟩,(R (R Z4979 u14 14) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4998 u14 14) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z992 u28 28) u52 52),Z5653,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2209,Z6418,Z2209,Z2209⟩,⟨Z3382,(R (R Z7524 u28 28) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5187 u84 84) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1386,(R Z5837 u127 127),Z1386,Z1386⟩,⟨Z2417,Z6590,Z2417,Z2417⟩,Z3666⟩,⟨⟨(R u65 Z430 65),(R (R Z5324 u26 26) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1752,(R Z6076 u99 99),Z1752,Z1752⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6840 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3882⟩,⟨⟨(R Z703 u94 94),(R (R Z5415 u26 26) u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1975,Z6248,Z1975,Z1975⟩,⟨Z3018,(R Z7121 u99 99),Z3018,Z3018⟩,(R (R (R Z4311 u26 26) u90 90) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5053 u14 14) u117 117) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1124 u94 94),Z5705,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2245,Z6460,Z2245,Z2245⟩,⟨Z3443,(R Z7594 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z291,(R (R (R (R Z5207 u22 22) u26 26) u90 90) u127 127),Z291,Z291⟩,⟨(R u29 Z1458 29),Z5968,(R u29 Z1458 29),(R u29 Z1458 29)⟩,⟨(R u57 Z2509 57),(R Z6652 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3735⟩,⟨⟨(R (R Z515 u3 3) u12 12),(R (R Z5354 u26 26) u90 90),(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R Z1790 u3 3),Z6124,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2834,Z6885,Z2834,Z2834⟩,(R (R Z4123 u22 22) u84 84)⟩,⟨⟨(R u71 Z748 71),Z5455,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6300 u80 80),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u121 Z3060 121),Z7224,(R u121 Z3060 121),(R u121 Z3060 121)⟩,Z4566⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1201,(R Z5760 u127 127),Z1201,Z1201⟩,⟨(R u76 Z2288 76),Z6504,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3519,(R Z7693 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z326 71),(R Z5265 u22 22),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1637,Z6000,Z1637,Z1637⟩,⟨Z2605,(R Z6741 u99 99),Z2605,Z2605⟩,Z3787⟩,⟨⟨(R u76 Z576 76),(R (R (R Z5372 u26 26) u90 90) u127 127),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u116 Z1864 116),Z6172,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6916,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R Z4214 u22 22)⟩,⟨⟨(R u65 Z856 65),(R Z5502 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u121 Z2112 121),(R Z6338 u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z7289,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩,Z4722⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5152 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u57 Z1250 57),(R Z5795 u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2344,(R (R Z6544 u28 28) u99 99),Z2344,Z2344⟩,⟨Z3611,(R Z7763 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5306 u22 22) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1712,Z6040,Z1712,Z1712⟩,⟨(R u116 Z2695 116),(R Z6789 u80 80),(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3830⟩,⟨⟨(R u29 Z618 29),(R (R Z5392 u26 26) u90 90),(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R Z1923 u117 117),Z6204,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2952 121),(R Z6995 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4279 u26 26) u90 90)⟩,⟨⟨Z926,(R (R Z5616 u32 32) u127 127),Z926,Z926⟩,⟨Z2167,(R Z6376 u99 99),Z2167,Z2167⟩,⟨Z3335,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3335,Z3335⟩,(R (R (R Z4941 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5008 u14 14) u117 117),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1046 u22 22),Z5669,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2219,Z6426,Z2219,Z2219⟩,⟨Z3388,(R Z7546 u99 99),Z3388,Z3388⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5193 u22 22) u26 26) u90 90),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1391,(R Z5867 u127 127),Z1391,Z1391⟩,⟨(R (R Z2448 u112 112) u127 127),Z6606,(R (R Z2448 u112 112) u127 127),(R (R Z2448 u112 112) u127 127)⟩,Z3690⟩,⟨⟨(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z5341 u26 26) u32 32) u90 90),(R (R (R Z461 u12 12) u14 14) u26 26),(R (R (R Z461 u12 12) u14 14) u26 26)⟩,⟨Z1756,Z6090,Z1756,Z1756⟩,⟨(R u126 Z2813 126),Z6848,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3886⟩,⟨⟨(R u7 Z710 7),(R Z5435 u32 32),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6260,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u57 Z3022 57),(R Z7145 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4358⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5064 u22 22) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1132 7),Z5714,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u48 Z2253 48),(R Z6468 u99 99),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3470,(R Z7614 u99 99),Z3470,Z3470⟩⟩,⟨⟨Z296,(R (R Z5218 u22 22) u117 117),Z296,Z296⟩,⟨Z1553,Z5976,Z1553,Z1553⟩,⟨(R u121 Z2535 121),Z6672,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3754⟩,⟨⟨(R u76 Z520 76),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1820,Z6134,Z1820,Z1820⟩,⟨Z2840,Z6889,Z2840,Z2840⟩,(R Z4142 u84 84)⟩,⟨⟨(R (R (R Z779 u12 12) u14 14) u32 32),(R Z5463 u127 127),(R (R (R Z779 u12 12) u14 14) u32 32),(R (R (R Z779 u12 12) u14 14) u32 32)⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z6308 u80 80),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7247,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,Z4598⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1207 u32 32),Z5780,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2310,Z6512,Z2310,Z2310⟩,⟨Z3545,Z7727,Z3545,Z3545⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z5275 u22 22),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z6008,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2629,Z6756,Z2629,Z2629⟩,Z3803⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1885,Z6180,Z1885,Z1885⟩,⟨(R u116 Z2905 116),(R Z6943 u80 80),(R u116 Z2905 116),(R u116 Z2905 116)⟩,(R (R Z4250 u22 22) u127 127)⟩,⟨⟨(R Z887 u22 22),(R Z5588 u32 32),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u121 Z2121 121),Z6350,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7354 u28 28),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,(R (R (R Z4908 u14 14) u32 32) u84 84)⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R Z5159 u84 84),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1341,(R Z5810 u127 127),Z1341,Z1341⟩,⟨(R u126 Z2384 126),(R Z6556 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3633,(R Z7799 u99 99),Z3633,Z3633⟩⟩,⟨⟨Z387,(R Z5310 u22 22),Z387,Z387⟩,⟨Z1726,Z6048,Z1726,Z1726⟩,⟨(R u116 Z2703 116),Z6803,(R u116 Z2703 116),(R u116 Z2703 116)⟩,Z3854⟩,⟨⟨(R Z646 u93 93),(R (R (R Z5396 u26 26) u90 90) u127 127),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u40 Z1937 40),Z6218,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2956 121),(R Z7018 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4291 u26 26) u90 90)⟩,⟨⟨(R Z942 u3 3),(R Z5627 u32 32),(R Z942 u3 3),(R Z942 u3 3)⟩,⟨Z2185,Z6390,Z2185,Z2185⟩,⟨Z3351,(R (R Z7461 u80 80) u99 99),Z3351,Z3351⟩,(R (R (R Z4946 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5033 u14 14),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1103,Z5684,Z1103,Z1103⟩,⟨(R Z2237 u99 99),Z6438,(R Z2237 u99 99),(R Z2237 u99 99)⟩,⟨Z3415,(R Z7568 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R Z270 u22 22),(R (R (R Z5198 u22 22) u26 26) u90 90),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1427,(R Z5872 u127 127),Z1427,Z1427⟩,⟨(R (R Z2452 u112 112) u127 127),Z6626,(R (R Z2452 u112 112) u127 127),(R (R Z2452 u112 112) u127 127)⟩,Z3708⟩,⟨⟨Z473,(R (R (R Z5346 u26 26) u32 32) u90 90),Z473,Z473⟩,⟨Z1760,Z6108,Z1760,Z1760⟩,⟨Z2825,Z6859,Z2825,Z2825⟩,Z3963⟩,⟨⟨(R u7 Z719 7),(R Z5441 u32 32),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u7 Z1992 7),Z6272,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),(R Z7155 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4478⟩⟩,⟨⟨⟨Z35,(R (R Z5071 u22 22) u84 84),Z35,Z35⟩,⟨(R u7 Z1141 7),Z5729,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2270,Z6484,Z2270,Z2270⟩,⟨Z3498,Z7634,Z3498,Z3498⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5239 u22 22) u32 32),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1571,Z5984,Z1571,Z1571⟩,⟨(R u121 Z2548 121),Z6700,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3763⟩,⟨⟨(R u76 Z526 76),(R (R Z5363 u26 26) u90 90),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1827,(R Z6144 u99 99),Z1827,Z1827⟩,⟨Z2850,Z6893,Z2850,Z2850⟩,(R Z4154 u84 84)⟩,⟨⟨(R u1 Z821 1),Z5479,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u40 Z2053 40),(R Z6316 u80 80),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u116 Z3117 116),(R Z7254 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,Z4640⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5119 u32 32) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1224,Z5786,Z1224,Z1224⟩,⟨(R (R Z2319 u46 46) u61 61),Z6524,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3550,(R (R Z7741 u28 28) u99 99),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5288 u22 22) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u1 Z1666 1),Z6020,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2640 116),(R Z6772 u99 99),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3821⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5382 u26 26) u90 90),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1895,Z6188,Z1895,Z1895⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z6964 u99 99),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R (R Z4266 u26 26) u90 90)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5596 u32 32),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z6358,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3320,(R (R Z7416 u80 80) u99 99),Z3320,Z3320⟩,(R (R Z4929 u14 14) u22 22)⟩⟩,⟨⟨⟨(R (R Z166 u3 3) u12 12),(R (R Z5168 u84 84) u117 117),(R (R Z166 u3 3) u12 12),(R (R Z166 u3 3) u12 12)⟩,⟨Z1369,(R Z5816 u127 127),Z1369,Z1369⟩,⟨Z2401,(R Z6568 u28 28),Z2401,Z2401⟩,⟨Z3644,(R Z7820 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5315 u26 26) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1739,Z6056,Z1739,Z1739⟩,⟨(R u116 (R Z2714 u84 84) 116),Z6814,(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩,Z3861⟩,⟨⟨(R Z651 u93 93),(R (R (R Z5407 u26 26) u90 90) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1957,Z6230,Z1957,Z1957⟩,⟨(R u121 Z2960 121),(R Z7074 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R (R Z4299 u26 26) u90 90) u117 117)⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z5642 u32 32) u127 127),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z2189,Z6402,Z2189,Z2189⟩,⟨Z3357,(R (R Z7471 u80 80) u99 99),Z3357,Z3357⟩,(R (R (R Z4950 u14 14) u26 26) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5044 u14 14),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1109,Z5699,Z1109,Z1109⟩,⟨(R Z2241 u99 99),Z6450,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3427,(R Z7589 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z287,(R (R (R Z5203 u22 22) u26 26) u90 90),Z287,Z287⟩,⟨(R u30 (R u29 Z1449 29) 30),Z5960,(R u30 (R u29 Z1449 29) 30),(R u30 (R u29 Z1449 29) 30)⟩,⟨(R u48 (R u40 Z2463 40) 48),(R Z6638 u99 99),(R u48 (R u40 Z2463 40) 48),(R u48 (R u40 Z2463 40) 48)⟩,Z3716⟩,⟨⟨Z484,(R (R (R Z5350 u26 26) u32 32) u90 90),Z484,Z484⟩,⟨Z1764,Z6116,Z1764,Z1764⟩,⟨Z2829,(R Z6866 u99 99),Z2829,Z2829⟩,(R (R (R Z4059 u14 14) u26 26) u90 90)⟩,⟨⟨(R u7 Z725 7),Z5448,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u7 Z1997 7),Z6292,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3047 121),(R (R Z7195 u80 80) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R Z4510 u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5077 u26 26) u84 84) u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1148 7),(R Z5752 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2278 76),(R Z6496 u28 28),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3505,Z7674,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z319 71),(R Z5252 u22 22),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R Z1600 u87 87) u93 93),(R Z5992 u28 28),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6716 u80 80),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z3780⟩,⟨⟨Z538,(R (R Z5368 u26 26) u90 90),Z538,Z538⟩,⟨(R u40 Z1836 40),Z6156,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6898,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,(R Z4178 u84 84)⟩,⟨⟨(R u65 Z849 65),(R Z5487 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u57 Z2091 57),(R (R Z6324 u80 80) u99 99),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3198 126),Z7271,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4694 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5140 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1231 u84 84) u87 87),Z5791,(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2332,(R Z6536 u28 28),Z2332,Z2332⟩,⟨Z3579,(R Z7747 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z5302 u22 22) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨(R u65 Z1695 65),Z6032,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2648 116),(R (R Z6783 u28 28) u80 80),(R u116 Z2648 116),(R u116 Z2648 116)⟩,Z3826⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5387 u26 26) u90 90),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1919,(R Z6196 u28 28),Z1919,Z1919⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6988,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z4274 u26 26) u90 90)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5607 u32 32) u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6366,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3326,(R (R Z7437 u80 80) u99 99),Z3326,Z3326⟩,(R (R (R Z4936 u14 14) u22 22) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z5181 u84 84),Z194,Z194⟩,⟨Z1378,(R Z5831 u127 127),Z1378,Z1378⟩,⟨(R u48 Z2408 48),(R Z6576 u99 99),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3651⟩,⟨⟨(R u65 Z421 65),(R (R Z5319 u26 26) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1746,(R Z6064 u28 28),Z1746,Z1746⟩,⟨(R u116 (R Z2718 u84 84) 116),Z6831,(R u116 (R Z2718 u84 84) 116),(R u116 (R Z2718 u84 84) 116)⟩,Z3868⟩,⟨⟨Z696,(R (R (R Z5411 u26 26) u90 90) u127 127),Z696,Z696⟩,⟨(R Z1971 u104 104),Z6238,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u121 Z2964 121),(R Z7100 u99 99),(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R (R Z4306 u26 26) u90 90)⟩,⟨⟨Z971,(R (R Z5647 u32 32) u117 117),Z971,Z971⟩,⟨Z2200,(R Z6410 u28 28),Z2200,Z2200⟩,⟨Z3375,Z7497,Z3375,Z3375⟩,(R (R Z4983 u14 14) u32 32)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33563 ok33563)
