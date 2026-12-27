import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s32363 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 112163608428616) (lf 90117) (lf 90117)) (node (lf 125905692565667) (lf 1117024664419172454) (lf 125905692565667) (lf 125905692565667)) (node (lf 972888033719779464) (lf 7969786148149640167432) (lf 972888033719779464) (lf 972888033719779464)) (lf 3162371)) (node (node (lf 1138699) (lf 9371927859933582409756) (lf 1138699) (lf 1138699)) (node (lf 95119232770189) (lf 1130525562193559572) (lf 95119232770189) (lf 95119232770189)) (node (lf 15101141137) (lf 7969687076654419230742) (lf 15101141137) (lf 15101141137)) (lf 3391803)) (node (node (lf 1319057) (lf 102261695397942) (lf 1319057) (lf 1319057)) (node (lf 101716973625493) (lf 1130522264866586662) (lf 101716973625493) (lf 101716973625493)) (node (lf 140202699612319) (lf 891817192172601406) (lf 140202699612319) (lf 140202699612319)) (lf 13422878792)) (node (node (lf 86322065875085) (lf 9371981919621785370682) (lf 86322065875085) (lf 86322065875085)) (node (lf 13356277955) (lf 6051162634893771505672) (lf 13356277955) (lf 13356277955)) (lf 69826572574799) (lf 1035937874518523976))) (node (node (node (lf 1138823) (lf 2031828) (lf 1138823) (lf 1138823)) (node (lf 88859811120685952352403462) (lf 16846143582) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410416439491) (lf 8191246156226359771144) (lf 120410416439491) (lf 120410416439491)) (lf 3178765)) (node (node (lf 81000834017453136196747268) (lf 8043645201829859950636) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 4228243499) (lf 137998776467478) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 8191246163922941165590) (lf 119311307530389) (lf 119311307530389)) (lf 3342667)) (node (node (lf 117108525670547) (lf 139652204838966) (lf 117108525670547) (lf 117108525670547)) (node (lf 172627285327898) (lf 1130507971886301232) (lf 172627285327898) (lf 172627285327898)) (node (lf 123709958062240) (lf 8781541996272953114686) (lf 123709958062240) (lf 123709958062240)) (lf 98967590363180)) (node (node (lf 6375596055) (lf 8855473088855513284672) (lf 6375596055) (lf 6375596055)) (node (lf 125907840311491) (lf 6051207670890045292552) (lf 125907840311491) (lf 125907840311491)) (lf 1144045712428351662) (lf 16644866183))) (node (node (node (lf 1409392645) (lf 15435907174) (lf 1409392645) (lf 1409392645)) (node (lf 101166882275492) (lf 1130522262853320712) (lf 101166882275492) (lf 101166882275492)) (node (lf 13758931085) (lf 7969759128750899150860) (lf 13758931085) (lf 13758931085)) (lf 3293463)) (node (node (lf 647215) (lf 136350985437228) (lf 647215) (lf 647215)) (node (lf 1450033) (lf 1130534358689366042) (lf 1450033) (lf 1450033)) (node (lf 136904298930389) (lf 8191327234213792120864) (lf 136904298930389) (lf 136904298930389)) (lf 3309929)) (node (node (lf 10604437638) (lf 139646433312822) (lf 10604437638) (lf 10604437638)) (node (lf 96114251527134608856825886) (lf 138004682702958) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 57731273252903) (lf 999910174930747466) (lf 57731273252903) (lf 57731273252903)) (lf 123157383012448)) (node (node (lf 10625756950164884652048) (lf 136353670594636) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172896167501956) (lf 7305604282303086018568) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 2056419) (lf 16644276252))) (node (node (node (lf 73735) (lf 864776894657511452) (lf 73735) (lf 73735)) (node (lf 90068884532267569981440010) (lf 1130512367516958732) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714443) (lf 693635713455046676) (lf 16040714443) (lf 16040714443)) (lf 3211559)) (node (node (lf 7600842271574581133446) (lf 136354073051226) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 11879686289) (lf 1130496975964553252) (lf 11879686289) (lf 11879686289)) (node (lf 1126020317460381850) (lf 909818391173873702) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3383707)) (node (node (lf 120409073901723) (lf 918836585679126586) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356162593) (lf 1130522267014070342) (lf 35738356162593) (lf 35738356162593)) (lf 199018987479114) (lf 864793387331960839)) (node (node (lf 2617548835) (lf 9371981937213971415130) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 6494001586253917896712) (lf 57729259987013) (lf 57729259987013)) (lf 2089211) (lf 13422362678)))) (node (node (node (node (lf 286727) (lf 15302459464) (lf 286727) (lf 286727)) (node (lf 12148056197) (lf 139654620758122) (lf 12148056197) (lf 12148056197)) (node (lf 50032947060803) (lf 101164197412872) (lf 50032947060803) (lf 50032947060803)) (lf 3227907)) (node (node (lf 614411) (lf 116560313548844) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 1130491477466808342) (lf 130304007577741) (lf 130304007577741)) (node (lf 1008919579920498832) (lf 7969732112650693017622) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 3277119)) (node (node (lf 1812111379) (lf 918839882200645686) (lf 1812111379) (lf 1812111379)) (node (lf 99517749035156) (lf 1130500274902138922) (lf 99517749035156) (lf 99517749035156)) (node (lf 9371954918371161129118) (lf 891820490707484740) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 15033491552)) (node (node (lf 87971467575436) (lf 1026932878112030784) (lf 87971467575436) (lf 87971467575436)) (node (lf 13624729795) (lf 7010393326728413020168) (lf 13624729795) (lf 13624729795)) (lf 110620845065368920025317422) (lf 123159530496096))) (node (node (node (lf 1204363) (lf 131956025983066) (lf 1204363) (lf 1204363)) (node (lf 1035923583015338118) (lf 1130485978969063432) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981896882577490058) (lf 8191327221019652587528) (lf 981896882577490058) (lf 981896882577490058)) (lf 3293453)) (node (node (lf 6346382602072256233604) (lf 1117004869317263404) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 1130494776270176282) (lf 7449600047) (lf 7449600047)) (node (lf 118761551708308) (lf 999881587628425238) (lf 118761551708308) (lf 118761551708308)) (lf 3391835)) (node (node (lf 117110136348821) (lf 1144034160575987766) (lf 117110136348821) (lf 117110136348821)) (node (lf 1126004372998078618) (lf 1130514568956166192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007363) (lf 1071961172301643838) (lf 15504007363) (lf 15504007363)) (lf 864785695783780396)) (node (node (lf 12819112095) (lf 1144019866924957760) (lf 12819112095) (lf 12819112095)) (node (lf 125908377215173) (lf 7010438362724686807048) (lf 125908377215173) (lf 125908377215173)) (lf 1657386792662138928) (lf 136354878021734))) (node (node (node (lf 4630814725) (lf 16107044970) (lf 4630814725) (lf 4630814725)) (node (lf 101166882259080) (lf 1130484879725854732) (lf 101166882259080) (lf 101166882259080)) (node (lf 5302214727) (lf 7305793435686459179020) (lf 5302214727) (lf 5302214727)) (lf 3277083)) (node (node (lf 1302673) (lf 116561118920768) (lf 1302673) (lf 1302673)) (node (lf 62125695672337) (lf 1130500274231050272) (lf 62125695672337) (lf 62125695672337)) (node (lf 136354476007636) (lf 7969786163542802956324) (lf 136354476007636) (lf 136354476007636)) (lf 3309935)) (node (node (lf 50031738724379) (lf 7527136375461634375738) (lf 50031738724379) (lf 50031738724379)) (node (lf 140200686117051) (lf 1130522266477199422) (lf 140200686117051) (lf 140200686117051)) (lf 131407143297191) (lf 16644472971)) (node (node (lf 106113677910173) (lf 15302557802) (lf 106113677910173) (lf 106113677910173)) (node (lf 6912811079) (lf 8781343808202534502408) (lf 6912811079) (lf 6912811079)) (lf 1859763) (lf 13691682892))) (node (node (node (lf 1122439) (lf 1144000075715231772) (lf 1122439) (lf 1122439)) (node (lf 6862972516324592599178) (lf 1130534357749841932) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214409) (lf 7305766418486741418004) (lf 13893214409) (lf 13893214409)) (lf 3326247)) (node (node (lf 3288473613) (lf 16644866228) (lf 3288473613) (lf 3288473613)) (node (lf 12953460881) (lf 1130512369127571492) (lf 12953460881) (lf 12953460881)) (node (lf 69825498701915) (lf 7969786166841337839658) (lf 69825498701915) (lf 69825498701915)) (lf 3539327)) (node (node (lf 8043618172539944263818) (lf 136353670447162) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691389105) (lf 1130522267282505802) (lf 106115691389105) (lf 106115691389105)) (lf 16175177901) (lf 981886982677020730)) (node (node (lf 11476967587) (lf 1144050659424714842) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 7305658325498614562824) (lf 57729259986953) (lf 57729259986953)) (lf 2048236) (lf 105565599039546)))) (node (node (node (node (lf 548883) (lf 14228750412) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 16845586458) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979607107) (lf 8191210127429340741640) (lf 58829979607107) (lf 58829979607107)) (lf 3318163)) (node (node (lf 1663115) (lf 1080958476085542956) (lf 1663115) (lf 1663115)) (node (lf 1062944631225090188) (lf 1130500273559961622) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1080987069563076752) (lf 7969759134248457289750) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 3522881)) (node (node (lf 12013707411) (lf 1035933474257109046) (lf 12013707411) (lf 12013707411)) (node (lf 136902151184565) (lf 1130511270018580522) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332690018337) (lf 108864000032838) (lf 53332690018337) (lf 53332690018337)) (lf 1867915)) (node (node (lf 2214846491) (lf 8855419045659984740416) (lf 2214846491) (lf 2214846491)) (node (lf 15235375299) (lf 5682263782215928414216) (lf 15235375299) (lf 15235375299)) (lf 132507192058031) (lf 1035947770123173978))) (node (node (node (lf 1597587) (lf 131956428636256) (lf 1597587) (lf 1597587)) (node (lf 12416589991) (lf 1130494775062216712) (lf 12416589991) (lf 12416589991)) (node (lf 182524098199620) (lf 7010429357724455305228) (lf 182524098199620) (lf 182524098199620)) (lf 3260687)) (node (node (lf 7527046286980775231620) (lf 981879283881033772) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 138001058578458) (lf 16040468655) (lf 16040468655)) (node (lf 6376071191) (lf 828755800259641370) (lf 6376071191) (lf 6376071191)) (lf 3318163)) (node (node (lf 954862087049461892) (lf 131956697071670) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1564735) (lf 138001461477438) (lf 1564735) (lf 1564735)) (node (lf 129757741859012) (lf 972885278631592004) (lf 129757741859012) (lf 129757741859012)) (lf 94567328989228)) (node (node (lf 14966579355) (lf 116561655185480) (lf 14966579355) (lf 14966579355)) (node (lf 117111747289221) (lf 7969669054559328321544) (lf 117111747289221) (lf 117111747289221)) (lf 132507192107185) (lf 16644137066))) (node (node (node (lf 13221568645) (lf 139654083887216) (lf 13221568645) (lf 13221568645)) (node (lf 58827026571307) (lf 1130491476795719692) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449731143) (lf 7305586274501646270484) (lf 7449731143) (lf 7449731143)) (lf 3211553)) (node (node (lf 1433739) (lf 119860995981402) (lf 1433739) (lf 1433739)) (node (lf 91882494649641645491191824) (lf 1130511269347491872) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232909840411) (lf 7305676356389798494246) (lf 52232909840411) (lf 52232909840411)) (lf 3482023)) (node (node (lf 85232590831888008332066826) (lf 864793390150582330) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140200551866527) (lf 1130534361105285182) (lf 140200551866527) (lf 140200551866527)) (lf 1071983720075411622) (lf 105557411676171)) (node (node (lf 123708011454621) (lf 136355549708400) (lf 123708011454621) (lf 123708011454621)) (node (lf 127007486189767) (lf 720650714149552136) (lf 127007486189767) (lf 127007486189767)) (lf 16712130791) (lf 1867956))) (node (node (node (lf 1122313) (lf 8043618171436002656284) (lf 1122313) (lf 1122313)) (node (lf 837765199679471754) (lf 1130493676355878932) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16175079631) (lf 7969885233938512265236) (lf 16175079631) (lf 16175079631)) (lf 3260715)) (node (node (lf 9731940489) (lf 136355549446256) (lf 9731940489) (lf 9731940489)) (node (lf 12550840499) (lf 1130534359360454692) (lf 12550840499) (lf 12550840499)) (node (lf 69825364451407) (lf 7305766430581369323562) (lf 69825364451407) (lf 69825364451407)) (lf 11543863340)) (node (node (lf 18143888236565) (lf 8486484160886587736122) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115624272048) (lf 1130534361910591562) (lf 106115624272048) (lf 106115624272048)) (lf 1080994217999302828) (lf 1144016569262653498)) (node (node (lf 15235080355) (lf 126459138883686) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745161) (lf 6494019600652427411464) (lf 57730333745161) (lf 57730333745161)) (lf 210015244501054) (lf 16644522042)))) (node (node (node (node (lf 1138821) (lf 14631469146) (lf 1138821) (lf 1138821)) (node (lf 10846928735012479320070) (lf 16845766704) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 8191237149027105013768) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 3211529)) (node (node (lf 80999653353768227677749252) (lf 8043618180232095678508) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 1130511268676403222) (lf 3288719399) (lf 3288719399)) (node (lf 14698569923) (lf 999900282413105174) (lf 14698569923) (lf 14698569923)) (lf 3227975)) (node (node (lf 14161240211) (lf 136352864206902) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1130525563669954602) (lf 1531963) (lf 1531963)) (node (lf 15101321433) (lf 1071975470918910040) (lf 15101321433) (lf 15101321433)) (lf 2031755)) (node (node (lf 2080595991) (lf 1080989267780304960) (lf 2080595991) (lf 2080595991)) (node (lf 112713432342723) (lf 7969660047360073564168) (lf 112713432342723) (lf 112713432342723)) (lf 1144046262788341934) (lf 1144034161180262490))) (node (node (node (lf 872488965) (lf 1867882) (lf 872488965) (lf 872488965)) (node (lf 11879620745) (lf 1130507969201946632) (lf 11879620745) (lf 11879620745)) (node (lf 13758980237) (lf 7010501415318493364236) (lf 13758980237) (lf 13758980237)) (lf 3227925)) (node (node (lf 385035) (lf 8855473077860397006892) (lf 385035) (lf 385035)) (node (lf 12819226791) (lf 1130514567479771162) (lf 12819226791) (lf 12819226791)) (node (lf 1777753) (lf 7305766421785276301338) (lf 1777753) (lf 1777753)) (lf 3490145)) (node (node (lf 10256632915856606773254) (lf 1080990361923141686) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356211759) (lf 138003206307928) (lf 35738356211759) (lf 35738356211759)) (node (lf 129757741613220) (lf 972886378143219782) (lf 129757741613220) (lf 129757741613220)) (lf 105565197000768)) (node (node (lf 8191210140627843104918) (lf 981894677043822664) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 7822338331541218279556) (lf 6272586614173472079880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056439) (lf 109961632350236))) (node (node (node (lf 11074183301) (lf 774704904928591900) (lf 11074183301) (lf 11074183301)) (node (lf 58827831861283) (lf 1130500272888872972) (lf 58827831861283) (lf 58827831861283)) (node (lf 1827023) (lf 7010456383720266088468) (lf 1827023) (lf 1827023)) (lf 3178789)) (node (node (lf 1695879) (lf 14228553834) (lf 1695879) (lf 1695879)) (node (lf 132503030849709) (lf 1130525562998865952) (lf 132503030849709) (lf 132503030849709)) (node (lf 122610245001371) (lf 8191210143922015158310) (lf 122610245001371) (lf 122610245001371)) (lf 3187075)) (node (node (lf 120407194837147) (lf 8265042167208377647162) (lf 120407194837147) (lf 120407194837147)) (node (lf 9371810785588751483038) (lf 1130525565414785092) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 62129454243913) (lf 126453166161974)) (node (node (lf 1008911880453079196) (lf 1080989269525135450) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1035941177416278150) (lf 7305649318299359805448) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16712122584) (lf 2031796))) (node (node (node (lf 1188989885118226438) (lf 8043645193033766928412) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 24741897609229) (lf 138001058529300) (lf 24741897609229) (lf 24741897609229)) (node (lf 16175079629) (lf 972858890352525332) (lf 16175079629) (lf 16175079629)) (lf 3244337)) (node (node (lf 10805715081) (lf 116560715268150) (lf 10805715081) (lf 10805715081)) (node (lf 12550824083) (lf 1130507971215212582) (lf 12550824083) (lf 12550824083)) (node (lf 140202833862875) (lf 891806191687614506) (lf 140202833862875) (lf 140202833862875)) (lf 1138742)) (node (node (lf 1279039888305635348) (lf 9371954898024021098554) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 106115221553312) (lf 138004682096744) (lf 106115221553312) (lf 106115221553312)) (lf 62129856929871) (lf 1080969471201902599)) (node (node (lf 1315075282931302404) (lf 1144046262049292400) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 119310502125705) (lf 7969759126551875895304) (lf 119310502125705) (lf 119310502125705)) (lf 1148555360443678942) (lf 15302393920))))) (node (node (node (node (node (lf 155653) (lf 14228717640) (lf 155653) (lf 155653)) (node (lf 125906229436579) (lf 9372026979807314968678) (lf 125906229436579) (lf 125906229436579)) (node (lf 1663051) (lf 855785093397463048) (lf 1663051) (lf 1663051)) (lf 3187075)) (node (node (lf 106507) (lf 8855473069064303984668) (lf 106507) (lf 106507)) (node (lf 130303739125925) (lf 1130534358286712852) (lf 130303739125925) (lf 130303739125925)) (node (lf 16174882961) (lf 693636812966674454) (lf 16174882961) (lf 16174882961)) (lf 3473723)) (node (node (lf 1450129) (lf 1080966172666970166) (lf 1450129) (lf 1450129)) (node (lf 101167217918116) (lf 1130525563401519142) (lf 101167217918116) (lf 101167217918116)) (node (lf 1144037465621479630) (lf 999903583229689918) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 1736839)) (node (node (lf 88521223348365) (lf 1144016568390074426) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 6124949611188743929864) (lf 13624713411) (lf 13624713411)) (lf 69826438324327) (lf 136352864755784))) (node (node (node (lf 1204359) (lf 123159932829786) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 16846274670) (lf 11745419427) (lf 11745419427)) (node (lf 8043708269824413548682) (lf 891787499989942280) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3195149)) (node (node (lf 112710479126669) (lf 1026926279699988524) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449468971) (lf 1130534358420930582) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 891795196571336726) (lf 117112149942421) (lf 117112149942421)) (lf 3457357)) (node (node (lf 117110136283283) (lf 1008926169741606966) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015911276699) (lf 1130511270421233712) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 909831585313407038) (lf 15504023779) (lf 15504023779)) (lf 94567328563244)) (node (node (lf 6375858207) (lf 1117019164310814784) (lf 6375858207) (lf 6375858207)) (node (lf 125908377182403) (lf 6124994647185017716744) (lf 125908377182403) (lf 125908377182403)) (lf 1974385) (lf 16644866187))) (node (node (node (lf 2483134469) (lf 131956831289446) (lf 2483134469) (lf 2483134469)) (node (lf 96768164659336) (lf 1130525561388253192) (lf 96768164659336) (lf 96768164659336)) (node (lf 15906480269) (lf 7010555458514021908492) (lf 15906480269) (lf 15906480269)) (lf 3162395)) (node (node (lf 81605370723245044590002182) (lf 1144008871808679980) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 35737416622125) (lf 1130493677161185312) (lf 35737416622125) (lf 35737416622125)) (node (lf 136903762026697) (lf 7010528450110397169700) (lf 136903762026697) (lf 136903762026697)) (lf 3391851)) (node (node (lf 1269787) (lf 1144046255204073526) (lf 1269787) (lf 1269787)) (node (lf 96114251527134608588390430) (lf 1130511271360757822) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 61029808136231) (lf 8781650089261079969866) (lf 61029808136231) (lf 61029808136231)) (lf 126455917895782)) (node (node (lf 87046201075363972919820304) (lf 8855473095452583051340) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 7453178234893030866952) (lf 1630279) (lf 1630279)) (lf 2056403) (lf 15302230060))) (node (node (node (lf 188423) (lf 981870486713974812) (lf 188423) (lf 188423)) (node (lf 102816082665643) (lf 1130514566540247052) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 7010483405318030360596) (lf 14966972615) (lf 14966972615)) (lf 3227943)) (node (node (lf 1187857) (lf 136354475704416) (lf 1187857) (lf 1187857)) (node (lf 16174686381) (lf 1130500274499485732) (lf 16174686381) (lf 16174686381)) (node (lf 9224371956382669815962) (lf 8781559997477323096102) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3408255)) (node (node (lf 120409073868947) (lf 981901279482298426) (lf 120409073868947) (lf 120409073868947)) (node (lf 175926223028272) (lf 1130525565549002822) (lf 175926223028272) (lf 175926223028272)) (lf 199018987479082) (lf 864793387331960843)) (node (node (lf 2885984291) (lf 1080983764853407834) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 828753600028393480) (lf 40136939708425) (lf 40136939708425)) (lf 2056411) (lf 868406)))) (node (node (node (node (lf 548871) (lf 13422641224) (lf 548871) (lf 548871)) (node (lf 15369412773) (lf 1144050660901109872) (lf 15369412773) (lf 15369412773)) (node (lf 58829979623499) (lf 1071957875511640072) (lf 58829979623499) (lf 58829979623499)) (lf 3252619)) (node (node (lf 1155211) (lf 864785690750533676) (lf 1155211) (lf 1155211)) (node (lf 792728653582860428) (lf 1130493676490096662) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1080977173958426768) (lf 8191102048734865047574) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 3350935)) (node (node (lf 1812127763) (lf 116561117970486) (lf 1812127763) (lf 1812127763)) (node (lf 101167217803412) (lf 138001058709546) (lf 101167217803412) (lf 101167217803412)) (node (lf 1144037465621381278) (lf 107764488405060) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 15033524320)) (node (node (lf 86321998758028) (lf 1144030866470584384) (lf 86321998758028) (lf 86321998758028)) (node (lf 14161600707) (lf 7305541231908302716936) (lf 14161600707) (lf 14161600707)) (lf 110621361578709332299202606) (lf 16644735111))) (node (node (node (lf 1335435) (lf 16644784218) (lf 1335435) (lf 1335435)) (node (lf 11879637157) (lf 1130488177992351752) (lf 11879637157) (lf 11879637157)) (node (lf 981897982089117834) (lf 972852293282758664) (lf 981897982089117834) (lf 981897982089117834)) (lf 3162383)) (node (node (lf 7526974222789667537028) (lf 9371864818334892130348) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 93468823470106) (lf 11879702699) (lf 11879702699)) (node (lf 117112082825364) (lf 828750302701420570) (lf 117112082825364) (lf 117112082825364)) (lf 3473755)) (node (node (lf 117110136283269) (lf 1144037459110920246) (lf 117110136283269) (lf 117110136283269)) (node (lf 1126004372998013082) (lf 1130525564072607792) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15504007331) (lf 7969885260326791331908) (lf 15504007331) (lf 15504007331)) (lf 981879282806915079)) (node (node (lf 14966595743) (lf 9372026958916594040896) (lf 14966595743) (lf 14966595743)) (node (lf 117111478853765) (lf 7231799291609604079624) (lf 117111478853765) (lf 117111478853765)) (lf 202317723713584) (lf 1144040758250029158))) (node (node (node (lf 9463472261) (lf 2031722) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1130485979237498892) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 891789699013197836) (lf 6375989323) (lf 6375989323)) (lf 3391773)) (node (node (lf 1433745) (lf 116561924227148) (lf 1433745) (lf 1433745)) (node (lf 62126769446929) (lf 138001058627616) (lf 62126769446929) (lf 62126769446929)) (node (lf 136354006204616) (lf 8191246171619522560036) (lf 136354006204616) (lf 136354006204616)) (lf 3342703)) (node (node (lf 50031738740763) (lf 954868686601584698) (lf 50031738740763) (lf 50031738740763)) (node (lf 140200686117039) (lf 1130525565012131902) (lf 140200686117039) (lf 140200686117039)) (lf 135805189808295) (lf 139650057429118)) (node (node (lf 123705863954589) (lf 16644866260) (lf 123705863954589) (lf 123705863954589)) (node (lf 98531217785703672605851654) (lf 6493974564656153624584) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 1728691) (lf 1736884))) (node (node (node (lf 1237127) (lf 7084387479601361141788) (lf 1237127) (lf 1237127)) (node (lf 783720904639398026) (lf 1130485979774369812) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 15101190349) (lf 855765300040679444) (lf 15101190349) (lf 15101190349)) (lf 3162411)) (node (node (lf 2214731785) (lf 139653279023230) (lf 2214731785) (lf 2214731785)) (node (lf 16174817457) (lf 1130514568150859812) (lf 16174817457) (lf 16174817457)) (node (lf 8523620447) (lf 855785095679164458) (lf 8523620447) (lf 8523620447)) (lf 16644136967)) (node (node (lf 8043618171440365453450) (lf 1144030866067931194) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691389089) (lf 122059347443786) (lf 106115691389089) (lf 106115691389089)) (lf 15906676941) (lf 1035930177937129530)) (node (node (lf 12013838499) (lf 136354744500320) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745221) (lf 7453232278088559411208) (lf 57730333745221) (lf 57730333745221)) (lf 69826438225983) (lf 15302344762)))) (node (node (node (node (lf 548899) (lf 15302492236) (lf 548899) (lf 548899)) (node (lf 125906229436549) (lf 16845635616) (lf 125906229436549) (lf 125906229436549)) (node (lf 99739700883462732043010058) (lf 8781505937789120135176) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 3482023)) (node (node (lf 1155085) (lf 1144008871808253996) (lf 1155085) (lf 1155085)) (node (lf 1062946280693858444) (lf 12349259798) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698586323) (lf 7010555464011580047382) (lf 14698586323) (lf 14698586323)) (lf 3547567)) (node (node (lf 14161191059) (lf 105560230330422) (lf 14161191059) (lf 14161191059)) (node (lf 16711622837) (lf 1130512369530224682) (lf 16711622837) (lf 16711622837)) (node (lf 193520556818520) (lf 1071965575314260038) (lf 193520556818520) (lf 193520556818520)) (lf 15436144742)) (node (node (lf 2214846487) (lf 9371927879724791709760) (lf 2214846487) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 7010429355525432049672) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 140203907735727) (lf 119855827992666))) (node (node (node (lf 1597603) (lf 16644833376) (lf 1597603) (lf 1597603)) (node (lf 11879637129) (lf 1130496974085505032) (lf 11879637129) (lf 11879637129)) (node (lf 182524098150412) (lf 828747003226963980) (lf 182524098150412) (lf 182524098150412)) (lf 3293455)) (node (node (lf 139275) (lf 1117012565898772524) (lf 139275) (lf 139275)) (node (lf 11745452199) (lf 1130507970409906202) (lf 11745452199) (lf 11745452199)) (node (lf 5973270551) (lf 7010555466210603302938) (lf 5973270551) (lf 5973270551)) (lf 3408225)) (node (node (lf 954862087519248516) (lf 16644866102) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 35738356244535) (lf 13289062470) (lf 35738356244535) (lf 35738356244535)) (node (lf 129757741858980) (lf 999906876395864132) (lf 129757741858980) (lf 129757741858980)) (lf 136350985707564)) (node (node (lf 12819095703) (lf 1080980472224153672) (lf 12819095703) (lf 12819095703)) (node (lf 125907840311429) (lf 8191029983444245594120) (lf 125907840311429) (lf 125907840311429)) (lf 16175194289) (lf 139647305891946))) (node (node (node (lf 10000375941) (lf 17047683198) (lf 10000375941) (lf 10000375941)) (node (lf 32438613270563) (lf 1130493675819008012) (lf 32438613270563) (lf 32438613270563)) (node (lf 7449862223) (lf 8191029990041315360788) (lf 7449862223) (lf 7449862223)) (lf 3244321)) (node (node (lf 1695883) (lf 123159530864736) (lf 1695883) (lf 1695883)) (node (lf 11216124835161333678096) (lf 108862389141536) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 190221820584010) (lf 8781415882289246978086) (lf 190221820584010) (lf 190221820584010)) (lf 3539313)) (node (node (lf 85232590957989897477251082) (lf 8855301948771138011194) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144299262110) (lf 1130512371275055172) (lf 864796144299262110) (lf 864796144299262110)) (lf 1108012517094375590) (lf 105562444922934)) (node (node (lf 123708011454609) (lf 139654621462654) (lf 123708011454609) (lf 123708011454609)) (node (lf 927851487757353094) (lf 6125057697579801018376) (lf 927851487757353094) (lf 927851487757353094)) (lf 17114783975) (lf 15436513382))) (node (node (node (lf 1188959098322862084) (lf 837755299711893532) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1417261) (lf 1130494775867523092) (lf 1417261) (lf 1417261)) (node (lf 15101173961) (lf 8191246162823429537812) (lf 15101173961) (lf 15101173961)) (lf 3309867)) (node (node (lf 10805715085) (lf 139654621200510) (lf 10805715085) (lf 10805715085)) (node (lf 12148170915) (lf 1130496976098770982) (lf 12148170915) (lf 12148170915)) (node (lf 8523604047) (lf 7453340383171314171946) (lf 8523604047) (lf 8523604047)) (lf 1474695)) (node (node (lf 18143888236557) (lf 981886980462428218) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115624272032) (lf 1130534362850115672) (lf 106115624272032) (lf 106115624272032)) (lf 1957999) (lf 1035933476740448320)) (node (node (lf 12013887651) (lf 136354878750822) (lf 12013887651) (lf 12013887651)) (node (lf 13490512069) (lf 7010528434717234380808) (lf 13490512069) (lf 13490512069)) (lf 1720444884026638398) (lf 139650460008506)))) (node (node (node (node (lf 1204357) (lf 15034122336) (lf 1204357) (lf 1204357)) (node (lf 10847144907794593103878) (lf 2056376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813212455107) (lf 882780300735184904) (lf 113813212455107) (lf 113813212455107)) (lf 3227913)) (node (node (lf 81000833945388945089052676) (lf 837764095804915756) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 4228259887) (lf 1130512368188047382) (lf 4228259887) (lf 4228259887)) (node (lf 14698569875) (lf 101165136936982) (lf 14698569875) (lf 14698569875)) (lf 3293511)) (node (node (lf 1220629) (lf 1035940071326974006) (lf 1220629) (lf 1220629)) (node (lf 34638576050203) (lf 138000118644778) (lf 34638576050203) (lf 34638576050203)) (node (lf 123710025179297) (lf 1071978769453793374) (lf 123710025179297) (lf 123710025179297)) (lf 17046757502)) (node (node (lf 4228112411) (lf 136354744238144) (lf 4228112411) (lf 4228112411)) (node (lf 117111478853827) (lf 8191020976244990836744) (lf 117111478853827) (lf 117111478853827)) (lf 1080995317645164718) (lf 1144034161448697946))) (node (node (node (lf 1409359877) (lf 16107995248) (lf 1409359877) (lf 1409359877)) (node (lf 12416491657) (lf 1130511267736879112) (lf 12416491657) (lf 12416491657)) (node (lf 112713566560397) (lf 7969732107153134878732) (lf 112713566560397) (lf 112713566560397)) (lf 3162391)) (node (node (lf 647179) (lf 1117019162968637484) (lf 647179) (lf 647179)) (node (lf 16040452263) (lf 1130522264061280282) (lf 16040452263) (lf 16040452263)) (node (lf 6510288969) (lf 972862188887408666) (lf 6510288969) (lf 6510288969)) (lf 3514795)) (node (node (lf 86871553228934) (lf 136354877718582) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823350956087) (lf 14899675230) (lf 69823350956087) (lf 69823350956087)) (node (lf 1892455) (lf 999907975907491910) (lf 1892455) (lf 1892455)) (lf 112162266734668)) (node (node (lf 1318945) (lf 1117012567777820744) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 6493947543058389352456) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2023651) (lf 119857237147676))) (node (node (node (lf 13221666949) (lf 8855211860285916020764) (lf 13221666949) (lf 13221666949)) (node (lf 90067113590792198824411146) (lf 138001058463756) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1958095) (lf 7305604288900155785236) (lf 1958095) (lf 1958095)) (lf 3195173)) (node (node (lf 1433759) (lf 131955623886960) (lf 1433759) (lf 1433759)) (node (lf 12953460911) (lf 137999447556128) (lf 12953460911) (lf 12953460911)) (node (lf 1126021967331868874) (lf 7453376409769309945894) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3219847)) (node (node (lf 102814874558611) (lf 8855337977568157040698) (lf 102814874558611) (lf 102814874558611)) (node (lf 1144019871287591070) (lf 138001863475268) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 197919610052710) (lf 16644137014)) (node (node (lf 1008911880453079184) (lf 1144039664308437082) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1035941177349128326) (lf 738665112659066888) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16712122552) (lf 17047126142))) (node (node (node (lf 13490004101) (lf 9371810766343270563868) (lf 13490004101) (lf 13490004101)) (node (lf 26941055082509) (lf 1130507970007253012) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101173905) (lf 999880488116797460) (lf 15101173905) (lf 15101173905)) (lf 3260721)) (node (node (lf 11879456905) (lf 981886979388424246) (lf 11879456905) (lf 11879456905)) (node (lf 101716973740197) (lf 1130511269750145062) (lf 101716973740197) (lf 101716973740197)) (node (lf 140202833862863) (lf 8781541985277836836906) (lf 140202833862863) (lf 140202833862863)) (lf 12483354682)) (node (node (lf 1279038238836817932) (lf 1144039662160953402) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1597507) (lf 5534653800828964536328) (lf 1597507) (lf 1597507)) (lf 62129856929839) (lf 136352327884864)) (node (node (lf 160531180961796) (lf 139654621593726) (lf 160531180961796) (lf 160531180961796)) (node (lf 13490495625) (lf 7010555456314998652936) (lf 13490495625) (lf 13490495625)) (lf 1148555360443678910) (lf 12885770304))))) (node (node (node (node (node (lf 286725) (lf 119860189937736) (lf 286725) (lf 286725)) (node (lf 12148121765) (lf 1144050660230021222) (lf 12148121765) (lf 12148121765)) (node (lf 50033081294923) (lf 882806691161735176) (lf 50033081294923) (lf 50033081294923)) (lf 3195139)) (node (node (lf 221195) (lf 9371981903129110954012) (lf 221195) (lf 221195)) (node (lf 97318390243469) (lf 84672461881366) (lf 97318390243469) (lf 97318390243469)) (node (lf 16175079569) (lf 8191075027137100775446) (lf 16175079569) (lf 16175079569)) (lf 3211583)) (node (node (lf 1204243) (lf 136351924568118) (lf 1204243) (lf 1204243)) (node (lf 101167217918100) (lf 137999850209318) (lf 101167217918100) (lf 101167217918100)) (node (lf 1008928926708908190) (lf 104465953521726) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 14630838362)) (node (node (lf 720662262378037388) (lf 9372026955618059157562) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14161584323) (lf 6272523563778688778248) (lf 14161584323) (lf 14161584323)) (lf 61030076833871) (lf 1144024265575612488))) (node (node (node (lf 1335431) (lf 15302606938) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1130480481410842632) (lf 15503515811) (lf 15503515811)) (node (lf 927853687049044106) (lf 8781541966586139164680) (lf 927853687049044106) (lf 927853687049044106)) (lf 3244301)) (node (node (lf 112710479093893) (lf 1116998272247398444) (lf 112710479093893) (lf 112710479093893)) (node (lf 4228243495) (lf 1130491477735243802) (lf 4228243495) (lf 4228243495)) (node (lf 119311307415701) (lf 909809595080851478) (lf 119311307415701) (lf 119311307415701)) (lf 3424599)) (node (node (lf 99516339626117) (lf 125358956036150) (lf 99516339626117) (lf 99516339626117)) (node (lf 105015911211163) (lf 1130512369932877872) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 8191327250706466537534) (lf 15369789635) (lf 15369789635)) (lf 837764092583575559)) (node (node (lf 10805829787) (lf 1080969471202246720) (lf 10805829787) (lf 10805829787)) (node (lf 117111747322053) (lf 6272568599774962565128) (lf 117111747322053) (lf 117111747322053)) (lf 62129856913457) (lf 126453166194790))) (node (node (node (lf 4630618117) (lf 16644882534) (lf 4630618117) (lf 4630618117)) (node (lf 101166211170440) (lf 137997836943368) (lf 101166211170440) (lf 101166211170440)) (node (lf 1062962225558880396) (lf 7969786150348663422988) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 3195163)) (node (node (lf 1187979) (lf 9372026947921477763116) (lf 1187979) (lf 1187979)) (node (lf 35737416605713) (lf 1130494776672829472) (lf 35737416605713) (lf 35737416605713)) (node (lf 136904298930377) (lf 7969759141945038684196) (lf 136904298930377) (lf 136904298930377)) (lf 3457387)) (node (node (lf 32437539397651) (lf 139654620758070) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691405487) (lf 1130512370872401982) (lf 106115691405487) (lf 106115691405487)) (node (lf 1612349146718330950) (lf 1071967769371410506) (lf 1612349146718330950) (lf 1612349146718330950)) (lf 12080701546)) (node (node (lf 10625756967207516225552) (lf 125359359688800) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5302198343) (lf 7969687068957837836296) (lf 5302198343) (lf 5302198343)) (lf 2056371) (lf 16644407340))) (node (node (node (lf 319495) (lf 1035913683047727132) (lf 319495) (lf 319495)) (node (lf 102815948431523) (lf 1130525561656688652) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040714439) (lf 7305676346494193844244) (lf 16040714439) (lf 16040714439)) (lf 3260711)) (node (node (lf 1140957193) (lf 15302295658) (lf 1140957193) (lf 1140957193)) (node (lf 132504104607917) (lf 138001058660388) (lf 132504104607917) (lf 132504104607917)) (node (lf 1826911) (lf 8191327237512327004198) (lf 1826911) (lf 1826911)) (lf 3473791)) (node (node (lf 6862900449933387776138) (lf 125358554169402) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 175926223028256) (lf 138001997692998) (lf 175926223028256) (lf 175926223028256)) (lf 16175177957) (lf 864793392365174842)) (node (node (lf 2886000675) (lf 1144034160576118874) (lf 2886000675) (lf 2886000675)) (node (lf 57730333745223) (lf 7010510420318724866056) (lf 57730333745223) (lf 57730333745223)) (lf 2056379) (lf 2031670)))) (node (node (node (node (lf 286731) (lf 16644636744) (lf 286731) (lf 286731)) (node (lf 99517413499013) (lf 16845471756) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829174300739) (lf 7305766411889671651336) (lf 58829174300739) (lf 58829174300739)) (lf 3285391)) (node (node (lf 1269899) (lf 981879282806997036) (lf 1269899) (lf 1269899)) (node (lf 1062946280693907620) (lf 1130494776001740822) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1080987069697327248) (lf 7010528442413815775254) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 3375425)) (node (node (lf 10134659219) (lf 981890277923356726) (lf 10134659219) (lf 10134659219)) (node (lf 34638307581975) (lf 104465013653546) (lf 34638307581975) (lf 34638307581975)) (node (lf 1144036915530023070) (lf 1071964475802632260) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 1867783)) (node (node (lf 87971467526284) (lf 1026940574693539904) (lf 87971467526284) (lf 87971467526284)) (node (lf 15235342531) (lf 7453115184498247565320) (lf 15235342531) (lf 15235342531)) (lf 140203907735783) (lf 16644735115))) (node (node (node (lf 1597579) (lf 139652607492186) (lf 1597579) (lf 1597579)) (node (lf 12416508069) (lf 1130491476527284232) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 999873891047030792) (lf 1679437) (lf 1679437)) (lf 3211535)) (node (node (lf 7527046280383705464964) (lf 125358554054700) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 1130496975293464602) (lf 11879702695) (lf 11879702695)) (node (lf 118761551593620) (lf 7010483408616565243930) (lf 118761551593620) (lf 118761551593620)) (lf 3490139)) (node (node (lf 810733704834072708) (lf 126459138850870) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1126002723126591642) (lf 138000521297968) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130307497681093) (lf 8191246189211708604484) (lf 130307497681093) (lf 130307497681093)) (lf 981879286095626284)) (node (node (lf 10671579287) (lf 1144050657679884352) (lf 10671579287) (lf 10671579287)) (node (lf 125907571875973) (lf 7305586267904576503816) (lf 125907571875973) (lf 125907571875973)) (lf 202317723664432) (lf 1144040757645852683))) (node (node (node (lf 10000343173) (lf 17046683754) (lf 10000343173) (lf 10000343173)) (node (lf 25841543503907) (lf 1130488178260787212) (lf 25841543503907) (lf 25841543503907)) (node (lf 7449731147) (lf 5682272796012252938260) (lf 7449731147) (lf 7449731147)) (lf 3473693)) (node (node (lf 1695889) (lf 125358017249356) (lf 1695889) (lf 1695889)) (node (lf 11215908654132681342992) (lf 104464342564896) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 136354476007624) (lf 891802893152731172) (lf 136354476007624) (lf 136354476007624)) (lf 3375473)) (node (node (lf 50031738707987) (lf 8043645209526441345082) (lf 50031738707987) (lf 50031738707987)) (node (lf 140200686117023) (lf 138001460822078) (lf 140200686117023) (lf 140200686117023)) (lf 1108016365720846534) (lf 139650057461886)) (node (node (lf 123708011454623) (lf 136354878619750) (lf 123708011454623) (lf 123708011454623)) (node (lf 113812943986883) (lf 7231844327605877866504) (lf 113812943986883) (lf 113812943986883)) (lf 1126035161941164210) (lf 14631207002))) (node (node (node (lf 1368199) (lf 7379535384781250838556) (lf 1368199) (lf 1368199)) (node (lf 837765199746654346) (lf 1130488178797658132) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 15101190345) (lf 7305793440084505690132) (lf 15101190345) (lf 15101190345)) (lf 3195179)) (node (node (lf 3288473609) (lf 16644472938) (lf 3288473609) (lf 3288473609)) (node (lf 16174686353) (lf 1130525563267301412) (lf 16174686353) (lf 16174686353)) (node (lf 6376087631) (lf 891813892698193962) (lf 6376087631) (lf 6376087631)) (lf 10470088732)) (node (node (lf 8043618172539877081226) (lf 8265123232001670463546) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691323553) (lf 1130525565817438282) (lf 106115691323553) (lf 106115691323553)) (lf 15906676909) (lf 1035930178205564986)) (node (node (lf 11476983971) (lf 1144039664711090272) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 747672311913824264) (lf 48933166948361) (lf 48933166948361)) (lf 210015244632158) (lf 12483117114)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126457528238156) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113556504708) (lf 16845684774) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 99740291179273090748661770) (lf 7305793433487435923464) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 3383707)) (node (node (lf 42333143932933) (lf 7084387488397454164012) (lf 42333143932933) (lf 42333143932933)) (node (lf 1433647) (lf 138001058545686) (lf 1433647) (lf 1433647)) (node (lf 14295916739) (lf 7305703369191469744150) (lf 14295916739) (lf 14295916739)) (lf 3178821)) (node (node (lf 10403111059) (lf 136352327270454) (lf 10403111059) (lf 10403111059)) (node (lf 16711688377) (lf 1130514568553513002) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457315872) (lf 999910180299456586) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 1138794)) (node (node (lf 4228128799) (lf 1035953271506518080) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 7305577260705321746440) (lf 1613893) (lf 1613893)) (lf 140203773452495) (lf 119856096428122))) (node (node (node (lf 7158066364012550996100) (lf 139653010145376) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416508041) (lf 1130500272620437512) (lf 12416508041) (lf 12416508041)) (node (lf 13758980293) (lf 7010456379322219577356) (lf 13758980293) (lf 13758980293)) (lf 3326223)) (node (node (lf 139271) (lf 9371927868729675431980) (lf 139271) (lf 139271)) (node (lf 12819226795) (lf 1130511268944838682) (lf 12819226795) (lf 12819226795)) (node (lf 6375923735) (lf 855785094605422618) (lf 6375923735) (lf 6375923735)) (lf 3440993)) (node (node (lf 1237015) (lf 139653278580790) (lf 1237015) (lf 1237015)) (node (lf 35738356244527) (lf 138001998348358) (lf 35738356244527) (lf 35738356244527)) (node (lf 125909249589412) (lf 909835983359918150) (lf 125909249589412) (lf 125909249589412)) (lf 1144008871808172039)) (node (node (lf 14966579351) (lf 1144030867007455304) (lf 14966579351) (lf 14966579351)) (node (lf 125908377182341) (lf 675614717875765256) (lf 125908377182341) (lf 125908377182341)) (lf 16175177905) (lf 136355549110384))) (node (node (node (lf 11074117765) (lf 7379472334386467536924) (lf 11074117765) (lf 11074117765)) (node (lf 58827831877675) (lf 1130494775330652172) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695947) (lf 675621314945531924) (lf 1695947) (lf 1695947)) (lf 3277089)) (node (node (lf 1302663) (lf 15302557876) (lf 1302663) (lf 1302663)) (node (lf 11216124835161333661712) (lf 1130512368859136032) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 190221820583962) (lf 855785095410728998) (lf 190221820583962) (lf 190221820583962)) (lf 3252619)) (node (node (lf 85232590957989897410068490) (lf 1116998273186922554) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1144019871287689390) (lf 1130514570298343492) (lf 1144019871287689390) (lf 1144019871287689390)) (lf 1108016365720617126) (lf 109960223064118)) (node (node (lf 864779649745649808) (lf 1026943874973302874) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 8486430125394151096454) (lf 6272631650169745866760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 139654621749478) (lf 1474666))) (node (node (node (lf 9740205138888510980100) (lf 9371783744745506291740) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 1130496974890811412) (lf 26941055131685) (lf 26941055131685)) (node (lf 16174915785) (lf 891794097059708948) (lf 16174915785) (lf 16174915785)) (lf 3178801)) (node (node (lf 11879456909) (lf 864793387331960886) (lf 11879456909) (lf 11879456909)) (node (lf 12148170899) (lf 1130500274633703462) (lf 12148170899) (lf 12148170899)) (node (lf 105785658228184424664121374) (lf 855777394668585002) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 1474699)) (node (node (lf 15944730714125) (lf 8855419042361449857082) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624206496) (lf 138003608305758) (lf 106115624206496) (lf 106115624206496)) (lf 62129856929895) (lf 105560230330375)) (node (node (lf 15235113123) (lf 1144040764491153510) (lf 15235113123) (lf 15235113123)) (node (lf 14564270279) (lf 7305676339897124077576) (lf 14564270279) (lf 14564270279)) (lf 140204310257855) (lf 109964048269376)))) (node (node (node (node (lf 1335429) (lf 1867988) (lf 1335429) (lf 1335429)) (node (lf 10847144912192639614982) (lf 16845881406) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416455883) (lf 7453376393276635529224) (lf 120410416455883) (lf 120410416455883)) (lf 3260681)) (node (node (lf 81000834017446539126980612) (lf 9371783753541599313964) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449485359) (lf 1130514567211335702) (lf 7449485359) (lf 7449485359)) (node (lf 981901281160872082) (lf 882787997316579350) (lf 981901281160872082) (lf 981901281160872082)) (lf 3195211)) (node (node (lf 1243008891726479364) (lf 1144026463994478646) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 172627486793770) (lf 1130534359763107882) (lf 172627486793770) (lf 172627486793770)) (node (lf 15101321377) (lf 8191237178713918963774) (lf 15101321377) (lf 15101321377)) (lf 17046790270)) (node (node (lf 6375596059) (lf 1144039662563606592) (lf 6375596059) (lf 6375596059)) (node (lf 125907571876035) (lf 666607518621007880) (lf 125907571876035) (lf 125907571876035)) (lf 1144046262788145326) (lf 136354475335776))) (node (node (node (lf 2483101701) (lf 2031844) (lf 2483101701) (lf 2483101701)) (node (lf 12416589961) (lf 1130512367248523272) (lf 12416589961) (lf 12416589961)) (node (lf 130305886871693) (lf 828755799320117260) (lf 130305886871693) (lf 130305886871693)) (lf 3227927)) (node (node (lf 647175) (lf 9371981911925203976236) (lf 647175) (lf 647175)) (node (lf 16040583343) (lf 1130525562596212762) (lf 16040583343) (lf 16040583343)) (node (lf 189122443157576) (lf 8191237162221244547104) (lf 189122443157576) (lf 189122443157576)) (lf 3408231)) (node (node (lf 86871553228934) (lf 1144040757645852726) (lf 86871553228934) (lf 86871553228934)) (node (lf 69823216705591) (lf 138003608961118) (lf 69823216705591) (lf 69823216705591)) (node (lf 61029942616135) (lf 8781650087062056714310) (lf 61029942616135) (lf 61029942616135)) (lf 14228553863)) (node (node (lf 53330676293661) (lf 9371927884122838220872) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 828747002958528520) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2023635) (lf 15302098972))) (node (node (node (lf 13221798021) (lf 9371720694350722990108) (lf 13221798021) (lf 13221798021)) (node (lf 90068884478223274941366282) (lf 1130507969470382092) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198023) (lf 7969687075554907602964) (lf 13893198023) (lf 13893198023)) (lf 3227941)) (node (node (lf 1695903) (lf 16644735156) (lf 1695903) (lf 1695903)) (node (lf 16174686383) (lf 1130534359092019232) (lf 16174686383) (lf 16174686383)) (node (lf 1126021967331868826) (lf 8191246172719034187814) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3416479)) (node (node (lf 120407060603027) (lf 9371846811632964010042) (lf 120407060603027) (lf 120407060603027)) (node (lf 1144019321196232862) (lf 1130534361507938372) (lf 1144019321196232862) (lf 1144019321196232862)) (lf 1621357445551800392) (lf 139646432886795)) (node (node (lf 1008911880453062800) (lf 1035947768177016922) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 1646665) (lf 8781388844198808289288) (lf 1646665) (lf 1646665)) (lf 136905708208312) (lf 12482723894))) (node (node (node (lf 13490069641) (lf 8043681221830785957916) (lf 13490069641) (lf 13490069641)) (node (lf 97318390292645) (lf 1130512368053829652) (lf 97318390292645) (lf 97318390292645)) (node (lf 16174915729) (lf 828747003898052630) (lf 16174915729) (lf 16174915729)) (lf 3309873)) (node (node (lf 1187977) (lf 125356808290358) (lf 1187977) (lf 1187977)) (node (lf 101716973740181) (lf 1130512369261789222) (lf 101716973740181) (lf 101716973740181)) (node (lf 140202833862815) (lf 7305766433879904206896) (lf 140202833862815) (lf 140202833862815)) (lf 12483387450)) (node (node (lf 88521223397525) (lf 1035930175990972474) (lf 88521223397525) (lf 88521223397525)) (node (lf 5033730115) (lf 5682227753418909384712) (lf 5033730115) (lf 5033730115)) (lf 69826572574823) (lf 1144019866924613643)) (node (node (lf 12148056227) (lf 1080990361923174502) (lf 12148056227) (lf 12148056227)) (node (lf 119310502109321) (lf 7305703361494888349704) (lf 119310502109321) (lf 119310502109321)) (lf 1148555360443547838) (lf 16644571200))))) (node (node (node (node (node (lf 548869) (lf 123158724870216) (lf 548869) (lf 548869)) (node (lf 15369347237) (lf 136355548889194) (lf 15369347237) (lf 15369347237)) (node (lf 58829174317131) (lf 891813890416492552) (lf 58829174317131) (lf 58829174317131)) (lf 3219847)) (node (node (lf 352267) (lf 1144050655263965212) (lf 352267) (lf 352267)) (node (lf 130304007577765) (lf 1130488178931875862) (lf 130304007577765) (lf 130304007577765)) (node (lf 1080987069697327304) (lf 7305649325995941199894) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 3244351)) (node (node (lf 1543675923) (lf 1144016568389681206) (lf 1543675923) (lf 1543675923)) (node (lf 828761849185206420) (lf 1130534359494672422) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1144037465621479582) (lf 1071961177267748926) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 14630871130)) (node (node (lf 87971467575444) (lf 1144050657277231162) (lf 87971467575444) (lf 87971467575444)) (node (lf 15235326147) (lf 6493884492663606050824) (lf 15235326147) (lf 15235326147)) (lf 69826438324303) (lf 136353133191244))) (node (node (node (lf 1597575) (lf 126458467762266) (lf 1597575) (lf 1597575)) (node (lf 15503581351) (lf 1130484879457419272) (lf 15503581351) (lf 15503581351)) (node (lf 981897982156300426) (lf 7969903241739952013320) (lf 981897982156300426) (lf 981897982156300426)) (lf 3260685)) (node (node (lf 112711552966797) (lf 9371810775139363586092) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 1130493676758532122) (lf 7449468967) (lf 7449468967)) (node (lf 118761551708356) (lf 8191327228716233981974) (lf 118761551708356) (lf 118761551708356)) (lf 3227993)) (node (node (lf 117108525670533) (lf 1035947767908483126) (lf 117108525670533) (lf 117108525670533)) (node (lf 1126004372998078634) (lf 111062486171696) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15369789603) (lf 8781650082664010203198) (lf 15369789603) (lf 15369789603)) (lf 837764098019508268)) (node (node (lf 10805829783) (lf 136352327614528) (lf 10805829783) (lf 10805829783)) (node (lf 125907840344261) (lf 6493929528659879837704) (lf 125907840344261) (lf 125907840344261)) (lf 202317723713640) (lf 1080990363735162982))) (node (node (node (lf 2483200005) (lf 139653412798566) (lf 2483200005) (lf 2483200005)) (node (lf 101166882275464) (lf 1130534357481406472) (lf 101166882275464) (lf 101166882275464)) (node (lf 1695823) (lf 7305766414088694906892) (lf 1695823) (lf 1695823)) (lf 3244315)) (node (node (lf 1187975) (lf 1144050656337707052) (lf 1187975) (lf 1187975)) (node (lf 62126769446957) (lf 1130496975696117792) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159866671304) (lf 7010555471708161441828) (lf 123159866671304) (lf 123159866671304)) (lf 3285391)) (node (node (lf 50029725442067) (lf 7379562422871689527354) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691405471) (lf 1130514569895690302) (lf 106115691405471) (lf 106115691405471)) (node (lf 127008828350631) (lf 8781650096957661364312) (lf 127008828350631) (lf 127008828350631)) (lf 12080734314)) (node (node (lf 10625756967207516209168) (lf 136354475966560) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 56630151028807) (lf 693629116385280008) (lf 56630151028807) (lf 56630151028807)) (lf 1859795) (lf 13423247432))) (node (node (node (lf 581639) (lf 85769020948508) (lf 581639) (lf 581639)) (node (lf 102816082649251) (lf 137998105378828) (lf 102816082649251) (lf 102816082649251)) (node (lf 16040845519) (lf 792714905257377812) (lf 16040845519) (lf 16040845519)) (lf 3309863)) (node (node (lf 2214731789) (lf 131956697628784) (lf 2214731789) (lf 2214731789)) (node (lf 132503030833297) (lf 1130507971080994852) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510338139) (lf 7010555475006696325162) (lf 6510338139) (lf 6510338139)) (lf 3506559)) (node (node (lf 8043492070650799079562) (lf 116560715661370) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 175926222913568) (lf 1130534361642156102) (lf 175926222913568) (lf 175926222913568)) (lf 16175177933) (lf 981886982408585274)) (node (node (lf 11208532131) (lf 9372026973210245202010) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 7231871349203642138632) (lf 48933166964745) (lf 48933166964745)) (lf 2056429) (lf 17046683702)))) (node (node (node (node (lf 286739) (lf 139651399532616) (lf 286739) (lf 286739)) (node (lf 125906229502117) (lf 16845553686) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979639883) (lf 7453340364479616499720) (lf 58829979639883) (lf 58829979639883)) (lf 3293443)) (node (node (lf 1400971) (lf 125355868733484) (lf 1400971) (lf 1400971)) (node (lf 1062946280693907596) (lf 1130496975025029142) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1080987069697294480) (lf 7305676347593705472022) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 3473729)) (node (node (lf 10403094675) (lf 125357210992694) (lf 10403094675) (lf 10403094675)) (node (lf 12953526453) (lf 1130507971483648042) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 999907981276201030) (lf 1843297) (lf 1843297)) (lf 1867911)) (node (node (lf 1302559) (lf 981890278997311552) (lf 1302559) (lf 1302559)) (node (lf 14161633475) (lf 5534689829625983565832) (lf 14161633475) (lf 14161633475)) (lf 132507192058063) (lf 1008926172627337306))) (node (node (node (lf 1335443) (lf 15302656096) (lf 1335443) (lf 1335443)) (node (lf 11208532105) (lf 1130493675550572552) (lf 11208532105) (lf 11208532105)) (node (lf 42336231399437) (lf 5534689831825006821388) (lf 42336231399437) (lf 42336231399437)) (lf 3244303)) (node (node (lf 7527046286980976582794) (lf 136353670332460) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 1130500273828397082) (lf 12819243183) (lf 12819243183)) (node (lf 6376071239) (lf 7010510430214329516058) (lf 6376071239) (lf 6376071239)) (lf 3277151)) (node (node (lf 954848892909928580) (lf 15301689398) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9224227823600260169882) (lf 1130534360165761072) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 130307497435301) (lf 891820485338775620) (lf 130307497435301) (lf 130307497435301)) (lf 1035922481624170540)) (node (node (lf 12819095707) (lf 1117004871196311624) (lf 12819095707) (lf 12819095707)) (node (lf 125908377247941) (lf 7453160220494521352200) (lf 125908377247941) (lf 125908377247941)) (lf 16175194349) (lf 1144040758518464614))) (node (node (node (lf 11074084997) (lf 16644964464) (lf 11074084997) (lf 11074084997)) (node (lf 32438747504683) (lf 87970325725196) (lf 32438747504683) (lf 32438747504683)) (node (lf 6375989319) (lf 5903633724897170210836) (lf 6375989319) (lf 6375989319)) (lf 3178785)) (node (node (lf 1302667) (lf 136353133527116) (lf 1302667) (lf 1302667)) (node (lf 11216124826914795126800) (lf 1130507970812559392) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1794139) (lf 8191327236412815376420) (lf 1794139) (lf 1794139)) (lf 3457393)) (node (node (lf 85231410240267290920763402) (lf 1026926280639512634) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140200551866543) (lf 130854635290686) (lf 140200551866543) (lf 140200551866543)) (lf 1108016365720846502) (lf 102263909990454)) (node (node (lf 106113677893777) (lf 16644735082) (lf 106113677893777) (lf 106113677893777)) (node (lf 127007083520195) (lf 7305631303900850290696) (lf 127007083520195) (lf 127007083520195)) (lf 17114800375) (lf 15033860192))) (node (node (node (lf 1630343) (lf 7527109337371195686940) (lf 1630343) (lf 1630343)) (node (lf 837764100167843978) (lf 1130491477332590612) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 16174932169) (lf 7453376399873705295892) (lf 16174932169) (lf 16174932169)) (lf 3244331)) (node (node (lf 3288604689) (lf 139650057355370) (lf 3288604689) (lf 3288604689)) (node (lf 8855301943827497320592) (lf 137999715991588) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8523604059) (lf 999900283755282474) (lf 8523604059) (lf 8523604059)) (lf 10470121500)) (node (node (lf 1286173) (lf 1026940574290886714) (lf 1286173) (lf 1286173)) (node (lf 106115288670369) (lf 138002266128458) (lf 106115288670369) (lf 106115288670369)) (lf 15906480301) (lf 136351925231674)) (node (node (lf 12013854883) (lf 1144050659827368032) (lf 12013854883) (lf 12013854883)) (node (lf 57729259970569) (lf 8781397851398063046664) (lf 57729259970569) (lf 57729259970569)) (lf 210015244632126) (lf 131953878499386)))) (node (node (node (node (lf 1106053) (lf 16644669516) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 16845717546) (lf 1368103) (lf 1368103)) (node (lf 99740291233317385855918090) (lf 7969876220142187741192) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 3178761)) (node (node (lf 42334217805837) (lf 7379535393577343860780) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 1130507970141470742) (lf 3288719403) (lf 3288719403)) (node (lf 14295916691) (lf 7969786155846221561878) (lf 14295916691) (lf 14295916691)) (lf 3162439)) (node (node (lf 12013756563) (lf 1144019866924613686) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261812) (lf 1130522265135022122) (lf 136352328261812) (lf 136352328261812)) (node (lf 1585320401457315872) (lf 999917876880851032) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 2031751)) (node (node (lf 6375612447) (lf 125357211336768) (lf 6375612447) (lf 6375612447)) (node (lf 11953832472922519257092) (lf 7453151213295266594824) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1144046262788341966) (lf 136354072715354))) (node (node (node (lf 1089541) (lf 15436906598) (lf 1089541) (lf 1089541)) (node (lf 12416589989) (lf 138001058430984) (lf 12416589989) (lf 12416589989)) (node (lf 15906480331) (lf 7010483400919983849484) (lf 15906480331) (lf 15906480331)) (lf 3195157)) (node (node (lf 385041) (lf 1035922479409578028) (lf 385041) (lf 385041)) (node (lf 16040452267) (lf 1130512368456482842) (lf 16040452267) (lf 16040452267)) (node (lf 188022797303878) (lf 999900282681540634) (lf 188022797303878) (lf 188022797303878)) (lf 3473761)) (node (node (lf 3691175955) (lf 126450951569462) (lf 3691175955) (lf 3691175955)) (node (lf 69823350956091) (lf 138002266783818) (lf 69823350956091) (lf 69823350956091)) (node (lf 1062975421309026468) (lf 8781560015069509140550) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 1144008872681259052)) (node (node (lf 14966841503) (lf 8486484168583169130568) (lf 14966841503) (lf 14966841503)) (node (lf 8412670172896167502018) (lf 6125012661583527231496) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 132507124990128) (lf 139654620864638))) (node (node (node (lf 13221601413) (lf 8043555121041219354652) (lf 13221601413) (lf 13221601413)) (node (lf 58827831894059) (lf 1130496974353940492) (lf 58827831894059) (lf 58827831894059)) (node (lf 1695943) (lf 828747003763834900) (lf 1695943) (lf 1695943)) (lf 3293473)) (node (node (lf 1433735) (lf 126458065748070) (lf 1433735) (lf 1433735)) (node (lf 11879702701) (lf 1130514567882424352) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066907) (lf 101166210678822) (lf 122610245066907) (lf 122610245066907)) (lf 3449251)) (node (node (lf 102815008792731) (lf 9371810782835944980538) (lf 102815008792731) (lf 102815008792731)) (node (lf 1144019871287689374) (lf 1130522266879852612) (lf 1144019871287689374) (lf 1144019871287689374)) (lf 9076870067985174806694) (lf 119856096297014)) (node (node (lf 1008894837821505680) (lf 1117015867520712794) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1035937878814244998) (lf 6493992579054663139336) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 136905775325369) (lf 16107602032))) (node (node (node (lf 9740205138888510980100) (lf 7379562406379015110684) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26941055131661) (lf 1130500273425743892) (lf 26941055131661) (lf 26941055131661)) (node (lf 13758963857) (lf 909808495569223700) (lf 13758963857) (lf 13758963857)) (lf 3211569)) (node (node (lf 1187981) (lf 918836583665713206) (lf 1187981) (lf 1187981)) (node (lf 12550824099) (lf 138001058676774) (lf 12550824099) (lf 12550824099)) (node (lf 123710025195727) (lf 8781505956480817807402) (lf 123710025195727) (lf 123710025195727)) (lf 1105974)) (node (node (lf 18143888187405) (lf 9371927876426256826426) (lf 18143888187405) (lf 18143888187405)) (node (lf 869299194036617376) (lf 1130534363252768862) (lf 869299194036617376) (lf 869299194036617376)) (lf 69826572574827) (lf 105562445267008)) (node (node (lf 8338730055520019054755) (lf 16644866154) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13490512009) (lf 7453250292487068925960) (lf 13490512009) (lf 13490512009)) (lf 140203773386943) (lf 119859653066816)))) (node (node (node (node (lf 1597573) (lf 1736810) (lf 1597573) (lf 1597573)) (node (lf 10847144912193109417990) (lf 16845979722) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410282221763) (lf 7969885227341442498568) (lf 120410282221763) (lf 120410282221763)) (lf 3293449)) (node (node (lf 81000834017453136398098442) (lf 7379562415175108132908) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 3154468903) (lf 1130525562327777302) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 7969885235038023893014) (lf 119311307530437) (lf 119311307530437)) (lf 3260747)) (node (node (lf 99516339626131) (lf 16644735030) (lf 99516339626131) (lf 99516339626131)) (node (lf 172627486793754) (lf 138001058758704) (lf 172627486793754) (lf 172627486793754)) (node (lf 15101272225) (lf 8191246185913173721150) (lf 15101272225) (lf 15101272225)) (lf 136349911965724)) (node (node (lf 4228112407) (lf 1035933474525855808) (lf 4228112407) (lf 4228112407)) (node (lf 117111747289283) (lf 5682272789415183171592) (lf 117111747289283) (lf 117111747289283)) (lf 9372026984762097385646) (lf 1144037459983581280))) (node (node (node (lf 4630585349) (lf 17047519358) (lf 4630585349) (lf 4630585349)) (node (lf 828759099600830600) (lf 1130514566271811592) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 15906480325) (lf 7010528436916257636364) (lf 15906480325) (lf 15906480325)) (lf 3277079)) (node (node (lf 385055) (lf 1080958476085968940) (lf 385055) (lf 385055)) (node (lf 8781505959783715651750) (lf 137999044902938) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 123709622493385) (lf 891800694129475616) (lf 123709622493385) (lf 123709622493385)) (lf 3228009)) (node (node (lf 10134634630) (lf 131948912394294) (lf 10134634630) (lf 10134634630)) (node (lf 96111964126363120197550110) (lf 16845832296) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029942616103) (lf 8191327257303536304202) (lf 61029942616103) (lf 61029942616103)) (lf 119858848129114)) (node (node (lf 10625612834976808796176) (lf 136352864485448) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 8412670172895966150788) (lf 7010456377123196321800) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 2023603) (lf 131951865233436))) (node (node (node (lf 1105927) (lf 837755296490635292) (lf 1105927) (lf 1105927)) (node (lf 90068884532267570048622602) (lf 1130511268005314572) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 14966972619) (lf 8191048004439824875540) (lf 14966972619) (lf 14966972619)) (lf 3162407)) (node (node (lf 1695919) (lf 139652205281406) (lf 1695919) (lf 1695919)) (node (lf 12953460909) (lf 1130494776941264932) (lf 12953460909) (lf 12953460909)) (node (lf 1126021967331803290) (lf 891803992664358950) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3359103)) (node (node (lf 120409073885339) (lf 8043699252721969889338) (lf 120409073885339) (lf 120409073885339)) (node (lf 1581121) (lf 1130514570432561222) (lf 1581121) (lf 1581121)) (lf 61030076604459) (lf 139647305891894)) (node (node (lf 1335331) (lf 8855473103149164445786) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 6272640657369000624136) (lf 48933166964805) (lf 48933166964805)) (lf 16711876792) (lf 12885426230))) (node (node (node (lf 900799099506311300) (lf 1117012564825030684) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 97318390292621) (lf 1130514567077117972) (lf 97318390292621) (lf 97318390292621)) (node (lf 16175079625) (lf 7010456384819777716246) (lf 16175079625) (lf 16175079625)) (lf 3359035)) (node (node (lf 11879587985) (lf 1035930175722176566) (lf 11879587985) (lf 11879587985)) (node (lf 99517816152213) (lf 1130514568285077542) (lf 99517816152213) (lf 99517816152213)) (node (lf 140202699612367) (lf 7453340386469849055280) (lf 140202699612367) (lf 140202699612367)) (lf 12886007872)) (node (node (lf 88521223397517) (lf 8855473085556978401338) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033746499) (lf 5903588682303826657288) (lf 5033746499) (lf 5033746499)) (lf 62129856897103) (lf 1144019867797536832)) (node (node (lf 15369281699) (lf 136354877751398) (lf 15369281699) (lf 15369281699)) (node (lf 14564270217) (lf 7453277314084833198088) (lf 14564270217) (lf 14564270217)) (lf 1148555359906676926) (lf 139650862661696))))))
set_option maxRecDepth 524288 in
private def p32363 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19d413982cd1c1317942f08e0786be0d526e3c5e50bc2371c702c2b906b9371e321872b050a2cbc7028a4701da0a0458e8b0703ca01946e3816f1be22b0402a8da9011602ac14b808704e617942f0835506be0b3433a8603088210e4300866b16ba2dc412d803f06fa051400a4dcb8bc617846de8daf1b9505fe0bf8df09b8f371c7038e05148d381e321872b05022c746ed82b9160e07941428b2f052e021c2f285e106aa0d7c1e34e0584762d02321c643019e3812321ca690e5638046fc8add01ce020c2f38643163a0a4470281b7036606bc5bb8aa3158205cc0318daf1b8a3794061829f04562c1a702c72b1c020abc2f285e11bc20d62701c6db0c89190e534872b1c0237e456e80e71b8a0abc04182730bca178c2f0827d04e22bc401780330086377c56081730132188430186431c060d6406e81b7036610ac5bb8aa316e2042c26881509c071cac6f08e018bce17941478293011e0ad46fe4dff852637f60f482709bf7117c286469f8db21a5a306c6db0c59002e0a886450c92181c306862d0d3e030c00584129bf306a42f285e1055e0db41ac472b8e562d026fbc10b00c6021c2f285e30bc23794061824f04a2260c0a789730c8613a4301864f038137960858de49beb06fc0618df39b6e193a6f8c5e50bc6375604681689b6736cc0b9808b14d11cae2f285e11baa37ac3958b2f1bdf0da41aa4ded8c06185c0394deb8bca17840d4836b06b11cae6ee8b1d0e5609d4578827714d201540458dd515ba08ec5238deb02de36a40544deb80c203bc6e28297010e376c0db81b3035e2ddc5518ac11b5e37a608580c31bcb18ac31686030c0e193c32281c109ce05426efc1af1b4d37563958ddd163a021c2f285e10196034414a82b9055e2c1c59781e504ea09dc5788a6900aa02a40b7835506be0dac56e83c70476291a1e3c0ef1b8a01940df864f0ca6180c305862b0cbe186c061821b00f201cc29d83c7007e2d9c2838b5c9b93086442bc63f0d8e199239ac13900e618ec36c86168c6f194436d86368e5717942f0873510ae1cac1aa48578bc61cb46e480c9036e06cc0d781a916ee2a8c560810b10ae37926dac42d08251cae2f285e106ba0d7c6ee8b1d0bc6179439a88991162095c396872b1b92021c6da47359b92377458e80870bca17846ea87350e6e227446182571bd2373c1af8ddf1b6b032c06f82af165e36d456e836b168137a62f181b7036606bc5bb8aa31582379e2688de596e2364425a8b669bbf377458e8dd51bbe37861b48b409bbf0d7c6ee8b1d0bca178444e88c304ae1cd46e48087165e376c0db81a916ee2b746d780ef1b7937762f28dcd811e37326eacdcf06be37546e485e30bc2021c6ee8b771bb6032c06880df052a0ae41578b07165e01946ef4ddd810e373c1af8ddd1baa37242f285e106ba36bc2f180d101be0a5415c82af1b7e2c1c5978ac100ca36f426880e91bc22dc26f1c439084d3786213843914d137766ea85e50bc617842778b771bba0d6406f850c9bbb13bc5bb8aa300c637546e485e30bc20d7c6ee80cb01a2037c14a82af056a2cbc58e80871bbf36d46b18adc9bbb37546edc5e51bb317841ae4dd78c82079410c86110ccd37560db84ef16ed374e37186c38dba1b0a6e8c667018618443194dcf8bca17841aa4dbf8bca178c6df4dcd856a09b26e5cd6316ed37266e28dc795ba2d042f285e106d60d526e2c18f0bca178c0c8819315822a8c0468dbe9b87079410c4dc18a1a2dda6dfc11502d936f61668dbb818636e633a8db78db218aa6dac5e50bc6178407782cd0cea19ec301860d0c5619540618daf16ee142428781c302de36cc0b48ac090af2b0456e8db31b5e02142f184d110ae05440c481870c92014c056860d085a1a7c209837d08822d726d9c16f02e205cc5418a691b63014c0544daf8bc6113c2258dad96ce36445b84dab8bca178406a80d706b936a62f285e101921b3e065835c8c27184c3674da78bca178c6d2c08d02d9368e231850c86af17042dc854e86ab0d5c06d83549b4316342fd41f1874a129a0f7c1ef03e217326cfc3150bb51a3626185d882f305240bc46158c2a1a326cec5e10b9e17ea6cdc10106f136662f2832906560bdc1354d978b8217a2370c2b304d51b7e26085d8892317b42d386df0dc21b32243c487019a12426cac01b00620ee20f5c1eb03d20cb26c9c329065a023c0f482b504d535a61c48d689b23024422e83890855363e18783029b1b04340964d8b859e362632f86d90ce90cb62f2832c9b0f17842f44d85819a03740eb4d8380de0f4a6c0c06901f201fa6bfc2f1060535f606980d9006935ee037845d07a535e62e785029aef01a40808d7587fe01fa6b9c459035614120eec4cf0bc2358c6b341d983ba03240ec4d71898a177a6b7c5cf0bb935b622c848e9ad717842f289828b3f0ac42cf4d69812211742114d67947e13445214d65841614e26aec09107063572283c45700de0fcc1c083d48a07141c06e85029ac706ac28e84590a113586034845707ee0f526afc06901fa0fec03f4d5d886a11542114d5b88ae0fdc1e94d598426080c01a4d57856e09b26aac56f0bd1354e236848101c1354637086de9a9f04640b34d4d892a125c01a457b8af215ec06145ad858e16b2693c333063933666938d1f0a8633626a5c1ed056608a26a4c4e709a5) (ReplayFast.packedGroup 6 0x39ce36d86229b7736ec1674e7195fa39be29e8b049cdb03a4735c0b314a939a62a1853f16c9399e2f18aa91572150c6c88ab69ccb03dc731c05501513986043806503ca378c12e86611cbf1b6c3364e5d8a9e277272dc04b07ee01fa711ce230cc539660e88378917b118c45f48b78aee278205ec5e1116e22f42bb80bc9caf06440b980c30136395631586d90c41394e045804b015139462f285e1130215dc4be48838bca178c4ef897f0292220a727c06b00fe3936025804d031502ce22a80b28d3711342288b5e8c23197c33386030c22185c34d8e189c97182c723c62f0185390e061862b0c5e180c30586170d32386670c80769c7b06cc6ed4e3b80ca019c57e4e138436383e0ef82709bc7079410d4049809236fe0d989f180d60502059c08b0bc6378a024cdbf009228d40758e131591012600586431c7601247078dbf01c62c7c0258af51612022c2f385c10b7208ec2a78b2d0a660a3429f80ad08722ca42af89f080932a446df80e3016638ec321800b15ea0a9c2e085b901b606dc0d781a916562abc564810b01d628d4715823b0a9e2cb429f80489c5717942f08e2a8093012c04580650bce179457181e10436198430386051c7a00cc1bd8271002a0a3402480ad08822c8a71ecd61096a2c926dfce3b0116190c71c800b15ea0a9c03285e51b7e036c0c781af155e0214061862f0c16198c596853f0436077c0f28271161136fe71d808b00162bd43218e471c1e2c246ed80df1c8636fc71e4e4383ca0a9c0328e43118a2abc71c82a700ca198c305862f0186067445f8b2a9c1f17942f08e0e9c8f17940428087155e2c246d382b51c8b00bc1384e3d9c720a9c03285e50bc2030c317860b0cc60d7415a8b0903ca390a709c5e50bc238f41aa4dbf811636fc7098e3f82fe2b2271dc6431c72002c57a82a700ca17942f185e11c0229646ee808316120d5471f8e451c76030c1ae80d101be36fc5648e471522384c0d08df1165639260e885089b7f06440c98aaf1b7e2a42723c5e30bc22314557819d0a1a2caa722c1e5054e0194317860b0cc6390e10d8e418a7e2cb271fc5e50bc20d5452c80e7159238f61b58b1e9c77020c0c781a90186039c5644e398bc611342288e37965236445924de18abe0dfc2688418918b02346df48bf8bc61784286400b8bca178415c800b1173063c1ae40bd8bc222e446288be8017190c6f0800b057217942f080bd1c6b06a41ae48c58b06231205ec5e50bc238ac15180871c02377415c85e50bc208b411a835506ba0d7c0db81b3017a38d46e28a511496294c6db8a249c6b2b245718a351b6e2a426e2c08704ee03a400440bd8bc602f4226845308a23714719cd9116c537860058e011bba0ae432185e50bc237841ae4e318c7a04e2717cab71b222ae2716c073000604e270fce1f0185388622a80e08017002c11685e50bc238840d48e2b86f20d52714ce250185389e36a863c934317844d589a50b062682712c63d1c471b543174e218572376a70fc63305a23876308867c9c37386c55e81a1150d386e0cc819d153d386600383ca80130a742f182cd1b7a19d4004806300ce180c5478a9b0cd6364412e8e178abe2a7270ac085010e2ab2005c2b90bca1784005835c9c272abc0cc8a909c232ab40cc8a8e8e571cac5724df78116060c6d8472b84ea2c2a005c5e70572022c395828d0c8603240c781b7036606bc0d48de1010e0a8c0058ae315162a9c5618aed01de114c6f48a71811605bc0b880a900a629c2005c6430572022c3958de10546021c0d481b3036e063c0058ac915222cac2298db71bee28d26f4c0631bd137de11a8b1e9b6f018c01e80eb116301cc06180b59b6e185a005c6430572022c395800b1bc2078c1518087035206bc0d981b7031e03742f3828d00da17942f185e10b8216e413a80b506aa08a41af82cd0a9a19d46c886030cd609742af8a9d00c6371205ac08b0bc602d407788b11bc62b5a6f0c1a9035e06cc0db818f16122ab45478b19158e0a74042806308a603bc061862b0c0619d414e85e50bc20d541af82d31b8f169458d4aef8d8e1922458c2a3010e178c226855f1162097433686070c5a030c0778aa509a22b62005c02f1bbe00cc00e85e70572022c395828d0c8617942f185e1044a0d546d4835d06be02b405480dd031e06dc0d981a9085a05bc2158379046a16dc0058aef15222a2c5438a9d153e09d42af84d111612bbe2f080631b8a157c57788c3117e15f445b4aef8abe11342f18dc704ea2a9c5768aef09a216944f14dc795922abc51a8b2b01d637da005c00b151d3716151808716522bac56b8b6d04ea03bc2298dbc80172b1c5848aad16322c54077829d010a042c22984d100151cae2f28e108c87179c2f2872b0c86022c6e38dc5057237841468e1183da09c2706c1e3010e110421c8b5d16e201241be80149bdf17942f08dee9b8b371c39585e70bca1784706818f1b8a2b746fc828d1c1f0ad41ae4e0d9c1a2cbc6f0c5e50bc237841aa4e0d9b8e2c1c321808b0e5609cc2f385e505820a3415a8271005e377c56080851c1a382c0778add1bd62d02706c5e5056a190c0458271004a36a42238daf01c206dc5bb4e0b853201942f285e11c0e36f26e3cdc7031e190c3958281163a021c1428b2f052e06dc5bb8daf03662a8c03181a915ba03bc061862b0c06)) (q (ReplayFast.packedGroup 6 0xcec29d8ea585a6168c2cb4ea38bca1fb23f1c4eb0be101263f1804914213a86598822d04622b9c13a8b208093012450e4e9f933e2d1a74ecb47089a2d4274cc08d0bca3a6274dc1af06b93a66137826d005e036c6d34e9787de00fc03b47e38fc60cf42f0884c9d2b06940bf48c5835a23126fbc08d0bc617946fb4e93811a178c2f280390076297453d8df7821e06040b540499d2217842f281af1bee01241ac4e91857a3a2e15780bc809306bc2f085e500920b6c1ae4049835e012415e8dda9bef06bc2f085e5058202f415e835c9acf03cc6fb48c3888202b245acaad0abe2ae2455cd6714550b562f185e1118622d445584b508162d7a10bc21705a93a062e085b90bc238f62a985a09c6b116c0704deb852e0a6457942d5858202f415e85e10bca373c71a8378842f377416085e10bca085c05e82bd1bd638f46ed80dd031e06bc0db85a10b3a38542d18e81046a1524303835506be0b5433c86d50c363a445478a29153e0a5c0308e8b1b753a463038e8d80c63a3c14b8dbb1d162d8c5218e8d16e93a3e0318a3316362c4c746c3e900f13a2e227844b147a3a1c5af4e818bc617042dc8a8d15e62b14581855300c60a5c0778d911b76112c57f460b889e112c3054db181e2394a6c5c0c9019e36c2524cd8b1d0229240b88a4c9d0305dc0b98a6c9b1729bc552817514a122e60778a50842f3a2c03488b91d020af46f582171bba17042dc85e11bb6362c06480dd01d203bc2d08a511cb7396c2a94e8b91723a0415e8deb1bba181c6c5c2bd0532085c03285c10b7217846ed80dd036e16842ce85a3035e154c70a83c31b1636ec741844b16313a262f2835c9c1701ac0d9813a9b170af414c80650bc2382c22385a10b3a14ec2d18d8b1bc522e674082bd0bc2179445c4e81858202f2724ce491d02295a743c99f1d0b00e40394e838bc62c546c88b129cf7178c213899f085a39e601c809a9cdb04e45474e6b81da03a45124e4984f609dc5704e2b8ca6386e36a861a9c23019473e4dbf8abe2bfa421c5e3089a1144305caff1b222bf2301c5e30bc2180a05ec5e50bc202f41aa4603896a143458140bd817a002c3018aff0c8601246df88431c362bcc04385e31b222bf422885b90b82155c7368a8d0c16179c2f2835f06d62b140c980090b6e2c1412a85a50a7a25fa421c5e31b222bf42288a8d0bca17847158355035239dc1af80df056a39ec5798dc51cd502f630586030c86012400585e70b8216e42db854f017a38445b740bd8bc636447348843017a02cc70048438bc636447348e1b1086169472882551635386e04885e50bc6178470d49fd8202220e28f81da8c1717942f083550c0636fc2f285e30bc2182c4418a9d151e024470d48838c16180c024800b0c8617942f185e10b8216e444180911b22155c4fe8af31c370ad41388033085636a606e835c93fb178c6c889fd056a2c4c2a1884093fb178c6c880910bca17841ae80dd036e10ac0198271162623be25a8b18910717942f08b1515fe023c15a826d04e239dc139802f15ae377c077819315720d7404281b71c16114c5b6460b8c06182c59b8dbf0c1638ac73b80df01a20d7c32180490bc610ac0188ddf0bc6364412585e10166358c70d8883133e2d8c2298dc49107092c2288dc514b5182e04386031b7e012400586430bce178c2e085b906d616dc2a788831c9236a4477819316de03bc3058d9108a22d924cfc5e301223644213843914c1220e2f18aff160a36442d28afd0a7a27f2303c0ef01da28b2301c0490016190c73c86071106157c30180ef1b9e0dac47746038c86220c2af8e830c0e39e4226808900920a74005860b031e064c0cc860304ee23bc1b585e70b8216e42db854f0cd60b1c4fe853f14ce05fc55f466b8bc2267c4d0857d1351180e0f285e50bc2097433586030cea381c16648ef8bce17042dc85b70a9e36a456d460b80ca0a742f285e1018618ac31786030c1619d43318de306aa0d7c18782d30afa23ba441c643009239e44418ddd0016179c2e085b90b6e153c58d8e118b4a14fc42149c388e6076a441ce830c0e39e40328643089a02246df8049053a179c1398e0111060a3411d8b1b146616940768dbb031e064c708817f158d220e700808b04e63a0c73c8643089a0224024800b0bce17942f185c10b720ad41388e77005e377c7428e0b01de2a942db854f15b6169429f89df110627f420580a713853a160c9819915493a0e73c8643089a02246df8049001617947418a8f011e0ad413682711cee09cc0178a891bbe03bc54381911c153a0e2af8e498bce17042dc85b70a9e2a846d4c5a50a7e27f2303cdbf152a38ac73b80df035217942f083550c0e06640d085e30bc22ac47248b3c8c0f36fc7158e77056a03442f285e106aa0d7c0d48da91cf2190c226808900920a742f18b0b1b8a296c0bf8ab10216358c59e84d10c0e03b451b804b1aee12c459c460780ca382c061827304ea18b4572860700aa1914054816f02a13a0613a8a529cff01346c0493f8bc2250449f857d126d39f601d80729cf7178c2f0819903422aa45818e499c9237c273cc643001601246df8e7915e6157c2f385b7160a16944244e79951a018c2268089053a179404782b504da09c4139802f1bbe2aa40cc8e77158a03bc6dd85a5160939de2f285e11c6939d657f854316bd) (ReplayFast.packedGroup 6 0x2c2c73c80871e562b9a73cc1af0ea23ba45858e190d321b5431786970db2185c3108143009206940d8818f01ba036c06a80710bc2079c114822b1cf22cdc044855f1e0a16742a485a31e562b3c77f8b2101d609447464f2b80c20a845658f2981d6030a793cee90bce168c2db854916262c9456a8b45054203b478ec36105a539e63a880dd019e178c2f28d91084e10ac216803102d605bc05984b514c2020c0728e789c331d4406e80db01aa033c03085e31c323c7479281e7045a08a459b853b1b2210ac59f8b3506f60fa41e54f258bc62bac6c884b515d13c867748b0b045a2b8278ec751035e38647908ee91e3a3c8e25a8e829e43178c5a38f1f9b223aca78ec0871c321d440d2818f0bc60a846db8ad71b2212d456a4e199dd21d440a18049034a06bc0c780891c32157c5878ac705522c2c1168f039b6e2b8270cc7511c323c0c25a8f050a922ba41168b349e0b2bc41168b409e07037406d80d50bc208a42d081e715e138660448ee90ea206940d7818f01ba036c2f08f030b42022477484b50a922d1456a8e1916253c0e5a88add163a38661508db68ea302e40a18049034a06c40d788c5031e01845468a89152e2a7c77480eb1e062a3c04382a1018618ac31786d90daa185c34c8e19153a157c3a88aa29c33037406d80d5019e01842f18d9108562a6c019837b070608a454c853b10af0f8c1e5475181ba036c03085e10b42152429d8a9b15420fa470c40b9834a06c40d788c5031e036c03080b910ae2a2454b8a9f01d60a9478187511e0a030c31786d50cc63c1e06d80cf0bca370c10c8e0f151d1d4646281af10ae2a5c15281a5151203ac05c8143009201841ba8a9106c21d447614857834a01c442b8f071e3703ac3038ac89e0f02e40c78f071e330a947884f1781b6033c2f28dc304323c567078ac69e23018471686b10cce086400780050e69215e05c81b1031e036c06780610bca3c1c15288571e2238b435886671b8608647078b189c5b018430f86411c59215e78382a5017206940c780db00c203ac0728a511bee09fc5378ac7020e370c42b81389e233c1c15280b9031e037406d80610bc23c4436386310cca086410f800d0a76030c2d08f1388a636ba788cf07054a02e40a18049034a063c06e80db00c217847888f0b09de1d7478982e30b3a250c56e85750af6388e711821e9e2717842f289071d32224c12a8ac69e23195431f8f070172069406e80db0bc617844948f0f0bd624343b182eb0b3a2b72783c0b9035e06940d8818f019e01842f185e10bca3a4c5678b4b01d601cc30b861b0c3a1b6436a86c70c76194c7858139125204142758f069e1f178c2f085e512520cdc47d4f0d95ae364456a4f0b8caa18fc0c780cf00c2178c2f28139020a139c783c16b02de0702780c0c3068618c436386888ec7063c06780610bc6179409c81bf020a3c0205cc0b90ec537ce0618df303891d8e0a18049034a06bc46280610bc217945448a9701d60a9478383751dfa0d847618763067a1df2761c8c5034a2a240d78a9706c206c454f8f03031e036c2f085e5018636f431582730db23a6433a8a8f05a609542d18ec312ad3c2675e8aa29e0f23147838a4b007206c454f8f03035e2a5c15281a5151203ac0c7806101b63c144584ded9bda18aa783c8c503622a7c78181af152e0a940d28a8901d6063c03080db1e0a030c31586d90c2e37dc73e8a6a9e0b021c0418a8f04fe292a781c5e30896113c54e8d91153502e60d281af01b6033c03085e30bca0c347498acf01d601cc30b86190db21b6c31586231dfe02e414c829f16422c3c74c827f04e209cc52e802f01323c060b7816a9dff06bc0d28acf01d606c45a5818f00c2178c25a8b451b222d1c044844b01853bf6590830d15213bee2f085e5055e3a6a306c015018618343024ef98c66096c339c6b10ce53bde2f28ae31612023c6fe4ef5821a3bd2779cef315813b8e0f48ee29deb01ac0da813c9de70c6c58e4ef185562bca705c10d1c1509fe04585e504fe09b272ace5501853bbe31680c29d2b03ac0728ac51d2a2952776c109020e2aa44628a8c9dd72c2418d8b209dd3023c7644ee7873a3562772c16f02e63b2c52d4ee38bca023c13e826e9dc324e419e8a029d5b17042dc85e11d593b7e18d814e9dbb0184072809900ea386c3124edb821604e276cc4e709a93b5e043825a9dab369c087818c9da7179c2f2829305223b4615582709d9317947644ecf8dc61a0636e86809c4f01840758193037e04e471386529d9b1ac43144ecb811603d41428e629d9307b415982709d8f19cc00a8ec58d62183a761c8c50bc203740d8859d1d832a7c2f58aa2816b030c05a80749d7f006c025818d02d53af62d9859c8d531b743544ebb8c66030a75ccab3118a2a5a758ceb116a13ade2158b469d6b2d2c759c4b516893ac62d28b4c9d5f08b459841699642178c2f2835f06ea06940b6816902fe00bc087816f14ba29ec04180e90082026431186db0cee0b3414a82971d5309c4587467f86be179433f8ea91ad5244e2f289129d573aac6b5494180ca17946e182191c1e2ab2489c9510cff178433f8333067a26a233fc5e112820cdc489461586c6185433f4ead8a9e154c232859c9d572544754c33b12013a8e0e88374809301247514ea784c219bc33686d50db6198c33b8dc31bc6))) (q (q (ReplayFast.packedGroup 6 0x2ec075818f01b6033c2f28173037e087432a831b0d8e2bcc313826d04e600e404c421d82160214421814e826f06ec05c80eb031e037406d80d500c20c345598b311cf20214085813702de062410e81bf06ea194c32a827f0daa1b1c58786090c3618c414f80c31c6201d400a83dd078a0dec1e98b449c6300f411b8ae6826f0c3471840bb8bc217941af80bb06aa04dc186821d1c6339e46f580b91566042c04281bb026a06e407580dd019e01842f185e11d0a01d430b86d90c0200541bd842b0a062d1c2878e309d0b03240678037007200fc52e8e29168538c605c8ab3010a03ac0c7806100ea185c30d86d90daa1804329801503820df47188b429cf3036c06785e503be07947544deb837604d405c81b90bc617841ee8deb16860fb45a485190a0537ae05c81bb026a37ac0dc4e318192033c0b8817314f629740298e29888202aa6f5c0dd01aa178c2f085030a322d242598e291689087605c85e50bc20d5418681bb026a06e4075818f01ba03542f1816f043a070432986d50c3637ac1ee85030a322d2425983ed168a2d0c714c38107a508760dd80b90bca17841aa81350372178c10e4deb81d6227e03080789087178c2f086450db6194419ac1c1043b143c281413786be17942f080bb06aa2be4199833b0fe502ee07580b9031e018405d81371552021476d863b0c7e1b6436386170c620874061833515be1d4601e8072866b03ac06480cf00c201cc01b803914aa3b2c0548af5050237aa128c0390ea1087606e80db0bc617042dc85e11086182c5838b030b4206dc57c8f0f0cfe103c57f8d910aa504de07580b9031e1d8c09b8aaf043a2a9c77182511559087607580b9031e037406d80610bc207847888e2d054e1ac45608667043904de0c78763026e03ac0308edb0c761b6430b83351d0a29623b1c0eb05323c4219ac061031e3b6c31f86c70cca18ec36c861701d6037406d85e1066a3c4403982a7000a00f439a821d843a14ec2d0475182e6026239acb1d1dc62bc219ac18f01d6094614f8f10817702ec0dd80b9031204de030818f026e3b6c31d86d90c2e18fc363866501d6063c06e80db00c21784788807305320a7c1538005007a3bdc10e827f0a76168458e413781d602e40c780db1e220a6414f8aaf04fe2ab205dc1bb017206240b780eb031e0184554808502163b6c31f863d0d8e1b543188647029e054405d80b315fd02ee042818f09a22c0c0db8af90cfe0cd420780c28173063c06e80db019e178c2f281af0362069405c8751017604dc74a8af916062b1470c8e7915e63a641388273005e00cc0b5842b02de2bfc044825106c23c3c57a8f0b04fe1b1c52a86270131094670c8e95037e389c32a8eed0d8e29cc3138df70132295209bc751034a06bc06e80db019e178c2f085e71dd204dc39a82510896114c2278daf1d0616842ce854916ca2b545a28b5f0b66109c4cf80b3086a0dd41478b2508ea2d4c1b0827707de227a39ac08701123c8a128c1371dd202ec3a881a5035e063c0308251161e2b1c0758763018618bc39a86d5000638c23b1cee901ba036c2f082a9163a16842a484b516251cd60d28ee9158e03ac6f642518ec602ec3a881af031e018412880031d2604e41508e2884a31d8c05d8751031e033c03085e30bca09440b581050e691d8e0d2807101d6181c0728763159109460d2807104a23c6c0d782511d66063c76ec06111613ace15082971641094609b8751035e063c06e80db00c2178412887631bda030c15082a316a216842a48eb29bdb01846f64e8d94a237dc5374763828601240d280dd01b617840758a5101663a3456b425182de050c024818f00c203943b1825111611d8e07281370ea206bc0c780dd01aa018404c8edd0c460f7436d862d018612d415082a3168a2d442a483d8826f3ba405d8751034a06c40d7818f00c22d2c56c8b1901d6021c1508137018618ac31786d90daa193c31e876306c22cf41188b2a826f3ba40d88b19010e037406d80cf0bc617842f28f2d16da36442158b6300620e0c228816b16b22ddc0b7803f07c602cc2ce8a650b663b7413b8b2a81771d4405c81a5036206bc0c780dd019e01842f180bb16062d2c56c8ee901d62c6459e8087054208b4576803d03c636dc03986170db218047968b6d08560dec09b80149e5b037406d85e1089211345b18b771e5715242d04eff96ee0ce62af8b6c817702e40d281af031e037406d80cf00c2178c2f280bb1d2a2be4562860b1c3239e45798e9904e209cc017803302d610ac0b78aff01120ce436d86230132295413f8af506c20a6c6de43398c5a19440618339037d39e605c8e190c1606bc57c8e95031e018404382a11161386601c803b14aa37dc539469780c23a5a305c5e30c1502ee06e80db019e178c2f085e51dd21a5c05d844b08a6113c6d78e830b4216742a48b5f16ca109c215899f086a16cc018803916a62c940b583ef04ee05bc76e4697834a06bc0308e190d2e1b6430b8e79007a3bfc7958ace9dff39e401e8e190d2e1b6430b8ee9034a018477f8ac71e5703ac0394f2985522c7277fce190d321b5431781a5031e0184038808705423cac06180eb0c0e08c45644e8d8abe3af456e4e799c321a6436a862f034a06bc0c780611cf208b47908ae71586021c1508f289cf3386434c86d50c5e3ba40d281af031e) (ReplayFast.packedGroup 6 0x2c045bb4763861a1d8c4954b01810a0a942f185e10bca2ce458c831b11f6241c58089009673063c06e80db019e178c2f2827104da00cc139842b1b7a11345b6467b80c20a9418680ed128224ac04280b9031e036c067867b0c4e2ce42f584531e012ce62f28dcb1de6263e139826c9283037406d85e10b42167429d85a31b12087a495c2a50172063c06e80db019e178431d89410cbe198c36c86d50cea1a1c1a185eb158216742d188a1155e03b416948a181ba178406d8ebc8c4f178c2f2862711f5190605c8e771566000456780bb1cf204d406d8ea9125613b403086411662371459c8b5111423bf40768ecc914303742f080db0b3a168406785e30b8216e42f285531b222d1c268894d131e0b8c13688a104aa2c3a59cc0b91566021473c8135031e036c03085e3054e114c3358efd1672086c33386b10c66030c6f280e5168e2974268827f131e398e2af8b0e8cd70a9c03080ed018618ac31786d90daa19d433182d30436168c2ba853b0cd5371605c8ab3010a39e40c780c901b6033c03085e503920dbc77e80ed05323b345a884531b7a09cc1368b0f1b8a09d452e8e6315cd3b3614c80dd01b617842d0859d0a76168c10d8d899b120b4a73bc0db000213b405d80dd0bc239dc6e78ecd05320a7c1538ac9158e2b746ee82e50b393b3606e80db019e01842f085e515960da456480ed1d9a2b742d0859d0a76168c16986790daa198c10d8de31e293b961388ac69d9b15cc05e4ea9835606dc56744ed89da0d7c6e78a1c87ab0f54742c3dd00ed37962f18f1e967314fc5a646419cf2063c0308b390c82086259cc0dd01b6033c2f085e505320a7c1538b21161e2d4413682e30b3919ee030818f0cf5190633386b10c8124ae5a58e7715b113b605d80010172063c152830d1e1e19fc276863b0ec624ac59580ed1e212c060c780dd01b6178c580821f0cce1ac431980c3081e161c5b68b771b223a02580c0dd01b61784580492b861a0a940c780dd01b601842f085e5121a241c49586b10cce087c580c53b0b0616845bb492b80c219063208eda921b021415280db019e01842f2831b02922c64138826d04fe077c1398a650432039401c80991d9a199a3b1c30d054a063c03081ab0cf719ec76d475d84e6096a33dc63f0d8e199478b463b957a06ac55244ed8cfe0c3478782a5066204d405c84e5037218ec27780b9031e036c06780610bc21d7425884b509da2aec55b867b018618bc36a8663128119ee2f18d910172037406480db01da03945578a4d04fe147c1fa88b5091e16cc560463b866204d405c84e503723c3c2f08627066e052443481cb09ce24aa313c5e10bca180627789068177000405c80db0bc62aa45628e7703562be458180bb026e134457f8d91096a2bf209bc5e30bc217947878333067625da05dc001158a06ac581860b01b639dc57c80b9155202140c780dd019e01842f185e10bca02ec583859d0b4604dc579827104da00cc139842b15fe13442bf82e515ea03b414d8e1e8aff178c2f085e5121a264c19e894c826f000456281ab1606036c73b8af901722aa42f185e10bca0c6c09b895709de253209bc0db00022b1473b8af9054203742f080bb160e16742d181ab1606182c0e4813715ea0dbc57b413781722aa4042818f0192033c03080ed1c3e09cc13b827514aa398c56f40bb80022b140d58b0301b639dc57c80b9155217842f285eb01762bcc18d87f28177000456281ab1606036c73b8af90bd60aa430580b9155202140c780dd019e01842f185e10bca09c4136803304e610ac57f84d113262bdc1b78af501da36f2000c0bb026e00042bf8def15ed15fe09b81b70176000458180eb031e037406d80610b8216e42f080bd0b422c142a983c700f201cc34b83dd07e200dc01c803b15f62c0452a8a7308820e0425283b8878f186c36a86530c4e0712000c1b701d6018430087630c76194c32a86d50d8e186c33186310cf601cc07580dd01b60354030807907ba000477b8b2b053e378c25a853b07b22c92000c039000a000401b80eb031e037406d80610bc20a6459c82d30186086c0b785a30afe16741e34b39831e037406480db019e178414c82cd05a6030c10d82730b4615fc054859d14d118ee0c780eb037e05bc0e287630c0206dc05c80c9019e018459c81730c7619e431386d514ca2bb430d8055015601cc01f844116b12ce63138abc8ec7179430080eb0172063c06d80cf078a186c36a86530cf207140df863b155e0a64166827304ea09b4556463b82de06dc0b881730c4e2cac5328a8105320b341398d8a8c4f178c2f084e709d620b2300c1b701d602e406e80d500c237bc5588b3d010a042c3138ae5007a07841e286170db2180400a837b096a12c459a8b3907ea0f4a313c0b915620214075818f01ba033c0308ee31dca2c2c0df8de5053e195406186c70896113c3138e7b166d0f160308750826f02ec07580b9031e018409b83c50ec63a145598b2102163b6c713863b02de05cc36c8deb14ba185c03a8ecb007a2b9a742c18f026e0f140758f18878b04dc0dd8135017206e405d80eb031e036c0308aa915f2042c76d83c51c4e18f452a816f02e21b5453986871b163a1457982a11d2b0c6c19f4137817604dc50a4e8584e6018413f828115ea2b7c14d803d059a01cc718ce1b0cf10f1605c8aa9010a)) (q (ReplayFast.packedGroup 6 0x1842f185c10b7217940758553078636446f281df000a07941388e83089622c26f2c5a30af6086c225865f0db216cc33a8f1d1651374606183611b7336e416940019246037406d85e104a2168429d833f034e06cc05d8001031e018475c8acf1cf22d2c04280eb0af636262f1844b089e2d1c6c88b44924703742f080db04a2167419f81b3019e179449182a505320a7c58787631641248e06e85e101b609442ce833f0366033c2f28af905420a6c5798af50ec70b8c1364251867e06cc12886278c4e0a9c1548af88c4f2c1c1528b5084a3189c19f81a7036602ec05c818f01b6033c03085e504a22c1c5608add16a22ddc6d78085018618ac36c86590ec62c74138826d03be07a41398af110af00f40fc476381722b04042818f00c236bc061862d0db619b432280dd0192033c2f1831b03ca096c1398db3029e054c00184d116e2109c2168e5707ab02cc53442518c4e0cfc0d980bb0172178c1288b0316962af41ea8b1906361d8c22684510efb38cc5b6476387aa2c640f280b9157a02140c780dd019e01842f180c30c5a18bc36d86d50cda1a64130855f16da36442158b6306f60e0c2a1866b90ae2d621eac0b9157a02140c780dd01b6035406780610bc61794138803303be07a42158aed16da00f4226857b018614ec2a1862b16c61b641ea42518c4e0cfc0d381b3031e01842f185e108a609441ba87630efa0214061862f0daa1a64491866b158a2be457f8af50bd636226e5c361132519ae33581b3034e0dd406d80cf0bc617842f281df03c239e41388ef70bd62b1c58a8d8986c213444c9466b88a6063c03080850366069c1ba857b0a86372c2f58d890cd62b5c26881369b9714ec06e80db01aa033c2f28b45161e09c401983da9b1317ac3358361167204da335c08508a6178c2f089930cd62ce62688b288efb0cfc0d981a706ea114c05c818f01b6033c2f085e515522acc5528aaf155a17ac1b082710efa077c3354763867e06cc0d3825106ea114c05c818f010e1d8c5548ab3154a2abc0f283610cd5094622986270172063c06e80cf00c2178c128804915522ce470a8aad116a030c2af8d91085618bc7338ab706f60e0c36a8ab50d32215a59cc0b9031e037406d80d5019e01842f2827104fe00cc0ef8a4d010600e4061857b0c5614ec2a186d9156e0f5630b83d484a30cfc0d380db01aa033c2f2876304a22b1c138802f027d09462298627031e018404280c30c5e1b5434c8763124618c436386af0c561b6430b8621067e06cc06d80cf0bca2ce46e585eb1b12134458a826d04fe09cc1288a629b97021406d80cf0bca2c3c136827f04e6094452e4d898c4e0cfc0d3818f01ba03542e085b909ea14446c48b13162e0fd46e2c54f07b1362605c80db0bc6178413f8ee3031222040b983c514a52ce62298627031e018404280c30c5e1b5434c876312460cfc0d985c10b720f0c2ab8a1508a6063c0308085018618bc36a866301b6033c2f285431c262b862f185e1161e2c542f584d113c1248e06e80db019e01842f185e5080610ac019837b070609c45888af3121a3a0a3b1c4530c4e063c0308085018618bc36a86630d3218ac36c8621067e069c0d980dd019e178c3b18d91084e10ac216837b070602cc4918b3915c229840b98e7a9673021457d8a55007e05cc04d4ae180c224ae2a18de2924701845628ad515a224362a188568ec728742f185e10bca17ac18d89770cf7134450f45858bc617942c28ace8c83157c4b94627867e069c0d980bb0172036c2f185e501d603b40728aa5159e2b6456e8ac914a209fc0598ac70b0b2b5c18d855f09a225ca2bdcdd1043513b607685b315210cfe0008a0e817700040da8a8d036e2a5c0d58a8901ba036c2f080bb06c219fc09b8a911e1213b405c8a87010a0a94075818f01ba018419f86670d6218cc30f80c3081e11447438a9c867f0a9410d853f154102ee00081b5151a13b405c8a87010a06dc54b82a503562a24075818f01ba036c03085e30bc202ec10d853b0af616845488aa30a862a6c6c88a9d089a030c315862d0db21b6c310866d067e2a3c18d855f04c115ee27680b9150e021454480eb152e063c03082c106ea244c7668aa30b0a19aa276c0db019e17940ef81e504e22a3a05dc061000206d40db8a9701722a1c54681ab151203ac05d8085054a063c06e80db0bc2199c32f86b10db218cc33a84ed1dfa0dd416989130b4615ec2ce8aa289db06d400081ab151203ac05c8a87010a2a340db8a97054a063c03086670d6218cc06186630daa1a1c337862901ba036c2f0833f151e079418d834104c2161c784433f817206d4543808503562a2407580db019e1794136827f04e6094452540bb810a0a940c780dd01b6033c2f185e10bca3c1c333865f0cc61ac436c86d50c6619d434380c3067e0c6c547827104da00cc139842b059a2a74548844d1e11000600080bb09da1904186892b0cf62ce40728763061a0cc409a80b90372243418682a501ba036c06780610bc21794313831b0686087c10c853b03be07842d082711dee2b8458e8a570bd63b2c0e489168687063c2f186630daa1a1c1a184eb09de15fc0e689229673063c1868f189603178c22684511e19243619880b90bca06e459e8b2b06de15fc48688f48cf7000405d84ed0c820c3449582a500c203b44a0867b0ec6) (ReplayFast.packedGroup 6 0x38540c780cf0bc617945528ac715b62b5418d83e90d36112456b8427016611d41478a510ea309dc44b469b80c2390a335c0090002037406d85e10b42152405d8ea90cd62b3c56a8ad9036612d4544466b81763aa4004800101ba036c2f085a10a92069c0d48eb5152d0026000800b143a1a6c0008ee900160f1c05d80b91c2a063c03085e10bca248c34b80c3001218bc5528ac706ea1b5418d895712a21a642af866a8d2f113434b4009835602ec000800b1dd20f1c34d8923017238540c78061018618ac36c8675001217ac58c8b3d045a222c5764009817200047748e1500160f1c0c78061018618c436386890d360d0431586d90c2e069c05d892300121d447904009817200047748e15031e0c6c02482550011248e05c80011dd238540c7806115ba2c740d58b771b5e030c31586d90cea3c14445c27505991a6e0008ee900160f1c05d80b91c2a063c03085e3143a1a6c5608add1de6069c0d58aa316ee042c6d780c30c5a1b6c3228de702a91a6e03080b9000202ec0058ee9078e287470a818f0bc619fc50b855f0d2e030c31786d50d3219ac34d8aa50c762ae40d38d91150e12d455b466b8d2e037406780610bc617ac2c1866b03562b5c6c8842b15aa0dec1c183cb07c62b42335c0dd019e01842f18b6d1b2210ac5b1837b070619aa34bc5e31602114c34b469b8636000406e80cf0bc617042f085e70bca286c50f897b045a109c21583a10a6d1a5e22881ab0ef916066c88b6c829b00047748b0f0172385406e80cf00c2178c01e81e3002a09741bd855f1d6d02ee00080dd01b6178405d859d001605342c083611d61160605d800101ba178406d859d001606ec1ba814d0d2e3ba41e380b91c2a063c03085e30bce179434d858115822c747798855129a25441478dbd081e02cc5b84581817200047748e15031e01842c0469b817200047748e15031e01845a885819b7a17842bc858113511a5e06e85e101b6167475882c712260b1c06e85e101b616740008ee90bca1a5c4ab8577163a09d4782469781ba178406d859d017200047748ef304aa371a0a6c1bb000203742f080db0176167400583751dd202e42f185e50d2e1a6c4d5899112a6269412a8b1d155a2c3c2f5814d02920cf458c81b51c4e2a3a34dcee906c23a84587469780023ba406e85e101b602ec2ce800b078e06ec1ba80b9031e01842f3869b06c21a5c559809302e60624147885a8d3738542f085e51c3e26ac4a989a50b0e3bcc5a8469781ba0d845a88697089a114474f4697817200047748e15031e01846dd40bb8bce02ec2db46778d362d9c2248b7084a32d2c0da8a968177094405c80011dd238540c780dd01b601842f085a10a9219dc139888b052e09dc05d81b716ea299434b80b30c2e2db436c8f2d114f18ac06140bb8cee222c13b82730002037406d85e10b4215242d180b91dd238540c78061114e1a5c5b280bb14ce11240598b6e914f19dc4458277052e000406e80db0bc216842d181bb01723ba470a818f00c2185c30d86d90daa18ac33c80c31e4e3c742248a5d112b02cc5a346978192033c03080790d2e01cc1f48b53006e230c530488b8002037406d85e10b42152412885a31dd201c458c81b7036a0f1c5878a8f1e3a38c474746778bce000406e80db0bc216842a482510b4602e47748e15031e0184445828f016619dc58c8b13162a06dc22483c71b7519de2f380011dd2222c14780b301ba036c2f085a10a9209442d180b91c2a063c0308297112a06dc491867706c22adc55c84491c3d225600080dd01b617842d0854901723ba470a818f00c22d8c5b684491b7519de14b85e700023ba4445828f0166037406d85e10b4215242d181bb017238540c780610bc617941ba892306c20c6c70f82d1129a254433c8677081e1b5436d8b6f16be186c33683e904b6001403b488b800217842d181bb1dd2179410b8375078e248c1b08895114e0cf444549238002037406d85e10b4215240308b4d168a0fa4167867d00f21ac430f485586c20c6c44a42518376000477480b901ba036c06785e30bc2179c12884530896113c7178daf1d0616842a48b5f16ca109c0598d5d133e11d40c4828f16a605cc13b83ef10a909462d185e70b6e02e40008ee91c2a063c0308251078e030c19f862b0db219d478e8eae878f3acc14d8b0e867f030c6dd862b0db219d478e8b0f04ea2b9a128c00101ba036c2f085a10a9202e47748e15031e01846e7835f04a20a5c6dc80c284a300046e7835f03663ba40c78071151e0f1c74740bb9dd22c6c14b80c30c561b6433a8f1d05a638245a640018172063c06e80db00c2178405d833f0366069c128859d0b46248c0008aa9158a2be4581860b010a03ac061862b0db219d46f28f1d15e9379606e85e101b63af4128400181b6094419f81a70176033c03085e50002379456c80eb11422cac1b08ecd03be07941388b189bcb248c06e80db0bc209442d0853b067e069c05c818f019e01842f185e51bca2a940758e2f1cf209c401981df085615ec0448ab89cf338545568e7783ca15ea717c5e30896113c7174de59246037406d85e104a2168429d859d067e069c0c780610bc602146f28e131c6615ec225844f1e1938ce07685b31591384e06d80cf0bca077c0f28ee49bcb0214000892301ba036c2f082510b4214ec2ce818f019e)))) (q (q (q (ReplayFast.packedGroup 6 0xf0c05c85c10b7206e432185830a9a25c20a6c751028a094402b818f029a2c040db8ea9043a2a5a580c75104a2269445080b900023ba470a818f00c236bc58080c29b5f05343a88dae829b1d440a3814c8ea3094402b81bb0ea105160a2825100ae269445080b900023ba470a818f00c237840618b01036e381e58782a316a12c060008ee9017206e458086429bc3015c0c785e30bc218ac36c864f1b5e0cd47544daf8c561b643278251001202e40c785e10bca06e46f78acb167f381c0df425180ae269445080b900023ba470a818f00c204d40d98251161e2d4415180c30c5a1b6c34e8a711bc22d1a538c0b900023ba470a89a5031e018402b88a116a22c3c15180c301ba033c2f1842b0d2a0e0c5a1414580ae05140a681bb034e1d460d4886d0ea105360a681b714e12c061518a1a94e305340d980091bde2a5425a8b3c829b05bc02b89a51142002405c80011dd238540c78061161e2d4456782a302e205cc0618a7b14ba18b47658d8b0db62b9c13986050cda0532529ce150bc617842f28a5312ee05540858ec094a70c6c50d4a0f817200047748e1504b6097c0f18af115da157c79249a9914202e406e80cf0bc6373c215869507062ad2461c42d084d1d765478a4b1516362c154c1e30eb9015e0008ee9142e22841548dcf017200047748e15134a063c0308397018618b436d866d0636230c12d827300ad230e45080b900023ba470a89a5031e01841cb80c30c561b6430b8009000a26a41f4807680af015c45082a91b9e0c6c000800911860fa44d4c231167d230e05c80011dd238544d2818f00c222841cb80c30c5a1b6c322862b0db2185c00480c9045601dc0018039007a053c5618a7114a5015e45082a91b9e0c6c05c80011dd238544d2818f00c20e5c061862d0db61a7433686450192033c0d381ab00ae389c5ac8a9f16ee2db41be810b0abe053c12f841502de09cc2168097015e299202bc1ab034e22841548dcf063602e40008ee91c2a26940c78061072e030c31686db0c8a1814461803700b6017402b89a91bce17ac5b88aa315e20dfc08581e3002926a654f8a8114ca042c0ba814e918706ac0d388a10552373c18d80b900023ba470a89a5031e01841cb80c30c5a1b6c34e866d0c8a26a40ef82611dfe0c6c4618de706fe2c024d4c1ab034e22841548dcf063626a405c80011dd238544d2818f00c20e5c061862d0db6191406a80cf006a04140aa8a0f1bce1344580c5eb16e1283e45082a91b9e0c6c0c780b900023ba470a89a500c20e5c061862d0db6191406a89a9019e00d4082814f02de36bc34e866d1c522db4532837f1c6126a645082a91b9e02e40008ee91c2a26940c78061072e030c31686db0d3a19b432283c30b82170c00f837b07262c044618e29135206ac51049a9935206d451049a981720cc40dc8a0f063602e40008ee91c2a063c03080c30c5a1b6c34e866d0c8a042c0a7816f1b5e26a45288ad71c63157c12f8097082926a60048001031e26a2714c31b001200040c78b77035606d456e8aa3135208740b78dae91870c6c46181a71c4f379c2f58e09896a2a8a6f3c5e30bc217944bb84d11bcb12d454e4dcf80023ba405c8dc7809222d456048c38662063c06480cf118605bc6d78db902e6161456e4db994c629a426884198abe10626d7c0c9019e38a2461c31b0bc217940a9814f09a2003c5b8825b0bd609cc43a88c303112c060008aa19dd2285a52fc0b900023ba4556818f00c2297a54cc0011dd22b1c05c8aad031e018452b818902e6220458c8a5f836a2a3c76d821d066606fa440c5e30bc217ac2688880943723bc547439785423ca2154c9a5114202e40008ee91c2a063c06e80cf00c2178c213842b086a02cc2168397163a2c44154869501850e5e1bd89a5017200047748e15031e018415080c3072e1a5455a8a5f0072286c72b81a715a1286e25a8a988d2b18ac36c861700c226aa1cbc0b900023ba470a89a5031e018415080c30c561b6430b8397035626ac5ac4397817200047748e15134a063c03082a1018618ac36c869514362b4401f83e3072d286e15089a5017200047748e1500c2286c0da8abd16b22a845324a1b85420cc44d280b900023ba470a80610372286c54c8a4b150e2a8601f8e56943702e40008ee91c2a26940c780610542030c31586d90c2e00244d48ab5135700fc1f1807493530c6c10e81730462296a4d2c8a10786000477480b9031e1144227867715822c743218b7701662d440d581b514d20c6c56e8aa302e60872450c8a10011248e2f08ebc911710ac58a486d896a2a5a3a8cea9169606a456c466b82e621b2004c009143115262f08f2a81770a8418d8011002605542088260801302e40008ee91c2a063c06e80db0bc202ec00485a10b3a14ec2a485a30cd60a6c44581a703561d44491899116ea12d4550499187d21a6a491c0b900023ba470a829b031e0184061862d0db6191406e8ab716c62c4c54d831b021605546dd84d104ee267c5af47518bce000477480b901ba033c2f185e50ea22adc5b18b1316ca112c18d8b5f084e267c0598d5d08ea09dc1478b5307de225a3a8c5e700023ba405c80dd019e178c2f2844f089218ec58c8b7516da0c6c1f48427016611d4532828f0ea1222e335829b01ba178406d80090b3a179c00085a10a9214ec05d80b91dd2) (ReplayFast.packedGroup 6 0x1b6c322866d0d3a10542a485e3082a364450b82a91352042c0aa831b14390aa655182a916a1105654d8b13168a0aa6085831b02a908760608057017200047748e15031e037406d80610bc617842f284f5036e06d434b88a1055210546c8861b0c8e191436d862d0186210c74e831b12ee25cc10e858715b9191e0a8815302160c6c54b461b81b603740008057036e1a5c05c8ee91c2a063c030875d0c36030a154c8a109ea06d40db80c100ae02e40008ee91c2a063c06e80610bc617842f2816f0d5e0aa452f8d9110863a74085831b12ee25cc0aa85870c8e2b7412886d502e6101c3048a6912be38347824a5f95aa29c433b42a982de1abc45080db01ba000402b84f5036e1a5c0da80c1001202e47748e15031e032403085e3018618ac31686d90db6185c322866d0d3a29f41548d911352042c0aa831b159e2d1c6f58419000e01d24d4ca97153a02ec20c42a9968a0c6c15446af9142036c06e800100ae13d40db8697036a3ba43ae89a889eb000477484f51142036c06e80570d2e190c15180091bde2c2a27ac8a10002002402b8923018202e47748e15031e018406184f51bde190c52f86af0bc6364405c80011dd238540c78061018618b436d869d0c561b6430b80c11532106459b4a9981ba0354030837b000e3a141e94a5f80ae2cd2357c0011dd22c2a27ac62d0db61a7433686451c2a063c06e80c90bc6297c0a98151002213d418d8b4516a2364420c8b4689eb18c436386af0c5a1b6c34e8b0f16263a0c5638b19163a104c2f5842d09ea143c2888b1707ea122252fc18f0192033c2f1816f14be29f454c8b45159e36440b88173168e29ec52e855f00a6105c21680aa9533178c2f085e506360aa44bb89731b220ce62f5833894fb2b745a88db3063609cc0aa800f04b5297e2f185e1161e2c6458e86358bd620b20a3c6350185030602b80090002178c06081ab028e364450f8a0f89a228823a8ca9f09a22a7219acb7709a209420a3c2311669030602b8001031e037406d85e30ea206dc0da80c10d2e0cd450784151b22152474e831b108608740a348439546113454e4415836a06dc02b80b900023ba470a818f15aa210c20a4a0f9dd22c4c2a4875c8d2f1a5c15082a3168a15245a846979dd22c3c5898549072d0cd60608751036a06dc02b80b900023ba470a818f01ba036c03085e3018618b436d86450cda10546c885490c360cd40a7800f0216098470b8aa2866b1d44060861b0c561b6432781b7031e178c2f0831b066a2b3a30dc62f0daa18f431586d90c9e06dc0008ee9161e297c563441595362c4c5a2810b1dbd030620a88a10182051e34b8adc8183000477480570eba03040a3814902de002405c8e1501ba032406a806102e205cc507844d133e29fc5318b5f1d96362c5758273007a078c12d866f0daa182430d801500ea0dec1ee83d2941f05cc0608147029217941288db314d2103c2028273050a258412f8af11c1a19bc4d2c6d50c111d76741844d163910563a881b5036e000477489a5082a19fe1cb8e06882b1d440db81b5134a05240b78057001202e40008ee91c2a063c06480cf00c2178c061862b0c5a1b6436d86170c9e1914336869d13520aa46c8867f15ba3aa456b80bb0abe105412f842d012e09cc0578a508cff05240b781b5036e002405c80011dd238540c785e30bc205c40b9875d0a06143c0e28a230cfe157c50f467f817200047748e1500c2098433f80051bd601d23aeca6b14963b2c3ae42a982de2b540b8817314fa29847658d8b05522ba24d4c0b900023ba470a818f00c2030c31786d50c7a18ac36c864f00ae00245878e83158e2a3c58e8a991d963c0a4d2c16f00ae002405c80011dd238540c780dd01b6152456a8a9b16262d140b982a114c23b2c6db8ae88ea3015c00480b900023ba470a818f00c217842f2814512461d440dc89a90c860a8c061862b0db2193c4d28a0f167e2b62507c9a500023ba402b814501721d440dc89a90c860a8c00489231c2a063c2f184d1141e364456b8de91539283e02b80b900023ba470a818f15aa37a454d49a5817200047748e150012015c491818f00c205143a881b91352190c15180c30c5a1b6c33685e302de052450789a516c5283e0a4816f017200047748e150012015c491818f00c205143a881b91352190c15180c30c5a1b6c33685e309a236b46c88ad7153a05c40b98a7f14c63b2c6c58273141d36b626880dd15aa2d7c538c173133d26a60048001017206e46f7805701ba036c2a48b348ea30004004805712463ba40a280b91c2a063c03085e30366053418d82a101861d4431686db0c8a19b4450814f001e09844d48b6316ee364419c49a98002015c00485c10bc2179c2f284d104a217ac115853312f5248e06e80db0bc6248c7898b631e5a16023a8c16f00023ba402b814503660534150831b017238540c780610bc6030c31686db0cda22843a88b6316ee269656c8d9102e205cc5b68a8114ca157c6c5827304bd1d460a6831b09a209442f585e10bca1fca128c5e31b5905362f18b45169636442688b46828b3a0c2688b1880af02e40008ee91c2a063c03088a1134a015c5608aad13520a8c061405780ae22840008ee90bc617943a88145029a25cc12881b7161e2d445388b018abe2d1a128c5e30ea205142f2814d12e617844bb82511142)) (q (ReplayFast.packedGroup 6 0x78c2d980911b22118405c842b16c62c641c18b59007e0f8c0598a6501ca052c14a82b105762cac581827703ca096c03b8e1b0cdd052e04884610bc610ac01385e1029616722d9c1e300ae021403085e116da116c2d9829505620aec15e82b716562c0c5a58b1901da07940cd864716c621b42078ea71ad521b603080c30af618ac29d86d90a0e185c5ac8e9716e9191e224857b0a822dd22d9c45b03c62db402b8085000217842f2859d0b662cac0608b751632191c14b80ed0bc2168429d806110862d8c2a48b0303ca378c2bd8663081e1b543378260908703b422489908c8f066c32346878002376a0f1c085033a078c14a82b105760af4343814d16422be434d8b4c8d0f078c15b82bb05620a5406f80d109a2067402b80850bc6287c6c88427016610d4215837b0cfa222c343847908ea210c4368b5307de2d92436c3e907c62d6a343c0610bc2165c29d886d15fa1a1c592486d80c2113c725886c911703b40728a5890db018434c866307960f8c6f18afa8cfb13440ce808500c213b47418b1101ca00e4227867c8d3703b4227854113211a1e0f285e10bca165c29d821b0af6198c27886d5130a19bc343825b058e0d0233ec3e3016919e61f1869a83c713440ce8085000201842f085e503c6116c2ce85a10b4616cc29d80c10fda2d1c58a8b2906b203b414b835f05a619e433e86d50d62198c3198de301862bfc227854916bd1fb62f187ec908717842f2895d09d225620f1c4d100ae00042f185e108b616742d085b30a7603040f1875d0fdb0244215802702951d76000845b0bc216742d980c10eba1fb4070806d00de3a023f6cb290bce17943f641e389a206740428e8309da078c58d844f01ca0a6c4c840c18bca023c138802501811fb60458a63051e09dc393475d96522c5419885e70bca040407b8ad706ea13d6531828f07a709dc42a414b8bc6024427a84268183179c2f2808f04da09c407081e90181015e02b814b01ae0af41e98b4a829700042f085e50296191e1ae8b4a8297179418d83d316320094010827080af05240a5808500c2015c323829505620af415b8585161e362459080e5007209dc72a80988c8f116c00085e30bc216743238091084e10ac23e8697804e0382323c5e100ae134400085e506ba2d1a02bc4d10bc6179418d8057004a008401380d701b209c444543d3800217842f385e506362c6404782b704da09c40f4845b07a513d623e80e080af134400085e10bce179418d8057028a023c15b826d04e207a405c8b5f08ae0f4e2ce80e10b66030607b82928173179404782b704e200cc2f18461085502de29d857a80af0c6c26881490296021400080610bc60f0c22780570202116c0048b1509da024421380e500720384216809b052a395202bc44f0786134404280610bc6178422d8009162a2b1c2768091084e03ac01c842d1cae0a5414d81e30b39002622d85c10b7217840478ec9056e38f2000c5e101b6037405c800901da03940008aaf149a02cc75e8dce8003002407280ed0002037406d85e30bca015c0d481ab016e267c060841507a613d45a58b6d16ee0c6c32044f587a6030400480e501ba02dc4cf80570352178c2f085e509ea25cc4bb86470bd62c02323c5e1018217942f184f512ee036c06e8001001203b405b841500ae069c55184b109d62dcc28f896c89eb0f4c02b81a9034e0c6c54b84f509622d2227ac0570352036c06e8001001203b405b841507a60c6c5a880e5133e2d1c2af8a5d168a030406485e307ea147c4dc848908822d0c1f78b4c87a7036c06e8001001203b405b84150182015c0d581a9034e3ba406a85e30bc22c3c5898a8f16322c742f584b1162e0fd44de83d307022c441f78b1a882b17842ce85490b662c92060c00901ca037405b899f00ae06ac0d384f5082a2db406084b116d1030605b80570356036c06e8001001203b407280c1066a06a40a6899f082a2db42f58a6316be3ba40a2831b019217842f283f50a3e2574244844116aa0fbc5b74415816e015c0d580db01ba000400480ed01ca030419a8ee9028a06a40a6831b0bca157c3f640c18bc208742ce40b780ae06ac0d481a7001203940008ee90bc617842f28415016e286c34b831b12e625dc357855f0bd603043238a9e8d5f38245bb469790da2d2a05bc41500ae06ac0d381a90012039407680011dd213b427a85850636191c06084d1016e2caa323c4b50c3702cc53240c196e22db42f58de6816f0004774800901ca015c0d584ed0352161418d81a709ea042c20a80b7017238541bf84d116ee157c060822b15d916165a58a5d09a2225227ac7510166292a276cb1914ae13440598b14882b015c0d581a7001203b406e80db0bc2167427685b3096a2caa10ec5b314b22cac0598b3883c716cc5844057801203b40758ac900ae37bc5654057801203ac0728a5101662b5c0008ee9158e015c56e855f0bc6179456781e306360df44b98ad1081211044b041e3801203ac0728a5101662b5c0008ee9158e015c56e855f01da2b2405b80b91c2a2b3c2c2831b15b206d4544810b018208ac56140c180c200f40f18ec704c1015e00480eb01ba036c2f08e330b39002600080b901ba036c2f1805700122adc6c885491b9d002602b8009017200047748e15031e037406d8061018208740d381a903561a5c49180c30c5a) (ReplayFast.packedGroup 6 0xb9e15582e695f70184061862b0db2185c03b80050af50b9e2f2808f04da0b9c070476381be034c00585e30b8216e42f085e516c62d9c2ab85eb12ee27944f0831b0aea2c4c3b189e695d32bcc01e8a5495ab02d45834ad194ba00f45874687857a1a1a54cc5e30bc229c253ec5c10b72178414a8e3c94e3358c5674a1f8bc217940c8835d159d286e2f185e11ac528362f189b9812210aa4d5cdab01c125fe2f28e5112fd26a645e8ad4930b0c344c0c55f120125f603682ad01c1256e2f185e11ac62b22491c5e30bc2358c563803d14a1230e58e803d14d1225e2e085b90bc2230a335c0910bc6117c21583830bc2000428484270636092c19885e70bca248c0598d630a3211e4239828f06ea19ac4bc895b112e0b1c4a3497987ce0f8c5ab466b828606242f28b2314b22b241f1866a8a930aec2a4496d8662178c2f085e5164a358c56a837512bb0d844a849238b8216e42f082b10b4222f42a940798bc6178400084470a12143c18d819b00c20f0c22486771246358c3ae8ad705622ca41b080791c5607124acc9590a1902de03080b692b3118c2338b6692470f9c28c8b68921b39d473b48c3856238f243bc0910bc6117c21583830bc20004284842708060cc40a18e83162211441f18b1d0166052c6b1847314ae06241588ac706ea05cc584836110ed228600088be801721b400548578002178c2f08da315f91966047862b0db219642f2826d04e209cc0ef81e910ae2b7a44ac1df0af50f5603083d490db00043f6c5e30bc21dae22c850c8e6b18bc36a8663163a023c7648b070662189c00080610bca1cd415581e104e20864012802f061a04ec55146c9861a3c4233dc67900122c4a33cc3c30892002458a461b85360a9457a40c1856e03022c5c5e30bc200042c2c4670a190f562a1857a85470f54042819b06360a8a1eac0e50c350a8e5bb82a30bc636445b1845101220184061862b0db218841ea8b2b016611542d98a6487ab178c6c88b7716c611441518061018618bc36a866307aa2ddc1518b63000201842e085b90bca2c0c2ab81e50a8608843b58341861a050454f427f8a7a25f20a6cb0316ee17042dc85e516c6155c02bc54312f900f6155827e8017288402b80010cf600f40a683410b1603942c282b90d2e002a2c5c03d00ae19ec0a6834108720a8c0488f13033a021403085e3018618ac36c86210b16002c59086790b0916ce13b85b28b1719ec0a683d580020ab434b4341833a021418d87ed055a228404885e30fda037c215838306f60ab4150824b1b223c4c03085e10bce179406183d50c5e18c431985eb0daa1b1c35886990d121b241a080b3051e227444a858b10da0b1c59248958bca17842f389830aea16dc4c2486d80c2162c1e582c707c62c8a3f6c7ed0002024403680e31c411fb6150806d0496178c6c880911e26000403085e10bce179406186310d8e1a2444a83d50bd60d040598d5d08aa1fb4147842701c2261444e8477058e2c8c4ae83e316490f5678982a100c2030c31586d90c422cbc04885e307aa19e613b84550b67230c2d9414d807a19ec02b886d0cf205340728585055e22820a6c0570cf600f443686790122178c06f842b07060dec14a8f13033a021403080c30c5e1b5434c8e8b00ae10e4030814d15f224345a146798bc63644125833106360afc2dc85c10aae17842f286790bd626044c1857505ba261233cc5b90b82155c33c8b0690db19ec000886d0d2e2282436c03d00ae21b42f1867b1b22248c4ac8f13010a067421c82a300c2030c31786d50cc624ac05e8af892b302f45a249238cf6225600086978122178c34b486d80ae19ec01e831b10da17ac2f085e5130616e42f18d910b82155c4c08575130a00043f6c4550fd921b658385b90bc636442e085570bc6364433ccb6709de19e234bc455020619f634b842a8cf317842f28981016b15045bc403d800217842f2803d016a3ba47028b0e816b015c01e84390cf60244789819d010a178c05a867d01be0a5415a82ab0856053457c8b210706150c0768679168519f605a867b0bc602442f2886c8873190c5a840b5807a2c3c3438057163a2bcc153867b0122178c06f842b070619f201ec67b0122015c789819d010a01842f1803d01be0a54215838308723ba4156814516222c2401f83e301da02d221cc67b0122178c01e80df085600cc14a85e508720aac1378895114302cc445489584e6015c2dc85e30cf636442e08557012210ac1c184271e26067404280610bc21794061862b0db2185c34a85eb016622544c189810aea261423c84e712f122560428061018618ac36c86210122178c213842d0292027c506469580c22d9c4d58b5c8873015c58e843901ca13b201ec67b00ae3c4c0ce808500c2178c44a803d1dd205141cb80c31aba1a545884895812200042f280e301ca13b413880251c4100f602b83310c4e178c33d80911e26067404280610bca030c31586d90c4200f421c886d84e200cc323c455085516ce01c809c887317ac02b8f13010a0674198862700c2030c31586d90c4216e42f1867b1b2217042ab80910bc217940a28af30a8626040a484ed08aa00e4461809a807b024404285e30bca2c74136827104e600cc0f4842915e210b421c803d013a29a20f1cb710b8216e42f085e50aae39d44c04057810a000403085e300ae))) (q (q (ReplayFast.packedGroup 6 0xdc4b940079b16021403080c30c561b6430b825116ce001c495c07707ba0f6245bc2d30012362c05d800b0002178c2f082bf163a2c4c5ac806f10da19042f5879b01c204041ba8dcb158d228604780c30c561b6433a85e50af6077c09b826f04e60b3234ac08f1b1617945b942d3833a021403080090c4e030c31786d50cc618b436d866d0c8a18ac36c86171b160f0c169869506362be449584388d2b16e42e08557001602142f185e10bca25cc4bb876902aa054c4b8800f021205bc2c1825b15061a54139827700b629a4441c0f701510b4e2dc80090b820f0c2ab8627033a362c005808500c2178c2f085e505a62be45878439011e150c4ee857b13c2077c2bb865984de09cc6dd42d3801600242dc85c10786155c0ce808500c2189c06185e30bc20b4c5838af30cb2228459c8b028cb3037c32c42d3801600240ce808500c2189c061862b0db219d46c582d316ba16e42e083c30aae002c2f185e11106150c45b89de910702146c588a116ee1a6c5bc42d3801216e42e083c30aae067404280610c4e030c31686db0d3a362c2f280d301be116422a8b73163a0a8c2a18ae08013067405d808500c200241698eb3018618ac36c861711062d1457c81e5016e141c5a18e971699220e0428061018618b436d866d0c8a116c6c5800b0bc617842f2831b12ee1da40aa8153001e05bc12d827304ee09d46d98061018618bc36a86630c561b6433a85e11b8602dc19d8ea485a7116c05d800105a6030458742d3833a002422d8d8b0176021400080610536030c31586d90cea2d847418af316460f7453e85a305a63c7458d835f158e0fc40808883162d29f60428061018618b436d869d08b6002c2f0859d0b2e032c05b848b002636d20cec19b03222a640ce4009801202ec7598d8b0016021403085e30bca030c31686db0c8a19b453e8af906361da40aa8153001e05bc12d827304ee09d46d9ca551cca2b7a53ec62f0daa198c31586d90cea116c03085e11bc614ec2a085970b460b4c09b8b4c80130f0c6c5845b001229f4587819b16460fa458d4daf8bd616dc2f185e113ca17042dc8dad93ce15d46d5c54f13c1362e05d8a189ad70c6c18688fa96cb178c71b4037866e0b4a003c08500c2030c31686db0d3a19140058037000e000c01c841302a22d94534842d02de09cc0584b7384da09cc5b2c08500c2002c09b8dbc96c300040604b5d8b4604dc16948b7916e27725aac5eb0a862782591c08500c2030c31786d50cc618b436d86450c561b6433a8617001617845798b0f15f601dc29d8003000a165c0aa82190b460ccc1694a1b965612d454849df8bc617844f389e30b06277a33fcb2116a62cba05dc00b0002178c2f082c1017601b477482ad0cfe111c50d8415164610e408180e10f36161c3ca4b239e26002c0008641143f22f419c4a1b888e0ab41e18697167e19da33fc0bb055a000433f819b143e37e450d819c8cff02ec15680010bc217941ae867f01760ab4774806d0582002c0008b59082a2d245918b5516b52d2621c81030d2e2d240704b558bc617945aa4b5b8bc6178458e8b0f0bd6040c3cd80e096b3116422d8a2316a22d5c5a9864096af115c5a24b538bc617842f2831b0bd625da5a8c45b08ae2d9a511c457162519fe05d82ad000217842f2835d01760ab4774800b010a00040308a23167e19fc061862d0db61a745a980bb055a288c036800b0002178c2f28b5116ab0c6c3b4810301c1288e05d8ee9010a0184511845b0cfe030c5aa845916952d5631686db0d3a116c05d8ee908b20a8a511c0bb055a3ba400580850002018422d867f018618b436d869d14462d4e58784390d2e22045a34a238016178c2f085e516a20c6c4bb85eb14452d4655080ba96930b9c5a34b239dd2002c00085e30bc21434320c5e30bca2d8c58c8b771b220c6c3208b6c94bf1434151c00b010a2ddc58c82a316da22061bf8418833b066c0ce8b4a8f3300042f082af0bca0d641b48df91595160671180c2817702ec00085e1055e3a2205dc0bb14390b9e2f1808f1cc61e5205dc00b0002178c2f080bb088e143417343398bc6111c2f080010a12002c0a186770122109c0598d5d1ac61464239818916a6297c5b083ed10f90b9e22385e305ce3c4c5bb8451089a160458042e7888e2cfa05dc86d01750b96172826c8177002c00085e30bc217945918b3f01762c0c58385eb020625dc3cc879b01c20c6c77840bb96462cfc313800b0bc617842f282e70786364405d8881063625cc19c8976910301bc0008881137b2c640818b10910301bc59f85c10b7217ac44083dd1b89220600585e30b7217844de83f50bb227a239ac173110102ee0cd808500c2030c31686db0d3a19b4322800b0bc6179439a825102060c6c0f280bb08261da40a9825b085a025c0b78273015e29a2173c00b0002178c2e085b90bc217942ab8b011446150c3c889dd12e2278418d85eb0aee2c6417389de967f17841588ebc9647116c3138b2308ae1d8a591c00b0bc617042dc85e10786155c5918b03160e2ce62f58e6f13c12c8e0cd808500c2030c31786d50cc6037c069800b0bc617842f28a230a8625c44f0831b067a17ac58c8e0f04412c4604782ab01c12c2e0488426855304f41544b018bc617042dc85e10bca2d8c5b385570bd627844bb89e50f3215d418d89e71626) (ReplayFast.packedGroup 6 0x1a7c30b407988b62cfa005c0070002178c2f28ab3161e02340054013800e00042f185e515722c54005ce4502d900260cf81a3153e231455e40078002001c07180090016222c04580bd057a116c4d5400b8012001c07587988013001c07680eb00160024009807912b619fc59540798026000400580090bc617042dc807900da0ab434b80bb08722d245a3845716ae157c5a6854d0a7a277205dc0130636002c03c85e50bc617042f3822b0a6625ba03cc0130002002c00380e50012038c2f185c10b72178403c8a5d0872022c0598b470abe27943c980b508ae038416e89e30afa397205acaf90872178c2e085b90aae2d142a189dc80f3004c125800b000e002407585e30bc2179418d8973016a0f0c6c8807916a6157c3208d6315ad01e62f18001000e038c2f2800b00260c6c3b4876701d60024076824b00f2038416e82db12ea25342d586d30d261a441b340b58bca178c0058013063600242f0897712e617042dc855712e2160c58380b516cd01e62f085e50bc625dc4b985c10b72115c5ac855712e2160c56a40138016001c076800901d6178c2f080131116256c5908b2f1612022c5958ec90bd62bd403c8e4113c101e600380ed00260024445808b16123b241ab40138002002c00380e5001203ac2e085b91186248c568801300da3ba41568b190d2e2d6c22b8b591636153429e8ae08027001c0728ae901d6248c00488c30002002c07185e30b8216e42f0801300f22c0403789bd0bd627943cd80e105ba36b203cc5e30b8216e42f083c30a86155c3c889e10bd626f2009c00b0012178c2e085b90bc2115c2ab87630a86278400985eb07d22dd2009c5e30bc227744f089b70aee11bc4ef400988b62cfc00380ed0002038c445808b0bca178c005800916420c6c3b380e105762bd447d81411df9001e05d8007017a1a1c003c0070176002c2f185e10bca004c03c8f13006e052c18d897312ee161c5bb8d6306ea2b74169c3611299052e00380791e26178c74e843916963644228833880f3004c0038447000201e403685490576052c1698b4508922d1a169c5e1088e1674000814b0016178c2f2831b0eba25cc3b4840701c211f44af4079800e111c00085e30bc201e46c4825d8a1a2d2a03cc07904ba004c05d800b0002178c2f085e506360b4c6b18375129a0d844d442d385a617942f1800b00260c6c3b3800116060d0447d42d380260c6c2f2800b0bc617844bb84f3000d01e612e8013000e111c00581430002178c2f08449089e01e45a58b470a122a646b1809101663574213851908e6062452e897902e621f203cc007089e112405d800b06360b4c335807885a7092c2f185e70bca2db4059828f14ca0aa613b889884bb001c22380bb0002097415d841502961124594425d81762c840098007000209745928b65089622f459542a3826e15fa12ec007017611242278b290cd62caa009c0070176002c00080131e2600dc0608451089a287c0a9419d86c215fa0a9c5e30ef903062f185e108722ddc6b1837515ba0d843fb40379c722cba009c007017600040088b0f00263a0c225858b1631004e227867910ee2c62008c447018100260608b08800f02ec00380bd0d0e001e6c580bb0016021400080610bc606740038ee9078e030c31686db0c8a19b434e8009006e0a8c0a98439168a36445a382e70abe106420b8011002610b40a8825d02de09cc13b8a5d01ee02ba0a9cb59078e067404285e30bca0c6c4b9876902aa054c007810902de096c139827704ea267c1548b530abe190445e8b5e854700dc004819d010a01846c580bb000e3ba41e380c30c5a1b6c34e862b0db2188400585e3054610e44408b47012202cc22a85b314b90a8e01b8009033a02140308d8b0176001c77483c7018618b436d869d0cda191400580010bc617842f2831b0ed205540a98011001e04240b7825b04e609dc13a82a305522d4c52f42a9950629a4578805911050a8e2f285e300160c6c3b485e112ee0214066845908aa0a8c6dc85eb01522a0c02c8af0806f00246c580bb000e3ba400580010bc617842f38b1d161e00dc5ac850d0c8217ac2db8b1b04a316944f34037800e3ba45878009033a02140308d8b01760f1c061862d0db61914036800b028600042f185e1026e15fc1ba8d630282294a004c19d010a01846c580bb000e3ba41e380c30c5a1b6c33686450bc20aec004803708b616842a4853b168a26445a64037857601b400580850002178c2f085e506361da40aa800f04b609dc22d814b0b4203843ae853b01ee299c2a4884314c1002615d8ee90bc2116c2d085490a762c4c4c88b1a800f06746c5800b010a01842f180090c4e030c315862d0c5e1b6436d86d50cea1914336869d0cc60b4c0038037168a2be421c8d91168e378c20c853b06fa141c5a140378016092c5ac8627033a02142f185e5063625cc0aa800f04b609dc4cf80371b7e2c1a01bc19d010a002c18d8155020a17942f187670bc225dc00080611bc600dc154400785a6067404280610012189c061862b0db2185c0038b4516ae01bc1ab8507168600fc495400785a6002405d800b0bce001c58388571b5e2c0a003c2d3033a021403080090c4e030c31586d90cea362c05d800b0bc617842f388b7011e1a5445080d701be14ec003803713ca15d42db89e6806f178c2f285830afa)) (q (ReplayFast.packedGroup 6 0x2c1ea839700c217840098a7f162a00ec0438ded0186111c789850d16d9004e05b80051dd2105c2f185e5011a00040b6810f00160f541cb80610bc2022400980c3088e112c2268dc08027001c0248ee900c218ac36c86170026157c73e8a74802718ac36c861700c239f45414005802602dc00580070002178c2f0862706822314002819f0012368c54d4005801602dc009862706820f54462857f016e189c00580130682001c0248221000a00dc225844d081e0302002ce990112178c2f2808d000205b408283d5118a0184061862b0c5e1b6436a86170c7a101c1ab80051c3201ca002c08900c2030c31786d50cc618ac36c86750c4209cc0038049059e36f42ba81370af6087c205800503c20c3404e8a8b0502292a1abc06115220d5c57a42218bc61794046800102da0414462841904410d0600380011582105c5578ab9156e2aa4044844d068222f4004434181da023c003804900c21794061862b0c5e1b6436a86170cc60d04543830d0b0208642ba81df0cb10d060768007068204347088a6c86830004037813c802702dc0098ee910da105c4628007009213cc16c88ef0abe1aba16cc3671545054e5948b090abe2cba009c0070026002422c842a8027002c05b862702a6178c2f2808d000205b4082802f118a0f542f080130a1a02dc313800b02a6023446283d50bc61794000816d005e04140098415016e002c3138153118a0dec1ea83c30cee0b6450d8e9904e60d021bdc08909e50d061e185b90b82155c03084271b7a36ec2a18e510666160216cc153011a23141ea85e30bca00040b6802f020a004c1e1867700c20f1c1738341010e2432009c5e501be09c40094153878619dc00385e30bc22b0455c8aa906f6150c0448007155e03b44c88abe816f001c00085e30bca116c0a980b700da0aec2a48ab7011a37c40b680e1021e162a05bc45b0856116c00085e30bc21434005845b05b202340008df107aa178c2f2816d0046043c2d982b70c36018405b8af31c322c0c043860b116102de005845b02a60b6404688c5000237c41ea85e30bca05b4011810f0b660adc018861b0c0618fc1ed850703ca021c030853b016e378c2258667153e1ac41868e2c8b6700042d9463f8d922a6a301c6c9151d0b660038a1082a7116c00085e30bca0b640468df102da008c0878153057616ce070858b820203dc0c6415388b60b64462842b00160f5430d8153056e0f1c2bfcaff0a0f1b2454e442b800e00042f185e10a1a00221eac00101d603b471f888a878f0dfc22480890c3600044628061018618ac316862f0db21b6c36a86170c0a198c1e383d5082b180c54643d58bc61794046800102da043c08288c500c2079400a803b14d60c346e143c78bc61794046800102da043c53a8e1115e50b6622d800b000e178c2f08aaf15720a6c04482d90576168429d8abf10860dee0ca80091ac62a9216cc00b000e2abc00085e30bc214340038aa901120a6c0048abd0d362afa0a9c3c31d0102ce75983c71611002e00380490002178c2f2807901662acc21c808d02da00c4005855f017b191c5a3400b8166002c1558b0e816701e400083d501663ba415680bd082902ce1ea80070002178c2f280b302a602446c8842b156e00c40b64153816601e431383d50002178c2f0837b017a14340a9422180c22a8c58e8b07033e0c346eb840682a70aac2f185e5011a00040b68105118a001c02480610bc200241a084191d06054c57f8a9d03ca17ac18689070272095431f88930d8e0b6433289430aea088220cc5e30bca0234000816d020a2314003804900c20224226855f15e62a3c18681390c7e1b1c31880c301d60394563817f14ad0d0600380090bc61794046800102da04144628061163a2ddc20380871e2618fc36386310682030a1bdc0070002179455b841700de023c155826d05c20382059c3d50002178c2f0850d0b7201e42e083c30aae189c1ea8007000201842f185e1001210642018091085600c41bd83831b4e2ad45608abd1cce0f8c22885eb07961eb434c86d50c5e030c07280b31499106603c83d5000e01240008419118a02f415582e7084e157c279cde516d9109e46286ae868303ac0728340883316e42e083c30aae001c00085e115822aa455e8417020617ac2a1808f05561eac07040bd8bc6179405e4417800e371a1eac0070092000406f83d51dd2106420b8b508833037c06c80791dd210542f185e501a600040b6802f045217042dc83c30a991056003804900022b0434b88b487ab001c22c80df01a6012400085e30bca0f545a8841502da00bc13884179446157c34b845716bd105622b8ab687ab037c0008697000e002403c862701be034c02480010bc617941ea88c502da00bc0828271002603ac07282e70682157c56b817f14c50b9e2dc85c10786155c58c833905cd0f5622380df01a6001c02485e515822aa455c88b5011200f41388a4d03be03941ea4013888e001c02480610026021c061862f0daa18f4203855f15fe0d5c54e440780c22a8c1ab8b068027111c06f80d300c2004c5798a8f01120c340618e251cd90df60cf8aa3153a0d9e2af8a8e86af0c3409c434195ba05fc5344339963a150c57942e78bc22c745798a8f034717ac186893c82970a9457940e38a822afa05ec08d1be205b4011810f01c203d407f818c8177) (q (ReplayFast.packedGroup 6 0x2a0405ac109029d015e2f3828f0bc6179452c8a6509a22264724823b00770dc415140138002179400980cf01b6032406e818f00762acc55c8a2b1552022403282a500f2371c5608ee3007a09b4138844d154e2934139801d0086015c04e80e70c762a940d38d77150e12c455d4057800228ac216842f156a0fec171848a8077015c01d8001147e08f459b403b80f2189c01d801301b6033c2e085b90bca068c0a281ab016a3b8c01e8271031200cc0f180850002178c5188a29148e28b45178a2500ca0c34226804302e6039c4338e570816218a05ac0130b72068c03c803b01ba03542e080b507ee371212ec55f1d55052e0b9885e828b16e40d1807900760f0c00980db019e17042f281b9028a09c4019814b03c7153c6b0414b8002178c2f08a311452291c4558a43061a052a0a2c14506360b3c0f14145963a2bcc547830d0289068e03c803b0026069c0da81a307ee037406a85c10b7237120f1c5e30bca240447d855f0669068e0008a471156290c5168b53146600f40c487351449053618685e30bc2179418d860111f502e62f185e5120223ec20588f6807700ec02bc00101c500ee2dc801301ba225c2e0855701b6033c2f085e500762bfc5b88e750346037444b8b711cea16e42e085570bc617840d381b516da17ac0f189e10636052458a8885007a062201dc01301ba225c31385b90b82155c33b8e3b010a063c06d80cf0bca097401d81ab0172015c1258ee3007a09b4138818904e6077c0a6827f15fa2a345628ae915be0dfc08581730086039c00a8281013109fe1868a9b1512292c2a180e70af505360a68e711cd205362f185e511fe249c0a4886480af16e42e085570bca053402b8afd15e62c1418d855f04fd02e62dc85c10aae178c2f28b0715462d9c1868b790a8223fc4938ef3029200f40c488648077097400980dd112e036c06785e5017200ec19c826c84bb004c06e8897034e06d41a0823d06e600dc15141a3953a0c3447f8937127a0c6c19b8577162a2444172893880af0c3402b831b151d05362f28a17016f0c6c4c040b5800228cc18d814c807702dc58c40138026000401d40138bca02d404782ab04e200941bd80b50496068c5688ee315ce010c57c806500f23a745a380850c4e179404782ab04e2077c5a2837f04ba2a5c0858199002a181436d862d018612d407380128347179405a808f055609c4012837b03450dbe2f0836f127e160c2ba894286f7040c22b80e08347179405a808f055609c4012836703450dbe2f18927126e102c48d41a38b72097403c85c10aae17841b78aff153a2dc473a81a316d90dbe2f280b5011e0aac136807904ba0ce61b782a106710dbe2dc85c10aae178c1b78b0715fa2c0c58284d10a7a249a1b7c5e3141e249c73486af16cd0d9e081835788b2038212ec5e5016a023c155825d04e10d062dc85c10aae00042f185e11462291c51e88ab16aa290a19cc2df05450a064d2862484bb00bc012813a813b395404e40b5800227c403c8dc7142e097407185e30bc2179418d80b515fe2a745b8830d120e17ac6d18b6c816b0c6c1e185e30bca0a0405a833912e60b642af830d160d0ce61e182810bc6178428682a0816b118c05a42cf854219041518b5306de2d02150c4d10ea20c3458142818636178c2f085e511f62404268855f12b22dda12ec00104ba038e0718a3884bb16e403c85c10aae285c6e389f10bca0c6c12e8aff153a2dc473a830d11fd097650b80791b8e1fb405c422190be0cec43540578bca0c3454d8aa305b2015a0a6c0010bca28c45148985148d05162f185e1163205140a5c5eb1251038e11e8b30818300042f185e5146228a451c88ab1ad502f616e80e081730c6c2f085e50172157c4c185eb029902e62dc85c10aae2d9c5bb84d1017102d622b80b5168e2db45b8831b0bd6078a05ac0b516962ddc18d855f029902d62dc85c10aae13445ac80b9016a157c21c40b98bc6179418d8b5315aa25c205bcb1d0b8216e4589855706722b8203bc07705420a7c57c407782962c3a01dca2b047a2ac201bc4d11679003e26882a2801b096c00781e502aa2bfc2688b0280173ab42cc400581be0d72000c0051d2217940008dd90009001e157835c800b001c00085e30bca0014559808d02da00c405e8007000a3ae455985e300160f5474980490bc202240068af91dd22c3c059855f087200dc76e81a1032629c45a54037888e11242a48b44801b001c0028eb9001a06840c9801395322d2a006c00b000a2c840038ab30bc61794046800102da043c53d83d51c22185c36c862b0532022403085e10186111c225825c800b0014006806d0bc6364404880070002179401b8013156d00de2f180910002179401b8013000e00042f185e1150e115425a850d157900de0008455141a00c409e400d8bc6001400380010bc200346fd8008801b002c30d85e3000a36442018007001a2d9455b8afd01da231431f400d801600142f1809100021794006801382da00c4323400d8c36004c201800700c22b045578aa91cce11440768455141a0e0c55a83e315f61844006821a8027178c6c880070002018423080b9141a00c41c18da7156a2abc55b8aa9155a00fc1f180ed00ee185c36c865f01c6378a002c007009202dc0028ee9082e23141be80b7000a3ba420b85e30bca0234000816d021e) (ReplayFast.packedGroup 6 0x2a2418680b682970a8c0cd808506c203bc489840f05b2018c06186310d8e1a240a5855f142d052e0cd8b07163a0c3474a41378bca054c7758eaa8023004c0018137165e004459540c180260dd4001861b033602142f185e101822bfc5948ad700ca0d84077814d043e2db428684470295087e0008a3f00d22b5c5b8819b010a178c2f085e51e2617ac061899312ae18ac0a486d910f6193c7268189038603c42888d7516d105365948ad706c2000451f806906ea0afc58a813b0636022c07883570289030600980030bc61784060876b026d052e032808f0bca037c13682731b7904de0098003026e178c2f085e715ba2b6426885eb0b6e094456d413786ea04dc5bb84d1033904de0088a208183178c2f08b2f00221dac595405780ca086a01dc08f0bce17946ff826c8023178c2f084d10c69003600085e5148e28cc516855f06362572001c0130bce1794001808f056e09b4138802503d20a4c00680f31c6a004c001808f056e1794138800d03be00cc012861b0b8216e42f080dd0b4214ec00881ab034e000451888ab148628a4032813704360c341a1400d8026000c04782b70bca09c40ef8033004a17042dc85e1001a03742d0803b002200045188a2d0c0e01941b08ecc807700cc01280010b8216e451a80119ab6154a006c5e7011e0adc2f2826d04e207a4149802504e6004430d819b010a00ec0068001146228b4303806506c236f201dc001146a00360788e348007004c001800d15fe2c5401d81a703562a740a68b6c80772c540f2806516522b5c1b080ef1d9900362f0800301ba036c2d080c901aa004c2e085b9001a069c0d5803b00ae396c06040578356069c29d861b15e62c64547806509a20c3409b8343043d00ee009803b00ae0df201dc5e7051e00042f18a3316122bcc58c8a8f09a20c3401d888d04763922006c5e10006037406d85a10192035400985c10b720dd400681b50296096c18d8e5b000217945188a35145a28a41b0830d11e9096e0da82808297004c1ba800301ba178406d85a1001a06d4151853b0c36066c04285e70bca0a3c0c482810636052c12d8ac507a6295212dc0651bc6079403286670cc61ac436a86330cde098412d840f04ee22e4061414b8bca2bd45648efd02962962140c61b16122bcc5638a8f00ca0d84077830d128102d62f3828f000228cc1728a34801b004c1ba81e304fe003418d828116061344167400d85022bca001c0130c36066c04285e30bc2000c57f8b1500ca079418d82a9058a358c0008a3f00960c6c57f861b0336003436d8685016a068e22d80f900d201fc0d181da816b000451f806903360d7c74a830d02822a72006c001147e03e404286450cda00341398e531ace05bc05a8a7e858b2c5459485e30bc2179c2f2828f14c609dc074889904b6227433686db0c5a030c2788d6316d90aa658a831b1652178c2f0837515ae0d842c281448543156424841a38b8216e42f083f708fe068a0a2c5e30bca25342f0895709de2db209dcb151652179c2f284f48007004c2f185c10b7217842f3845b0672358c080800306fa015c045813b00d2012c0a2834100750516025837d063604042f185e11ac6186c0cd80850bce17942688b0300ca051436d862d0cc21a1415480c305420e5c1628b3d066a370a1cbc069063604042f28951081625244e1807e854301a42f185e11ac6186c0cd835f1d2a050415042a98bc617846b185e50b861124207840516c625841fb84411cfe12ac4b34145810a19143368145001904ee08085e30bc2358c009861b000228c406088ab03ca00ec151806b01160c6c0cd8085000217042f3813b005e006c08281550c921b1c338825b04e609d40568a2f08820c3c298821480af0c6c009861b033602142f185e70bca0a3c154805704ee03a444c8725113613442078b030186079477c42a98002178c2f288ab055228921bec31b0202178c2f08d630002179c2f285c3146a2cac03484d100761da411d828d15c6226413c8a59009602b403f8d7703e2258a001c1010bc617846b1845b0c36066c00085c10b72179c5198b0915e62c6403480650896134401d80030116012c1a0c07f04760fdc1468553015a11d42cb4003800228cc03485e30bc2358c58c8101010a295c07480c30c5618b436c86db0c42191400181d70a3e2c5c25884af151e2c4c09e80311ab5000e074808502de054411d80031c92026219cc45b0026186c0cd80850002178c2f085e506ea0ce45188af315ea2b1403480fd06360d84077876112a22534205840f09a225240618b030c56142436c850f08e6193c0e1817102e629cc52a805300fd0ce622d85e30bc2143414043358676227411d828c85cb00042f28a2d07a62892169c63101850a06032801306ea186c0cd80850bca078c13f828106360b4c16784d115b20d840778951081e030c31686db0c8a19b4006827515da08ec59e42cf8096178c2e085e70bca0b3a169c04b0bc617042f385e516561344167c03b1abe08ec29b896e8503024c1ba8b09158e13b40ce427f8bce1794147818904fe0c6c14082cf09a22b641e98a64859f178c2f2894d11320d8413b8a508503178c2f28ac914b22cac0b984d110e109fe2f18b0914ae2b1c58c817306c2134443c41e38002178c2f28a33146a28b4455831b05a5068e2a98596828b09cc7298d6702de)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4e2005c001001608c41198a36802300c41df400d808e0052005c00300020034071808d0bc617940d2816d005e04ec018801b1be205f40bf8143009223142e085b90bc2179c2e1803d026e08e47698533001601e42a78d631aee358425480b7028211140088b71153a298c5758b6d04f217ac16a41418062006c1fd83bc801723140a18049034a02342f185e502da00bc09d803d026e004c00d802301fe0b6c17580e100163ab403f8b3708d20dbc5a0403d847a00f209dc5e51da1014602882a28027004c54a4137800228da01ec001147e28cc2af8079148d003600080e30006171404685e30bca003407d80b9047a08e41818137007a0aac138802f02d604ec0c640b5816a0a8a09bc003001a08f403c8373026d04ee03485c300fe030409883ff094d04de006823d01f602e403481430092231403f83f7166e178c2f0801108e6140c05b855f168102e6026808d0bc6179475f40b785ce2c4a008c2a305b2102c008830d15e6157c583400b8bc2002a05ac40b152a004c008405188160042009c30d15ed004605c8908801f018c0328a8c801b050c02488c5011a00042f185e10bca28c451f8a2d145201941528089032a0c3403c8a47089a157c5198e991dc600f4155827104e628bc512802f01ce010c04e8da7081606c449485eb1485000e0008003001a28ac11a8ab0801b000c000800f001a000c77485e30bc2179c008801300a208d4117828d166e358c18d85e30bca2c7c59e84d1113209d4572405180260c6c008800d00063ba40008051016a08b451b40b5800228d42f185e70bca28bc14680b680a300040ee40139542000a008c003046600041188a36801b00340018001001f28e411a8b30801b00441ba80031dd200042f085e70bca003451f8b2915ae2c5409d83610636255c4a88145001e2dc42bb85b712a5003e0258ee90bc2179c15d84670b3a0534117828c801b00441ba80031dd2179c2f2800d00260144117828d026e003c56e8af104ea2152028c19b06ea3ba40598e150bce2c2458e8ac7089a03bc1b0822f0b6e2c6c2d28779067d004e001801106ea00340cd8ee9016638542f085e70576002422d859d0b46004c05a831b00a208d411782a3051a054c0ce814d0282068c56480e914a1068e07780e714b10676224840f12d9054e0338b34829b03f42f185e1011602b423c85028283030c31586d90c4205045648ae314b205cc0218279013105067248dba80a3178c2f385e5009a012c7268051149211144388873081621ba05acb09158e19ec58980ef00ce3742009c5e10576116c2ce85a301fa00240cd83751dd202cc70a806d0bca09fc049808b01c206e415184d109da087456c8b631e5a0c6c1b080ef00ce254470f840b04e6252472984751c9d003677480010bc617842f28a33146a28b40f180b5063600341b082bb08ce00244a8894d0b3a28f42058949148a11d4220894707c228ea008c0030002004c0018001002201e400182330002291c0008ee9146608c41b9800e802708cc51c4011846628fa004c4650a91000e2f185e10022358c0088003157202240098ab3157a002456085eb15622b045578001145617042f085e7047616dc55f85330b4a27e2004cab302a62ac45548aaf08b62af47178009000228ac07c80690c3617042f3823b154e14cc0a0814d01d22934025807f03460fdc06d8e80829b078403285e10af636ec29d8275029a16820a0caaf08b617842f385a30282167416582c9056e0a34451415395522abc55e8e2f156600240008a2b01f20194034861b06be0dc411d8aa702a629340258d7700fe2aec1fb84af156d053615b8aac8023000c5548065157202240098ab30c362abc02485e506ea2a940ca836101de05340088dc71582023c22680c30c561b6433a8dbd1e3a09cc2ba889504dd00465598aa900920044207819c8023022400880ef032a01946e841a7811e355a0a6c01300062acc554861b155e2a940778ab9011206540328abd1c5e030c31586d90cea3c742d181411582169455f414180ca178422d859d0b2e0adc29d8e78818301446af400380062872008c4670bc617842d1859d01b61432001c5e30bc200446b180028173178405c83371239003e2f2831b04b9000e0018013001e2dc45b685eb16e22ca457f85c10b7217842f381a6801f05040018013001e03040a68b030b8216e42f085e70b6e153c5ba85a50a7e26844bf8337140505362e085b90bce0532007c00f16ed050600180130b8216e42f085e702822bfc5948b7116da17ac0d3c5b70a9e2dbc2d2853f1405050600983710022000c2e085b90bce05040d38b03029b16dc2a7814c834f050406085c10b7217842f385b70a9e05345ba85a50a7e3b844bf415384f603a46de414d8bc6178426885eb13be27940a5c57513c1050600085e30b82179c5238b0716ee08ec2688533124a0c3455181a70002291c034814081832cbc59584d10bd62cbc57a85e30b8216e42f08e411b5502de13a88988023000c009861b033602142f085e506ea030406780db00222bfc5948b7115ae01941b080ef043e2db40da8a9d12260c3447a89170636161c2bb8b15131e387a008c0c101b6033c00983750006179400881b5016e09b450982730546186c0cd808514320d840778913081e28540328dbc816f0dd430d85e5026e052c5628ac715ba) (ReplayFast.packedGroup 6 0x4ce097813302220c0a1edc46302890f6671581c087af00e400943d388ae0f4a1eac4571b050f4e1c08d82879700cc1dd43c7823e07f401a439786a60af40ee438788ae003a1bec44301590dee6cb853086df0e041dd43619c36004a1abc2cb06c90d0e1c383850b990d061628512867f0404244409d81060272032c0650af50ce60c98db6866b17946c9432f80de0dea195c29f1cc101d60308074829f02140a74151810a05420aac08502a90ca603383ca8133020c04c43278112104a04dc0830135027e041809e84bf021c12f43178dae1a92173c6dd0c95005636a801485cb1b5435f42d98daa1a9a16ac6d50c710b3e36c88a685971a4c34842c58d761ae215fc6bb0d590aa636886c485471b4435142818d161b2a13fc6b10d8109c6363865484df1b6c32d40158c120052136c5e11b4109ae04786e084d3024421140b1811602c2056c08b01590986048842484bb0244214422980da08a212dc08f04e109460478268843f023c135421d811e09b210dc08f04dd08662f085fe83f317842fd41e38bca0ca20eec5e10bf106e62f085fc8347178c26e419f8bc6137a0cec5e309c1066e2f184da80ff01a403f40ab811602aa054c08b015102be04580ae827b01ac09e417f8bca0cba0b6c5e5065505ae2f2832682d302346a74167811a059a0b2c08d02c9054e046816a829b178c271414b80de0f5a0a2c06f07b100262018008828317442ec413f871235ea09dc06d1a9504e60008a42821b000452040e3800228fa061c001147902e60008a34816f000451940b5800228b2059c0011451029e0008a26814300045124077800228aa039c001147101460008a44809315ac2f44047821a00f6035813e807715bc14640378a3a35ca009c06100e5003e03783da801b3614285400980063bec00182af0bc217941ae80dd06aa178c2e085b90012003c4f282eb0b3a278c2a7800d0c85003e004800f009100260018def1562000c15785e10bca0d7406e83550bc617042dc800f05d61674004400f80060abc2f085e506ba06dc6f78036801b15f44ee400b8d161a82004c54f0c86277c2bb814a800700ec59b800300762cc2001c009000606946f8817d02fe02240a188c5007601240058371016e0a8c207840b001a3ba40598a9500c6067c007822f1c922b9453c8a5b008e03a404e400f801600ec58f400d8006050c462803b0092002c1b88009016e06940bf85e70026029c028400980762cc4001800b007604dc044814300920dc4151840f001a3ba411780b3001202cc58f8acb033e018c07783610e5636f2004c089118a2a2454880e306c20022006c0030286231401d804900160dc4151840f026e022404685e5001e004c30d80b5001a01dc06d818f01422c7c05c8acb1bfa179407783611b7a030c47a862f04aa1b5453a863d007902e600185e71bee029e0608444814323145448a9101de3b0a03bc8c50286012405a80b900d202342f185c50b82179c2f28df102da00bc087818d060a03c405382150a620e9c03f403b8016000c4628001007628fc5a38b29153a08d411d861b00c62bfc575830d03c2086433386b10c5201dc0d2817f1be2298c0b78079810603a413d8043013101de001800b0076000451f823515fe08ec57581e1168e186c4628a9d00c60c3410c865f0db219d45948143009217941ba8ad701de0d8447a82cd04aa09cc74c8b148077050c02488c5011a178c2e285e70bca022403c8069046a08ec007803b034a05fc07c8df102da0a4c0b7817d00363a64184807f00ee04e40508e4902760d7c0e881690112178c2f0819f028236f4223844b081e1424581830d111905062e085e70a6603a452a830d111d04ee2dc81db062e13142ec40a180ee179c149800f0112178c57a8a7714b22b8c5848efd008e09e40f08219111a199c20586b10c52028209cca8d15222a2c5258a6b1c92078407480410132189436a865d03f100ee462800f00f202240a185e1001a3ae457c8acf16422d345738193053203bc0f0803b1b4e036c06e81b1169636242bd853b0a7e168421c403b83c20a640448143009200c4082810f14f6011c01d857b043610340a0403b8a7615046b08b44801b0dd4462800f00f202240a180490c360a8c20784110816038c0cf813b01b6032401d8ac9158a2b0c1868e131e2e199c35886330c1e030c0748e8d020e003201dc19f0c362314007803b1bee04e40778361018636f431582730db2394c327816f037d00ee0d1803b028a0d847248dbc828b29645718b0904f2010c04e413b918a003c30d80e3011a178c2f2816d020a043c09d8ac5158629bc18681e1008e08640a0c0151d8a199a09dc5e30bca02340b6810f1be205bc0cf861b118a003c09c80ef06c237d209cc00f15ea29dc5718efd03c2372401e40e3918a2a245488a8b032a03bc1b08dbd04e609d474c8a8e80f3000451c8a35016e0a6c1ba8078816f02240d28df102fa05bc0bf88c50002178c2f08a35145239ac5128a270536018c0cf8041016e026431186db0c5a030c2258d63148502de000827304ee3a6451940099dd2019c3ba8a9b00120b6203cc089118a000451a8607145228b4031819f06c201e40d88a430896030c31586d90c9e071427382a280f300044628a2900c602242f185e11be205bc0df86550d8e18c4061844708961434521403d820e)) (q (ReplayFast.packedGroup 6 0x142435280a70a320f12357c027002e0ef42b583b8878b00041ee8027002e0f14356851f19791ab625286ac878b01bc0358023002e03ac3578d2d1a1e32842528193026204bc180816f078a332a357c3dd07d21abc2528d328d5f34cc0008027002e1ab61de804907710f161ec83c48d5730241f08c048d4f0fbc69c40a7814e1a94034806f172a31cc63a83f118e2146413f879c814f01a405383dd0d4e0fa41f38c7918f6146434c46a780d22e6c1ee86a704fe15742668b988d4f01a40358b8f096614645cc46a58a1e142628483dd0d311a8e29185328aab09fc38b45518aaa16ec2a846a181aa031c0ed469f8d3e0fbc1f18d108d3f34241f48d0a8d3b009c00b85670aca0eea34dc0d9004e1a6a284c0d901aa01a42f085e30a1204e234dc56704c1145e2b28530874b15b42f4427f84fe0e9428b85d88abb1c2425d8700874b036406a869a84ff1a7418a851700da09fc672806b194e035c06a86f7061a1a84692427f8a2e1a8c352869f00d601bc65083e701aa031c0ed8c8501d61c04381806b00de32840368c8b01b2031c034889f080232a430f83a50a8209fc24685a30ab91a9618a869c8d471a7418a84b30a2e01bc06a806d19ba035c37b830d1a3e1a8633f835a8d3f01bc035806918522ecc2598c208d3b145c34e806b00de345c68784b319311a7606c80d50bba1a6e2e7850a8d3317a434ac0d9018e123c2b384888d130c4c09845178d1212e406c80d50e121c6c34386f70d2a176c2df850b0a2e0cc434945178e1203540638d03067a1bec0f18373028606ec0eb851702be1acc38286978d523b6234ac6f70e121a2438d84b90dfe0cec349c5f106830d04373469186c61a2e16586e88d1319d4343c3130de519a633483bc8d0b1c4c1e487008aff15b4107857f060519a6037806d0b13148c2a9432b85320192164c04b01e201fa140c3910b99015e044855f03ca019402b832b0cd20b2414085888d0711841c8826085530aa4355467f8b9e176233dc5e50bd119e62c685d303b90e1e1c3840083e3130c0f8460b8352182a303c6070cc919de0c4818700a602b2336c5230a6119ae17a81230611199627484d28cb315d42b0439d873a0eb401a4011803600421b2c33b06c9192e6868c0b07c6344a31cc6390a3518fe045808f0ada083c14846398116023c16f8633840a0a2a318c2050615146e37e86f90c7218fc37886470dde198432380d3019e023428d84cf029218c42ee85cf0a1a32dc319825509de1eca319c08f011a32c2318c02900321304097851f0c61146e330851b0cb2192a28dc33d0a36192438e451b866218cc2e783730bba146c0dc464b81a2033c0478ceb06ba1924383463f8c72191c37c866101a60344067808f0e661c7c31f84790f6a192c3cb864906ba1edc2ce86650f61192e39986470e3e052432587b08c7f1e1c04b863f0116023c61e46398cd619b43d8863d0f2e1ccc045808d04aa18e40a4871f0e9204a40c5466d8cd61e32136c5d304d919ae330866d09ca19dc33a866a8cef0244046819e8cdb198437c866d0ceb173c2ed466d8cc2034c06880cf06ba142c336466f8ba2176a336cd03067a1c72335c66b0f1e13ac3cd466b89ce13bc3cf46679aa217ba332c33d0c01198e2b285e88cc30c5438c465f897e129a32ec2070515196e045808d0315191e045808d0c8d196612a87148cab09e413a8c428c9b30e413b8cc68c97095431c46498122023427c819e8c8f07440c446458816134a31ec091011a18f2321cc4d185e05cc6274641811602340c4463f84aa1ec231ec493033918ee0a48cb48c73023c0468aaa86430954190856305521a0a31ac33d0efd18ce3cd833d0ead02ee22480ba8c57184c2d541718c5605c46318175186d18ae3158cac8c63022c0468cab186605dc62b462f84720de2316c029019e04f2315cc5902ee30d20b8c17102e630c20f9c1f303ea1732314c5cd03ea0cb2043c087052e3aea313c103091903be07480ef16fd18960d7832502c9188e0d480e08c43068c6ae461b81fe06ac0704617855609f40f482508c2306a4157836d06a5013e027807e8c1f182c070808d0659053e0cc810b029d182e04782b501c1182608b8da48867017401a442f819a032c2fb859c835b06b408a813c82f7025c219842f02f5181e35582a90aee1582302c2890c0703d4056460184aa15dc67b45ff87f60de22fec5150bf70b1437345f9862a177a2f5c205060516ce087816485cf0b9c35945a58b8e14c22c5c49303e1161e15a835a8783124c25343b7876e007c1e0458581ee02b22c0c5d90b7614ca2bfc5c90a6d15ee24984a88a930bc4196451d892612aa288c20f0611141e105830a89eb0ebc29b44f383a20dca278c6b30a2513b60af81a289c7149c01a44e185d60de226fc1270955137629385250069136e249819a89af04a418444af84160c0a248c3a9094d0a8e15186aa88eb07a410f447385be0dc2228c5f503c5111e22c848501c1110615a83251d3510be151864c8653022422682ce81770dfc1f48329017601d2215c04b015505a626b81688853045c1788164884f043c0d2817d02c910960b28dd50232066a211c4590a15106615782ee882f0e341c585cc882b10fc2f4441386860ee21bec28906f90fe61fc807e882316d42f4440d8ace17a2203c34701c10fee15781b706cd) (ReplayFast.packedGroup 6 0x1482278c6a909e111de23b80e08d9323c436488e28db304c40c546d788aa14c41c889b88da7076c0c4469b87221b4a0fac1f50d351abe46886af11b11b4e1c185308d9711842ce46af8d5e237a364c8e10c0e23ca360c5230d490ace16f82b28d3f13bc34f46bb8afa17b2357c8db0c0e234a355c4c70bbd1a962e8854c8d3f0f2469e45458792151234dc1e90a651a662be85ee8d2b06940704689840e14e2159c207052507b60f682b304b519562e781b88c9b178c2f443ed9d9e17ba1e3c209078d0f1632a864c821317240f1409d82120272137c3c507d903be0d8826e81db03b40774685867617c2339c30f0a0d0df607b837c83f7178c2f281530062375406e89b9035e000a09cc0d500d201bc06185e301b217840fd850d027119a6178816a82d306c40b4461988a6166405645d796160984019838f09da086a2ccc01d003e165e10f80df04c115be0ee82190b7a0c940d1455d82be067a26cc45504c112c60af81a30b960cb2229c0cb019a087c019826088970aac121442b82be0a0a1f7c5d11b3d0f8626184a70b7a17621ecc5c90aa50d8617881e2865303dc057429d865a09f419a429981e210aa141c493034509ae0d885b283cf14ac01a41e1865a0d720e0c1ed04d506860f38228810b165c06f8598804f021408581990c19005e1f28bb48003005c000802707d20f8c1ee806b193a01ac03480b30d75009e0358069002e02cc00085e907ba1a740d04017800207041ee8027050600041f483e3002e070428c81e08507070400083dd0506009e01384cc8507005c0e0800100d2146425a8c1907c230b202bc1a31371005e0e083dd002e143c26680170a1e0004013c4b504fd005e0e0805700020f7401380170e121c5c2eb84c10cd21a12137c4d902cd021e76b8673010d078625a8d328383000436981c1096600020e0c069021a1b04000405780d2015c00084b10d55015e03784b10d3d008e68d8d150abe33ba000c001004601bc03480c300ae17a2000c3dd000201bc03480c30d3217a202bc3dd00de1b62000c00100de2b4a01fc19301d600fa000c06f000201a4061811b07ba17a402b826f031a1bb20bac29d0651029e1b0865280af01bc000802300ae05dc1ee86d70d3a31241f78c4a80af01bc03480c307ba015a04ec04102ea0472011c0230002046c04e871709821c0a04ec7170e06176402fc5bd095101462e384aa808b1694255402380020f7403780690aba307c266827f09ca131c08d80d9018e122438484e70e0a124c0cd8435095500061ee806f00d2029c352800100461a540e086d480470004352805100de01a401180450a3e2f3a022c069008a147c5e6404580d20f8428f8bd080470004352806f00d2008c3558c068047008c00086a5014e01bc03481e1182a308c037806901860f740228b8b00af09bc2f4404580d201bc061819707ba039c02285e901ae01bc034802500be16d42b485af0d362ff410f8c25183a0a645fa84530a7e015a02fc0d901ae031c037806900be0094245842d0ade10dc10f8c1d17ea112c14f809d04ee09e45fe823717b109be06c80c708861b2424541fb80d601a425a80b283c3029c3528001038312d40d0c06b00d22eac1f08bb480470004352806f00da01a45f48be707c22fb2000c06f00da1abc34483ef19be008c00085e8807f0f6400940238d120fbc357803f0342008c0f281e101ae01bc0128cf9199a0a0c10f41a180de31d201fc6a50d95008e344803f07de1abc02880a707ba01bc0358023002e328c0d086950d32143c65f80eb0026186430e826f04e207040b7812d060207ec66646998a3e1a52344c00107ba1a6403786a50d5e34240288c6d0046005c38b84c10d111b862b2866c8d9701bc34f46af87d20f8c05386a500d612d464e46a5896201441ee80270046005c36584a50d4a0ef409883010a66170435746cb80d21b2c053806b096a1b765c783e918a91b6e2be86d1867617ba365c3dd0d3a1b5a258c3dd0d3a01a409b85e880a30f74028800109620f8c1f483e70da112c6028806f00d612c464f83f1194512c602880a7096200041ee806f0d951b6634e83ec80a301bc0348051183e0434360c3dd18560f8435d8c1680a30f7403486c10d3a1b5c1f280510bd11b5e03780690dab030c2f443eb87ca0fac60a46bf97320f945ce46a787d20f9c63c43ed87da34ac1f88d2e87db0fb435343c587c60fa41f38d30814f029c1e286bf0da70f9c1f483e300020f74368c5e90d3a34c235fc0a7078a00041ee806f0d7e1b2e69c83ef0d7634aa35fc3c507e20fb400083dd00de34bc35dc5e90d3b0364063843f0d3a122a1e2c0a7078a0f7406c80c700de01a435f848b0d961b441f283eb182a1a7435d85e88da31b2c0378069184601ac03484b317690f7e61183df18351b2e06383dd01b2122c35d806900de307c1ee85e918561a741f08c168d93005c2c286c58ad217a235fc0a700de01a435f86c50d8f307c60b83e118551b1635f86c180de01a43608c1507d6308a360c06907be0f9460d46bf814e0f1420a86bb81b2035445f46b99c3a0b32358c19303891ab613b827b17a9142613c8bf0878b01bc0348c2918420f9461640a78a12029c1ee806f00d2009c00b83c50a3204e46108c2d07c21ab460c46af8bd21a9625286ae878b14241e283e307de01bc28c8d3a878b))) (q (q (ReplayFast.packedGroup 6 0xbba06cc3110ce9031e02285171041029605280c7008a273a063c5170fa902963c980a5018e01144e340c7808a145c46940a58b2e011405289d3008a145c46f40a5814a0114063887113821e2c205860701b22742063c4e9008a145c46580c708161a6c2818b6a8a2f0bc435740d985e2036439a87030aca21bc28b85f70a651cee22f8b0a8d5f0c4c25745f782b63b9a278c20b0a690466178856b0232056c39a80d90e0614c429983a11ab107d619a8302814b01140528820818f232c46888d908161aba052c0450bca223c27880a50cc61b2406383a103ea234c44784f1014a179433186c9018e0e840fa80451112236446d88df11a223242bb82c709d222042d541f58ad607d41788669065a06bc0ad873b0c1600942fb473b840617da278c0451022011440d842d008a13c41788857028617943c9881909761cea40cc9b1136a102c3038663136517de17880d9006a17dc06b835b0cd11e4e02288188e6b0494109830889e3234c46888d911be102c3c9873509e1223e02285970d56232c46888d908161abc44787928d570c44355488f8aca174437087ad8d46223c2ed43b382be0eca063c0a50ad6031c3d6488f80ba148c1dc8381045a154a442c5bf0bb5220e2c380c9035219da2c3c32d0b0e078a2d4c2c70b511d0600e802f0e811d861d685348767172c24d8799003a1d020f5c56b0ec20e9c1d986c903d50aae155816a91031b346a885ec90e70d24441416382be058c0cf4871808a2372437c56502321d8417b82f90739219e2b286a290cb159429c44f189d213c433248578e8a0cd43cc801d00660ee429a40f3830e062c07980ac9087159408c47ed803a00cc1dc47ad8a621c0e2938525111d07ae3a2856b0a6214cc1d081eb111d02962b5801f014a0ecc38147458b92149c3cc474182621cfa380c0cf10851b2606280d3091d1ace00087008cb30234010888a83eb07d42fbc745111d10ae06f83e19b06154206cc08d00561e62063c0c701b2123a022c865008904663cc81f50659011636485970232011436485970bca198c2e783e1092618f4215815f0a02129c272819d10e212e4201871f110a17dc36087cf0fae144c35986c30faa19643e943e18d920f842cb87cf01461d0236bc5cf06921b5c6ce84670a0a033c43947418f921f34433840b0fa91cee76c84e709e11c16585845f08c21d5a364c7d905e204a4350c20b0611158e2ba8562808b21bc02245a588be142a093c5530a9a089c2ce411985e204a418284ab0cb60c241888495092e084c6ac80c70d421fb2051c4bb0f8d011608c83e10232179433184870bca198c2b587ad008a1114093873b014607c424780d90e0a14c208cc1190b4a1d0409486c88ef30f3c3a5c77907251d1606b821e8e870dcc11b83748e8312ac24b84950b8e196c2d281190a6a1b2410182131ab235f4063848c8e7f22040f181a9030d1b2647688e1119e102c364473b8ad6171c2e5849509ea0cd40c087028233140c2b286e1023214c429c85c70b92149c29284ab066a097409081270252023401a8d7d01ae1cfc3a5873b0e8a1d043a185a109d2160c2058d428fdb02b40c641198aca215c3f686f709ea0bc4101821302520cd408c84aa9117078c0b6808f11151906046808f02d9076e06280cf03b61902447c88b006a22360ad879891170bdc17c8034910b36640b680cb0c321b4a441c16d03c6023c2df88708e0b15ac292870501161c0a440c187031603cc0ed47038e06111243cc2c706c521de155821e90e706c44214871869236640b68863856e07e236bc349037116962b585a509561b5c431844490df124c31e842b02be067422f88430a1521b6205860690d708b42ed486789ce13c46a4486587520ebc42a848690af159442b486383021d8242fc5bd09421762382c5c70a4e149438284aa90af11143b0818110ad1d8629887610a71215e2b5804490ab159433d44658aa6153c2328d829087036c0db8d988b2f15ac33d44b18a4614d20b1c4b10b2e15ac0b147f7870609722d2c56b0b491fb61c887028fc715ac29847ad875e1b5e2b586d68f5706f428a479b8ad219ea3bac38309b11bde3cd87750856124c0d186f70ace13623cfc4eb0f1d1e7629585cc8f37159c3bc4799865a078c15a821e83ff149c0ff85328403149c1008532827f04fc2a845678ace19ea2ccc5830b32374c2f7479391a2237c469879311ad1e5e2df85528f2713a43c7479186b605aa3c7c5991ba61e3a34dc5650d351e3e2c185ec8f1b0d6c6cc4787843e05aa3bec5bf0b9215323bcc45516151a6e34d87028eeb19ec2b288d48adf12c42eb84610add1d9e27585ec8ec705841a881a30b7a06e236cc4b90cfd182e29c85330766138a21dc2eb06e10b961728e4682c7058c20e815f0962068c2e385cb066a078c29b82b508760ecc10f81890db2009430547618b920cd23aec33b0fc51b6605186d885db0adc0b540bd85da02f23abc5cf03b91d4602a80b08e6b12e40a04281871e0a02395c69b09b116662c185608b2f165c2cc861902be1b622cbc02f0062165a07bc0f701551c9614c829282c7126c0b181a28e3f0e2422e826086af0d5c3744119871e04646be89b88e2b06f4417471380fe090a382c12100691c0e22a89b88df703741ad46f7803e0e0c37b44df8762137a37bc4ab0de7043c09646a9884e) (ReplayFast.packedGroup 6 0x12fc10a4643882211c424285f106e90e1606480dd0915063e0dd80e7018205dc0b9816f01260d7c287849f092e14840b48b91007201d430e82710d620714321818f027908560bb817302de06ec40684c10a4212a410a838502d20f5462d8c4d0966317240cc01b1031206e0d88164842b06d44f8410780ba00d41d182148173041c05c481980620eea05cc19302ee010405c81c488bb11741c4800e902313e40d144f789ee11540cd47dd880e19a45888370842b017410a43278626082c4428302828f15441fb8246813f01741c7400b86fe112403380890332051c777800b1cbe39cc1938ed70292027a38dc11501dd15562b48d8684ff1f7413f41bf8e361c24275855481d703ac0df87f39c5601d23eec4eb0e351e862e9859c8cb3006432c47938bc2198a344c56d0d1113d62b584f4840315b4100478f85c60814124478d80b63654097478b8b9e077415e86548f13081c3514745809a01fa1e1c565078609b21dcc05b07711d060808e348e7f074c2f8461b8562186a2f8c34d06960382274c4e90be11cf606d80dd0b391c4e2b287d904161c4a222c08b01221112363c26f0d8d1c4e6cb853281e303c405647058a4a0e8c298470383a21382380cdf900051bde0e8818c8db30cdc3ee4607876a181a0d2c1a51b4919e633c89ac830b06a40c246d79616000a369c03502b6222a366c08d1b4a035401a46b7831a062408f86b68c6f102c2cc40b98c6e047205bc0b9016e028235bc08d00691ad62b28532878b0f146738c3f04f6330a1c7c091071d1abe0db81e28ac315846748c4504f233222b0c56104ea09ec6204561987609dc662415d82ba1582352c5e91daa0622190c583064112260648488816f377410b8277016d1a6e17883048d2f06bc6d2438f870600d2134c38f04d119f627784eb13ad112e064844a8ccf199c4634679930e0ccc4a245fd82b2068a2d2c5a50bf9199e5048255130d199629985c90a4a149c1848629823e00d230cc2f305ea00d2303c3a3025217da2fec955067a24522fbc66b06120bcc01a45f382520c2a2ecc4ef0f99175e19987f28b5b13ac27788228b57252c19e890a8b4b0cec19b89048b2f0cdc18e8ecf0be5044608881130b99158624d81a2880f0d14203455d8b96129a2a2c4750cd1072e0af819c82fb072c0be85868a2f032c064835a88c311c4242860e83eb11840fa44ed848e013c12044df831a01542c2818c89ab10441ba44b7861e138224ec431060511ee2ba854488ef055c380446b86220dca234c31506f10d5e19d83570da1112e066850c883b0c3c1b942f7869e218c0b5404588f611ac0704025804a01144748045004a0bc420e812906120bdc3d087a30895079e29481e688a70e7c255444b841207f42188d4d095612a41cd84cc886307f41048034883b011401289ca8787163433c83fb0b6d021e14b808685470a8c21843b38cce1b32022c045004a20ba17cc2c70d210bde017888c857f18ac372425d88c615420fac0910cf9011601280450fa10296273882c808b01140fa802505e20c4405283050286057c0be83730662209441f84eb0be21a5c37141198bfa17c2022c119004a01140fa8503104a097447584eb119a2394205886d16d61bdc473425d804a07d408c80450a060bdc41282f1107e13ac40988390bca102c3c7866516d60afc12e838f07221b9c2e686850ba224b217bc997133a26244c6840b09d62dac3c78b0b1ad2097423083910d4a26520f8c3130bb9011602281430bca10340fa8119004a20fc27581f11332276476c82bf0dce1a1449841f1804a04640fa8045028620fc27581f1104a135415f86e70d0a17b42bb892e83e313ac4c68ed9057e1b9c2f685770ff5031e1648242808b031c2df85d903ea031c17882f903b60bdc2e585e5081a009402284c709be08540f8836b8192037424741f18f1a032c03f81f102da070422541f185720abc121404583b6130c1e1804501b606a46cc40c783ea1e6419685e5081a0ecc2c3826701920bbc0e0801d066a031c1b581f10e250ece39f81190f3200cc017885f0939067e2f286290f3104660fa81190766172c0cf43b382be13b40ce87010b49067e0af832d033e1c042c3411983ea046420e8493076510760af819d09da1074380850a82330bc40af8118878727f4022436b8e821e6218bc46908ed0aa6154856083eb07ac01287d083d70c4c33a416389ce145208cc335018f0c4c6bf40a585e20c440fa4045830e06240298130804b011405280c711a61e2401240c7814a057c02285e5018e21c439e866302c6179433188db02be1d1443988c90b2e157427286d911120b1c28986b50d6e0c5c30984b70b5a16ac1e1853d0ae61a9446b4025804a046428b402585e202940af8799004a04641b580a482c707ac0b1419f833e175c30c845301ba1b4a1b5c15f06c20d4402282f110860cb415a81c10f32009419a88570aba13fc307807d0c4e090a0b1c15f008a058c380836b0b0e172c2b7c5a503390dae022816310e2057c380850b01a6037c066845f1b3219dc0ce836b0b7a176a28bc2f102be0cd41b0832d1afe145c1b082f1110515760af856f033d145e0af834706d619dc06684530a161572052c5970149122606e8488814b17943318045014a031c43886d711b21c1446888c91112232c46d82c708162c9c313810301be)) (q (ReplayFast.packedGroup 6 0x2f6c1f38ccc814f06ec00a84a50a420484049818900ea11640d88da7026a1a9475180a7087e010c25180b90ad2122c06581b106ba072c22540b9837600542528075012614840c481b10d4a1a7421f8647024204a402d80b90a5e0f2c08340b98376005425285210242024c0c4807508b206c46d381350d4a3a8c053869d0c8e128c02180c10172072c225840681730d7415c8242814f06c427c83491b4902761f283f10d5a2ff204dc07507a5020e073835f0a1e005c0e3865300ea0b640dd8015094a148422c80c1097a0434406813508d101d6021835f0a1e005c07381c70ca6386c01f8015094a0304049808307ba0ea41f980750a1e0d7c0e3865305b206ec32785210f7a06240d886470a1e0f74387870d1aa60a5425e8bb1183e309c0c98449059d010e21a8774807f06ec00a84a5007d010602180790a12026201fcef50a41005607380c1002e024c37b80150082143c1af80b9007e06ec0e386530ca20b54739811d013a026c082842d014e12fc24f8519007a01dc37786ed03762e7c05f8775033502fe0b381530192037426a40a78a4205a408a8b9e807f143c1af80e7002a010400b80a7038d005606080930dee005c00a803f007202fc0758191032e06540d68c5e81d7039c060801701261bdc00a803f00720d7c28787f3038502fe1af80bf0376146408a8169189a064407540bf832603aa01fc1bb007e146408a81c5172a0fcc3dc403f8a422e6c25f849f07a62e5425a8b8f035a2e44141862102ee21f200ac1bb0182024c37b80170a1e00540d681690a3200fc30e803f07d206b41ee83d3031e315201fc1ad07ba0f4c5ca8c51007200fa00ac3dd07a606ec07380c101261bdc00b808306be143c05f81910386194c328864f1c0639cc0b78b950072026c04c80150a420a0c63984c11aba03bc637401584e610b403081910a32116408a84a90af63144134814f021631bc3dd83190812101400a82cf03be093414a825118c905be1af80e7002e143c06080bf0322070c3288e03036a05ba0e2cb9909662e3a0b7c6dd021605442678d5d02de146435386be836b0d7c07380170a1e030405f8191038619447018115050635740b78151020a00f20b7c16f07d22e6c0bbc4d1172d05be63d84d118ed045628c81b50952125c09e40ef89a221fa05fc3dd07a60da200bc1bb02de05cc0bb811507ba005c1e980bf01de05a462e83e718b503be05f811507ba005c1e9817302ee143c28c836702ee06b40778195832e064c629418f98f612d463a40ef86be00e407382a4817f04541ee801707a606ec060816f02e605dc5ca8b91035a2e3c0b48519089d005e0ca80c102de05cc03b811507ba06ec1af850f094a148422c8135031e0c6433d83450692382c0ba810f0c4a03bc1e98013017e071400b8bac838b039c1af86b10cae38740e284b304be2fd20e2c4b317f902fe07380831762307c6138c0117f2018c0c9844904ee0a5c6de40139c1609c401c80e705360f9c3588013038a3254647861f017e09dc35c429b8072039c00981c50c3e02fc0c98e1d192e324413b82cc84e300e407380a684bf09dc14b82cc82eb382c1ee869d036e039c287827100c6064c0e286530ca2195c3278e1b1cbe38741eb843f08b22eec12f8bb9011e111c3ba859d178605d45e4425f810609dc14b825f059e0b442bc85a30b3a2f220c7c1bb094a14840b7826b022a0f7407380c102e606541af850f1c1609c40c981c50ca6386c1e983d7031e2f02138cc81173e0fc464141698a4205a42544195818205bc0b98077022a0f740dd82710a42127c25283d3083a06542f48135087e037c06e8455033610940b3802f003600c408b83bb02d615b410f4195837609c4290850f01ce030408a84a507ba0f4c20e81ad02ee0d7c240819505362e5401c82a485370a6c30ecb8f089f12d45cd429b80ce0654073808307d231ec633844f053637ca240cb9318d20fa4635441d82e605dc1b4cb9106cf316c1f48c60854b029c0e24271837604541ee80c102de05cc03b8459026a0dd20fdc3bb006204b20c7c18f07ce0f945e3418f978a0fa465d407783f601da09ac5e9087e0a9208ac1bb022a10740c78115105e10fc2f381bb094a148422c8135054a09c41bc42a58822040c24542718622203209ac1bb031e129429081b7022a048c22c816f018212041f98135011a16cc2038717042b0c442ef4135837614840db81730a1e04f41af8215026a0c3c63e413581ce20b208ac1bb031e05cc09a811506ea382c542818f00b605bc37941158a1e039c060818f00b6129409a882f087e179c0dd852108b205cc0b780830822040c245839b07e6045403a861d0de60d7c13881c5032a0a941b48822854b3bd463e4115822a1bcc5e0411583761484287811506d21bcc5de411586be0454152826b1b1a2e7a152c659054a03540d8888a822b2efc5d4811502590a96081845912fa06540e2865304e20b6438d8295054a0d9c0358ba28e37019c1698449097a2f145d8871b184d04d60c784a500b605bc060835f0a1e1bcc09a44d58916101c26a4135832604d40b980e7042a07143298e1b00ea12cc5e083f307a520be0dd818f094a14840b9816f018219ec13580770bd120b635886531c3601d42598bc09047363463f4075807201d210ac0e7178a320401c81930fe607120c7c18f0952) (ReplayFast.packedGroup 6 0x1ea4040c3330131019606880cf011e02340bf810906b5018e047808d0a360cb4442874880171c4406880cf011e0234005811501da018c032834903c216fc6cf874880cb045407680d1019e031400c808f011a0d6c3a4867f0cea08ec03f83fd065a172429a40638e22002c08a80ed0e921c44135800b012a04540a8834903620c64068802b0452033c04880810052023c046867f027a039c085872f02aa018c5fe8bff17e22eec5f08ba708920a7c0f2819900c9018e03180910102023c04682c304ee0b1c0438bb917ee2e942ad819908920b920aac09101160204047808d170a2e345c58b7d170e2e0c5bd81e508920664195410b8116055408581b5971615045c1415597fa15045f0410b80c6034c06880910102023c04680870a7a15045ef8beb176e2e8c5f78277052e11240cc859b0b4636ea043c0630122023c0468c1d17ea2f045f48bad053e079413b819902161cc476b80870ce2103c5778154822b022c08a825e8363002c076815106921ce20a8c09500160344067808f011a0d6c0f080e9832e16fc6cf87a8812b002c38880d301a2033c047808d0a4603a40b6826b04be054404a81e10b7e2154093409584be0d243bd87290cea08b404a416d81a2033c047808d0b1209342e981e082a3148c069808f011a08bc11a8867065a16fc442812706921dea074c7110a46002c06880cf06be0d6c1a985d301da154c0748235021319d43a440e98e22002c06880cf06be0d6c29185d30aa609ac1a980ed0e9219d41168721012b022c04781b5012a2e0413a8b86812b09dc13c8bd680171c44048808b0102023c046816d021207ec375875b0f621dec320862d0ede06c41998bbf17e62e246078bfb1752095c12a825901d211241bf81990216002c169860d08162bbc04a815083bf06c4199854117c9065e06880d30b4200ac11481df032d09c606880d30b421e9c3d787590f4a15dc19d8c1284a3034c068825083f707ec38842518d8209442b2859c838f071c0ef87a48363023c0468bf503622f020efc54103bd094629185d10aa621ac35141fb864e1bd2084c0d301a2031400c810903f619fc33a8d9d00fe08ec12883fd0aca12c42cd41fb83f609c40478273066e09ec1938747052b0954586427b84d61bc2139c75f04e609ac39b427386661ecc045808f04aa30fc673827b1986082c3a642718c821bf2128c0c5003209420fdc64102da1d940b687770ea6034c068826b0e520954138856503f609cc19e877f0b9e36742cd8523046a154a139c08f161909c63bb872904aa031400c81fb04a308ec03f858107fa14e20fdc77701a6034404786750bb61dfc2e8833d03f61dca0b6c08b011e190432e851a82131ec43ad80d1004200b400c808f005602340e1877b04d61ccc0848229045e219c3da888b058e1dbc199825519cd0426135873303861dec3d8875b011e05b43d48523021215442a9862d0ede15cc2e9833304aa1edc6788c8d096a165a0b6c77b011e0234128833302da1dba135c08b011e19720e1c66103850946045808f013208ec128426986920b7c28d425f81a2033c28d835284a30a2c1e28732849b16fc1ec4109811e02340bf81090f2d081e048808d0b7a06720fdc5a10b0633da0efc0d101a61684068802b045202445f5808f03f62fbc29e87a4838f18b4068802b0452034c04785a1038e077c0fd85410eb21ebc19e876c83f72f7c2af8bee83bf2fcc2af8c12838f034401582290122303c5d78beb002e0c343ac41c58676300a0e1c64108e6146a076c08f011a1522073c0cf0116039c5c389fd01d9039e07480e713fa2f2a0dacb8517aa09ec5f841b1863630320cbcc250a7e2fa20cac08f17ea024460e8c250abe1ec436087a4832715ac3054051875e014427a41918bc2174c3ce418f833a206c0cd4177852203d40554175840a0a320b7c0f9009d05a60e88520829f164c2db40a58b5a029441a40c38aca030c2db413599ae326c1868d04825b0c3c21d4111822200d2090c19d04d6066a08ec05301610456103856d0525041e103856d0a6504161d784a681e3119c30d40ef83621aba033c55908f5018e030806300ce2eb2061c75707f63672025c04b01e102fe02d84a681730cf418e40b38ada1e22053c56b0a71027608781130345026e04782b70e810266680854119a9024e042859b08ce06e2041c2b704b501e622b814480eb349c199861480871a2c1b240418202148201fc01719c234d42a18d44802f005c66d853d19c5005e2a0853f1a6d005615e859c802700fc00a80c10136004c25285e9021a02cc25980c28027029c04d808300ea010c1af850f002e039c0e386511ce6380c01f81bb002a129429084590182179c21f813506f20dd405c831906920d1404c809300f202740a78175064a004c020409d992e2e9c1f38c94812710fc22c805b036e02fc24583191c0612940738093088205d40a78c8917420f9c643409980b60c0429781fa812739cc049828b085e027404c885910b6217401c857717b903ae1d18570817f1a7421f8565088e00b41dd40b9894a148422c85e7026a0dd40db83790d3a10fc251805b04d6067405f8565077600b4321850c813b024c2b0809d017102fe34e843f0bce116402d848b018a112c2fa80bf0062044429683ba817f179c02d80bf0686173427183ba817f016c17e812c8173)))) (q (q (q (ReplayFast.packedGroup 6 0x633a80011ae209fc384400181ae035433a835b0dfe19d4037806d00021d543c2833b00d6176c2e880990f0104d633a81be80d701b4035813486cf17c407843658b7a130c24843599a52348c2af8cf4869312d46524345811a1a52199c56b0d450cae0ee835c864b033c076835886473534255431f879e1df218ec49b093200d2110c575007103a60d7832301d1085e110821710e90c6e27789ec82230d240b5406980d2013408842b78206123a159c2b7056508462b6821104020e7218cc30f0e050af62e58495092e10c426b427984f2155a14cc1a904e10a3e14c828a842314c426e82110a7108861108217842e21ec19e8860808301040ea8520842f0cdc199886882a31a0c0cd413d827a054209cc5bf0b8a172c0b641278cfa27a205bce01016d026e1ff80e680cb06a408085e3057a07d409c812700162dbc0468abf0bc2358c5ba84d10bca37e4596808b0bce026c147821700ca2c6a186c5010ec506661c08198822f045c12342fb87ee039a173c4eb0d250b96275875d0bf61eaa0e7c2e9039e0de216ccd6d08b20324285400d835600320f7c1ef04850b562ff84f285a7119c2ce42d18ba2148c351886b08c90afe15f85ee824f116c09342cf89f21d5a166c04109150b0e151813b02d50ade15b8a010b06281a15bc5770afa27fa159ca05141615d450442ad899211fc26542a98766169a098c05b094a365409842a582be1e62151c2b9045105e60d7835a82c705e41738162853f13042ef40f181e206e214dc2e906f10a5e2d885e884fb174c27d859503b9029e1d380a681e30dcc1b880f103f109ee3718681063d09e620b8d8284ef0074017812e84eb00bc01987ed03260ef2139c125023e079a138c397037109b612a856284d7137410781de84d3083c2fb40f7821e059a029c05301ed096602980aa84af221418242538bb60bec2e642518cfa27ba127c4dd0a6908de09281b0829f0b740a742358a6a17241844231876212aa106c5230ec1081e170824283f709541e48cec83d3102c151864483cb118c0e341e185ea047c28841df8ada14da05cc2550171071e0db850a838b08340958308838719f42f64127857a188a084c109024e0cec19e87e8836b01341fc4185835e06120d8c2f1061106661c584aa82ff040c0bf4197855a08a20cac5470a9617320bfc2b11c6905d60f4827d043d05b60f9825a82cb0d0c21941558ad20b8c0ba4151926a2674199897a827b04f4487833d129d04f619d833711f9049e08485d70ffd045e0d08248821304243f341158b4a19e2085c32d035e05aa084c6d90fbd03a608b816481cf03f43a240e5924225ac199898a804f148c2c685d3004e153205dc2eb0491021e094865a8103095403ac2c700e9018e2b5806280e3082c4334063875e1112021c4bf095100a606880cf06ba070a010c0430d09006631e8021011600b40148019005604bc35b81308017002c38c403f81da146a01cc40b0552134a005c00b01a600b4007800b01a600b46c1800b07ea0502013c0d3005a11fc6c1400b804e1bd407680d1019e00ac114806106a6002c3b787650eda0c4c33a8771010e0262005c6f500c2009c005807100721dec01f877280c303b431c4039804e1bd4005807106be00e438c803f81a2033c0768353005608a40698091011e02341898675048a018410280810bb6081c28685a1007e018c66c84d100ca1cb201cc0d1019e1bd4076835f06a6009c0158229001601c43d4875906260ccc1228039040a1cbc12a87a4804f1bd40138095862619ba030c0610c6a1d4a030c08706661d7a01cc08b011e00e2013c53b0dea03b4005808b011e1dbc3ad80270aa21df4030851b0e66097c3bd83330f62095401ccc3f00720394048808f19e602ec67840618116023c10285eb04620a2a013c00b0dea03b4013863f0f45009e316875b0ede018406880c50122022c047808d0a361ccc12f877b066602543da82ef058e32cc6738cfd188633fc6498253049e11241bf80e50072009a04ac5730b1a1ec43db825501723b3c3684087866e0cec3a740819972150465740658ed209543ca406380c614fc29e8cd080c733ec2a08cd280171c4406980d10016018c03282390466219c04340658a46041c040809501a20314177806510ce08ac0b640958a46034c06880cf011e0234320834903c216fc17581268103148c04081070a35021e2c487a10aa1020629180d1019e0d4c083806581a20314177886704da08dc128875b0ef607143db406380161c44068808b011e00ac114806300ca020404a825f01ce021c11b80e9036a042408582790e461c9c0ef872882172f642a08bd282132fd42a08bde81d3097c047876d0eb21dcc3d2872f04aa0ccc5f940e780ca025412f87110016018c06980d10b42065c0e38194812b1c4406280d100ca002c040885505dd021e388800b00c6034401582290cea1ea45f18541180d0206388800b00ca018c047808d0386146c13480e906590196388856d0016018c06980d1019e022c047808d0566041c17185c90b76166c196835303f2065c138877280c7022c047808d00c615b41598107047a17242dd832d010d018e068802b045208e411e8063064e03b43ad876f0f52097c28d80810ef5018e06880c500c60bbc2b285330b9216ec03280878bb603440678353005608a43ad877b0ede) (ReplayFast.packedGroup 6 0x10a632585750aee211a136c3271039019e03387c3106e09b43f5439792ca0954456426d872e09b21b4c3271011083e12a88ae838f037c6d44005836e00140e340478ff6011c107884a85630ac42cd420d8752083425883010851083e1b483110cde083c4248d6f010a3464420857d1099083e26183271391011e3fd884b0622177c1bf83110bb616fc181820f060a12942dc85e9064e048c2dd85bd0cea19bc023857101da0cd4245816706b6107c26d83db07250b6621b82d909b5011e188804708b611dc1bc837306d6001a23bc00d1b0a2cec0a28a93096a2cca233c4a10b99083e22d86aa83db15fc10781ed0615116e18885df0982207a12ec4770a1a163c12e40679076019c41b4453857607e2214c2030001103e21484c487cf08c418243dd883e0672135c3a307b108462b2873507b9078631f81e10421077e105839d0605035e20780d68133082c04c4063879233e2028c4f500c6119c02841c58cd609ac0ef85c9038909a631f856d0e0a080429c83b504d10f5e3de87150ff108c62e5823084eb021c268402b805609d20c9c059032502661eb808701310f0e04384bc804f009c1e140598a4a016216fc49508a50af607683e684eb007413a426b8c7e09aa13dc1290ce6021c18782bd0632116a0f6c05b0265011e023803d05ea0c1209cc30f0c6204ac13d82df027207b424043d7810e0f5a149c10b0f210a46149829105ae096a09cc5eb040a08fc164807f0c66032c09c42618242098406e85b3089111162e985e10889120610284910c65111e2ca8366857b0af422984ac8087010c32f41018202075a0a3c43b05d6051c240444583ce1112202c1fd04120c04202432581a20c9214cc42f078e0c2a118c2f3085e08c41ec41b9853206e21e5c30f0b96125c1d5c49506b5010e1d5839b085e0e9c02142138192111a04cc129013212ac10983ca89d312fc16a44e3861e05a222dc30f03a2396427984ad05be0ba4018801f0ae202b42f48ddf03110e762e482f305ea0e74278405580aa0a16142860288b30ea423943f1861e09f2112c4bf0782162c24984f7044a0e6c130427d8ba609f41f8420d84260832195c45908b60caa26ec57713e9135622d859c87430ea443242e389d60c6a0aac2e30ad2055409d82050741134e28084da89a30c3c25e41a185d6092412381a105720dc2267c0e9035e13162d98304897b04a4035830509670eac1cd83d8895b12b410481fd093d12b6181830b024a0f6224fc13507b20c120a3c2eb08760de40d4835d0b22089c0a3417985e235fc23a8179066911d61788d7f08ea05aa24ec0db043e10aa191c2f3064510ae1a38668818f15a40aa820505c604ec063829282a316ec0a843cb84060e9a112c1210af5069e1da83a307960f64217822503ee069c215821c89370e8c179842e89230b24124448f89ce276a246c56b1b0d09c60d2815909f209c2199c20b0665122e06d83470a890fc6078836707e20a6a241c3c7036112061ae83758196089c27641518b8e13e40a8837488f7033417743a18e4a090a0c6c585031101661d087e280ab015402c818c88cb148c2c4838108c911ce105800b08d314d411a84678a4a149c21744618196037c24644558c4e366c2464269885e09a204bc7bd1026025c3e1444f817a090a225c839104a20fc31b881286370c6c4ea44498506117c09044478392056433b412189260482222c3a70b99110e2f184930b991106237848301c110be095842e8867121407040bf817e12a2218c0c1048510be0918034840f01f410341d383a60a6a216c2f11b1e0c3c1048425866a1a6c19ec10f025d09ee178830f0bd5052619e84e9029209ea20ec1a90d9e075a207c08705790b560948087057a12a20b4c1d10c8e0b540b441bd837a025c527440990320002049c09303f1101e18684f9008110161d384a887fb124c2bd881109f21aa2170c2d705c203820d2c6971b4a13f40dc418b834a062a1fdc5711b0d0fe6122824101f601fa13cc5c70b9609e2144c2c90512090a1fbc1af03520e142218188864709dc18440f581ea02ba000c00106450d16000834486cf00041b3431d80020c7215ec00105790846000821085ab000416a40f1800203c205ec001017909a60008268849f0004127426b800209aa13ac00104e9079e00081e684e7000413941658002059204fc001013d0fd600084dc878700041e140c38002030a1f9c0010be10fc6000873e87cf00043ee43e580021b4a1eec0010cc90e3e000838e87b3000430c43d78002181a022c00100890f4e0008460879700042fb431780020c5a1e3c0010861064e0008192873b00041ce43c58002183a1d9c001088d0ec600083c681c3000407043af8002354a01ac00100690e9e0008d4c872f1b0c35e438b8b5e17a215ac649056905fe000817f1cb10ad600084f90f1619541a680448107096c04182b503f10dfe18782df040a18c41248e7f06f10dd627c81dc86b7000424e41a5834a063218ac39f094d04d600081250c5100060008717062a1acc1ad81350e2d0d6e38b84c506b50da625c85f886b7177c38b41bf837e0c1204cc129013109fe09481bf09ad04461788110837f172c25440d7825212aa02fc6df0982017a06ac59b03b9026626b806f8b9612aa000c7170d0e0002036c12909590006000871680d704a425585cb0609)) (q (ReplayFast.packedGroup 6 0x184034830f03fa082422d8820801b0d1c1b0400980aa0184034830f041607f4104845b1d9608e4009800d08020efc21a843f001217a2006c05500c201a40fe830f0412116c1028057001a1d0c216800480af01540fe830f04120184034845b040a10b402b406d863613ac2474057861e01540fe820900c201a422d84c90cde0f1c08781130416011c2cf8057029a185c0528023107101a602a8ecb0472018417f8209002600c409783cb073601a42fc806d080101a602a82db02ea01541048031025e004c261806105b60f2c17f82391d9601b418784b90416081403485e5085602de2f483170ae101b61e7845d071a175400485cc80d300c4097839b04560b6c11c811b07ce1754034812100da06ec15980e280db0b043a18331056627ec15f884e80d30e4409b85cc80ab0c3c0098d7f06160c0c03085c50b7e1724179805500d201b425b82eb025a06a412082a3028e163418f406d861e0c2c18185c50b7e1724179806100aa01a4009807d073a172c6bf806d016e03c41a5836706f20f3423b81830bd201742b88399021b106c1c940e984a2139c09340b7861e004c0748275016d03a6187806d1afe0d12071c0e3110e261c4f4816313dd038e33e81c30dce0b1428a89ea8177108427f819a80db004c0368275061e02de18185bf0bb62082036c30f1afe0c0c17982db061617142df85c900c20154034801300f601f42e58133096602dc078834d06ce03a41e68449072607d403640b7861e0184009805500f60c0c18581330966172c2538013061e0c0c2df85db00c2015403d830b026612cc2e285c905e601a405b807d073a172c0da8393080627ec42589eb0f3e27ca05bc3cf0465015618780bb061e092418783030b7e176c17482db061e0c0c2df80610026015405b8367088e0f443be40b7861e0c0c0098061073a272c18782db00aa0c0c17982f500c2004c14c83cf09aa1df2036c45f03b901ae027807f009a0c2a02ec16d0515002600180e3016e08ac004400788ce001c2354055860609141798228808f071c6c2846a808b1b1c13783eb05b1004e009830f008a05bc1854013861e011400981251cfe0a6c03f4045802601b40868311008e015426381d11cb213cc022869b060a01ac0c3404580260174036810d008e0c4402a84c7024a059417f84f31cb20abc0228181053a176c33a85b906ba0fdc2f44045802601b40868047062201542638e5909e60abc32381d1031206bc0224165862213cc72c81d11afe0c0c2e285e900d60df40c4406b835e182415a800680ab021c10e806a808f004c0868311008e0154193816480ab39640e8830b00aa1bda0b2c013024a0434023831109e639640e8805d02ca0a140c481af0d4a0a1c2b84165862213cc72c864703a235fc18185c50bd218140c481af0c12001c0bf82ce808f004c086831100da131c023806a821b0734036c21500da004c0b2830f02d207ec086841483e714d411a85270a4a04d2036c01300da20820b2c01309c6121c02ec165002601740e681f30622011a02ec21502ca004c3898821025209fc02e84a882cb059400981cd062201ac0f9c319098d073600984cb04f613320b2c013061e0854035882080270c3c00940f981f217940f9819f085603da02ec5c3092a017420683ba81f30bc43cc849d01ed03ae1c280f6802709b4009823105d203e41bc40d98baa0592023c5db0bbe16fc2528304802709b41bf801306060c2c01f85c505e604ac2f4845b008e0e7c24d80bb0ae1011e009824504da011c00983030b96129c26082f30a3e0dcc15180ab896220f2009c04706fe004c01f82eb048e12dc0e6812d03fa0a8c15c827d028e0bc41e9401386fe09b41af805d007e03641bf803f04da011c1af805d01d607f40e980ff08b602ac2b883830bd202840018013016e0db405a40eb894a0c1401f85c507b2087407585e886bf09b41bf835f094e00fc1e542bd843e086c06580db01be0af21afc26d008e130419fc20b1079080e1cf8486808f011c19f84cd03f604342068203096d0cfe21480468407361419f413980f210dc1c9404784da011c09c41fb83f6203206cc2030746116a023c4cd04da0d7c06c804688ef36141bc445b87b2116a119c233049905be11c816f06f1119e1888378877b016c1de44298cde068220ec0331b05007e018801f025d0fbe17881b10f32016c19e41d78196036c0eb43e78a521544365839287bf115c15b43698156032c0b6435b848e0a8c1b8434586f210741b842d984de0f7a118c04f00fe04ac185421d894a0e7c1f341fb897620ca09cc4870d9203fe1e584a709520e7c091823106b5036607f80d906d103fe260821481b30c442ef80d901fe03641f7808502720c441f781fb08d636140a285db0b7e0c0c182816f094a10a209cc139064e0c442f282f11afe1a6c19a848b01ee17a416c857083f70fbc18881c7028a176c2df8303060a082425284291b0218ba0f2c0ed05e21a6c23b846681ff04e41f7831103ca11ac1b88d85001a03fc16d8145068a11d410e828303f5079609c832707de0c442ed8061090216f42dc85bf0b7635fc34d8335091607f4252842f01ee17a42b8841f033607941c944819b9a133c00281c7050605140fdc1fb0f7e214441887ef029220a223bc5c90a5214ac22dc42f060907ee481893903f62242136c26d1041) (ReplayFast.packedGroup 6 0x205c0bd87c08027132c0088d7f03fa0bc42f5800500ae001c28c80111afe082c34d812305e217ac2f280050bd2004c00684db086e15c202bc17905ba00a612383750585004e06d81788023004c00280cf018a07541aa80110032023408486fd0dde18ec38340138052015c18285bf0bba004c41040578026015c02ec3271041015e009801f00520ef42ef880d0026007c014805587aa0112014c013005217ac2e285cb03da1e3c0028007099602546aa8519070a103c0d1813d089620da014c05506160c142e585c50b7e1724129802880ab001c02a847900520c9c4048029012a0c9c009881f00ce20ea02ac029012a0c9c00280130bb616fc18182090ea204bc018814b10060d540848837012e0f246234051822a011e1598d068053132c009c013037e004c0918029094e015424d84ae8053172c1d54013800e130402b8007098200141aa8013022a20f403986628027001c25284a10256048c009820b00a212c41fa830307b2008c28c8385081e0a0a011c0790e95004e00384c11079001e00281d9000e03b4192801100321be4385871d0dfa1bbc0a487068023022c046810902e21bba003c0070bd616fc00880130bba2082009c4c70023001c2f585c5040a172c17885bf00221e3c1798631085e004c2e580288027001c31885eb05e610bc25285eb0b8a08142e582f10b7e00443c785c900260922003c0070046177c4104023898e001e00380471afe082c01180558bbe20f2011c00505e205e46bf80cb04620b740fe80230586091a023c0550bbe011c02bc33f0615011e02a85df067e015418185bf008d015602b80550609015e02b8209000e0174058847d01510176252805703fa082422d83a7000e00140ec80e700ba1044266840d0bb6174424485bb022e01e4207839301be01a4585405d86aa01cc03b80b5014205cc10b4057860601562df85db0999001e002800705e235fc34d817903fa082c091842f01b6037c0068055083e15c432640558a16136a011c5e500aa0792003c03f004607f4104845b000e07f410483a70053080c2534007804607f4104845b00620e9c105800500520b7c05880070a3a0e3c0c740298046082c0fe820908b60e9c25280290b7216ec02a85e9027215c202ac5d1099900a6252802305fe001410581fd041200a422d8355027a01cc20b828102420dac21180a5182234741f18d1e80470c2c18185bf0046011e02385cb0936129a023c5dd1079008e011803f81fa01aa011c30305e619ac0118298806b032c114402989721fd43f08807101e0b943dc402386160c0c12485cb094a1724009c48707be043415b401180d60b2407d80cb00b900360b38586800f04241aa81d902a605c43de4005861e004c0028061000e074c00883f108da0fcc1b882db0045001e187800500aa081410580610026178400681cf0022001c014834b069a0c5a008c43b08de0fca006c30f000a00442e98055040a07f41058061002600340d085e10bd215c41ad82db05d2008c06e831680470fcc07082b106e606ac10c4011800a0c3c02a81fd0412082c030801303d603c41a5834d004600d422d849f0992003418b80110802110422b845480470014187806101e20d341a58055040a07f415e81110046073c19583668053001402a820504160fea011c023000a07ac4104023861e004c002806100aa0034078834d06960f2c1cd8023060a0b7c28e85c90ef200a423b850503ba06842cd402985d20d9c1e6874a8047004c0188005061e0184078834d06960824105820503fa178417f8445034202da006c07d047211dc1f98370800f0dcc1b882db00190016003800500260c3c10580099ae220f2003c30f1afe363c0098029073a16fc2ed883c800b0c3c00283050b7e176c2e5800709522082003c30f000a01541028013060a16fc2ed803f0b96132425984aa800b01541028013061e0014270843b0352001c0948025028e06841ff8046800f0c3c002843b09c206a4080400580aa0814004802500aa081401f81fd001204d402b800705fe082418780e30bc6008c18e8069084e0ddc23380050baa0a040cd40e3801204a4023830f001204a402a8007041612e4264846706e206ec19889c5107e0b8c08c406d8aea1372034c56f0345015e009800904ea0c3c3378820801301541048009025e043c00382ff040a0c3c19a83448013018402a81fd061e004c1e5812305320e6c25380090026130c2ea812300c201540fe830f05320f2c00382ff040a015c2218391024206740cd81610845015e07c83448013048c030805503fa0c3c14c800704160814337805709720d14004833110a60b9c4f5405780260f3c1cd83cb061e03fc200822f08c20f9a004c3770cd2075c10f400780aa081400480250012004c13a8007008f17e44104023893205641ee8212801b072405b400780c2015400483b1002609d417482db061e13242ed85bd001a008c00380e1084e10840ce4023839217f40db846a801b0c3c02a8013001209d426485db0b72081410582db0c2e01841d880b7061e015400982750992176c6bc820b0cde03740e4859f08d606bc0368839001a0e24011400d861e176c6bc85bb0b7216f4009800d073217a40c4843d0725003658580228013015416d806100d20f1c0878009008e00341974047801201a418780570cde011c007405780aa))) (q (q (ReplayFast.packedGroup 6 0x4540428b4e805301ac0148099000a001c1898015022a02cc015c075002e00ac45782c706c618ac347402b8aee273a014c005002a0d540038313022a00a404282b3108a20342ac8d2880530054035820b000e0c4c0028523096202cc01481a7022a0d54191821b01162c3200bc9a7013615dc1f64015800e0c4c035820b01ce01bc04c8017014e078400a82b313a60bc44e6802b0676247a015c5ef0dc61ba436182cb10f2230445485630b32092c205832d02be22ca00ac06b0416078400a4017800e0c4c4298007062601bc03d806b041603b40d882f10bca07cc00b803b016e04d200bc005000e0c4c035820b01da039c037807b03e60acc0428061002e0cec3f24017841608dc07681b1023e02641788313032600ac1dc82a905860a941c783810ab2005c4df89af081626ea030c93b00c222ec19d82f880f701ac105809905e2001c1898005066612c405987ed004a1e6404b82a502ae132c28682cc80df001c189885301da01ac105806f00f60ea4234407b80de01ec035820b03620bc400383130646036416183ad018901ee035820b03620bc40768007000a02cc10680cf00f501be073806b041606c417880070626023415980cd00b603641d1866b00de00ec42280f1067624642ac80e481e30aa42ac880c8077099401d40d9867a078c19683310496273434c86e30d86158c42540cd800e0c4c04682b301ce01ac10580cd038a11cc0728844819b0234178806b04160c8c16180c580d6082c19181b105e200142788d650b8e16ec2b6819f067a0134062408d80d6082c0d882f1000a0ccc25880b300b61e3406783a30cd6036425183e10aa2033403f808c81cf001400383130ff900ee10281b105e20014149832d01960b5c01d828b03020962072c7e50db61b9430985a90f8902b60d8820903fa0bc40768005078e0f940ad85170b0e02b40c240e384460a4a06fc1ad0b0e06cc0f140b9847a0a3a04dc9a7122a229405c895480eb231c4c38a0b135a25143338074802b001417880cf0136037c2a8801509a9037e17d81b081370014178809a80f709dc3cc833d00f603161218877018a05aa06cc0150e7a1b2c16984db0019026e04d8242819f089c0e08292818b145c20c40b78baa0d0a05ac81901b102a600380a586262082050c0070626272a04dc10308320aac177409781be02843c3408d870200142f280ed00de06540f38d8303ee099c23d824280ab132c02a40778b8e16f413c84570aad01ce07381b080df03b4217848280d7001c034c3131079014626682d4809f1214027403f876a09aa014c0d101a6025a004c06f060d001e0028069007e001c3cd817908fe0bc46bf82dd019607f40358028800f01a401f847900a2082c034800900d2001c01f805104160814104800506aa01dc05285df0bb60a7c2de85b90b7e17a41828109015201cc2d7809b1006023441b88390b0620fa054c069000e01441058205041201dc052829f0bb616fc182811f0b7616f42ef81fd016a1b3405440b5876e008a052c821025203cc0a187f11096214c3e28321108901de028820b012a20f2036c0a50315014600383030b7e176c023c5f3104100fe0238d7f041601a4004803f008e0bc46bf81fd000e001410585eb066a05e4152815701be051428680851012209441c883b107e20dc036869e808f001c02884ad000a00fc02383270e21011e08a8355008d0146002806900a235c408a8355007e011a039c07707b6066a028c05104ae0144193800506aa00fc07380b50bd6042403985e90ae2176c2de85bb087e04e205ac88500a300fc042800506aa0142054c51f0319029605680c91b4900d603383f9006a01aa01fc095007e02461788090802b037c00a82ec807f025401f8091895e20f201fc095000e001401f84ad01a603442ce8090807f172404a80a5070200fa052c77d049a0aec26a40978b3a025a034c00700d20bc42f580248143037c37d40918016024404783550f6204541ac4097811e0d543d887330ede1edc3da81150c0102366948d2107d2304a045c9cf041e25a203bc091071212b2034c00506aa001c03b83270bb616fc2f58303060a07f4094821b00d101de003807705aa208203bc007099a0f0c264406980ee01a203ec177051901de07285ab066e0cec47c4069961a0e5c4e440678492065c1224061856628144d186d11275015e39982550edd004617880671afd001e00380111ae20182023c085008d00fe278883c8023004401f8205041201a4002803f04160d54084805680d30bc4212405783b2015a033c2090d360cf4102833480c30044410403f802200fc181405787ae2b3201fc5bf007e07c4410403f8b7e176c2644013874e010a008c011041207f4003805700c20c1400980ed007d004e003801100ae00140fe82090bbe0184182803f0016004a01fc3a7007d004e1aa801280c3172c17f84a880af001c00884c3067d00fe217839b094d00460038303002235fc00285bf03e20d542ae84b30016004e08a8d048023001c25f84c3000a12e46bf811510660b9c4294007807e004c2ef800700260044178869b1afe08242f584c100ad004e00882f10d3635fc10485eb0026015e097810f0669004e0088d7f03fa0bc42f5800500ae004434d80ed1afe07f4178801304120e9c253842f062a046c2f58005072a0e142c381430f8a) (ReplayFast.packedGroup 6 0x160038095107a001c00280b300e200ba003c007062619d40004007907a001c2468000800f0054003800d002a024400a800703d6002400a8011040a011a008c00d067e004441e8009002a005c181839d0025005e00281da8027002400a830b024a007418140118012005400280110416082400981291395004e18280f30b7e0bd401581a48023005400485e1000a0c2c1818125023e16fc179805504e200440098241052e18440fc4013802a002418185bf0616049417980551b0e15c41fc8041073900462f481890096181411f4009802a001c009801500220022009c1eb002a002417885eb1afe1d440028025002a002417885eb1afe082c34d820903fa03b422d8017063a00142038d8702a2004c27c8021061a15c42108019069e10ca00cc4750b26086200bc009002a35fc0fe82f10bd6005c34d4009802a0024003400d802a19d2004c1eb1042001400680090aaa0ca40124009802a008c0048005001a076400c849304c200cc091812b02420e3c25384cd03be108400d82050bd616fc02a824105c20ac428081dc8037076408e806b133500360118009002a13e4324809d001a007c1e3801a801b13e42498225050600340148d86804707ac41e80150a0d002600a8675107a017419380150012048c095871907ea077c25785cb0936008c1ec400984160c9c00a830700121c6401f401d85e600d200dc27709f20274097804d00cd005600d80150252029200ac01b06260074102830905ea005400d801d040a0c2417a82f30b7e06c40008313000a361c015805503160a24274803a803b0c4c19f801b003a0c4c021401d803a006c0008005006206c401583088063006c00e800109f205746c3865b062607f4105820904760c742b8819b013e147401b402b89f205742e585bf005500760188313003a006c021c30905ea00564108313002a014201bc47f055a20241db80790089007600e81b10063082c034401d8036196c189803703fa082c104823b01e601b4018801d077e010c26f851f070d00de00d8001000a0c242df82f5034a061c01b81b880370c4c00d815500de018402d8053090e208400281d900320bf41028001061a01d405c816b069e01dc21782c3040e090c1e2842100e501de01984d90926178426d80730bea07ba03ac493040a000409d826304ca081c07080bb085d01ce26d84d309fe0b82029c3131042006c0aa806f00b60184102812104c200cc210805308c2096a029c0530c4e0a2a030c01b02aa0c4c02d884f102e211441588331096139c110405b862620f4000801b02aa01bc17e82050bc200142b6863f0402041c1348d650b76016c2098061067a0bdc0f18351075d01be189801b040a0c242e481071079018604180b900aa090c16b809306a6037427e80d480ab08a4151845280870154404402989f220442d985af005100761d380430811006e189883d00021e4c052800107f60c4c030812b02460bf4180801d000a00042f0806f01da0fd412784a3094a0ea42e6801b004b076403587fc8037006c012406f86260014017401b8c7a006c252824e80d71f1440b87c1037a20ca012c02501d61142030c00100c20fea00ec75101ea36c405780b10486032c00e822880c30004105823503621a842df803f0083034412f8092807717841d289ca805f1fc442787c50fca1ff4040884a805709c44084029835e0862012c2cd01ba0102010c4a500f20e4a00dc40707f9005604380d702520e6c25983c7061100361c285b280030034035820b002a1ad42e08071000200ec063400d800a001c1898001002a01ac08a856503fe0d5410d87f10f8a0a54425400180021e6c00a400185e203b400a8001001a082c108400d8002003417885e5002a001c1898567014204a406b80b70159000600a80010036082c43283a106460fba00dc015000200340038313000a11fc4fb83d713e624cc4fd899b0b060d5a000c00d05e203b400a8007000a006c000820b0aca07fc0104001800e005400d800d05e203b42f283130ace009418081fd0412272c05a8000804b005400682f101da17940028021004a17a42da8242804b04ec07140218586025c014844e803708ec03940178f3200a407b400d8bca005436280150cf616bc00a800d004a11fc00a800505e2033c2a8800d0ace001c1898071002e0c0405681991395005e01285670aa21c7c17880ed0362135c139817d0a9e132c2de852103960972006c00d002a01c423f8005000e0c4c1eb89eb126627ec4cd84eb0041003600a800d0bca0e2a006c0150f36005417880ed0bca00140678551027e005c2b380a90bd2159403b802b00c2161c037800d01ee00bc00d840880df146426d406181ba1074014402b894e02fc1b7402981b6087c0854017800a0bc406780ed000e0c4c05484cd080a001c18984cd027e00542a8800505e203b40d8866b0256005c26d83c101de118c05e8430802f13340fd81d901be003428180e90192339469f8d471982333c653807f054e02242268339185100560038313109e00140358007062600541aa8115005200ac04282b3087234a422c803b002e01d201dc20b014e15b40f08689020e08041d685c70b760a441b4807c802f045400b88af00c20b1c348869880570014003831300d6082c0148015022a12c405983a9005500a60028015000e0c4c01482b306aa)) (q (ReplayFast.packedGroup 4 0x1f4c3ea85830021002e2e8800b0dbe1f2a005c5230ba2002c3eb86b50dc21194116866e8017002c2d18486801701642b582d0800f0014260800b0f8e004c08284930bb2001a009c7c70b46001c27285d9059a124c27b400b82821f4a001c5650c9a000c009871300161304290400b88fe005c23c80210036007c23c80170fee0e54389800b08fe005400e83e907922104413881503d2102c00c401d88fe200a00dc01f08f2005c3fb83950e2611fc0018015003a017c010802300360d246a0402387922104413881503d2102c1a440219b2a00f200ac4790aca005200fc5650e2611e423f801f002b05042608014803f11fc2b2807900161b5200ec01708fe000c23c8013000204c4290401b900a202c2058800803312d45d740178aca0dea005c47f009e0304432400388fe146400184fd0aca053c013867f0bc219ec1d2800b0765000e23c85650e761dac0db80030bd1004e2b284790e5615942f4801300ca1c042db40138aca193423c8471002500562e887ad0cd9004e36b85e8802313ac1a08766801f00143e8400b81a600b4007800b011e1ea43c1806300ae1ec2006c4e70071002627585130bf61aea003c57d054100161b2868c800300040f58821000e001407682f1000200240958123088a07f40c884a301550026002833f0361) (q (ReplayFast.packedGroup 2 0x1f5c00187cf0aca1f2406187d50ae6003432687cc800b001c2d187d90b9e1f2c00286df090d001e00787d9000e1f4c00587d0800f1f6c00780110fae001c3e780a30011001e3e887cb0fb200443eb80070fb5003e3ec800f0f9500463e58011001e1f62008c0110f9e000c3e840118fb6028c3e887d90016) (ReplayFast.packedGroup 0 0x400180070bc201243e840038fa21f6437a8007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32363 : (runProg 6 (evenMask 217) (s32363,get4 s32363 0) p32363).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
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
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5894 := (m.poolC false [15] [57, 60] 0 1 (by decide))
  have Z5902 := (m.poolC false [18] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [57] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [57] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h58 h61 h64 h76 h84 h91 h94 h104 h107 h110 h116 h117 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := posOk (f:=f) (i:=58) ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mpr h58)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u58 (R u57 Z2933 57) 58)
  have u49 := (R u58 (R u57 Z2935 57) 58)
  have u41 := (R u58 (R u57 Z2936 57) 58)
  have u25 := (R u58 (R u57 Z2937 57) 58)
  have u122 := (R u58 Z2965 58)
  have u62 := Z3177
  have u126 := Z3178
  have u60 := (R u62 (R u58 (R u57 Z2966 57) 58) 62)
  have u50 := (R u62 (R u58 (R u57 Z2970 57) 58) 62)
  have u42 := (R u62 (R u58 (R u57 Z2971 57) 58) 62)
  have u26 := (R u62 (R u58 (R u57 Z2972 57) 58) 62)
  have good : Claims4 f s32363 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4838 u12 12) u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z897,(R Z5866 u60 60),Z897,Z897⟩,⟨(R Z1868 u116 116),Z6835,(R Z1868 u116 116),(R Z1868 u116 116)⟩,Z3317⟩,⟨⟨Z194,Z5035,Z194,Z194⟩,⟨Z1108,Z6160,Z1108,Z1108⟩,⟨(R u104 Z2074 104),Z7184,(R u104 Z2074 104),(R u104 Z2074 104)⟩,Z3591⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R (R Z5427 u91 91) u117 117),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨Z1328,Z6436,Z1328,Z1328⟩,⟨Z2443,(R Z7734 u28 28),Z2443,Z2443⟩,(R (R Z4002 u12 12) u76 76)⟩,⟨⟨Z683,Z5580,Z683,Z683⟩,⟨(R u65 Z1689 65),Z6717,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2833,Z4494⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R (R Z4866 u12 12) u42 42) u60 60) u76 76),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z943,(R u58 Z5942 58),Z943,Z943⟩,⟨Z1908,Z6866,Z1908,Z1908⟩,Z3372⟩,⟨⟨Z272,Z5239,Z272,Z272⟩,⟨(R u7 Z1143 7),(R Z6228 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,Z7275,Z2166,Z2166⟩,Z3670⟩,⟨⟨Z473,(R (R Z5472 u42 42) u91 91),Z473,Z473⟩,⟨(R (R (R Z1472 u25 25) u30 30) u61 61),Z6500,(R (R (R Z1472 u25 25) u30 30) u61 61),(R (R (R Z1472 u25 25) u30 30) u61 61)⟩,⟨(R (R Z2503 u110 110) u128 128),Z7781,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,(R Z4192 u26 26)⟩,⟨⟨(R u7 Z723 7),Z5644,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1744,Z6750,Z1744,Z1744⟩,(R Z2877 u117 117),(R (R Z4686 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4894 u12 12) u76 76) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z6016,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1963 104),Z6978,(R u104 Z1963 104),(R u104 Z1963 104)⟩,Z3428⟩,⟨⟨(R u7 Z316 7),(R (R Z5308 u60 60) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1182,Z6292,Z1182,Z1182⟩,⟨Z2280,Z7483,Z2280,Z2280⟩,Z3799⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R (R Z5505 u91 91) u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨Z1577,(R Z6568 u28 28),Z1577,Z1577⟩,⟨Z2623,(R Z7840 u116 116),Z2623,Z2623⟩,(R Z4286 u26 26)⟩,⟨⟨(R Z780 u12 12),(R (R Z5715 u42 42) u60 60),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1764,Z6772,Z1764,Z1764⟩,(R u121 Z2958 121),(R (R (R Z4749 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4953 u91 91),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1049,Z6076,Z1049,Z1049⟩,⟨(R u71 Z2019 71),(R Z7066 u116 116),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3500⟩,⟨⟨(R u71 Z333 71),(R (R Z5395 u26 26) u60 60),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u84 Z1220 84),Z6356,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2346 u110 110),(R Z7621 u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3881⟩,⟨⟨Z641,(R Z5538 u117 117),Z641,Z641⟩,⟨Z1614,Z6640,Z1614,Z1614⟩,(R (R (R Z2740 u49 49) u54 54) u61 61),Z4369⟩,⟨⟨(R u1 Z814 1),Z5831,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,Z6807,Z1821,Z1821⟩,(R u126 (R u121 Z3151 121) 126),(R (R (R Z4801 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4843 u12 12) u50 50) u76 76),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z904 84),(R (R Z5871 u60 60) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1876,(R (R Z6846 u28 28) u116 116),Z1876,Z1876⟩,Z3321⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5198 u26 26) u42 42),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,Z6176,Z1118,Z1118⟩,⟨(R u104 Z2078 104),Z7211,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z3610⟩,⟨⟨(R u1 Z392 1),(R Z5432 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1339 u94 94) u122 122),Z6452,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2451,(R Z7741 u28 28),Z2451,Z2451⟩,(R (R Z4022 u12 12) u76 76)⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5602 u50 50),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u65 Z1698 65),Z6722,(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2848,(R Z4562 u42 42)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4880 u12 12) u76 76),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u91 91),Z5964,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1922 u117 117),Z6878,(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3378⟩,⟨⟨Z294,(R Z5266 u60 60),Z294,Z294⟩,⟨(R u7 Z1149 7),Z6244,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z7290 u116 116),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3735⟩,⟨⟨Z485,(R Z5487 u91 91),Z485,Z485⟩,⟨(R Z1496 u94 94),Z6512,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2547 121),(R Z7796 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4204⟩,⟨⟨(R u71 Z739 71),(R Z5649 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1752,Z6755,Z1752,Z1752⟩,(R (R Z2900 u54 54) u64 64),(R Z4704 u60 60)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4898 u12 12) u76 76) u117 117),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z6032,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1990 7),Z7009,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3446⟩,⟨⟨(R u71 Z320 71),(R (R Z5342 u26 26) u42 42),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1198,Z6308,Z1198,Z1198⟩,⟨(R (R Z2291 u76 76) u107 107),Z7518,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3824⟩,⟨⟨Z609,Z5510,Z609,Z609⟩,⟨Z1583,Z6588,Z1583,Z1583⟩,Z2658,(R (R Z4308 u26 26) u60 60)⟩,⟨⟨Z787,(R (R (R Z5775 u42 42) u50 50) u117 117),Z787,Z787⟩,⟨(R u43 Z1773 43),Z6778,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u121 Z2962 121),(R (R (R Z4788 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4965 u91 91),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1070,Z6100,Z1070,Z1070⟩,⟨(R u104 Z2057 104),Z7138,(R u104 Z2057 104),(R u104 Z2057 104)⟩,Z3506⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5406 u26 26) u50 50) u60 60),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1225 84),Z6376,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2404,Z7639,Z2404,Z2404⟩,Z3886⟩,⟨⟨Z649,(R (R Z5549 u42 42) u60 60),Z649,Z649⟩,⟨Z1637,Z6660,Z1637,Z1637⟩,(R u126 Z2813 126),Z4392⟩,⟨⟨(R u65 Z843 65),(R Z5837 u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z6811,Z1828,Z1828⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R Z4813 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4849 u12 12) u42 42) u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,(R u58 Z5890 58),Z909,Z909⟩,⟨Z1888,Z6853,Z1888,Z1888⟩,Z3326⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5219 u91 91),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1127 u94 94),Z6192,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u104 Z2082 104),Z7234,(R u104 Z2082 104),(R u104 Z2082 104)⟩,Z3619⟩,⟨⟨(R u65 Z421 65),(R Z5438 u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1433,Z6464,Z1433,Z1433⟩,⟨Z2461,(R (R Z7752 u28 28) u116 116),Z2461,Z2461⟩,(R (R (R Z4028 u12 12) u50 50) u76 76)⟩,⟨⟨(R u7 Z707 7),Z5629,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),Z6732,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2858,Z4630⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4886 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1001 84),Z5980,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),Z6892,(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,Z3386⟩,⟨⟨Z298,(R Z5288 u117 117),Z298,Z298⟩,⟨(R u71 Z1165 71),(R Z6256 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2196 43),(R Z7333 u28 28),(R u43 Z2196 43),(R u43 Z2196 43)⟩,Z3756⟩,⟨⟨(R Z490 u76 76),(R (R Z5496 u50 50) u91 91),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1553,(R Z6536 u28 28),Z1553,Z1553⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7813 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,(R Z4240 u117 117)⟩,⟨⟨(R u71 Z746 71),(R (R Z5668 u42 42) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1756,Z6760,Z1756,Z1756⟩,Z2908,(R (R Z4716 u60 60) u117 117)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4902 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1027,Z6044,Z1027,Z1027⟩,⟨(R u7 Z1996 7),Z7046,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3470⟩,⟨⟨(R u71 Z325 71),(R (R Z5374 u26 26) u42 42),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1206,Z6320,Z1206,Z1206⟩,⟨Z2310,Z7571,Z2310,Z2310⟩,Z3830⟩,⟨⟨Z621,(R Z5517 u117 117),Z621,Z621⟩,⟨Z1595,Z6600,Z1595,Z1595⟩,(R Z2662 u116 116),(R Z4319 u91 91)⟩,⟨⟨Z800,(R (R Z5786 u42 42) u60 60),Z800,Z800⟩,⟨Z1797,(R Z6791 u116 116),Z1797,Z1797⟩,(R u121 Z3046 121),(R (R (R (R Z4793 u12 12) u26 26) u50 50) u76 76)⟩⟩,⟨⟨⟨Z141,Z4971,Z141,Z141⟩,⟨(R Z1075 u117 117),Z6116,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u104 Z2064 104),Z7154,(R u104 Z2064 104),(R u104 Z2064 104)⟩,Z3522⟩,⟨⟨(R u71 Z361 71),(R (R Z5415 u26 26) u60 60),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 Z1268 121),Z6400,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2415,Z7653,Z2415,Z2415⟩,(R (R Z3984 u12 12) u76 76)⟩,⟨⟨Z653,Z5561,Z653,Z653⟩,⟨(R (R Z1654 u94 94) u128 128),Z6672,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R Z2821 u117 117),Z4420⟩,⟨⟨(R u65 Z853 65),(R (R Z5853 u50 50) u117 117),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1838,Z6818,Z1838,Z1838⟩,(R (R (R Z3234 u59 59) u61 61) u64 64),(R (R (R Z4824 u12 12) u60 60) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4860 u12 12) u42 42) u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z938 u20 20),(R u58 Z5910 58),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,Z6860,Z1897,Z1897⟩,Z3352⟩,⟨⟨Z268,Z5227,Z268,Z268⟩,⟨(R u7 Z1135 7),Z6204,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2126 121),(R Z7254 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3645⟩,⟨⟨(R u65 Z431 65),(R (R Z5452 u60 60) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,Z6484,Z1447,Z1447⟩,⟨(R u104 Z2485 104),(R Z7765 u28 28),(R u104 Z2485 104),(R u104 Z2485 104)⟩,(R (R (R Z4044 u12 12) u60 60) u76 76)⟩,⟨⟨(R u7 Z716 7),(R Z5640 u50 50),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1739,Z6744,Z1739,Z1739⟩,(R Z2873 u117 117),Z4646⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R (R Z4890 u12 12) u50 50) u76 76) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1008 84),Z5996,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1954 104),Z6950,(R u104 Z1954 104),(R u104 Z1954 104)⟩,Z3415⟩,⟨⟨(R u7 Z309 7),Z5304,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1172 71),Z6272,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2242,Z7363,Z2242,Z2242⟩,Z3762⟩,⟨⟨(R Z514 u12 12),(R Z5500 u91 91),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1558,(R Z6556 u28 28),Z1558,Z1558⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z7828 u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,(R Z4264 u26 26)⟩,⟨⟨Z754,(R Z5683 u117 117),Z754,Z754⟩,⟨Z1760,Z6767,Z1760,Z1760⟩,(R u121 Z2954 121),(R (R Z4739 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4933 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,Z6060,Z1041,Z1041⟩,⟨(R u104 (R u71 Z2012 71) 104),Z7059,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,Z3488⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5378 u26 26) u42 42) u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1212,Z6340,Z1212,Z1212⟩,⟨Z2336,Z7602,Z2336,Z2336⟩,Z3866⟩,⟨⟨Z629,Z5525,Z629,Z629⟩,⟨Z1603,Z6620,Z1603,Z1603⟩,Z2672,(R Z4352 u91 91)⟩,⟨⟨(R Z807 u76 76),(R Z5825 u50 50),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1816 u107 107),Z6799,(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R (R Z4797 u12 12) u26 26) u60 60) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4983,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨Z1082,(R Z6132 u28 28),Z1082,Z1082⟩,⟨(R u104 Z2070 104),(R Z7168 u116 116),(R u104 Z2070 104),(R u104 Z2070 104)⟩,Z3547⟩,⟨⟨(R u71 Z365 71),(R (R Z5421 u42 42) u91 91),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 Z1280 121),Z6416,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2430,(R Z7671 u116 116),Z2430,Z2430⟩,(R (R (R Z3992 u12 12) u76 76) u91 91)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5571,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6712 u116 116),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,Z2828,Z4457⟩,⟨⟨(R (R Z887 u20 20) u50 50),(R Z5861 u50 50),(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1853,Z6825,Z1853,Z1853⟩,(R Z3258 u128 128),(R (R (R Z4832 u12 12) u50 50) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4839 u12 12) u42 42) u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z899,Z5867,Z899,Z899⟩,⟨Z1871,(R Z6839 u28 28),Z1871,Z1871⟩,Z3318⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5048,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1109,Z6168,Z1109,Z1109⟩,⟨(R u104 Z2075 104),(R Z7186 u116 116),(R u104 Z2075 104),(R u104 Z2075 104)⟩,Z3594⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z5428 u91 91),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R (R Z1336 u94 94) u122 122),Z6440,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R Z2448 u107 107),(R Z7738 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,(R (R (R Z4010 u12 12) u42 42) u76 76)⟩,⟨⟨Z689,(R Z5583 u117 117),Z689,Z689⟩,⟨(R u65 Z1692 65),Z6718,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2836,(R Z4508 u60 60)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4876 u12 12) u76 76),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z944 84),(R u58 Z5950 58),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1919,(R Z6867 u116 116),Z1919,Z1919⟩,Z3373⟩,⟨⟨Z288,(R Z5241 u50 50),Z288,Z288⟩,⟨(R u7 Z1145 7),Z6232,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,(R Z7276 u116 116),Z2171,Z2171⟩,Z3675⟩,⟨⟨Z476,(R Z5481 u91 91),Z476,Z476⟩,⟨Z1485,Z6504,Z1485,Z1485⟩,⟨(R u121 Z2535 121),(R Z7785 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R Z4196 u91 91)⟩,⟨⟨(R u7 Z725 7),(R Z5645 u60 60),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1746,Z6751,Z1746,Z1746⟩,Z2878,(R (R Z4688 u50 50) u60 60)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4895 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6020,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z1966 104),Z6983,(R u104 Z1966 104),(R u104 Z1966 104)⟩,Z3441⟩,⟨⟨(R u7 Z317 7),(R Z5309 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1184,Z6296,Z1184,Z1184⟩,⟨Z2282,Z7503,Z2282,Z2282⟩,Z3803⟩,⟨⟨Z599,(R Z5507 u91 91),Z599,Z599⟩,⟨Z1578,Z6572,Z1578,Z1578⟩,⟨Z2632,Z7841,Z2632,Z2632⟩,(R Z4294 u26 26)⟩,⟨⟨Z782,Z5744,Z782,Z782⟩,⟨Z1765,Z6773,Z1765,Z1765⟩,(R u121 Z2959 121),(R (R (R Z4778 u12 12) u50 50) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4958 u91 91),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1051,Z6080,Z1051,Z1051⟩,⟨(R u71 Z2021 71),Z7073,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3501⟩,⟨⟨Z334,(R (R Z5401 u26 26) u60 60),Z334,Z334⟩,⟨(R u84 Z1221 84),Z6360,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2347,Z7622,Z2347,Z2347⟩,Z3882⟩,⟨⟨Z644,(R Z5543 u42 42),Z644,Z644⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6644,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R (R (R Z2741 u49 49) u54 54) u61 61),Z4371⟩,⟨⟨(R u1 Z817 1),(R Z5832 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,(R Z6808 u28 28),Z1822,Z1822⟩,(R u126 (R u121 Z3156 121) 126),(R (R (R (R Z4809 u12 12) u76 76) u91 91) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4845 u12 12) u76 76) u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z905 84),(R Z5872 u60 60),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1879,(R Z6847 u28 28),Z1879,Z1879⟩,Z3322⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5209 u91 91),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1123 u94 94),Z6180,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u104 Z2079 104),Z7224,(R u104 Z2079 104),(R u104 Z2079 104)⟩,Z3613⟩,⟨⟨(R u1 Z398 1),(R (R Z5433 u42 42) u91 91),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z6456 u28 28),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R Z2452 u107 107),(R (R Z7746 u28 28) u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,(R (R Z4024 u12 12) u76 76)⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5616 u42 42),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1700 65),Z6724,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2850,(R (R Z4582 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4881 u12 12) u60 60) u76 76),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z997 84),Z5968,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1923 u117 117),(R Z6879 u116 116),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3382⟩,⟨⟨Z295,Z5267,Z295,Z295⟩,⟨(R u71 Z1158 71),(R u58 Z6245 58),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7297 u28 28),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3738⟩,⟨⟨Z486,(R Z5493 u91 91),Z486,Z486⟩,⟨(R Z1497 u94 94),Z6524,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 Z2548 121),Z7799,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4221⟩,⟨⟨(R u71 Z740 71),Z5651,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1753,Z6756,Z1753,Z1753⟩,(R (R (R Z2902 u40 40) u54 54) u64 64),Z4706⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z4899 u12 12) u60 60) u76 76) u117 117),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,Z6036,Z1023,Z1023⟩,⟨(R u7 Z1992 7),(R Z7020 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3452⟩,⟨⟨(R u71 Z321 71),(R (R Z5363 u26 26) u42 42),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1202,(R Z6312 u28 28),Z1202,Z1202⟩,⟨(R (R Z2292 u76 76) u107 107),Z7549,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3825⟩,⟨⟨Z615,(R Z5511 u42 42),Z615,Z615⟩,⟨Z1588,Z6592,Z1588,Z1588⟩,Z2659,(R Z4310 u26 26)⟩,⟨⟨Z788,(R (R (R Z5777 u42 42) u50 50) u60 60),Z788,Z788⟩,⟨Z1788,Z6782,Z1788,Z1788⟩,(R u121 Z2963 121),(R (R (R (R Z4789 u12 12) u26 26) u42 42) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4966,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1072 u117 117),Z6104,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u104 Z2058 104),(R Z7143 u116 116),(R u104 Z2058 104),(R u104 Z2058 104)⟩,Z3517⟩,⟨⟨(R u7 Z339 7),(R (R Z5407 u26 26) u50 50),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1226 84),Z6380,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u43 Z2407 43),(R Z7643 u28 28),(R u43 Z2407 43),(R u43 Z2407 43)⟩,(R Z3966 u60 60)⟩,⟨⟨Z650,(R Z5550 u42 42),Z650,Z650⟩,⟨Z1638,(R u58 Z6661 58),Z1638,Z1638⟩,(R u126 Z2815 126),Z4402⟩,⟨⟨(R u65 Z845 65),(R (R Z5841 u50 50) u60 60),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1832,Z6812,Z1832,Z1832⟩,Z3231,(R (R (R Z4820 u12 12) u50 50) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4853 u12 12) u50 50) u76 76),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z910,(R u58 Z5894 58),Z910,Z910⟩,⟨Z1893,Z6855,Z1893,Z1893⟩,Z3335⟩,⟨⟨Z247,(R Z5221 u91 91),Z247,Z247⟩,⟨(R Z1128 u94 94),(R u58 (R Z6193 u28 28) 58),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2115 121),Z7239,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3620⟩,⟨⟨(R u65 Z422 65),(R (R Z5439 u91 91) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1435 84),Z6468,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),(R Z7753 u28 28),(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,(R (R Z4030 u12 12) u76 76)⟩,⟨⟨(R u7 Z710 7),Z5631,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1706,Z6739,Z1706,Z1706⟩,Z2860,(R Z4634 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4887 u12 12) u60 60) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1002 84),Z5984,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R Z6922 u28 28),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,Z3388⟩,⟨⟨(R u7 Z302 7),(R Z5290 u60 60),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1167 71),Z6260,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2198 43),Z7344,(R u43 Z2198 43),(R u43 Z2198 43)⟩,Z3759⟩,⟨⟨(R Z492 u76 76),(R (R (R Z5497 u50 50) u60 60) u91 91),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1554,(R u58 (R Z6541 u28 28) 58),Z1554,Z1554⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z7815 u116 116),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,(R Z4248 u60 60)⟩,⟨⟨(R u71 Z748 71),(R Z5669 u42 42),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1757,Z6761,Z1757,Z1757⟩,(R u104 Z2914 104),(R Z4720 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4903 u12 12) u60 60) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1028,Z6048,Z1028,Z1028⟩,⟨(R u7 Z1997 7),Z7050,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3471⟩,⟨⟨(R u71 Z326 71),(R (R Z5375 u26 26) u42 42),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1207 u20 20),(R u58 Z6321 58),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z2316 u41 41) u46 46) u61 61),Z7577,(R (R (R Z2316 u41 41) u46 46) u61 61),(R (R (R Z2316 u41 41) u46 46) u61 61)⟩,Z3832⟩,⟨⟨Z623,Z5518,Z623,Z623⟩,⟨(R Z1600 u91 91),Z6604,(R Z1600 u91 91),(R Z1600 u91 91)⟩,(R Z2663 u116 116),(R Z4320 u91 91)⟩,⟨⟨Z804,(R (R Z5788 u42 42) u60 60),Z804,Z804⟩,⟨(R Z1813 u107 107),Z6793,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u121 Z3055 121),(R (R (R Z4794 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4975 u117 117),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1076,Z6120,Z1076,Z1076⟩,⟨(R u104 Z2067 104),Z7155,(R u104 Z2067 104),(R u104 Z2067 104)⟩,Z3524⟩,⟨⟨(R u71 Z362 71),(R (R Z5417 u26 26) u60 60),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1270 121),Z6404,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u43 Z2418 43),Z7654,(R u43 Z2418 43),(R u43 Z2418 43)⟩,(R (R (R Z3986 u12 12) u26 26) u76 76)⟩,⟨⟨Z654,(R Z5562 u117 117),Z654,Z654⟩,⟨(R (R Z1655 u94 94) u128 128),Z6700,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,Z2825,Z4452⟩,⟨⟨(R u65 Z854 65),(R (R Z5855 u50 50) u60 60),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1845 104),Z6820,(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R (R Z3235 u61 61) u64 64),(R (R Z4825 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4861 u12 12) u42 42) u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z940 u20 20),(R u58 (R Z5914 u28 28) 58),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1898,(R Z6861 u116 116),Z1898,Z1898⟩,Z3353⟩,⟨⟨Z269,(R Z5231 u117 117),Z269,Z269⟩,⟨(R u7 Z1137 7),Z6208,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2128 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3649⟩,⟨⟨Z440,(R Z5459 u91 91),Z440,Z440⟩,⟨Z1461,(R Z6488 u116 116),Z1461,Z1461⟩,⟨Z2487,(R Z7767 u28 28),Z2487,Z2487⟩,(R (R Z4046 u12 12) u76 76)⟩,⟨⟨(R u7 Z719 7),(R (R Z5641 u50 50) u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1740,Z6745,Z1740,Z1740⟩,(R Z2874 u117 117),Z4648⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4891 u12 12) u50 50) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1010 84),Z6000,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1957,Z6955,Z1957,Z1957⟩,Z3422⟩,⟨⟨(R u7 Z310 7),(R Z5305 u60 60),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u71 Z1174 71),Z6280,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 Z2247 43),(R Z7393 u116 116),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3763⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5501 u60 60) u91 91),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1560,(R u58 (R Z6557 u28 28) 58),Z1560,Z1560⟩,⟨Z2613,(R Z7830 u116 116),Z2613,Z2613⟩,(R Z4270 u26 26)⟩,⟨⟨Z758,(R Z5685 u60 60),Z758,Z758⟩,⟨Z1761,Z6768,Z1761,Z1761⟩,(R u121 Z2955 121),(R (R Z4743 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4934,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,(R Z6064 u28 28),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2013 71) 104),Z7061,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,Z3489⟩,⟨⟨(R u71 Z330 71),(R (R Z5379 u26 26) u42 42),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1213 84),(R Z6344 u116 116),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2342 u110 110),Z7612,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3868⟩,⟨⟨Z631,Z5529,Z631,Z631⟩,⟨(R Z1604 u91 91),(R Z6624 u116 116),(R Z1604 u91 91),(R Z1604 u91 91)⟩,(R (R (R Z2688 u20 20) u50 50) u60 60),(R (R Z4364 u60 60) u91 91)⟩,⟨⟨(R Z809 u76 76),(R Z5827 u50 50),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1817 u107 107),(R Z6804 u116 116),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z4798 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4990,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1088,Z6136,Z1088,Z1088⟩,⟨(R u104 Z2071 104),(R Z7170 u116 116),(R u104 Z2071 104),(R u104 Z2071 104)⟩,Z3548⟩,⟨⟨(R u71 Z366 71),(R Z5423 u91 91),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1316,Z6420,Z1316,Z1316⟩,⟨Z2435,Z7672,Z2435,Z2435⟩,(R (R Z3994 u12 12) u76 76)⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5576 u50 50),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1659,Z6714,Z1659,Z1659⟩,Z2829,(R Z4464 u60 60)⟩,⟨⟨(R (R (R Z888 u20 20) u26 26) u50 50),(R (R Z5862 u50 50) u60 60),(R (R (R Z888 u20 20) u26 26) u50 50),(R (R (R Z888 u20 20) u26 26) u50 50)⟩,⟨(R u104 Z1857 104),Z6830,(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R Z3259 u128 128),(R (R (R Z4834 u12 12) u76 76) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4841 u12 12) u76 76),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z901 84),(R Z5868 u60 60),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1873,(R Z6840 u28 28),Z1873,Z1873⟩,Z3319⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5050,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1114,(R u58 Z6169 58),Z1114,Z1114⟩,⟨(R u104 Z2076 104),Z7199,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z3608⟩,⟨⟨Z387,(R (R Z5429 u60 60) u91 91),Z387,Z387⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z6444 u116 116),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R Z2449 u107 107),(R (R Z7739 u28 28) u116 116),(R Z2449 u107 107),(R Z2449 u107 107)⟩,(R (R Z4018 u12 12) u76 76)⟩,⟨⟨(R Z700 u110 110),Z5585,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1694 65),Z6719,(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2837,Z4510⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4877 u12 12) u50 50) u76 76),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z947 84),Z5956,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1920 u117 117),Z6868,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3375⟩,⟨⟨Z291,(R Z5245 u60 60),Z291,Z291⟩,⟨(R u7 Z1146 7),Z6236,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2177,(R Z7281 u116 116),Z2177,Z2177⟩,Z3719⟩,⟨⟨Z483,(R (R Z5482 u50 50) u91 91),Z483,Z483⟩,⟨Z1487,Z6508,Z1487,Z1487⟩,⟨(R u121 Z2541 121),Z7791,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4197⟩,⟨⟨(R u71 Z733 71),(R Z5647 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1749,Z6752,Z1749,Z1749⟩,Z2885,(R Z4696 u117 117)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4896 u12 12) u60 60) u76 76),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z6024 u116 116),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R Z1975 u110 110),Z6988,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z3443⟩,⟨⟨(R u71 Z318 71),Z5311,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1196,Z6300,Z1196,Z1196⟩,⟨Z2285,Z7508,Z2285,Z2285⟩,Z3806⟩,⟨⟨Z605,(R (R Z5508 u60 60) u91 91),Z605,Z605⟩,⟨Z1581,Z6576,Z1581,Z1581⟩,⟨(R (R Z2634 u49 49) u59 59),(R Z7842 u116 116),(R (R Z2634 u49 49) u59 59),(R (R Z2634 u49 49) u59 59)⟩,(R (R Z4298 u26 26) u117 117)⟩,⟨⟨(R Z783 u12 12),(R (R Z5768 u42 42) u50 50),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u43 Z1770 43),Z6775,(R u43 Z1770 43),(R u43 Z1770 43)⟩,(R u121 Z2960 121),(R (R (R Z4782 u12 12) u60 60) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4961 u91 91),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1054,Z6092,Z1054,Z1054⟩,⟨(R u71 Z2022 71),Z7111,(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3503⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5404 u26 26) u50 50) u117 117),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1223,(R Z6364 u28 28),Z1223,Z1223⟩,⟨Z2401,Z7627,Z2401,Z2401⟩,Z3884⟩,⟨⟨Z646,(R (R Z5545 u42 42) u50 50),Z646,Z646⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6648 u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u126 Z2809 126),Z4372⟩,⟨⟨(R u1 Z823 1),(R Z5834 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1826,Z6809,Z1826,Z1826⟩,(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z4811 u12 12) u60 60) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z4847 u12 12) u60 60) u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z907,(R u58 Z5878 58),Z907,Z907⟩,⟨Z1883,Z6849,Z1883,Z1883⟩,Z3324⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5214 u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1124 u94 94),Z6184,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u104 Z2080 104),Z7229,(R u104 Z2080 104),(R u104 Z2080 104)⟩,Z3614⟩,⟨⟨(R u65 Z415 65),(R Z5435 u91 91),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1358,(R u58 Z6457 58),Z1358,Z1358⟩,⟨(R Z2453 u107 107),(R Z7747 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,(R (R (R Z4025 u12 12) u50 50) u76 76)⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5626 u50 50),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u65 Z1701 65),Z6725,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2856,(R (R Z4584 u42 42) u60 60)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4882 u12 12) u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z998 84),Z5972,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,(R Z6881 u116 116),Z1924,Z1924⟩,Z3384⟩,⟨⟨Z296,(R (R Z5271 u42 42) u50 50),Z296,Z296⟩,⟨(R u71 Z1161 71),Z6248,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7298,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3739⟩,⟨⟨(R Z487 u76 76),(R (R Z5494 u50 50) u91 91),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R Z1498 u94 94),(R Z6528 u116 116),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2592,Z7800,Z2592,Z2592⟩,Z4224⟩,⟨⟨(R u71 Z742 71),(R Z5652 u60 60),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1754,Z6757,Z1754,Z1754⟩,(R (R (R Z2904 u40 40) u54 54) u64 64),Z4707⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4900 u12 12) u76 76) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1024,Z6040,Z1024,Z1024⟩,⟨(R u7 Z1993 7),Z7037,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3455⟩,⟨⟨(R u71 Z322 71),(R (R Z5367 u26 26) u50 50),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1203 u20 20),(R u58 Z6313 58),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7550 u116 116),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3826⟩,⟨⟨Z618,Z5513,Z618,Z618⟩,⟨Z1589,(R Z6596 u116 116),Z1589,Z1589⟩,(R Z2660 u116 116),(R Z4312 u26 26)⟩,⟨⟨Z794,(R (R Z5781 u42 42) u60 60),Z794,Z794⟩,⟨Z1792,Z6785,Z1792,Z1792⟩,(R (R u121 Z2964 121) u122 122),(R (R (R Z4791 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4967,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1073 u117 117),Z6108,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u104 Z2061 104),Z7145,(R u104 Z2061 104),(R u104 Z2061 104)⟩,Z3519⟩,⟨⟨(R u7 Z340 7),(R (R (R Z5413 u26 26) u60 60) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1227 84),Z6392,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u43 Z2412 43),(R Z7645 u28 28),(R u43 Z2412 43),(R u43 Z2412 43)⟩,(R (R Z3974 u12 12) u76 76)⟩,⟨⟨Z651,Z5559,Z651,Z651⟩,⟨Z1640,Z6664,Z1640,Z1640⟩,(R u126 Z2816 126),Z4404⟩,⟨⟨(R u65 Z849 65),(R Z5842 u50 50),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,(R Z6816 u116 116),Z1833,Z1833⟩,(R (R (R Z3232 u59 59) u61 61) u64 64),(R (R (R Z4822 u12 12) u76 76) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4854 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z915,(R u58 Z5902 58),Z915,Z915⟩,⟨Z1894,Z6856,Z1894,Z1894⟩,Z3341⟩,⟨⟨Z265,Z5222,Z265,Z265⟩,⟨Z1129,(R Z6196 u28 28),Z1129,Z1129⟩,⟨(R u121 Z2117 121),Z7241,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3632⟩,⟨⟨(R u65 Z424 65),(R (R Z5441 u60 60) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1438 84),Z6472,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7756 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,(R (R (R Z4036 u12 12) u76 76) u117 117)⟩,⟨⟨(R u7 Z713 7),(R Z5638 u50 50),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6741,Z1712,Z1712⟩,Z2868,(R Z4636 u117 117)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4888 u12 12) u76 76),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1004 84),Z5988,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u104 Z1951 104),Z6923,(R u104 Z1951 104),(R u104 Z1951 104)⟩,Z3390⟩,⟨⟨(R u7 Z303 7),Z5291,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u71 Z1169 71),Z6264,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 Z2207 43),(R Z7353 u28 28),(R u43 Z2207 43),(R u43 Z2207 43)⟩,Z3760⟩,⟨⟨Z493,(R (R Z5498 u50 50) u91 91),Z493,Z493⟩,⟨Z1555,(R Z6544 u28 28),Z1555,Z1555⟩,⟨(R (R Z2610 u116 116) u122 122),(R Z7821 u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z4249⟩,⟨⟨(R u71 Z749 71),(R Z5671 u42 42),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1758,(R Z6762 u116 116),Z1758,Z1758⟩,(R u104 Z2920 104),(R Z4724 u60 60)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4925,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1032,Z6052,Z1032,Z1032⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z7051 u116 116),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,Z3472⟩,⟨⟨(R u71 Z327 71),(R (R (R Z5376 u26 26) u42 42) u50 50),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1208 u20 20),Z6324,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R (R Z2318 u41 41) u46 46) u61 61),(R Z7588 u28 28),(R (R (R Z2318 u41 41) u46 46) u61 61),(R (R (R Z2318 u41 41) u46 46) u61 61)⟩,Z3854⟩,⟨⟨Z625,(R Z5519 u60 60),Z625,Z625⟩,⟨(R Z1601 u91 91),Z6608,(R Z1601 u91 91),(R Z1601 u91 91)⟩,(R Z2664 u116 116),(R Z4322 u91 91)⟩,⟨⟨(R Z805 u76 76),(R Z5817 u50 50),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1814,Z6794,Z1814,Z1814⟩,(R (R Z3069 u91 91) u107 107),(R (R (R (R Z4795 u12 12) u26 26) u76 76) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4978,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1077,Z6124,Z1077,Z1077⟩,⟨(R u104 Z2068 104),(R Z7156 u116 116),(R u104 Z2068 104),(R u104 Z2068 104)⟩,Z3545⟩,⟨⟨(R u71 Z363 71),(R Z5418 u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1271 121),Z6408,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2425,(R Z7658 u116 116),Z2425,Z2425⟩,(R (R (R Z3988 u12 12) u26 26) u76 76)⟩,⟨⟨Z657,Z5563,Z657,Z657⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z6704 u116 116),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,Z2826,(R Z4453 u117 117)⟩,⟨⟨(R u65 Z856 65),(R Z5856 u50 50),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1849 104),Z6822,(R u104 Z1849 104),(R u104 Z1849 104)⟩,Z3256,(R (R Z4826 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z4862 u12 12) u42 42) u50 50) u76 76),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z941 u20 20),(R u58 Z5918 58),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1899,Z6863,Z1899,Z1899⟩,Z3355⟩,⟨⟨Z270,Z5234,Z270,Z270⟩,⟨(R u7 Z1139 7),Z6212,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2131 u107 107),(R Z7270 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3663⟩,⟨⟨(R (R Z462 u12 12) u42 42),(R Z5463 u91 91),(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R (R Z1469 u25 25) u30 30) u61 61),Z6492,(R (R (R Z1469 u25 25) u30 30) u61 61),(R (R (R Z1469 u25 25) u30 30) u61 61)⟩,⟨(R u104 Z2489 104),Z7773,(R u104 Z2489 104),(R u104 Z2489 104)⟩,(R (R Z4048 u12 12) u76 76)⟩,⟨⟨(R u7 Z720 7),(R Z5642 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1741,(R Z6746 u116 116),Z1741,Z1741⟩,(R Z2875 u117 117),(R Z4666 u60 60)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z4892 u12 12) u50 50) u60 60) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1013 84),Z6004,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1960,(R Z6972 u28 28),Z1960,Z1960⟩,Z3425⟩,⟨⟨(R u7 Z313 7),Z5306,(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u71 Z1175 71),Z6284,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2268 u12 12) u42 42) u60 60),Z7465,(R (R (R Z2268 u12 12) u42 42) u60 60),(R (R (R Z2268 u12 12) u42 42) u60 60)⟩,Z3786⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5502 u91 91),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1566,(R Z6560 u28 28),Z1566,Z1566⟩,⟨Z2619,Z7831,Z2619,Z2619⟩,(R (R Z4274 u26 26) u42 42)⟩,⟨⟨Z774,Z5686,Z774,Z774⟩,⟨Z1762,(R Z6769 u28 28),Z1762,Z1762⟩,(R u121 Z2956 121),(R (R (R Z4745 u12 12) u50 50) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4936,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1046,Z6068,Z1046,Z1046⟩,⟨(R u71 Z2016 71),Z7064,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3491⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5380 u26 26) u42 42) u60 60),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1215 84),Z6348,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2344 u110 110),Z7615,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3875⟩,⟨⟨Z632,Z5531,Z632,Z632⟩,⟨(R Z1605 u91 91),Z6628,(R Z1605 u91 91),(R Z1605 u91 91)⟩,(R (R Z2691 u20 20) u60 60),(R Z4367 u91 91)⟩,⟨⟨(R Z810 u76 76),(R Z5828 u117 117),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1818,Z6805,Z1818,Z1818⟩,(R (R Z3120 u122 122) u128 128),(R (R (R Z4799 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4994,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1103,Z6144,Z1103,Z1103⟩,⟨(R u104 Z2072 104),(R Z7178 u28 28),(R u104 Z2072 104),(R u104 Z2072 104)⟩,Z3550⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R Z5425 u50 50) u91 91),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1317,Z6424,Z1317,Z1317⟩,⟨Z2437,Z7698,Z2437,Z2437⟩,(R (R Z3996 u12 12) u76 76)⟩,⟨⟨Z679,(R Z5577 u117 117),Z679,Z679⟩,⟨(R u1 Z1666 1),Z6715,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2830,Z4467⟩,⟨⟨(R u84 Z892 84),(R Z5863 u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1859,Z6832,Z1859,Z1859⟩,(R Z3260 u128 128),(R (R (R Z4836 u12 12) u60 60) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4842 u12 12) u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z903 84),(R (R Z5869 u60 60) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1874,(R Z6841 u28 28),Z1874,Z1874⟩,Z3320⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5056 u60 60),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1115,Z6172,Z1115,Z1115⟩,⟨(R u104 Z2077 104),Z7208,(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z3609⟩,⟨⟨(R u1 Z389 1),(R Z5430 u91 91),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1338 u122 122),Z6448,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R Z2450 u107 107),(R Z7740 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,(R (R Z4020 u12 12) u76 76)⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z5586 u60 60),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u65 Z1695 65),Z6720,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2839,(R Z4548 u60 60)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4878 u12 12) u76 76),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z950 84),Z5960,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1921 u117 117),Z6870,(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3376⟩,⟨⟨Z293,Z5246,Z293,Z293⟩,⟨(R u7 Z1148 7),Z6240,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7287,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3727⟩,⟨⟨Z484,(R Z5483 u91 91),Z484,Z484⟩,⟨(R Z1495 u94 94),(R u58 Z6509 58),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2542 121),Z7795,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4200⟩,⟨⟨(R u71 Z736 71),(R (R Z5648 u60 60) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1750,Z6753,Z1750,Z1750⟩,(R (R (R Z2899 u40 40) u54 54) u64 64),Z4700⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4897 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z6028,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1977,Z7002,Z1977,Z1977⟩,Z3445⟩,⟨⟨(R u71 Z319 71),(R Z5312 u60 60),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1197,Z6304,Z1197,Z1197⟩,⟨(R (R Z2290 u76 76) u107 107),Z7513,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3823⟩,⟨⟨Z606,Z5509,Z606,Z606⟩,⟨Z1582,Z6580,Z1582,Z1582⟩,⟨Z2655,Z7850,Z2655,Z2655⟩,(R (R Z4300 u26 26) u117 117)⟩,⟨⟨(R Z784 u12 12),(R (R Z5772 u42 42) u60 60),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1771,(R Z6777 u116 116),Z1771,Z1771⟩,(R u121 Z2961 121),(R (R (R Z4787 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4962 u91 91) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1060,(R Z6096 u116 116),Z1060,Z1060⟩,⟨(R u71 Z2023 71),(R Z7126 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3505⟩,⟨⟨(R u7 Z336 7),(R (R Z5405 u26 26) u50 50),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1224,Z6368,Z1224,Z1224⟩,⟨(R u43 Z2402 43),Z7634,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3885⟩,⟨⟨Z647,(R (R Z5547 u42 42) u117 117),Z647,Z647⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6652,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u126 Z2812 126),Z4390⟩,⟨⟨(R u65 Z840 65),Z5836,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z6810,Z1827,Z1827⟩,(R u126 Z3197 126),(R (R (R Z4812 u12 12) u76 76) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4848 u12 12) u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z908,(R u58 Z5886 58),Z908,Z908⟩,⟨Z1885,Z6850,Z1885,Z1885⟩,Z3325⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5216 u50 50) u91 91),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1126 u94 94),Z6188,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u104 Z2081 104),Z7231,(R u104 Z2081 104),(R u104 Z2081 104)⟩,Z3617⟩,⟨⟨(R u65 Z418 65),(R (R Z5437 u50 50) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1431 84),Z6460,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2454,(R Z7751 u28 28),Z2454,Z2454⟩,(R (R (R Z4026 u12 12) u50 50) u76 76)⟩,⟨⟨Z705,(R Z5628 u117 117),Z705,Z705⟩,⟨(R u65 Z1703 65),Z6731,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2857,Z4624⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4883 u12 12) u50 50) u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z999 84),Z5976,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1931,Z6884,Z1931,Z1931⟩,Z3385⟩,⟨⟨Z297,(R (R Z5275 u42 42) u60 60),Z297,Z297⟩,⟨(R u71 Z1163 71),Z6252,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u43 Z2194 43),Z7323,(R u43 Z2194 43),(R u43 Z2194 43)⟩,Z3754⟩,⟨⟨(R Z488 u76 76),(R (R (R Z5495 u50 50) u91 91) u117 117),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1499,Z6532,Z1499,Z1499⟩,⟨Z2605,(R Z7801 u116 116),Z2605,Z2605⟩,Z4236⟩,⟨⟨(R u71 Z745 71),(R Z5661 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1755,Z6758,Z1755,Z1755⟩,(R u104 Z2907 104),Z4708⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4901 u12 12) u60 60) u76 76),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1025,(R u58 Z6041 58),Z1025,Z1025⟩,⟨(R u7 Z1995 7),Z7038,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3469⟩,⟨⟨(R u71 Z324 71),(R (R Z5371 u26 26) u60 60),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1205 u20 20),Z6316,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2295,Z7561,Z2295,Z2295⟩,Z3829⟩,⟨⟨Z620,(R Z5515 u50 50),Z620,Z620⟩,⟨Z1594,(R u58 Z6597 58),Z1594,Z1594⟩,(R Z2661 u116 116),(R Z4316 u91 91)⟩,⟨⟨Z798,(R (R (R Z5784 u42 42) u60 60) u117 117),Z798,Z798⟩,⟨Z1794,Z6786,Z1794,Z1794⟩,(R u121 Z3045 121),(R (R (R Z4792 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4968,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1074 u117 117),Z6112,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u104 Z2062 104),Z7152,(R u104 Z2062 104),(R u104 Z2062 104)⟩,Z3521⟩,⟨⟨(R u7 Z342 7),(R (R Z5414 u26 26) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1232,(R Z6396 u116 116),Z1232,Z1232⟩,⟨(R u43 Z2413 43),(R Z7649 u28 28),(R u43 Z2413 43),(R u43 Z2413 43)⟩,(R (R Z3976 u12 12) u76 76)⟩,⟨⟨Z652,(R Z5560 u50 50),Z652,Z652⟩,⟨Z1649,(R Z6668 u116 116),Z1649,Z1649⟩,(R u126 Z2818 126),(R Z4416 u60 60)⟩,⟨⟨(R u65 Z851 65),(R Z5852 u60 60),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1834,Z6817,Z1834,Z1834⟩,(R (R (R Z3233 u59 59) u61 61) u64 64),(R (R Z4823 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4857 u12 12) u60 60) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R u58 Z5906 58),Z917,Z917⟩,⟨Z1895,Z6859,Z1895,Z1895⟩,Z3351⟩,⟨⟨Z267,Z5223,Z267,Z267⟩,⟨(R u7 Z1132 7),Z6200,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2119 121),Z7244,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3642⟩,⟨⟨(R u65 Z430 65),(R Z5442 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u91 91),Z6480,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R (R Z2479 u40 40) u64 64),(R Z7763 u28 28),(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,(R (R (R Z4042 u12 12) u60 60) u76 76)⟩,⟨⟨(R u7 Z714 7),(R (R Z5639 u50 50) u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1734 u42 42),Z6742,(R Z1734 u42 42),(R Z1734 u42 42)⟩,(R Z2872 u117 117),(R Z4644 u60 60)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4889 u12 12) u50 50) u76 76),Z35,Z35⟩,⟨(R u84 Z1007 84),(R Z5992 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z1953 104),Z6937,(R u104 Z1953 104),(R u104 Z1953 104)⟩,Z3413⟩,⟨⟨(R u7 Z305 7),(R Z5303 u117 117),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1171 71),Z6268,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R u43 (R Z2210 u41 41) 43) u59 59),(R Z7359 u28 28),(R (R u43 (R Z2210 u41 41) 43) u59 59),(R (R u43 (R Z2210 u41 41) 43) u59 59)⟩,Z3761⟩,⟨⟨(R u43 Z509 43),(R (R Z5499 u91 91) u117 117),(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1557,(R Z6548 u28 28),Z1557,Z1557⟩,⟨(R Z2611 u122 122),Z7822,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z4252⟩,⟨⟨(R u71 Z751 71),Z5682,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1759,Z6766,Z1759,Z1759⟩,(R (R Z2926 u116 116) u128 128),(R Z4732 u60 60)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4929,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1038,Z6056,Z1038,Z1038⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z7058 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,Z3473⟩,⟨⟨(R u71 Z328 71),(R (R Z5377 u26 26) u42 42),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),Z6328,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2334,(R (R Z7595 u28 28) u116 116),Z2334,Z2334⟩,Z3861⟩,⟨⟨Z628,Z5520,Z628,Z628⟩,⟨(R Z1602 u91 91),Z6616,(R Z1602 u91 91),(R Z1602 u91 91)⟩,Z2665,(R Z4340 u91 91)⟩,⟨⟨(R Z806 u76 76),(R Z5821 u60 60),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1815 u107 107),Z6795,(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z3107,(R (R (R Z4796 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4979,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1079,Z6128,Z1079,Z1079⟩,⟨(R u104 Z2069 104),(R Z7161 u116 116),(R u104 Z2069 104),(R u104 Z2069 104)⟩,Z3546⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z5420 u91 91),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1279 121),(R Z6412 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2429,Z7659,Z2429,Z2429⟩,(R (R (R Z3990 u12 12) u76 76) u91 91)⟩,⟨⟨Z663,Z5565,Z663,Z663⟩,⟨(R Z1657 u128 128),Z6708,(R Z1657 u128 128),(R Z1657 u128 128)⟩,Z2827,(R Z4456 u117 117)⟩,⟨⟨Z859,(R (R (R Z5858 u50 50) u60 60) u117 117),Z859,Z859⟩,⟨(R u104 Z1851 104),Z6823,(R u104 Z1851 104),(R u104 Z1851 104)⟩,Z3257,(R (R Z4830 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4864 u12 12) u42 42) u76 76) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z942 u20 20),(R u58 Z5930 58),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1902,Z6865,Z1902,Z1902⟩,Z3357⟩,⟨⟨Z271,Z5235,Z271,Z271⟩,⟨(R u7 Z1141 7),Z6224,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,Z7274,Z2164,Z2164⟩,Z3666⟩,⟨⟨Z472,(R (R (R Z5471 u42 42) u60 60) u91 91),Z472,Z472⟩,⟨(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z6496 u28 28),(R (R (R Z1470 u25 25) u30 30) u61 61),(R (R (R Z1470 u25 25) u30 30) u61 61)⟩,⟨(R u104 Z2498 104),Z7779,(R u104 Z2498 104),(R u104 Z2498 104)⟩,(R Z4116 u60 60)⟩,⟨⟨(R u7 Z722 7),(R Z5643 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1743,Z6748,Z1743,Z1743⟩,Z2876,Z4672⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z4893 u12 12) u50 50) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1017 84),Z6008,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u104 Z1962 104),Z6973,(R u104 Z1962 104),(R u104 Z1962 104)⟩,Z3427⟩,⟨⟨(R u7 Z314 7),(R Z5307 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1177,(R Z6288 u116 116),Z1177,Z1177⟩,⟨Z2279,(R Z7472 u116 116),Z2279,Z2279⟩,Z3795⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),(R (R Z5503 u91 91) u117 117),(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨Z1574,(R (R Z6564 u28 28) u116 116),Z1574,Z1574⟩,⟨Z2620,Z7837,Z2620,Z2620⟩,(R Z4282 u26 26)⟩,⟨⟨(R Z779 u12 12),(R (R Z5703 u60 60) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1763,Z6770,Z1763,Z1763⟩,(R u121 Z2957 121),(R (R Z4748 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4952 u91 91),Z88,Z88⟩,⟨Z1047,Z6072,Z1047,Z1047⟩,⟨(R u71 Z2018 71),Z7065,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3498⟩,⟨⟨(R u71 Z332 71),(R (R Z5381 u26 26) u42 42),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1219 84),Z6352,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2345 u110 110),(R Z7616 u116 116),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3880⟩,⟨⟨Z635,Z5534,Z635,Z635⟩,⟨Z1606,Z6632,Z1606,Z1606⟩,Z2735,(R Z4368 u91 91)⟩,⟨⟨Z811,Z5829,Z811,Z811⟩,⟨Z1820,Z6806,Z1820,Z1820⟩,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z4800 u12 12) u76 76) u91 91)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z5034 u60 60),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1105,Z6148,Z1105,Z1105⟩,⟨(R u104 Z2073 104),Z7179,(R u104 Z2073 104),(R u104 Z2073 104)⟩,Z3589⟩,⟨⟨(R u71 Z368 71),(R Z5426 u91 91),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1322,Z6428,Z1322,Z1322⟩,⟨Z2441,Z7699,Z2441,Z2441⟩,(R (R Z3998 u12 12) u76 76)⟩,⟨⟨Z680,Z5578,Z680,Z680⟩,⟨(R u1 Z1672 1),Z6716,(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2831,Z4468⟩,⟨⟨(R u84 Z894 84),(R (R Z5864 u60 60) u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1862 104),Z6833,(R u104 Z1862 104),(R u104 Z1862 104)⟩,(R Z3261 u128 128),(R (R Z4837 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32363 ok32363)
