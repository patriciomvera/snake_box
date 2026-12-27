import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s33260 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244337) (lf 57349) (lf 57349)) (node (lf 10625756950164884652048) (lf 9150593965840568942644) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 855787295844221098) (lf 1103486372377247766) (lf 855787295844221098) (lf 855787295844221098)) (lf 990912328639266970)) (node (node (lf 81000834017453136398098442) (lf 1026919677798285323) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11745419427) (lf 9150449853951027707962) (lf 11745419427) (lf 11745419427)) (node (lf 5033730115) (lf 108863999754248) (lf 5033730115) (lf 5033730115)) (lf 57731139264581)) (node (node (lf 46732801122323) (lf 1117018060974129252) (lf 46732801122323) (lf 46732801122323)) (node (lf 7449600047) (lf 14631370842) (lf 7449600047) (lf 7449600047)) (node (lf 50033081294923) (lf 972878684648833046) (lf 50033081294923) (lf 50033081294923)) (lf 62129856913489)) (node (node (lf 120407194820755) (lf 837764094462738476) (lf 120407194820755) (lf 120407194820755)) (node (lf 9002857884217955877012) (lf 1035953265466703958) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14295916691) (lf 891817192172601406) (lf 14295916691) (lf 14295916691)) (lf 1810621))) (node (node (node (lf 1597573) (lf 3162443) (lf 1597573) (lf 1597573)) (node (lf 15100813457) (lf 900825490804703286) (lf 15100813457) (lf 15100813457)) (node (lf 1564735) (lf 1103478676735262756) (lf 1564735) (lf 1564735)) (lf 53332690001951)) (node (node (lf 647185) (lf 12482723851) (lf 647185) (lf 647185)) (node (lf 12349391012) (lf 9150611983537613340730) (lf 12349391012) (lf 12349391012)) (node (lf 55531042086981) (lf 7305577262904345001996) (lf 55531042086981) (lf 55531042086981)) (lf 65428391780423)) (node (node (lf 12147925125) (lf 9150395794262824747036) (lf 12147925125) (lf 12147925125)) (node (lf 62126769446929) (lf 8265096220299510841420) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388921869) (lf 1071957876719599642) (lf 44535388921869) (lf 44535388921869)) (lf 974899)) (node (node (lf 15944663597068) (lf 11543429164) (lf 15944663597068) (lf 15944663597068)) (node (lf 135802102669463) (lf 125359358771296) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510330671253) (lf 118759604682840) (lf 121510330671253) (lf 121510330671253)) (lf 3227913))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 12013887651) (lf 8043699250522946633782) (lf 12013887651) (lf 12013887651)) (node (lf 105015911309471) (lf 134701986218032) (lf 105015911309471) (lf 105015911309471)) (lf 53332689952801)) (node (node (lf 927837191354318982) (lf 13690830859) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 1116998268757917760) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 125907571875973) (lf 6272640659568023879692) (lf 125907571875973) (lf 125907571875973)) (lf 66527500755045)) (node (node (lf 100615985488019) (lf 1117002669220626460) (lf 100615985488019) (lf 100615985488019)) (node (lf 132503030833297) (lf 9150621000632472748108) (lf 132503030833297) (lf 132503030833297)) (node (lf 5436465223) (lf 1071944679627030560) (lf 5436465223) (lf 5436465223)) (lf 2040053)) (node (node (lf 8117414157133615939732) (lf 8855256909476329340980) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12416639157) (lf 134700240912392) (lf 12416639157) (lf 12416639157)) (node (lf 53332287348821) (lf 1071975465952673872) (lf 53332287348821) (lf 53332287348821)) (lf 3227925))) (node (node (node (lf 1368199) (lf 1116978478555529244) (lf 1368199) (lf 1368199)) (node (lf 11611185285) (lf 12214517814) (lf 11611185285) (lf 11611185285)) (node (lf 106115691389089) (lf 134703731048522) (lf 106115691389089) (lf 106115691389089)) (lf 1153045214564909216)) (node (node (lf 1204243) (lf 136347495612427) (lf 1204243) (lf 1204243)) (node (lf 103915728511117) (lf 13691846732) (lf 103915728511117) (lf 103915728511117)) (node (lf 113812943986883) (lf 8191210129628363997196) (lf 113812943986883) (lf 113812943986883)) (lf 62129856897071)) (node (node (lf 118759605141654) (lf 8855464061865049227292) (lf 118759605141654) (lf 118759605141654)) (node (lf 12282388643) (lf 8855464092651374805076) (lf 12282388643) (lf 12282388643)) (node (lf 53331750412365) (lf 1071957877524906022) (lf 53331750412365) (lf 53331750412365)) (lf 66528373178456)) (node (node (lf 10805829783) (lf 8855355988668131672116) (lf 10805829783) (lf 10805829783)) (node (lf 16711688377) (lf 1103463281961631756) (lf 16711688377) (lf 16711688377)) (lf 1117015867454554312) (lf 3277089)))) (node (node (node (node (lf 548869) (lf 3244351) (lf 548869) (lf 548869)) (node (lf 106113677910173) (lf 9150611980239078457396) (lf 106113677910173) (lf 106113677910173)) (node (lf 855786745484361882) (lf 134702523695130) (lf 855786745484361882) (lf 855786745484361882)) (lf 14832853197)) (node (node (lf 112711552868493) (lf 12080021515) (lf 112711552868493) (lf 112711552868493)) (node (lf 15503581351) (lf 13423296570) (lf 15503581351) (lf 15503581351)) (node (lf 13356277955) (lf 972881979022753800) (lf 13356277955) (lf 13356277955)) (lf 57181383442468)) (node (node (lf 10182836931262867980292) (lf 15436144742) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16040468655) (lf 15034024032) (lf 16040468655) (lf 16040468655)) (node (lf 12175256455500754599946) (lf 828750302701420570) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 62129789796432)) (node (node (lf 981871590655615122) (lf 9150449846254446313516) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638307581975) (lf 1080990361923141718) (lf 34638307581975) (lf 34638307581975)) (node (lf 1744981) (lf 104465953521726) (lf 1744981) (lf 1744981)) (lf 17249018049))) (node (node (node (lf 1335443) (lf 3178833) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 8486367065097252634678) (lf 1335331) (lf 1335331)) (node (lf 35738356211759) (lf 134701181108260) (lf 35738356211759) (lf 35738356211759)) (lf 12913153249393488019486)) (node (node (lf 647215) (lf 12886007872) (lf 647215) (lf 647215)) (node (lf 90067113590792198824411146) (lf 131953878499386) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 11953940565910645915652) (lf 8191020978444014092300) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 127008828350631)) (node (node (lf 117108525670533) (lf 9150404801462079504412) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124835161333678096) (lf 1080976068271849548) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 43985633099788) (lf 855768598575562778) (lf 43985633099788) (lf 43985633099788)) (lf 64877763379250)) (node (node (lf 121506840682651) (lf 123156845821996) (lf 121506840682651) (lf 121506840682651)) (node (lf 105015642742935) (lf 131956428636256) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 8191237178713918963774) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3178765))) (node (node (node (lf 11074117765) (lf 3162479) (lf 11074117765) (lf 11074117765)) (node (lf 55528894275619) (lf 8855355989767643299894) (lf 55528894275619) (lf 55528894275619)) (node (lf 864796144299262110) (lf 134702926594110) (lf 864796144299262110) (lf 864796144299262110)) (lf 53332622835744)) (node (node (lf 3288473613) (lf 1117009264881107028) (lf 3288473613) (lf 3288473613)) (node (lf 24741897609229) (lf 9150593972437638709312) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377182341) (lf 747674510937079820) (lf 125908377182341) (lf 125908377182341)) (lf 1621361844068098150)) (node (node (lf 14563860629) (lf 954848888681562140) (lf 14563860629) (lf 14563860629)) (node (lf 132504104607889) (lf 136353133035596) (lf 132504104607889) (lf 132504104607889)) (node (lf 6375989323) (lf 7969849213937586257956) (lf 6375989323) (lf 6375989323)) (lf 2023543)) (node (node (lf 1302559) (lf 102266661453876) (lf 1302559) (lf 1302559)) (node (lf 136902151184567) (lf 134701583253512) (lf 136902151184567) (lf 136902151184567)) (lf 1549291054346977364) (lf 3227927))) (node (node (node (lf 1188959098322862084) (lf 918828887084204043) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369281669) (lf 8855446061760190873654) (lf 15369281669) (lf 15369281669)) (node (lf 141300197744801) (lf 134705073340496) (lf 141300197744801) (lf 141300197744801)) (lf 6778806307)) (node (node (lf 10134659219) (lf 1026940568519524363) (lf 10134659219) (lf 10134659219)) (node (lf 846771849111306380) (lf 1035944475950366804) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 8486430125394151096454) (lf 7969903243938975268876) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1648379043718479918)) (node (node (lf 50031738740763) (lf 126454307012636) (lf 50031738740763) (lf 50031738740763)) (node (lf 1482805) (lf 9150621005030519259220) (lf 1482805) (lf 1482805)) (node (lf 62127843418129) (lf 8781650069469870669862) (lf 62127843418129) (lf 62127843418129)) (lf 141303956299993)) (node (node (lf 12819095707) (lf 8265096207105371308084) (lf 12819095707) (lf 12819095707)) (node (lf 34638576050203) (lf 134702523580428) (lf 34638576050203) (lf 34638576050203)) (lf 51683154083866) (lf 3211559)))) (node (node (node (node (lf 548875) (lf 3178821) (lf 548875) (lf 548875)) (node (lf 123708011454623) (lf 126455917625396) (lf 123708011454623) (lf 123708011454623)) (node (lf 12685107357) (lf 1103473178908606496) (lf 12685107357) (lf 12685107357)) (lf 15101304989)) (node (node (lf 112711552966797) (lf 1008906378532012043) (lf 112711552966797) (lf 112711552966797)) (node (lf 8486322024707295297670) (lf 8855392020763685584954) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624729795) (lf 5903624713299868942348) (lf 13624729795) (lf 13624729795)) (lf 134155788370116)) (node (node (lf 12147925139) (lf 16107044875) (lf 12147925139) (lf 12147925139)) (node (lf 12819226791) (lf 15302459492) (lf 12819226791) (lf 12819226791)) (node (lf 13758980291) (lf 765696604417376282) (lf 13758980291) (lf 13758980291)) (lf 141303419363505)) (node (node (lf 1286173) (lf 13423181868) (lf 1286173) (lf 1286173)) (node (lf 105015777091763) (lf 16643981398) (lf 105015777091763) (lf 105015777091763)) (node (lf 48933972254741) (lf 999907981276201030) (lf 48933972254741) (lf 48933972254741)) (lf 1157561459784024256))) (node (node (node (lf 1089541) (lf 3293521) (lf 1089541) (lf 1089541)) (node (lf 3422871587) (lf 954873084379824182) (lf 3422871587) (lf 3422871587)) (node (lf 11732417495893935505438) (lf 134701315129382) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 1008928926708908190)) (node (node (lf 1433745) (lf 13422878806) (lf 1433745) (lf 1433745)) (node (lf 11745468587) (lf 9150503900445091135552) (lf 11745468587) (lf 11745468587)) (node (lf 117111747289283) (lf 6493947545257412608012) (lf 117111747289283) (lf 117111747289283)) (lf 135805189808295)) (node (node (lf 1237015) (lf 102265050841116) (lf 1237015) (lf 1237015)) (node (lf 12953460911) (lf 8855446073854818779212) (lf 12953460911) (lf 12953460911)) (node (lf 112713566560397) (lf 792721500716531744) (lf 112713566560397) (lf 112713566560397)) (lf 2007219)) (node (node (lf 121506572230797) (lf 126455380754476) (lf 121506572230797) (lf 121506572230797)) (node (lf 7010591510958326464662) (lf 9150666049822886068324) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 52232775720983) (lf 999903577860980798) (lf 52232775720983) (lf 52232775720983)) (lf 3162383))) (node (node (node (lf 13221798021) (lf 3342703) (lf 13221798021) (lf 13221798021)) (node (lf 10773348927598900822020) (lf 8412670160794827784246) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 35738356162593) (lf 134705074077790) (lf 35738356162593) (lf 35738356162593)) (lf 141302345490649)) (node (node (lf 5435957257) (lf 123154362794070) (lf 5435957257) (lf 5435957257)) (node (lf 24741830492172) (lf 126456722931776) (lf 24741830492172) (lf 24741830492172)) (node (lf 8412670170696942895236) (lf 765688909446594572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040681643)) (node (node (lf 12416458901) (lf 1008892084881113116) (lf 12416458901) (lf 12416458901)) (node (lf 3959857203) (lf 1117009263874195540) (lf 3959857203) (lf 3959857203)) (node (lf 7449862223) (lf 855785095410728998) (lf 7449862223) (lf 7449862223)) (lf 7986798679)) (node (node (lf 6375612447) (lf 109963243077684) (lf 6375612447) (lf 6375612447)) (node (lf 12953526453) (lf 134703328296968) (lf 12953526453) (lf 12953526453)) (lf 15101272277) (lf 3162395))) (node (node (node (lf 221195) (lf 1116987274648551468) (lf 221195) (lf 221195)) (node (lf 8412526040113556504708) (lf 9150611981338590085174) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 7121298999747529801888) (lf 134704670769240) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 15369789635)) (node (node (lf 10403111059) (lf 1080987063388209163) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 123158724870230) (lf 3288719399) (lf 3288719399)) (node (lf 119310502125765) (lf 828750302298767380) (lf 119310502125765) (lf 119310502125765)) (lf 16175194319)) (node (node (lf 85232590957989897477251082) (lf 9150395803058917769260) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 3557064724) (lf 136353669906516) (lf 3557064724) (lf 3557064724)) (node (lf 12396716473473078755344) (lf 909828291610361904) (lf 12396716473473078755344) (lf 12396716473473078755344)) (lf 9445854497302812229816)) (node (node (lf 14966841503) (lf 1008905279020646452) (lf 14966841503) (lf 14966841503)) (node (lf 32438948806682) (lf 1103473178103300116) (lf 32438948806682) (lf 32438948806682)) (lf 121510733373595) (lf 3326247)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677893777) (lf 7084387493895012302902) (lf 106113677893777) (lf 106113677893777)) (node (lf 12685058221) (lf 134700912476192) (lf 12685058221) (lf 12685058221)) (lf 8265136760400524181660)) (node (node (lf 918828892453732493) (lf 12214255627) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 12416589989) (lf 12482953274) (lf 12416589989) (lf 12416589989)) (node (lf 15235375299) (lf 6493920523659648335884) (lf 15235375299) (lf 15235375299)) (lf 1892455)) (node (node (lf 117110136283283) (lf 8855211860285916020764) (lf 117110136283283) (lf 117110136283283)) (node (lf 35737416622125) (lf 1117024662405972080) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698504387) (lf 855785094605422618) (lf 14698504387) (lf 14698504387)) (lf 140753663541424)) (node (node (lf 18143888187405) (lf 8855392013067104190508) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015777091735) (lf 9150666044325327929434) (lf 105015777091735) (lf 105015777091735)) (node (lf 48384216432660) (lf 972888582535184458) (lf 48384216432660) (lf 48384216432660)) (lf 3252619))) (node (node (node (lf 4630585349) (lf 3162463) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 1035937877672640566) (lf 15235063971) (lf 15235063971)) (node (lf 106115691405471) (lf 134701583761450) (lf 106115691405471) (lf 106115691405471)) (lf 122610177917086)) (node (node (lf 1695879) (lf 126457260073062) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 9150539929242110165056) (lf 102816082649251) (lf 102816082649251)) (node (lf 125907840344261) (lf 8781343810401557757964) (lf 125907840344261) (lf 125907840344261)) (lf 1108012517094375590)) (node (node (lf 84023517546408279781031942) (lf 109961632464924) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11879686289) (lf 8855464088253328293964) (lf 11879686289) (lf 11879686289)) (node (lf 990904631520952460) (lf 999900283084193824) (lf 990904631520952460) (lf 990904631520952460)) (lf 1859795)) (node (node (lf 103914386137229) (lf 7822239241346715402292) (lf 103914386137229) (lf 103914386137229)) (node (lf 9076653869361651826838) (lf 136354877866086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 52232641372183) (lf 999907975907491910) (lf 52232641372183) (lf 52232641372183)) (lf 3293455))) (node (node (node (lf 188423) (lf 136348502523915) (lf 188423) (lf 188423)) (node (lf 99517413499043) (lf 116560447045686) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115691421881) (lf 1103503967247908926) (lf 106115691421881) (lf 106115691421881)) (lf 1153045214564942040)) (node (node (lf 10805715085) (lf 126452897726550) (lf 10805715085) (lf 10805715085)) (node (lf 103915460059301) (lf 112163608510540) (lf 103915460059301) (lf 103915460059301)) (node (lf 12027664488512300269574) (lf 972878683977744396) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 15973564586)) (node (node (lf 101165808402580) (lf 1116978477548617756) (lf 101165808402580) (lf 101165808402580)) (node (lf 12550840499) (lf 8855446078252865290324) (lf 12550840499) (lf 12550840499)) (node (lf 14966972615) (lf 101166210482214) (lf 14966972615) (lf 14966972615)) (lf 16712130743)) (node (node (lf 4228112407) (lf 13423247412) (lf 4228112407) (lf 4228112407)) (node (lf 16711622837) (lf 134704670638088) (lf 16711622837) (lf 16711622837)) (lf 136904298930377) (lf 3326235))) (node (node (node (lf 42334217805837) (lf 864790088797028363) (lf 42334217805837) (lf 42334217805837)) (node (lf 10847144907794593103878) (lf 9150666024534118629430) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 9445602264933327044768) (lf 101165136265224) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 15504007331)) (node (node (lf 14161240211) (lf 15033171979) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 136352864600150) (lf 4228243499) (lf 4228243499)) (node (lf 118760746303684) (lf 909808493958610964) (lf 118760746303684) (lf 118760746303684)) (lf 16040911055)) (node (node (lf 120407194837147) (lf 8486322023603420708908) (lf 120407194837147) (lf 120407194837147)) (node (lf 103915996881045) (lf 1026943867054456918) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107619411) (lf 8191210149419573297200) (lf 6107619411) (lf 6107619411)) (lf 2105565)) (node (node (lf 35736342732817) (lf 12080300084) (lf 35736342732817) (lf 35736342732817)) (node (lf 105015911276715) (lf 134700107169812) (lf 105015911276715) (lf 105015911276715)) (lf 120410684874907) (lf 3260715))))) (node (node (node (node (node (lf 90117) (lf 3309873) (lf 90117) (lf 90117)) (node (lf 87046201075363972919820304) (lf 123157382692916) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 855787295844221082) (lf 134700241387542) (lf 855787295844221082) (lf 855787295844221082)) (lf 999919527894007962)) (node (node (lf 95117487743109) (lf 1116991672695062580) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282290339) (lf 1026930678686318650) (lf 12282290339) (lf 12282290339)) (node (lf 5570601027) (lf 118759604551688) (lf 5570601027) (lf 5570601027)) (lf 57731139264549)) (node (node (lf 29139004465157) (lf 15301640203) (lf 29139004465157) (lf 29139004465157)) (node (lf 11879702699) (lf 1035951073020133472) (lf 11879702699) (lf 11879702699)) (node (lf 50032947060803) (lf 999900282413105174) (lf 50032947060803) (lf 50032947060803)) (lf 62129856913457)) (node (node (lf 120409073901723) (lf 9150422824656682041388) (lf 120409073901723) (lf 120409073901723)) (node (lf 9002857885867424645268) (lf 1080989262411497558) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 14698569923) (lf 909831590682116158) (lf 14698569923) (lf 14698569923)) (lf 140753864720572))) (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 15101075617) (lf 864791189785149494) (lf 15101075617) (lf 15101075617)) (node (lf 35738356244535) (lf 1103486373316771876) (lf 35738356244535) (lf 35738356244535)) (lf 52232909938767)) (node (node (lf 253963) (lf 109964048203787) (lf 253963) (lf 253963)) (node (lf 12349472934) (lf 125356808634426) (lf 12349472934) (lf 12349472934)) (node (lf 55531042021381) (lf 7453151215494289850380) (lf 55531042021381) (lf 55531042021381)) (lf 61029808136231)) (node (node (lf 14295408773) (lf 8412535038512355262492) (lf 14295408773) (lf 14295408773)) (node (lf 11215908654132681342992) (lf 8855392030659290234956) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 42336231399437) (lf 7305766421785276301338) (lf 42336231399437) (lf 42336231399437)) (lf 811091)) (node (node (lf 17594132365324) (lf 8265123224305089069100) (lf 17594132365324) (lf 17594132365324)) (node (lf 105015642841255) (lf 8855473106447699329120) (lf 105015642841255) (lf 105015642841255)) (node (lf 9003002018649834406084) (lf 122058139566174) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3260681))) (node (node (node (lf 4630683653) (lf 3228009) (lf 4630683653) (lf 4630683653)) (node (lf 15235113123) (lf 8265060179407863906358) (lf 15235113123) (lf 15235113123)) (node (lf 7084410014100092207262) (lf 1103500667773452336) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 53332287299617)) (node (node (lf 1187857) (lf 116557292945492) (lf 1187857) (lf 1187857)) (node (lf 1417261) (lf 12885606464) (lf 1417261) (lf 1417261)) (node (lf 125908377247941) (lf 828753600296828940) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642343)) (node (node (lf 819742003734659206) (lf 13423050780) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953460881) (lf 126457528238156) (lf 12953460881) (lf 12953460881)) (node (lf 6376005711) (lf 1071944679627227168) (lf 6376005711) (lf 6376005711)) (lf 2007269)) (node (node (lf 8117414157133615939724) (lf 9150404814656219037748) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 136901614297269) (lf 134700912082952) (lf 136901614297269) (lf 136901614297269)) (node (lf 66526426882133) (lf 122052770775120) (lf 66526426882133) (lf 66526426882133)) (lf 3326229))) (node (node (node (lf 1630343) (lf 1116978477548142603) (lf 1630343) (lf 1630343)) (node (lf 15369347237) (lf 119858981978166) (lf 15369347237) (lf 15369347237)) (node (lf 141300197744825) (lf 1103503968053215306) (lf 141300197744825) (lf 141300197744825)) (lf 1153045214430691488)) (node (node (lf 1543675923) (lf 1106006) (lf 1543675923) (lf 1543675923)) (node (lf 103915460010125) (lf 116561655021652) (lf 103915460010125) (lf 103915460010125)) (node (lf 127007083520195) (lf 7453376395475658784780) (lf 127007083520195) (lf 127007083520195)) (lf 1648379043718676558)) (node (node (lf 118759605141652) (lf 9150611967044938924060) (lf 118759605141652) (lf 118759605141652)) (node (lf 12282388627) (lf 9150611997831264501844) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192783) (lf 8191210143922015158310) (lf 62128917192783) (lf 62128917192783)) (lf 8121139304)) (node (node (lf 12819112095) (lf 9150503893848021368884) (lf 12819112095) (lf 12819112095)) (node (lf 2039993) (lf 1103472078054785036) (lf 2039993) (lf 2039993)) (lf 1794139) (lf 3326241)))) (node (node (node (node (lf 155655) (lf 3309887) (lf 155655) (lf 155655)) (node (lf 123705863954589) (lf 125356405981236) (lf 123705863954589) (lf 123705863954589)) (node (lf 12953559227) (lf 1103486372645683226) (lf 12953559227) (lf 12953559227)) (lf 14832853149)) (node (node (lf 95118293049477) (lf 109963377696822) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503646887) (lf 954865381355978810) (lf 15503646887) (lf 15503646887)) (node (lf 13624713411) (lf 999903577189629960) (lf 13624713411) (lf 13624713411)) (lf 55531914428452)) (node (node (lf 10182981046450943836164) (lf 15435874315) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11745452199) (lf 1035953272043389028) (lf 11745452199) (lf 11745452199)) (node (lf 120410416455883) (lf 828753601236353050) (lf 120410416455883) (lf 120410416455883)) (lf 62129789796400)) (node (node (lf 981886983952629915) (lf 954873083708735532) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 65424633159703) (lf 15435874390) (lf 65424633159703) (lf 65424633159703)) (node (lf 48933972369477) (lf 909834889216999492) (lf 48933972369477) (lf 48933972369477)) (lf 17248952545))) (node (node (node (lf 1597587) (lf 3211601) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 8855301946572114755638) (lf 2617548835) (lf 2617548835)) (node (lf 35738356211743) (lf 1103478676869480486) (lf 35738356211743) (lf 35738356211743)) (lf 123710025195727)) (node (node (lf 81605370723245044590002182) (lf 12885426187) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10994466657705893576714) (lf 136351925076026) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713432342723) (lf 666609717644263436) (lf 112713432342723) (lf 112713432342723)) (lf 135805726941383)) (node (node (lf 117110136348821) (lf 100066027552796) (lf 117110136348821) (lf 117110136348821)) (node (lf 11879702701) (lf 13690912844) (lf 11879702701) (lf 11879702701)) (node (lf 42336164282380) (lf 828753601639006240) (lf 42336164282380) (lf 42336164282380)) (lf 2023669)) (node (node (lf 86322065875085) (lf 9150611975841031946284) (lf 86322065875085) (lf 86322065875085)) (node (lf 135802505322663) (lf 136354475212896) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834291348) (lf 8191246185913173721150) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 3195149))) (node (node (node (lf 13221601413) (lf 3244399) (lf 13221601413) (lf 13221601413)) (node (lf 55528894341157) (lf 9150503894947532996662) (lf 55528894341157) (lf 55528894341157)) (node (lf 864796144030826654) (lf 134703329247300) (lf 864796144030826654) (lf 864796144030826654)) (lf 53332220182560)) (node (node (lf 5435957261) (lf 1117009263874179083) (lf 5435957261) (lf 5435957261)) (node (lf 26941055082509) (lf 123158187999296) (lf 26941055082509) (lf 26941055082509)) (node (lf 8412670172896167502018) (lf 8781397853597086302220) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1621361844068098148)) (node (node (lf 12416458903) (lf 8855392004271011168284) (lf 12416458903) (lf 12416458903)) (node (lf 8855301943827497320592) (lf 1008922871206690900) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 7449731147) (lf 8191210142822503530532) (lf 7449731147) (lf 7449731147)) (lf 8121147495)) (node (node (lf 2214846491) (lf 9150449850652492824628) (lf 2214846491) (lf 2214846491)) (node (lf 1515703) (lf 134701985955848) (lf 1515703) (lf 1515703)) (lf 1549304248956297302) (lf 3277079))) (node (node (node (lf 145136138895364) (lf 1008900880973791243) (lf 145136138895364) (lf 145136138895364)) (node (lf 99517413499013) (lf 9150593966940080570422) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171377) (lf 16442523728) (lf 106115557171377) (lf 106115557171377)) (lf 6913024035)) (node (node (lf 10403094675) (lf 1117012562409111563) (lf 10403094675) (lf 10403094675)) (node (lf 846773498580074636) (lf 1080980472224153684) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1035937878814244998) (lf 909804097522712588) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 13503521126143398363182)) (node (node (lf 50031738707987) (lf 9150666010240467468316) (lf 50031738707987) (lf 50031738707987)) (node (lf 3557179428) (lf 126458065109076) (lf 3557179428) (lf 3557179428)) (node (lf 12396644407632502292496) (lf 909828291207708714) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 141303956054201)) (node (node (lf 14966579355) (lf 8855392017465150701620) (lf 14966579355) (lf 14966579355)) (node (lf 34088820293674) (lf 134699570298892) (lf 34088820293674) (lf 34088820293674)) (lf 50033282596890) (lf 3227943)))) (node (node (node (node (lf 286739) (lf 3195205) (lf 286739) (lf 286739)) (node (lf 10805813393) (lf 9150666023434607001652) (lf 10805813393) (lf 10805813393)) (node (lf 12953559221) (lf 1103478676466827296) (lf 12953559221) (lf 12953559221)) (lf 14832804045)) (node (node (lf 774704907479523460) (lf 1026920777309929483) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11879637157) (lf 9150539925943575281722) (lf 11879637157) (lf 11879637157)) (node (lf 14161600707) (lf 6051198665889813790732) (lf 14161600707) (lf 14161600707)) (lf 134155788370084)) (node (node (lf 14295408787) (lf 16643981319) (lf 14295408787) (lf 14295408787)) (node (lf 16040452263) (lf 1080990367828803686) (lf 16040452263) (lf 16040452263)) (node (lf 14698520779) (lf 7969759136447480545306) (lf 14698520779) (lf 14698520779)) (lf 17181843694)) (node (node (lf 18143888236565) (lf 9150503889449974857772) (lf 18143888236565) (lf 18143888236565)) (node (lf 101717107957927) (lf 123159932829786) (lf 101717107957927) (lf 101717107957927)) (node (lf 48384216547396) (lf 108864000032838) (lf 48384216547396) (lf 48384216547396)) (lf 3162371))) (node (node (node (lf 872488965) (lf 3342673) (lf 872488965) (lf 872488965)) (node (lf 11208532131) (lf 109963377295414) (lf 11208532131) (lf 11208532131)) (node (lf 11732412989545260630046) (lf 1103503965637296166) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 123160269373598)) (node (node (lf 1695889) (lf 119860190306394) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 954868679890862144) (lf 102815948431523) (lf 102815948431523)) (node (lf 125907840311491) (lf 828747003226963980) (lf 125907840311491) (lf 125907840311491)) (lf 1108016365720846534)) (node (node (lf 47832447049751) (lf 9150449837458353291292) (lf 47832447049751) (lf 47832447049751)) (node (lf 16174686383) (lf 9150593979034708475980) (lf 16174686383) (lf 16174686383)) (node (lf 120960038027460) (lf 792721502327144480) (lf 120960038027460) (lf 120960038027460)) (lf 2023651)) (node (node (lf 88521223348365) (lf 9150666019036560490540) (lf 88521223348365) (lf 88521223348365)) (node (lf 9076653869361651925158) (lf 131956697071716) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 65426915254343) (lf 972885277557784644) (lf 65426915254343) (lf 65426915254343)) (lf 3211535))) (node (node (node (lf 882795696851353733) (lf 3252619) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11611185315) (lf 8486457137089800208438) (lf 11611185315) (lf 11611185315)) (node (lf 4362584112) (lf 16443179112) (lf 4362584112) (lf 4362584112)) (lf 123710025179297)) (node (node (lf 3288604689) (lf 123151745466379) (lf 3288604689) (lf 3288604689)) (node (lf 26391299260428) (lf 131954281152576) (lf 26391299260428) (lf 26391299260428)) (node (lf 8412670172895966150788) (lf 882806691430170636) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15235375275)) (node (node (lf 14563942549) (lf 1026906483659030556) (lf 14563942549) (lf 14563942549)) (node (lf 3557187619) (lf 14227783764) (lf 3557187619) (lf 3557187619)) (node (lf 13893198023) (lf 882806693175001126) (lf 13893198023) (lf 13893198023)) (lf 7986798647)) (node (node (lf 2080595991) (lf 1035937877538422836) (lf 2080595991) (lf 2080595991)) (node (lf 12953526453) (lf 134703462531080) (lf 12953526453) (lf 12953526453)) (lf 136903762026697) (lf 3195163))) (node (node (node (lf 352267) (lf 11543085067) (lf 352267) (lf 352267)) (node (lf 1368103) (lf 125356540198966) (lf 1368103) (lf 1368103)) (node (lf 9445602264933595545776) (lf 134705073422430) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 15369789603)) (node (node (lf 12013723795) (lf 1117015861950873696) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 125357748158550) (lf 4228259887) (lf 4228259887)) (node (lf 118760746303684) (lf 828753600833699860) (lf 118760746303684) (lf 118760746303684)) (lf 16175194287)) (node (node (lf 85232590957989897410068490) (lf 819749695953223724) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 103915996995749) (lf 1035947767908483158) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728595) (lf 972878686393663536) (lf 1728595) (lf 1728595)) (lf 1121531563521802424)) (node (node (lf 8191210140627843104918) (lf 1026919677798563892) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 105016045559979) (lf 1103475377126588436) (lf 105016045559979) (lf 105016045559979)) (lf 122610245066955) (lf 3162411)))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 1106053) (lf 1106053)) (node (lf 123705863938193) (lf 7822257256844736544822) (lf 123705863938193) (lf 123705863938193)) (node (lf 12685058205) (lf 1103503965234642976) (lf 12685058205) (lf 12685058205)) (lf 1826911)) (node (node (lf 918828892453707908) (lf 864793387331960843) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 101166882275492) (lf 8486511182484352008250) (lf 101166882275492) (lf 101166882275492)) (node (lf 8338874188302428700867) (lf 828743704692031500) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029942616135)) (node (node (lf 10537312389) (lf 9150359765465805717532) (lf 10537312389) (lf 10537312389)) (node (lf 62126769446959) (lf 16107765872) (lf 62126769446959) (lf 62126769446959)) (node (lf 981897982156300482) (lf 909828290133966874) (lf 981897982156300482) (lf 981897982156300482)) (lf 17181843632)) (node (node (lf 144131132739452940) (lf 9150539918246993887276) (lf 144131132739452940) (lf 144131132739452940)) (node (lf 135802505339063) (lf 131956025983066) (lf 135802505339063) (lf 135802505339063)) (node (lf 119311307530437) (lf 999910180299456586) (lf 119311307530437) (lf 119311307530437)) (lf 3318163))) (node (node (node (lf 1409392645) (lf 3244383) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 1117002670965456950) (lf 11476983971) (lf 11476983971)) (node (lf 106115691372719) (lf 134702523875376) (lf 106115691372719) (lf 106115691372719)) (lf 1843297)) (node (node (lf 1433759) (lf 131954818211952) (lf 1433759) (lf 1433759)) (node (lf 11745452195) (lf 116561118134336) (lf 11745452195) (lf 11745452195)) (node (lf 112713432342661) (lf 828750301761896460) (lf 112713432342661) (lf 112713432342661)) (lf 1108016365720617126)) (node (node (lf 10671546515) (lf 1008916278163537948) (lf 10671546515) (lf 10671546515)) (node (lf 16174686381) (lf 9150611993433217990732) (lf 16174686381) (lf 16174686381)) (node (lf 120960037978252) (lf 101165808025632) (lf 120960037978252) (lf 120960037978252)) (lf 1859763)) (node (node (lf 121506572181645) (lf 819754093999734836) (lf 121506572181645) (lf 121506572181645)) (node (lf 9076653868811560468630) (lf 136355548954736) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 4353854988144777773126) (lf 8781650087062056714310) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3326223))) (node (node (node (lf 319495) (lf 810733698323546123) (lf 319495) (lf 319495)) (node (lf 125905692565667) (lf 1026920777310191670) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115691421873) (lf 134703462613062) (lf 106115691421873) (lf 106115691421873)) (lf 1013431976714764448)) (node (node (lf 11879456909) (lf 131948912230411) (lf 11879456909) (lf 11879456909)) (node (lf 95119232770189) (lf 981896882375311436) (lf 95119232770189) (lf 95119232770189)) (node (lf 12027736546106338197510) (lf 999900281742016524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 15168258218)) (node (node (lf 118757994446996) (lf 10469687324) (lf 118757994446996) (lf 118757994446996)) (node (lf 12148170915) (lf 9150593983432754987092) (lf 12148170915) (lf 12148170915)) (node (lf 16040714439) (lf 972878685722574886) (lf 16040714439) (lf 16040714439)) (lf 16577781943)) (node (node (lf 6375596055) (lf 7822338320538517733428) (lf 6375596055) (lf 6375596055)) (node (lf 16711622837) (lf 134705073340424) (lf 16711622837) (lf 16711622837)) (lf 15101272265) (lf 3178785))) (node (node (node (lf 80999653353768227677749252) (lf 109963243479092) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 10847144912192639614982) (lf 131953610063926) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 9445602263833815416992) (lf 891795194289242120) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1859779)) (node (node (lf 7748434236364146507923) (lf 1035953267681312868) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 1638486) (lf 7449468971) (lf 7449468971)) (node (lf 14497161414) (lf 7305631311597431685142) (lf 14497161414) (lf 14497161414)) (lf 16040911023)) (node (node (lf 102814874558611) (lf 8855256905078282829868) (lf 102814874558611) (lf 102814874558611)) (node (lf 9002857885867424759972) (lf 1035951066443415638) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5839151171) (lf 972874282441506864) (lf 5839151171) (lf 5839151171)) (lf 2105533)) (node (node (lf 53330676293661) (lf 119858847760436) (lf 53330676293661) (lf 53330676293661)) (node (lf 105015911276699) (lf 1103512760522489876) (lf 105015911276699) (lf 105015911276699)) (lf 999920078253867210) (lf 3309867))))) (node (node (node (node (node (lf 155653) (lf 3326257) (lf 155653) (lf 155653)) (node (lf 10625756967207516225552) (lf 8486529193584326639668) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 855787295844155546) (lf 1103500666028621846) (lf 855787295844155546) (lf 855787295844155546)) (lf 15101305051)) (node (node (lf 95118293082253) (lf 1116991671687872523) (lf 95118293082253) (lf 95118293082253)) (node (lf 15503515811) (lf 1080973874214862906) (lf 15503515811) (lf 15503515811)) (node (lf 5033746499) (lf 122058139484168) (lf 5033746499) (lf 5033746499)) (lf 57731139018789)) (node (node (lf 46732801187861) (lf 1080990363466727526) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702695) (lf 1080987069293920352) (lf 11879702695) (lf 11879702695)) (node (lf 99739700883462732043010058) (lf 101165136936982) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 62129856716849)) (node (node (lf 120409073868947) (lf 864785692227010604) (lf 120409073868947) (lf 120409073868947)) (node (lf 1499191) (lf 1117018059967332438) (lf 1499191) (lf 1499191)) (node (lf 14698569875) (lf 972881985465417790) (lf 14698569875) (lf 14698569875)) (lf 17249018097))) (node (node (node (lf 1335431) (lf 3244363) (lf 1335431) (lf 1335431)) (node (lf 123708011454609) (lf 8043645207327418089526) (lf 123708011454609) (lf 123708011454609)) (node (lf 35738356244527) (lf 134701180911652) (lf 35738356244527) (lf 35738356244527)) (lf 105784551419033653416149022)) (node (node (lf 385055) (lf 1008911876090232843) (lf 385055) (lf 385055)) (node (lf 12349472932) (lf 126456320278586) (lf 12349472932) (lf 12349472932)) (node (lf 11953868503918561476612) (lf 666609716033650700) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 131407143526599)) (node (node (lf 14295670933) (lf 8486322014807327686684) (lf 14295670933) (lf 14295670933)) (node (lf 11216124826914795126800) (lf 1008918473160179788) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 44535388872717) (lf 7969849208440028119066) (lf 44535388872717) (lf 44535388872717)) (lf 811059)) (node (node (lf 88521223397525) (lf 119858310889516) (lf 88521223397525) (lf 88521223397525)) (node (lf 105015642841239) (lf 126458870415456) (lf 105015642841239) (lf 105015642841239)) (node (lf 9003002018649834406036) (lf 1071978769453793374) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3293449))) (node (node (node (lf 4630814725) (lf 3309929) (lf 4630814725) (lf 4630814725)) (node (lf 8338730055520019054755) (lf 8412634131997808754742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 864796144299327662) (lf 134701986414640) (lf 864796144299327662) (lf 864796144299327662)) (lf 53332622901328)) (node (node (lf 1140957193) (lf 116554004594699) (lf 1140957193) (lf 1140957193)) (node (lf 26941055131685) (lf 119859653066816) (lf 26941055131685) (lf 26941055131685)) (node (lf 117111747289221) (lf 7305658327697637818380) (lf 117111747289221) (lf 117111747289221)) (lf 66528037642341)) (node (node (lf 10805764245) (lf 7822338307344378200092) (lf 10805764245) (lf 10805764245)) (node (lf 16174817457) (lf 9150666036628746534988) (lf 16174817457) (lf 16174817457)) (node (lf 7449747535) (lf 828753601907441700) (lf 7449747535) (lf 7449747535)) (lf 2007253)) (node (node (lf 8117414155484147122316) (lf 100067638165556) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 12953526455) (lf 134701180551176) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769431) (lf 1071975465952804952) (lf 66526963769431) (lf 66526963769431)) (lf 3162391))) (node (node (node (lf 1188959098322862084) (lf 10469212171) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 12148056197) (lf 8412724203990356328502) (lf 12148056197) (lf 12148056197)) (node (lf 106115691323553) (lf 134703731245130) (lf 106115691323553) (lf 106115691323553)) (lf 6913040483)) (node (node (lf 1812111379) (lf 704523) (lf 1812111379) (lf 1812111379)) (node (lf 846773498580123812) (lf 1008922878186094676) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 127007486189767) (lf 891789699013197836) (lf 127007486189767) (lf 127007486189767)) (lf 1648379043718676526)) (node (node (lf 1269787) (lf 125354795368476) (lf 1269787) (lf 1269787)) (node (lf 12550824099) (lf 125358553464916) (lf 12550824099) (lf 12550824099)) (node (lf 62128917192781) (lf 8191246172719034187814) (lf 62128917192781) (lf 62128917192781)) (lf 8121139288)) (node (node (lf 14966595743) (lf 112162266251316) (lf 14966595743) (lf 14966595743)) (node (lf 1531963) (lf 1103475376589717516) (lf 1531963) (lf 1531963)) (lf 52232909840411) (lf 3195173)))) (node (node (node (node (lf 155659) (lf 3326271) (lf 155659) (lf 155659)) (node (lf 12953329823) (lf 8855473082258443518004) (lf 12953329823) (lf 12953329823)) (node (lf 12685107381) (lf 1103503964831989786) (lf 12685107381) (lf 12685107381)) (lf 15101305045)) (node (node (lf 112710479093893) (lf 100064618528822) (lf 112710479093893) (lf 112710479093893)) (node (lf 127005875298467) (lf 8265096210403906191418) (lf 127005875298467) (lf 127005875298467)) (node (lf 14161584323) (lf 5534689831825006821388) (lf 14161584323) (lf 14161584323)) (lf 57181383196708)) (node (node (lf 10182981059645083369476) (lf 1117024657037197319) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12819226795) (lf 1080989268317175908) (lf 12819226795) (lf 12819226795)) (node (lf 13893214411) (lf 7010510430214329516058) (lf 13893214411) (lf 13893214411)) (lf 62129789599792)) (node (node (lf 981886983818403986) (lf 1008916279237279788) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 531458844581576742) (lf 1117024657037197398) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 48933972369429) (lf 107764488208452) (lf 48933972369429) (lf 48933972369429)) (lf 17248952513))) (node (node (node (lf 1597603) (lf 3244369) (lf 1597603) (lf 1597603)) (node (lf 2885984291) (lf 9150449851752004452406) (lf 2885984291) (lf 2885984291)) (node (lf 34638576148527) (lf 134702523793446) (lf 34638576148527) (lf 34638576148527)) (lf 123710025195679)) (node (node (lf 1187975) (lf 112163608428555) (lf 1187975) (lf 1187975)) (node (lf 10994520702001000833034) (lf 1117002671636545600) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 117111478853827) (lf 8781316788803793485836) (lf 117111478853827) (lf 117111478853827)) (lf 135805726941351)) (node (node (lf 117110136283269) (lf 8855274910680699322396) (lf 117110136283269) (lf 117110136283269)) (node (lf 106114751783085) (lf 119860458373196) (lf 106114751783085) (lf 106114751783085)) (node (lf 43985633050636) (lf 747685504442744864) (lf 43985633050636) (lf 43985633050636)) (lf 2007267)) (node (node (lf 121506572230805) (lf 125355869110316) (lf 121506572230805) (lf 121506572230805)) (node (lf 135802505322647) (lf 9150621013826612281444) (lf 135802505322647) (lf 135802505322647)) (node (lf 48934106587207) (lf 999903577189777470) (lf 48934106587207) (lf 48934106587207)) (lf 3244301))) (node (node (node (lf 11074183301) (lf 3285391) (lf 11074183301) (lf 11074183301)) (node (lf 10773132750418740527108) (lf 112162400469046) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 860289795624386718) (lf 134703463465030) (lf 860289795624386718) (lf 860289795624386718)) (lf 123710025212121)) (node (node (lf 2214731785) (lf 14228185172) (lf 2214731785) (lf 2214731785)) (node (lf 26391299309604) (lf 9150611986836148224064) (lf 26391299309604) (lf 26391299309604)) (node (lf 7822338331541218279556) (lf 828755799320117260) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 16040878283)) (node (node (lf 14563942551) (lf 9150539909450900865052) (lf 14563942551) (lf 14563942551)) (node (lf 1466419) (lf 1035944469373567060) (lf 1466419) (lf 1466419)) (node (lf 6375989319) (lf 828755801064947750) (lf 6375989319) (lf 6375989319)) (lf 8121147479)) (node (node (lf 2214846487) (lf 105565196386356) (lf 2214846487) (lf 2214846487)) (node (lf 16711622839) (lf 16443179016) (lf 16711622839) (lf 16711622839)) (lf 1549304248956297300) (lf 3293463))) (node (node (node (lf 145136608681990) (lf 1026915279751708683) (lf 145136608681990) (lf 145136608681990)) (node (lf 125905692565637) (lf 123157516910646) (lf 125905692565637) (lf 125905692565637)) (node (lf 106115557105825) (lf 134706147213392) (lf 106115557105825) (lf 106115557105825)) (lf 15504023779)) (node (node (lf 12013707411) (lf 14630469643) (lf 12013707411) (lf 12013707411)) (node (lf 1433647) (lf 1117009269243183188) (lf 1433647) (lf 1433647)) (node (lf 1035941177416278150) (lf 1071933684510949388) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 1648378493358686254)) (node (node (lf 85231410240267290920763402) (lf 131951865233436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557179412) (lf 9150666041026793046100) (lf 3557179412) (lf 3557179412)) (node (lf 12396716465226540220432) (lf 101166478917674) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 1153058410315284696)) (node (node (lf 12819095703) (lf 9150539922645040398388) (lf 12819095703) (lf 12819095703)) (node (lf 34088820293658) (lf 1103503963892465676) (lf 34088820293658) (lf 34088820293658)) (lf 122610379350219) (lf 3260711)))) (node (node (node (node (lf 548883) (lf 3342661) (lf 548883) (lf 548883)) (node (lf 12953329821) (lf 131953475846196) (lf 12953329821) (lf 12953329821)) (node (lf 12953559213) (lf 134702523744288) (lf 12953559213) (lf 12953559213)) (lf 14832803997)) (node (node (lf 918820095555379332) (lf 1035927978913873974) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 12416508069) (lf 116560715481146) (lf 12416508069) (lf 12416508069)) (node (lf 15235342531) (lf 6124985642184786214924) (lf 15235342531) (lf 15235342531)) (lf 1099004218327990436)) (node (node (lf 99516339626131) (lf 16644104312) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040583343) (lf 1117019164847833190) (lf 16040583343) (lf 16040583343)) (node (lf 13893198019) (lf 8191120065332397817882) (lf 13893198019) (lf 13893198019)) (lf 140753663541424)) (node (node (lf 18143888236557) (lf 112161729380396) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107957911) (lf 125358956118106) (lf 101717107957911) (lf 101717107957911)) (node (lf 48384216547348) (lf 1071965575314260038) (lf 48384216547348) (lf 48384216547348)) (lf 3187075))) (node (node (node (lf 1409359877) (lf 3178841) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 981894682144096310) (lf 11476967587) (lf 11476967587)) (node (lf 106115691405495) (lf 1103478677137915946) (lf 106115691405495) (lf 106115691405495)) (lf 1008928926708908190)) (node (node (lf 1302663) (lf 123158724870151) (lf 1302663) (lf 1302663)) (node (lf 11611234467) (lf 8265096213702441074752) (lf 11611234467) (lf 11611234467)) (node (lf 125908377182403) (lf 7453178237092054122508) (lf 125908377182403) (lf 125908377182403)) (lf 1108016365720846502)) (node (node (lf 10256632915856606773254) (lf 105563585773596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 132504104607919) (lf 123158993305676) (lf 132504104607919) (lf 132504104607919)) (node (lf 112713499443340) (lf 8781442900588476366880) (lf 112713499443340) (lf 112713499443340)) (lf 2023635)) (node (node (lf 103914654638221) (lf 131952938975276) (lf 103914654638221) (lf 103914654638221)) (node (lf 9076653869361651925142) (lf 136354743648356) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 48934106488855) (lf 909835981749305414) (lf 48934106488855) (lf 48934106488855)) (lf 3244303))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 12148056227) (lf 8855392018564662329398) (lf 12148056227) (lf 12148056227)) (node (lf 4362584096) (lf 134706147819630) (lf 4362584096) (lf 4362584096)) (lf 141302345490593)) (node (node (lf 5436088337) (lf 125353386082390) (lf 5436088337) (lf 5436088337)) (node (lf 97318390292645) (lf 136352327729216) (lf 97318390292645) (lf 97318390292645)) (node (lf 8412670172896167501956) (lf 909828289194442764) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 15973761226)) (node (node (lf 14564139157) (lf 1035913683047989276) (lf 14564139157) (lf 14564139157)) (node (lf 3959873587) (lf 9150566961834990714964) (lf 3959873587) (lf 3959873587)) (node (lf 14966972619) (lf 891813892429758502) (lf 14966972619) (lf 14966972619)) (lf 7986667575)) (node (node (lf 4228112411) (lf 1080973873812209716) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184565) (lf 134703730999304) (lf 136902151184565) (lf 136902151184565)) (lf 14564368585) (lf 3244315))) (node (node (node (lf 614411) (lf 819754091852234763) (lf 614411) (lf 614411)) (node (lf 56628540203047) (lf 8855473083357955145782) (lf 56628540203047) (lf 56628540203047)) (node (lf 9445602264933595545760) (lf 134706147213416) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 1892579)) (node (node (lf 14161207443) (lf 1117015860944044043) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 126457259802710) (lf 7449485359) (lf 7449485359)) (node (lf 118760746303684) (lf 999900282278887444) (lf 118760746303684) (lf 118760746303684)) (lf 132507192058063)) (node (node (lf 87421711769747) (lf 8264961094718503436332) (lf 87421711769747) (lf 87421711769747)) (node (lf 103915996995733) (lf 1117012562409111638) (lf 103915996995733) (lf 103915996995733)) (node (lf 5839167571) (lf 999900284157935664) (lf 5839167571) (lf 5839167571)) (lf 1153058410180837560)) (node (node (lf 1318945) (lf 1080962874132316212) (lf 1318945) (lf 1318945)) (node (lf 105016045559963) (lf 1103478675661520916) (lf 105016045559963) (lf 105016045559963)) (lf 122610245066907) (lf 3195179)))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 1204357) (lf 1204357)) (node (lf 123708011454621) (lf 8855274924974350483510) (lf 123708011454621) (lf 123708011454621)) (node (lf 12684992669) (lf 134700912672800) (lf 12684992669) (lf 12684992669)) (lf 53332690034775)) (node (node (lf 253969) (lf 109963646132282) (lf 253969) (lf 253969)) (node (lf 101166882275492) (lf 9150593969139103825978) (lf 101166882275492) (lf 101166882275492)) (node (lf 1613893) (lf 7010429357724455305228) (lf 1613893) (lf 1613893)) (lf 61029942616103)) (node (node (lf 12147990677) (lf 94568469331996) (lf 12147990677) (lf 12147990677)) (node (lf 35737416605713) (lf 16644636792) (lf 35737416605713) (lf 35737416605713)) (node (lf 1679437) (lf 101165405175834) (lf 1679437) (lf 1679437)) (lf 974947)) (node (node (lf 17594132414484) (lf 116559775957036) (lf 17594132414484) (lf 17594132414484)) (node (lf 101717107859607) (lf 136354072559706) (lf 101717107859607) (lf 101717107859607)) (node (lf 117112149942421) (lf 122058139484240) (lf 117112149942421) (lf 117112149942421)) (lf 3178761))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 12013854883) (lf 13423263798) (lf 12013854883) (lf 12013854883)) (node (lf 106115691372703) (lf 1103490772168654896) (lf 106115691372703) (lf 106115691372703)) (lf 53332690018385)) (node (node (lf 1695903) (lf 136352864723064) (lf 1695903) (lf 1695903)) (node (lf 12550791339) (lf 1008911876090413120) (lf 12550791339) (lf 12550791339)) (node (lf 125908377215173) (lf 8191075021639542636556) (lf 125908377215173) (lf 125908377215173)) (lf 9076870067985174806694)) (node (node (lf 12282159251) (lf 1035937875927810076) (lf 12282159251) (lf 12282159251)) (node (lf 106114751766673) (lf 125358016593996) (lf 106114751766673) (lf 106114751766673)) (node (lf 1695823) (lf 8191210140623480274976) (lf 1695823) (lf 1695823)) (lf 1728691)) (node (node (lf 6936696433977169445004) (lf 8264961099116549947444) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115288719541) (lf 134699569741832) (lf 106115288719541) (lf 106115288719541)) (node (lf 4353827965996922093590) (lf 999910174259544138) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3178773))) (node (node (node (lf 581639) (lf 109961631989771) (lf 581639) (lf 581639)) (node (lf 125906229436579) (lf 1035927976699150390) (lf 125906229436579) (lf 125906229436579)) (node (lf 106115691421857) (lf 1103503967784779846) (lf 106115691421857) (lf 106115691421857)) (lf 9445746397716005191840)) (node (node (lf 11879587985) (lf 136347495612423) (lf 11879587985) (lf 11879587985)) (node (lf 103915460059277) (lf 1026932878649098316) (lf 103915460059277) (lf 103915460059277)) (node (lf 12027736550504854511622) (lf 101164465848332) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 130857051963562)) (node (node (lf 972878685320429716) (lf 119857237147676) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 12148170899) (lf 123159530176596) (lf 12148170899) (lf 12148170899)) (node (lf 16040845519) (lf 999900283486847014) (lf 16040845519) (lf 16040845519)) (lf 136356019617974)) (node (node (lf 6375858207) (lf 918833285802065972) (lf 6375858207) (lf 6375858207)) (node (lf 1581241) (lf 16442523656) (lf 1581241) (lf 1581241)) (lf 16711950553) (lf 3211553))) (node (node (node (lf 81000833945388945089052676) (lf 109963242799115) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 10847144912193109417990) (lf 136351656640566) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1597507) (lf 87966299193352) (lf 1597507) (lf 1597507)) (lf 1859747)) (node (node (lf 1220629) (lf 1080989263955099748) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 1008926176720978010) (lf 4228243495) (lf 4228243495)) (node (lf 14497161412) (lf 828753600967917590) (lf 14497161412) (lf 14497161412)) (lf 1080995317645164718)) (node (node (lf 120407060603027) (lf 9150404810258172526636) (lf 120407060603027) (lf 120407060603027)) (node (lf 9002857885867424759956) (lf 1080987063388209238) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 972874283515314224) (lf 14698586323) (lf 14698586323)) (lf 2007261)) (node (node (lf 53330676293649) (lf 8412724202890844700724) (lf 53330676293649) (lf 53330676293649)) (node (lf 105015911211163) (lf 1103478675795738646) (lf 105015911211163) (lf 105015911211163)) (lf 999920078253867162) (lf 3178801))))) (node (node (node (node (node (lf 286725) (lf 3162431) (lf 286725) (lf 286725)) (node (lf 10805829789) (lf 8855464075059188760628) (lf 10805829789) (lf 10805829789)) (node (lf 846779546229620890) (lf 1103503964563554326) (lf 846779546229620890) (lf 846779546229620890)) (lf 14832853205)) (node (node (lf 112710479126669) (lf 12080701492) (lf 112710479126669) (lf 112710479126669)) (node (lf 12282355879) (lf 1117002671233892410) (lf 12282355879) (lf 12282355879)) (node (lf 5570617411) (lf 12348882952) (lf 5570617411) (lf 5570617411)) (lf 57181383442500)) (node (node (lf 46732801122309) (lf 1117019160485757030) (lf 46732801122309) (lf 46732801122309)) (node (lf 12819243183) (lf 1117015866312949856) (lf 12819243183) (lf 12819243183)) (node (lf 12175202411205714526218) (lf 6272613645666841002010) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 62129454063665)) (node (node (lf 837756402579759250) (lf 8265006130714777223212) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 30239992635415) (lf 15301640278) (lf 30239992635415) (lf 30239992635415)) (node (lf 981901281160872082) (lf 999903583229689918) (lf 981901281160872082) (lf 981901281160872082)) (lf 17249018081))) (node (node (node (lf 1597575) (lf 3342667) (lf 1597575) (lf 1597575)) (node (lf 8265006124671624773776) (lf 8265006136212335362102) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356244511) (lf 1103503965503078436) (lf 35738356244511) (lf 35738356244511)) (lf 12913153249393756454942)) (node (node (lf 647199) (lf 1116998268757737483) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 9150666026733141884986) (lf 1400875) (lf 1400875)) (node (lf 11953940561512599404548) (lf 7969660049559096819724) (lf 11953940561512599404548) (lf 11953940561512599404548)) (lf 131407143526567)) (node (node (lf 99516339626117) (lf 8855256896282189807644) (lf 99516339626117) (lf 99516339626117)) (node (lf 91882494649641645491191824) (lf 1035940071327055948) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 43985633099844) (lf 8191210137324945391642) (lf 43985633099844) (lf 43985633099844)) (lf 679987)) (node (node (lf 88521223397517) (lf 9150593961442522431532) (lf 88521223397517) (lf 88521223397517)) (node (lf 100617327796375) (lf 9150666047623862812768) (lf 100617327796375) (lf 100617327796375)) (node (lf 9002984002601856041108) (lf 130854232637544) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3326217))) (node (node (node (lf 10000375941) (lf 3342697) (lf 10000375941) (lf 10000375941)) (node (lf 1351717) (lf 8486421108292781178934) (lf 1351717) (lf 1351717)) (node (lf 864796144299327646) (lf 1103512762401538096) (lf 864796144299327646) (lf 864796144299327646)) (lf 53332622901280)) (node (node (lf 2214731789) (lf 1008922873824018516) (lf 2214731789) (lf 2214731789)) (node (lf 26941055131661) (lf 8855446067257749012544) (lf 26941055131661) (lf 26941055131661)) (node (lf 125907840311429) (lf 7453232280287582666764) (lf 125907840311429) (lf 125907840311429)) (lf 1621357445551800420)) (node (node (lf 12416376981) (lf 8855355975473992138780) (lf 12416376981) (lf 12416376981)) (node (lf 16174686353) (lf 131955086458956) (lf 16174686353) (lf 16174686353)) (node (lf 5302214727) (lf 999900283352629284) (lf 5302214727) (lf 5302214727)) (lf 2007221)) (node (node (lf 8117414157133615890572) (lf 9150422829054728552500) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12953526455) (lf 134701314785288) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769429) (lf 1071978764487688286) (lf 66526963769429) (lf 66526963769429)) (lf 3211543))) (node (node (node (lf 1188959098322862084) (lf 810742494416699403) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15369412773) (lf 8486511180285328752694) (lf 15369412773) (lf 15369412773)) (node (lf 141300197744817) (lf 134704670638160) (lf 141300197744817) (lf 141300197744817)) (lf 6778806339)) (node (node (lf 1812127763) (lf 1008926169741606923) (lf 1812127763) (lf 1812127763)) (node (lf 846773498580123788) (lf 1026937276695609428) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 927851487757353094) (lf 8781541968785162420236) (lf 927851487757353094) (lf 927851487757353094)) (lf 13503521126143398363182)) (node (node (lf 50031738724379) (lf 9150620974244193681436) (lf 50031738724379) (lf 50031738724379)) (node (lf 12550824083) (lf 8855473099850629562452) (lf 12550824083) (lf 12550824083)) (node (lf 53331750395921) (lf 999890383721447462) (lf 53331750395921) (lf 53331750395921)) (lf 8121024600)) (node (node (lf 10671579287) (lf 954862082821095476) (lf 10671579287) (lf 10671579287)) (node (lf 34638576115739) (lf 1103478675124649996) (lf 34638576115739) (lf 34638576115739)) (lf 51683154083914) (lf 3162407)))) (node (node (node (node (lf 286731) (lf 3350935) (lf 286731) (lf 286731)) (node (lf 15100813471) (lf 9150620987438333214772) (lf 15100813471) (lf 15100813471)) (node (lf 12685107373) (lf 134700510019610) (lf 12685107373) (lf 12685107373)) (lf 15101305037)) (node (node (lf 112711552835717) (lf 100061329932299) (lf 112711552835717) (lf 112711552835717)) (node (lf 127005875364007) (lf 8486457139288823463994) (lf 127005875364007) (lf 127005875364007)) (node (lf 15235326147) (lf 5682263784414951669772) (lf 15235326147) (lf 15235326147)) (lf 125909316706469)) (node (node (lf 10537312403) (lf 1117024658043895920) (lf 10537312403) (lf 10537312403)) (node (lf 16040452267) (lf 1117018065336205412) (lf 16040452267) (lf 16040452267)) (node (lf 120410282221763) (lf 828755800259641370) (lf 120410282221763) (lf 120410282221763)) (lf 62129386946608)) (node (node (lf 981886983952621714) (lf 1117002670294368300) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 531458844581576726) (lf 16107044950) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 46734814781461) (lf 972886383511928902) (lf 46734814781461) (lf 46734814781461)) (lf 17248821441))) (node (node (node (lf 873787397950718084) (lf 3260753) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2886000675) (lf 105565330604086) (lf 2886000675) (lf 2886000675)) (node (lf 96111964126363120197550110) (lf 1103486373450989606) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 123160269373646)) (node (node (lf 1302673) (lf 116561655423060) (lf 1302673) (lf 1302673)) (node (lf 10994520702000933650442) (lf 13423345728) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 125907571876035) (lf 6272586616372495335436) (lf 125907571876035) (lf 125907571876035)) (lf 131407143297191)) (node (node (lf 7822230220957683957892) (lf 9150422815860589019164) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 132503030849709) (lf 8486511192379956658252) (lf 132503030849709) (lf 132503030849709)) (node (lf 121509793849541) (lf 828755800662294560) (lf 121509793849541) (lf 121509793849541)) (lf 2007251)) (node (node (lf 103914386186381) (lf 9150620983040286703660) (lf 103914386186381) (lf 103914386186381)) (node (lf 135801968320663) (lf 126459138850916) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775721031) (lf 8191327250706466537534) (lf 52232775721031) (lf 52232775721031)) (lf 3326221))) (node (node (node (lf 13221666949) (lf 3309935) (lf 13221666949) (lf 13221666949)) (node (lf 10773348923200854310916) (lf 954863182332723254) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1581121) (lf 16443179088) (lf 1581121) (lf 1581121)) (lf 123710025212065)) (node (node (lf 3288473609) (lf 14227767307) (lf 3288473609) (lf 3288473609)) (node (lf 26391299309580) (lf 125357211287616) (lf 26391299309580) (lf 26391299309580)) (node (lf 8412634141899923931268) (lf 7305676342096147333132) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 16040878251)) (node (node (lf 14564139159) (lf 116558702215196) (lf 14564139159) (lf 14564139159)) (node (lf 3691421747) (lf 1080980466318360660) (lf 3691421747) (lf 3691421747)) (node (lf 7449731143) (lf 828759099599880230) (lf 7449731143) (lf 7449731143)) (lf 8121147447)) (node (node (lf 4228128799) (lf 954873084245606452) (lf 4228128799) (lf 4228128799)) (node (lf 16711622839) (lf 134702925594632) (lf 16711622839) (lf 16711622839)) (lf 123709622493385) (lf 3326231))) (node (node (node (lf 106507) (lf 1080958476085461003) (lf 106507) (lf 106507)) (node (lf 125906229436549) (lf 8855464076158700388406) (lf 125906229436549) (lf 125906229436549)) (node (lf 141300197630113) (lf 1103503968992739416) (lf 141300197630113) (lf 141300197630113)) (lf 1876195)) (node (node (lf 14161191059) (lf 1026943867054456843) (lf 14161191059) (lf 14161191059)) (node (lf 3288719403) (lf 14228717652) (lf 3288719403) (lf 3288719403)) (node (lf 1035941177349128326) (lf 828747003763834900) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 16175194343)) (node (node (lf 85232590831888008332066826) (lf 136349911810076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 29140413874196) (lf 131955623329876) (lf 29140413874196) (lf 29140413874196)) (node (lf 12396716473473078771728) (lf 999900283755282474) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1153058410315284664)) (node (node (lf 14966579351) (lf 116560312827956) (lf 14966579351) (lf 14966579351)) (node (lf 34088820228122) (lf 1103464382010146836) (lf 34088820228122) (lf 34088820228122)) (lf 122610379350171) (lf 3309863)))) (node (node (node (node (lf 548899) (lf 3162439) (lf 548899) (lf 548899)) (node (lf 15100813469) (lf 136351522422836) (lf 15100813469) (lf 15100813469)) (node (lf 12953559197) (lf 1103486373048336416) (lf 12953559197) (lf 12953559197)) (lf 14832738461)) (node (node (lf 918828891648401540) (lf 1116992772206690358) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416589991) (lf 1116994970223034426) (lf 12416589991) (lf 12416589991)) (node (lf 14161633475) (lf 6272559594774731063308) (lf 14161633475) (lf 14161633475)) (lf 134155788124324)) (node (node (lf 117108525670547) (lf 16643981323) (lf 117108525670547) (lf 117108525670547)) (node (lf 1450033) (lf 15436677222) (lf 1450033) (lf 1450033)) (node (lf 14698537163) (lf 828759098794573850) (lf 14698537163) (lf 14698537163)) (lf 16175186096)) (node (node (lf 15944730714125) (lf 954857684774584364) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015777091751) (lf 126458467762266) (lf 105015777091751) (lf 105015777091751)) (node (lf 46734747664404) (lf 111063023091786) (lf 46734747664404) (lf 46734747664404)) (lf 3195139))) (node (node (node (lf 2483101701) (lf 3277145) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 1008916279908368438) (lf 12013838499) (lf 12013838499)) (node (lf 106115691405487) (lf 134701583564842) (lf 106115691405487) (lf 106115691405487)) (lf 123160269275294)) (node (node (lf 1433735) (lf 125357748445284) (lf 1433735) (lf 1433735)) (node (lf 12550774955) (lf 8855392024062220468288) (lf 12550774955) (lf 12550774955)) (node (lf 117111747322053) (lf 693631315408535564) (lf 117111747322053) (lf 117111747322053)) (lf 1071983720075411622)) (node (node (lf 10256777031044682629126) (lf 954873082634993692) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953460909) (lf 8486529206778466173004) (lf 12953460909) (lf 12953460909)) (node (lf 120960038027404) (lf 909828290536620064) (lf 120960038027404) (lf 120960038027404)) (lf 2023603)) (node (node (lf 121506840682637) (lf 136350985551916) (lf 121506840682637) (lf 121506840682637)) (node (lf 9076626847213796245654) (lf 131956831289446) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 47834326425623) (lf 8191264204709729747014) (lf 47834326425623) (lf 47834326425623)) (lf 3260687))) (node (node (node (lf 73735) (lf 3219847) (lf 73735) (lf 73735)) (node (lf 15369281699) (lf 9150539923744552026166) (lf 15369281699) (lf 15369281699)) (node (lf 4362469408) (lf 134702925742142) (lf 4362469408) (lf 4362469408)) (lf 141302345441441)) (node (node (lf 5436219409) (lf 125351037157387) (lf 5436219409) (lf 5436219409)) (node (lf 97318390292621) (lf 954875284611039308) (lf 97318390292621) (lf 97318390292621)) (node (lf 1630279) (lf 101164465651724) (lf 1630279) (lf 1630279)) (lf 15973761194)) (node (node (lf 14564139169) (lf 1080949679992782876) (lf 14564139169) (lf 14564139169)) (node (lf 12282405043) (lf 119860995244116) (lf 12282405043) (lf 12282405043)) (node (lf 16040714443) (lf 909828290939273254) (lf 16040714443) (lf 16040714443)) (lf 16712130791)) (node (node (lf 6375596059) (lf 1117002670831239220) (lf 6375596059) (lf 6375596059)) (node (lf 1515701) (lf 16442327048) (lf 1515701) (lf 1515701)) (lf 16711885013) (lf 3277083))) (node (node (node (lf 1155085) (lf 837768490630152203) (lf 1155085) (lf 1155085)) (node (lf 10846928735012479320070) (lf 126456051843126) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 9445602264933595480224) (lf 666609712007053320) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 15504007363)) (node (node (lf 12013756563) (lf 15033491552) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 131954818023510) (lf 3154468903) (lf 3154468903)) (node (lf 13490503876) (lf 8191210134026410508308) (lf 13490503876) (lf 13490503876)) (lf 132507192058031)) (node (node (lf 102815008792731) (lf 8412535047308448284716) (lf 102815008792731) (lf 102815008792731)) (node (lf 99517816152213) (lf 14630469718) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107603027) (lf 101166881767472) (lf 6107603027) (lf 6107603027)) (lf 2105589)) (node (node (lf 53330676293663) (lf 1116991671688151092) (lf 53330676293663) (lf 53330676293663)) (node (lf 103916399583387) (lf 1103486372243030036) (lf 103916399583387) (lf 103916399583387)) (lf 122610245001371) (lf 3244331)))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 1335429) (lf 1335429)) (node (lf 12953329809) (lf 9150422830154240180278) (lf 12953329809) (lf 12953329809)) (node (lf 7084401006900703232156) (lf 1103475378200330276) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 53332690001999)) (node (node (lf 385041) (lf 1116994971229945914) (lf 385041) (lf 385041)) (node (lf 11812520100) (lf 123157785346106) (lf 11812520100) (lf 11812520100)) (node (lf 55531042021443) (lf 7231790286609372577804) (lf 55531042021443) (lf 55531042021443)) (lf 57731273252903)) (node (node (lf 14295474325) (lf 7527082315773431414812) (lf 14295474325) (lf 14295474325)) (node (lf 62126769446957) (lf 954875276960628812) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535388921925) (lf 999900282681540634) (lf 44535388921925) (lf 44535388921925)) (lf 974931)) (node (node (lf 17594132414476) (lf 1080958476085805100) (lf 17594132414476) (lf 17594132414476)) (node (lf 135802102669479) (lf 9150612004428334268512) (lf 135802102669479) (lf 135802102669479)) (node (lf 119311307415701) (lf 999917876880851032) (lf 119311307415701) (lf 119311307415701)) (lf 3211529))) (node (node (node (lf 4630618117) (lf 3342687) (lf 4630618117) (lf 4630618117)) (node (lf 15235080355) (lf 918834385313693750) (lf 15235080355) (lf 15235080355)) (node (lf 105015911309487) (lf 1103492971191943216) (lf 105015911309487) (lf 105015911309487)) (lf 53332690018337)) (node (node (lf 1695919) (lf 1638535) (lf 1695919) (lf 1695919)) (node (lf 12550758563) (lf 1080969471202082880) (lf 12550758563) (lf 12550758563)) (node (lf 117111478853765) (lf 738667311682322444) (lf 117111478853765) (lf 117111478853765)) (lf 62129454243941)) (node (node (lf 12282224791) (lf 1080973872201596956) (lf 12282224791) (lf 12282224791)) (node (lf 132504104607917) (lf 8855473095452583051340) (lf 132504104607917) (lf 132504104607917)) (node (lf 5436465227) (lf 87967910199328) (lf 5436465227) (lf 5436465227)) (lf 1108019663920054450)) (node (node (lf 8117288054694580748428) (lf 8486322028001467220020) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12416639157) (lf 134700106678280) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 118754235842640) (lf 1777753) (lf 1777753)) (lf 3195157))) (node (node (node (lf 1237127) (lf 85770967367708) (lf 1237127) (lf 1237127)) (node (lf 12148121765) (lf 1080963973643943990) (lf 12148121765) (lf 12148121765)) (node (lf 106115691389105) (lf 134703462809670) (lf 106115691389105) (lf 106115691389105)) (lf 1153045214564941984)) (node (node (lf 96767761850508) (lf 136348502523990) (lf 96767761850508) (lf 96767761850508)) (node (lf 97318390243469) (lf 1117004871196672076) (lf 97318390243469) (lf 97318390243469)) (node (lf 98531217821735768159698950) (lf 7969849200743446724620) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1957999)) (node (node (lf 118759605059732) (lf 9150593952646429409308) (lf 118759605059732) (lf 118759605059732)) (node (lf 12550856883) (lf 8486529211176512684116) (lf 12550856883) (lf 12550856883)) (node (lf 1071978770998051014) (lf 101166210678822) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2039929)) (node (node (lf 10805829787) (lf 8486421107193269551156) (lf 10805829787) (lf 10805829787)) (node (lf 16711688377) (lf 134706147213320) (lf 16711688377) (lf 16711688377)) (lf 16711885001) (lf 3244321))) (node (node (node (lf 81000834017446539126980612) (lf 98965106901044) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 88859811120685952352403462) (lf 900825491073138746) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4765294659) (lf 101166210138120) (lf 4765294659) (lf 4765294659)) (lf 1876069)) (node (node (lf 29139004465171) (lf 1080989262411497483) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449468967) (lf 1026940575230492762) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 909828289865531414) (lf 1663051) (lf 1663051)) (lf 1974385)) (node (node (lf 120409073885339) (lf 100067101294636) (lf 120409073885339) (lf 120409073885339)) (node (lf 9002839869819446395028) (lf 15033172054) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14295916739) (lf 8781623053369664536624) (lf 14295916739) (lf 14295916739)) (lf 2007229)) (node (node (lf 10625612834976808796176) (lf 8855446060660679245876) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 102816351084699) (lf 134702523662358) (lf 102816351084699) (lf 102816351084699)) (lf 999920078253801626) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p33260 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8642687e08033215c00c47e590ae204a3cbc8570fc900663cb80188f271e4c00c4065819a015c0324e5180b63942733c0e700b2399a784c1cb1e1138be2068e2e8eeb1d043ba4dff8e8237fa700c7411c011a4e3a1869286ff1d1c1bf43818e8e0e026efc0611bbd0a4603082908b4b1d142d244e980c613a20a1c05f02851a5e3a186968d2b1d0c34a45ab8e8a16aa2d3c7450b4d168e3a285a28b531d142d4437d8e8e0df21c1c74707050dee3a3837a8edf1d043b747738e821dca3b8c7410ee113ae03184ea89db018c2764e138e8e384a706c4911c19373e0308dce8fe71fcc15540659d620192784c07101ca064c0b6406d8c8601b2783c67b005d06fe3c5871a837b06fc3c081bc9e0b0bcc0698451064513be03184ee9e07194c780c1e50c6d202e41e880a88f31de43c0847288e311e43bd847099ff355c1c48cfe904f203c41347d190aa1f4277fc06f01920b2c01e807a9dfb00ac2694efb86a21ca277cc1e101813bde01684d28feb04f407d47b78fea0aba13cc05b04f102ae3db80aa9deb176c3314ef38ab60302778c33101813bbe19980c09ddb1c142b64eeb902e1e72774c05700c93b9e3ce8ec29dcb12ac27b4ea39d460812771c4850a1139c673880aa9ca30bdc728482390ae208a3d8c303018101a602b80ab0f6221543ce8069000e394a770c341018139de025809480cf015c0334819815639dc09b47b581561ec43da885510a61e7440c806780ce1362036c06d1d12081276dc1d500e23b6a76fc63b0add3b761c487ee9db7039c1c48e869db300cc03f4ed7819e151c3cc4ed58a7e015c24284da9da7015c26d4ed1905215b23f6c7ed0155019e00480668f771eec0554ecf8096024a766c057026d37b63208dec9d971e84416479980ae1e62764c7b10155394e72982789cbf0e2472f4ebf80ae3afa763c7a110013b160668ec380ae01b2760c63b04dd3afe01b80649d7b015c7344ebb88a20ca275cc6410add397e17e87ef80ae39ec41e87ef04ee004c0038e5e9cf7015c3d287cd1cf539c6738827c9cc700640558e630f2d1fee41e87fa9d6f07b41d9481f901e207a3d9c7b3015537b6055856f1bda1ec275ac3090e253ace01a8057019a064c03387bf02113ac674481fe9d5f015c062807b00ce3ab63d087ac9d5715e430e85e89d5318745d04ea783d23a961838448855301cc1544ea38f921f7a750c833101e1eba741c0db05be3a0a74fc2230cc51ee63dc80aa9c430d441b647f38fe638841914e9d87960eca74dc1e908993a661ee84729d2f1b043b14e9588f639be06c8e6e8f7f1efc42b879e9d270d441f64e91815e3922747c35106d53a3615587f58156398c3fa4e8b90aa1fca3f5c8530fd53a263ef87a190a61e82743c059015639dc09c4e85817a113273cc7f51cf20c923d5c8570f55393672683249d0701240494e7d80e6016c1178e7d05561fa473ac8570fe939c673a87ea8fcf016c73e479b8096025a3cac7e70fde1e543cd879d103a39c2740c7b501551e6605587b10f6a1e543cc879d103239c673880689cff214c40c4e7d845e09e273dc065000a04d273cc8570ffd39ce73980aa8f93214c3e44e778f9239d642987b49ce71edc70a813490071e6c4014e718012136a737c1b31c911f1642a87c49cdb016401b8e6b819a39a60328e4b8156392c3ce47d7909a1f5a72dce5b0fcd399e0e981349ccb21543f347d390ae1f4a40bc855102d398e42b87b29cc311942244e578fb608023f6ce570f711f2e3e5884d0fd9397e09a80651cbb1f1472dc8550f391f763ee8e5990ae1efa72bc2771cab1e6c3f74e538fde02ac3cd87b89ca308bc13b4e4f81e2063a726c0ab0ffa392e42a87b09c93011c04944478ab218e2222c44701761112723c3450e3539163a284b70c26168a11ec23d047e1cfa721c0870a7538ee3a38e3a9c830c5c2294e3f8b8a1d9271ec5750b2938ee1ab837c9c731d043c2876e9c6f1d041e787729c6b383c0174e338af217a2718c1fb08a938be3a28359024a0df23b6c7410ed938b610e8662866b0d2419a80c09c57105c3c14e29861a0b02713c6090a2614ca348c7430d2138962ba85929c47007401584cc85b308d416c82c0967f15647014633892218ca59cc74707a2104c1bd4b37966e2ce435f86c516812ce65a286c1167d2cde59d8b390d862cda3bac7870ee9388642a87fc9c3f103c2034e1d815e02cc3184e1b8ab207bc318480790aa201a70cc4150f05139e03184e68003002400280010a8216d426c81371c2f206c70ac84d0f95384e206835906f5384605c802e9c1f08dc11c873e9c1b018c2a984e69c171c4c38d83091c1315740604e0781de161a702c60f0a6d380e0f286309c031e243ba4dff8eae1dca6fec02b091a123c09783770e7d20e642a88389bf7183c29d4df9815a02d411345d98bb21dd26fbc7410ee937d605d82269be711b46f8c0dd069537be2b588171bdb21544144deb822209640174de986121bf2319c5530a3518be3a382670d2d09be31980bd0c5d0976137825d005d379e20e87829bcb185c3c14de384760b026f0c60f0f05377e3578dce9bbb03e40c44ddb9bb62d642e18b7c9bb717142e38b4e9bb31d3c3b24dd78afe16040174dd58eca374e390836a9ba30d5421183ea9b9f08ec18582909b9b18746e5c5790bcd372651985c5146d) (ReplayFast.packedGroup 6 0x148428f8c9ea1230c7c2294fad9f5a1362847c0d9194942362a08fad09b9422e01990898a4201f2843c6af052105b60e980e702d94216765856c9e53010c7945083861a03023dfc5910f7e3ba2840c0e301ce323a3dfc7bf0215206602c8818a0ff0144017507d8cee41ee3ad873ea0f30cf420a808905cd41de177822d058a0aaa83ac54f0d36136a839c705065141c60f380f1028540e62a99038a0df0d5c20d837ca0db07a41fe830d088541ae1fe8e28a0d301e4296506788420a9c200506581b6025a831c43506be1002830c6170122071a82fc55d1bd1417628f8644a0b717743ba50598446183433150578a32180a82ac5750b821652829c6650e5141463328688a09f0cdc23d504d87be3802825c11d06f9412612f837aa08f04941e9837ca08b1e243c150438c1a1e0a820c60d0b4540fe0758186a07b0c34225503b8afa168a81cc49109d140de3c28782a06b092c16844d58e4a1a2a265c4cb00421352819c04b0a6240c624584cca05f181c2be85a4a05b15f42d4502b80de01cc7f1502982fe0712813c26706fd40963c683450e29408e2e38764a043037432c81e51c15407e3c58782a03b1e2c331501b8e721a4c3488051091a133280cc4130f05405e1ab837ea02b130c34a5013856e387a808c61b0bf9403e2e18594a01b19bc36a500b8c12144c2fd50098c1605fc2fe50078ce600ba802c77b0e25400e03880751f89400639383f09fff1e341a2847a9ffb0c342244ffb8b2a3fe638f87649fef1c743434ff5825216a27f9c6730ce200ba7f8c57d0bf53b861ee8470865f0cbc7704fef8b8637627f6c74d0ec93fae10d820b01813fa62df87649fcf04ac1c04fe5823e16927f1c31f059d3f8608281a09fbf170c3b24fdd884211527edc2b70dad3f660aa81c09faf19bc3494fd5856e10027e9c35107e13f4603a806f1f953f3e1e883829f9b1d243b24fcb8aca14a27e4c07100de3f1e0fd819e9f8b15dc2f54e9b861a0ff474d4fc380b6207473f8e551d02003c13c4fc181b203027dfc6090c013ef624484f109cd3eee2428fae9f7315640ef8fa70bea086c3184fb785e611442174fb5819e3ba27d9c6750da93ec630881c69f5f136c7d6ceeb1dd13eae302860f0312007404a4fa983ce03c40c34fa78bea37727d2c7010d361b9a330c5db0cb719843bc865a9f4703dc1ac81869f4338043ba82269f3f11440e780649f3b0f2c0a14f9b83b20e2409a4f9981d6077c0d281869f2f032c01f852500fd3d2e0c3818b01f217ea73cc2c5045a39e2783c79d1dd11fb6038805b05fa07543f64dbd9e961bf26dbc67d1e0d36d66db85430a9a36d26dbcdbd0a8236da355c02b01da03bc27786a58d4a1aac39f4f958c2a1e0a7c9c4b70a653e4624a84930e7d3e3e20d837a8f6f01cc17c83e90f6d3e3672d827899ff33fc6c14f8b9e161332236c46f08da1e0a7c4c5770bcd3e1e30e82009f0b08ac75f8e5b04ed3e0e399876e9f030d5c1bd4f7f8a8621227bec05f03da03027bdc0330a4a3ba47bccead00f93dde33786909ed3112422584111ed13be602f8ef89eeb031479c4f7385f63a027b8c54510913dbe30987829edb0fa417c87d11d163db400982ae9edb0fa40ea816c9ed7112c7b4c35f080d3d9e21c80c09c1307c47044f658dfa19d436d4f638c8615aa7b0c47f09b13d7e37880c09ebb03a40a14f5b9e1613427acc033032a01927abc55d1e4d3d562ac84ee9ea70bc434e8f518e061b9a704c3151c113d3e2ac84ec9e9b19bc36d4f4b8cea1ae27a4cec31d9615aa7a3c6431e8b3b0c74482009e8712247a0c55909cd3cfe2bd87289e7b1f440b74f3b8a4a01f2675c3850885338e671869f19d53ce60198ee89e6f190c1004f3586a20faa799c0b1015e1122171c2e30f053cc623187829e5f12242664f2d805a133a795c35507d9395e4248e569da321247684f298b22042a793c3150df93c9636d866f0cfa09c2791c48909dd3c8616180969e3f0f940b64e0f9c1e09c276bc0cf1dad3c7623f84da9cf30bbc73c82aa9e370c542244f198092036417181b501253c5e01480f306fa09c278ac3e5089e110a789cf0f0f593c463d08ec29e1f1e847744f0d891213423f9c073058a08b43f94f0b891e123439f4ee383ae212276dc0cf006a3b667748e5d1ccd3b5e38285450ad93b4e18a844a9d9b0d3c1b543b98f0a37da1d8c3b10e6e0ee2036c05700d91fce17787f29ca7016c7294e7180b639c26fec04f1bf93b2603a8ed68f2b01743ca4e6d839a39b26f5c1211bd53aee068856a9d73150c75c4eb385e63aea757c0751dc539f617e8eda90af0394759485580de3aba429c1cd1d9921462a08ed2909f01bc76c484d85ee39f22ecc7410bb101ae02b806a82db01c40b6427780b609da03fc06f00fd0aae03982aa82df01c40b7417380e205ca26dc05d09b501ee037807a8a0f01d428344d980ba136226fc05d09bd137602e84dc82e301c40b8427b80b609ea13fc05b04fd09f602d827c8273016409c413780b204da09ac0590269141603a850480fb01bc03e408180de0202157c073055d142603a8508855b01cc156484390a6210a3e0c8530f81212642a8ec88f2721543c9484790aa2122410c8551041203e4078850908b203c423483f901e20fa419c80f106520564078814907b20f44274837907a2112409c84d106d)) (q (ReplayFast.packedGroup 6 0x582822c7412089489e3a68e3ea44b1d344fc5223866e0baa910c105218d487e11a8692a43b170c7f6521b820a403a90cc0510a75485e08290caa42b04142ca5213898e09b434a521192d604145b6520f83be0302906c10506d9482e0828370a413098c34a5207878e0ec2902c2630d2d480e4a0893f8d8a24fa900c2630d2547fe1ee82a2a3fb07ec0ce51fb8b8e170457c51f9820a16628fbc1df044d47d619d871aa3e70ce417551f1983a31cc3208c6aa3df16548f6c72706d947ae3a789c4a3d337644e251e78b8e285a897c0d1225d47960f781429e8f03447a347b783aa1eda036c0d100d93c5e0748f16a3c703448cd51e18d822342033c0d100cd41ce06b9072a15b016c85651df819a0802854c54321514236068908c9f4b153c7d246ab8ab61aaa8b5c03d22d544960eb912496271b045894f3b81963cea851c30721453eae3088faa9ef7032c7bd4eb981aa3ae2759c0d31d6547762a38eaea3a7182c8e951bf8c0e46fa282c53f0a09455e0f59156a2df07ac8c0504b8836412a8aac03b22dd43b630b915487c30f8487650478826411a8edc6bf20a1421e1899086a3b307c4769484f818a213a2ecc7870bb146ce1ac91b28beb07ac2fa42d9861a0b62837c11d20dd3e9e0f58fa69bc70c2c6f151d7809209c28eac6a30f29474e0bf85fea3a305fc8e7c5fd0e7a101a8e6c07100e63f4a8e5c55d23930c3c06051c78ab23ef28e2c11f0b51470e3a68760a383173c32c510b843a442a8dfc17f233146f61af83b2a3770f8c6fb51b983ea0c5c23d51b787c61dba8dac49d09ed437e3ab90dea367103420047b58f6a000c0088faca3633ebc13d51af8e761ae28d6c0cf0f2946ae39e83b6a353397477451a786b2103420151a59eba058a790c2c51e091e567d78794864f20b438282f51d0215bc2b681f70a3a3c84193427f845e09fa8d1c04d025d468630685a4a33f1d443a68bb8a33b036c16f834a96832da42508b40961b1afc3628b1496172c3c5868b0a90ab00cc42a45f581f217d28cdc6430add46662be85fca32f19e401751958b8e1d828c9c78d0e311416240851f0a094646226844b0816101a022c0450d0a129a8abc55522ad0f6e1ed876ea31f19ec28886d4a31b184420e901e847b017c1d783a7047a1cfc24c802ea31708cc1485189856e0b92468c74b0ec5231e46888c70b8a230a468c5c70b862342898c6a32261461e30b81c6a30b184c2d45183834e02528c0c5f703110b661f982d8a2ff0e14836517d83b645ee2dc8136a2f3076c09a517785321a4a8bac1b50f0545ce0ec8e5ea2e3182429b516f8332031c03e516d8e7216a28b5c2cb00fd18a63e7883f0c5145a61178e52a2cf092c1b847e785ee1f9a8b2c72106d9458e40d8e7f1c2a3a040068136a2c319b434946bb8f1a445235bc6bb0e661ada8afc0331cd1457600884dea2b700d477451598a261b528abc5f70c694556048853aa2a7121428250b183a642c28a8c5770b25453e125868c9f5f005c0038faea29b00e477484a722971f943cf51498c1240621e4c7590792436a8a3cebf0f3a09d44244dc780c613ea6ddcec7064936e63f284a49ad30f8c8a28d6700be018c0308d9f1b22340c6ae85b50ee61d5c46c869f1b45359e05c80b50c6d35966dc8d671aca1a6c6b44db99b8e36e434e8dba9b8f1a7c3518dc6a28b177c45f5143816e02d4030805f07621d641db90db06be1122830c41d20c145063058782a27f018402f8357076d44f60318061227719b435c40678f46206c03351398da21b4c3594fb7839e3eda89bc2f11ca51e563ca8278a26b1ce439e8244a267103c201513185fe09e2897c56b1e1f3c3c416512d8df219d4359512b8a6244a6245851aa24f03940cb816e8beb17d40c74de588223792892c5e502e510ce0ee83010865448e02c81db0f71448624c873ea23f02b4245804f005d44762fb863284ff0bdc13f511b809e133c269859f09f5446607a8142a22f06ac81f50638816418a88ac40b0f05444e3a587609c331e3c70c51118eb2443e1e68770a21b1c7c2ca510b8c22197a837c3c120dd442636291078d12441638e8762a207078c84151018e46163c34550ff838607040238096a1fb19b434850fb8cca1a1a818c6930d22014481850f9883a024417350f7895e130401750f587ae057a77ec01d1df943ce2e8902ea1e303f41b750ef84be0e0a876c7890bae1dc2875c4bd09f13e367c68ee8a1d3177482650e784960b32872c3170599438e209837a9eb3072c7ac50e1890a398a86fc3dd21b543762b28644a1b71e243b750d98bba1dc286bc22308f543561118474a1a7128434350d18942164a867c6170a6d33c618b82ce99df33c46778195193543363a78762a1970d3c1b650c98dd620f43dc45038a02140c73150c78b8e3fea862c0fd06d9430e2be8600a18300cc7ddc5471f7542f61aa90bca17f1d3c1c750198e8e406285ec16707d93ab60198ee91d5a213a85dc42308a9413e20a904ea17315dc2ca50b79cba04d285ac24104861cfa859c05b04561e4a858c0e7103142be03a8549109142b617e81dd1d0142ae0908382a15318f431450a781b60b5c04b50a583d20ff40c350a381ba42860f180c0a13f037484ec1e50181426e2ad84eca1330c0c16a9097846a0b02589c6c516252c3636186c1161942562bb85e8a127) (ReplayFast.packedGroup 6 0x14449ca9345227a37a2904c2b70cde1b6c36b85572412146a7b3c4371ecd4fb69f5841d02fe182c8e784051ace382270cc6111c314cde20e8e1f080205dc0bf84370182009c28d933708ce43e29f5c41d010a0cf417353e9a65a2d4a9e1c6c516dd273e9e189cea777085c9dd4e2d8c221e3c71653e78eca4f963a78a7aa7c741c40e04a0d8d821b1450653e182fe18029efc34b05354f7605880af08954f6e10b8662a7b3122427553d787a23ffa9eac7650e9a2caa9e9c30708954e3e9c78760a7a3285497889b4a79f4e941bd53cd8e9a2e3a9e5c0cd1dd14f263b287670e9a1d3c3628a5ea78f128456f53c58bb640729e1d2af14614f064d9824b14254efe2ed84fca77b208c41553bb8f0e18442ee8662a77302cc31c4adb89422b6a97bc57725ed4ede30a85a4a76b489c5c353b3812e070a9d3c615274d465e33b9196a763092c34453598cf24d629d7c4b10b514eb61e292d38f1a4b4a9d5c42125694ea62e285c7132d4e9e125837106d603f439293810b5125f6766897ca74b0954132802ea7471d6c14586772743138c35c539f94f64e7695789b4a737112c18a83110d6d4e662e28b52a72f0f747ff536b86b24daa9cac78d1bc94e4e3a6874f14b54e46750856a8f53141c41087a8a71f1c74344538d854e0b328c3c08d230d4e2e0b281c0a713170494052b78f0a4ada9c3c5650c954e161ec8772a7070f8c3b95381893a1a2a9bfc5df160149ae08f926aa6fb4de42795251a4a217a29bdc4b7267d3bce0318ef2a18718540bf90c2a6f33e442775377894245429bad3490c014dce21091b2a6e3099c1eb8e12a6df0efc1be536d87ae412a9b5c3d320954da61338694a6cf43f458b53658aca2baa9b1d35126c3012c0e2535f9d9a29829aed0f70d214d6e39b876ea07b101c81e84029fb3055c7ec5359850a1ae2592c5c316494d5e1ee8162a6ab171458f53539bb229629a8c1c1038a036404b5233803e00b4266471f8eca1c7c2c9507b8e8619b483d51fb84d21a5a89bc6a3226d2bc657891fb24662bb29a7d34508012bc65728af1160d0576838815ca69b3fb46ec888ca6971d3c3a58a76a693155431b534788064d161b28367005d4d0e3a7874d14454d0608587dd04014ca630a93288ba7174c826533f8c2a047c2ea85aaa5e7047c979533d8b7e16aa95ac75b25694cee35c86b52673156c27353378e863792994c5d726514b5618f92d4a66b16443b353338bbe37fa998c6c311a14cbe1658370a213092c884532d8e9a1d8a995c1a503114ca608f85aaa64f130c34853258b7e191a991c75b0cf21cfa990c04701b6024a8e2c61523894c7e309808d24c94c763a286130d754c6e3a68b76a6331d2c3a68b8aa62f16fc3b053158ef61c62989c73b08014c4607e90caa61f19cc12b869296871d2c5a1530d8ce6096c349530b9c1a1ada984c0791f8d4c1e1af843f08014c16123929708a54c0e2ea8b1ca60317542d252ffa196376407e92fd8b7e169297dc785236d4be63a0835f0eb21cfa95dc31725754bde2bc8b50a5eb15dc5bac57516e9390e30b8e42a5e708540e346818d021ca226ac4d506d546f614591bca5e3092c6ea52ef8b862dfa976c61d170d4bae2e38a64a5d3036404952e78b7e13ea972c72b0e5a1aca971c60f0cb14b862e38a02a5bf1cdc39d86b29ed706247b58404a5bb16e465452db8bbe413296cc3470e354b5622b92d505a5401e34b8693098e401a96bc4211c814b560cc8370a5a70d1423952d18f1a391a967c5c513cd4b360fd84569d6b3ad438d52cb86be4b263ad83b6a58f091c3494af18b862bc2962c5f90e7d4b0e1a380c0a583092c90552bf8f0a4ae295ec37106da1c9c39085970d0a1d8a95dc1f508ad3bbe1a38eeea56f1d6c95b52b98eb24ade1e6876ea56b0a2c74e52b384960daa74bc7531d2d4ac6024809aa55f092c76651d18c1610448e85121892e4482956d16125571adc1498716a5531de438952a78f0a1c4a952c55701814a8e205835f086a100a8dec75b23794a862b98594a53f01e4168529d8092025294dc34f25114a6619d82e4a52f0c5c17252958f1647d2949c2470d2d4a46250928f820a47b2946c1651fc14a2e3a68ac2a513091c1b552878b0a06142fe51eda3da165a942c4a10b314a0e0828ffaa50315d48685209891648227b5c1891ed549fe5628dcd158549f61af8441080149ee70f9279880207a40c45277862a1c5a93ac07100de3f82801c8cf200623b2911c415244549ce6eb85a30b4a122c08b802ea4e31d84937c74d0e9e29824eac6c513a938de3ac8e36a4db02f42254ff58c2613147fa526b8bae1692934c4152089499e2e28dd8a4cb131429d5263861a49860f48448a4bf03f4710525d8b8e1d9a92dc029031d49662e185c716f1495e1a7836ea4ab1b1486652538e821e1c3c152518e4e0daa927c33b05d5493610380c0a4970a2c35b52498f161c4a923c49d21d948f60b38fd2a43f04147104499893248f2121c243243d491625c90fca48712743485241876a48fe0f380f1031148f62458690a2cb45943b141a383f6068a91dc6650d7e1a1a91cc291054148de22083b4a46b0a8c16a82a0a4671714571523183f6191a917c0d71da1486e2ba921aa06f1d0481b522d8ef21c6a915c78b0cbd48a63958782867f1e3419f871aa01f15d480751a5a34a))) (q (q (ReplayFast.packedGroup 6 0x3f944634fcda9263f3448a4d8f80c6017c6c785b91a01524e03180610eae242445f85df07c636846c7869f1ab55246123829ea603035c22b4fe58c2a3f922e9c8f70ba6489c47148d582ce3aaa458c615023e4c02443c8b100c616fc46384f9116212f48f088d48ba7221c2e9948f11be232447b83dd20aa017c07e810502b20854430548fa28a41322e9c9150ba622faa46c6151c55522e1ee8160a9131d6c1df913ea90f1cec39983b6a16700dc8598f06a90b0d54211838c9fab103c7ea5483856e46caa40cfdb056e4c4aa3fc4bd21f923ce46388c90b8223caa23c1f123b21aec226536f88320d5c9b7507385ea41ca6dac61b1b694fb604893eca7fb106c9fe53d788264f5a9f0c60b27c149ae30a926a9f27184c7c9510b8f1e442a8c4c40f231145ae064916aa39f182c8e75163881a511a81dc607207543663ac8787079e4362193c801064d451e02d91468a0701d42814e7380b239ca82cc78f20b13eb602c916290a700e4774406780ce38544298015000a3eb2858c07121614cbe9978456865b0cf419680c0a8fb098c8b0504988324122a3dc691261e43daa3cc4190f05517602784cca823050c1ae837ca49f17448d041758612427a013c027016f106c13383d72825009e01380b7083a0244131924e816f3ddc45f80270c2e02dc24c930f096600bc3c5871b068e1c4c3a19403042e48ac705855d02ea18b4895941087770ed414a83baa64f04f41db52f7850e4982819c42308a522ce39a873701f502de013866f264e02da24cc4c723f502de01388b325a24c3c33786910d26131c12392f7206614346b3945d09320f2c05b545da88205d40608213068e037a6b3c3330de61c5a459c0270c2e4c3c3378691098e12cc459851323a64f842c28d669167009c3378691098612749878af1116612cc26384110c2e51b49a2802f021e05ec20381c50382021c29891030de24032013d337004d50ae33694158eb60a2c99d489d8ce212d43484027913a009c43dc77b0e35009ea15802710f5132626491fa90f7185433786910d2612d4264824704ae517443d9405005e167ca0a547787620a4c34994758e761ccc1da489d86660d1ca1580270cde1a4434984b509921e6c123825728ba4bdc28b947510f721ec747889ca8eb1854a0294410182167c8e7817d03ca06f2a39c7d30f3d51360de907102b151162e18afaa85f1ab439f542d82aa0a8aa15c027288950a61e582a49e5f4584336828b075e09a4797542783e211221d7c75b0d71009e3a184110cde1a44349824704d2095c0138615096a1e0c1d787111ae6018424c83cb054535ce9a2942c893321ec766888a875f1d0ca0180270c2a19bc34884b50d2609a436b900d285602d405c942f0931009e3a194030cde40c43498269004e025c34886db214e03646b983cb06be17841518161075e3e2a6b9c743280619bc818942928e5009e3a1866f20621b6c806830f0de21a443498269099a009ca148d73289a104410981c302ee037c0604d738c16500c2668489004e084ca3a947306be3e2c2f08af104de3684a1380c1068e35cc1d78160a8eb500c1e5947395e2502458e54718afa16040c7542d8c2a375ca16802ea8df077c0c75431a8622b52a36c02f02f64d1aa35c10f0fe951a60f1903ca8cf0d5c83e54658de61b5aa01c4112805518e08f90f2a8c312d42bf85a8a8bf1bbc36b545da5ee50ec24c8235287d50ae15f93451bae5014a20859f2855516e6f1930aa8b31dec0e340538236014a92dd25b0581515e66b8641197518d631a915728ab07c420148b3915e454445954538e6a4cea8e7c17d239d514618183090dad51363378743289a1e0c388944fa0624032a26c411288b51147eb544b86060b02a24c0510d213cee01f8f3aa88f0d641be54458cde40c497b544383d2063aa20c48b005d50fe05f82c0901b1ba4407880ca87b038c09b543b8cde1b5c36d86f10933126428d4db58a9236d2a1cc4970a354ee605793b8a86f04740af5435834e06ac0b154338b7242c2a18caab084629f297bc66f201a1b6c11a940e9acf359c0174b75a5ee2dd45aa417982f217f2a17c61502fe15f431b85fca85b501408b942b882205ec07d814d038150a6377900ca84f05dc2208207027e07caa12c75b24121cfaa11cdd9147950862cc8b70a83f1224a0651e5a3ca0562a0ecaf10ec9506ea07900ca8330edca0bc0f50e7d50560be9350a8271a4c39d837aa82319bc36d8243281f1b6c37982c0822b0454017540d86b60d740175409a6961d92904c361281102de03080b72411502e0f78160a8130d8c01750c1876e43041d9540782fa1802860c30d03da11226ccc8cd0b82238a6b9ccd91ae636646ad8d8f1906032434f90c082eb05d408782070379501630a8dd7005e045c2d254038c22407aa00c1c7038a081c0c753ff8122433a9fec11d07054fee39e83b2a7f3085c32d47b580ba1ed29fbc75d0e7d4fd60f783b0a7e71844929524d81da03bc39f4213842649329f8c1c302a607129f7c1eb03854fb630b8538a66f19bc9005213845e1eda904c05f016a11241d851cf8b0a17f289ed3190ec5386620e866f056e1b5c70c913d02fe182c8e78405062a07c47b4513da4120adc20e809104c60ba270cc66f056e1b5c3a18e1927da48243a182b70cde1b6c36b855727d64cdc39b921321f2) (ReplayFast.packedGroup 6 0x43862a390e0a35f1cdc8d7553f99261a1464f553d8c6e1814300553b832a0802a9cc40b08094ff62b98723270253ba8b6c25f27f9405630984c322da4052a65c02b0b063efca6585faaa6f103c16b8307080e07a40605535805e06149a355338cde00ac15b83671fb63d3470f8557030a146aa98c2b7081e4624a97c2e901b60252339c67304b64052a96c41904be0b9260ec707183954ae18a86d693c7278c4f64a0d84461782503c7770e3528165068a050d86281a4f1c4a113c554a62fb8e02aa4f03440678c40846308ac118836aaa4b08ac13d55238aaa157436a55138e4a0daa973c17f2545303e0358ae39dd636624e8c2b720c525264a48c0f0e821d143a38af115c6274410b81051271303e2df877d0eee1d043a2866315e1254604482ea92934b9c07e85bf02c60f2c0ad8951183a25240c99071181d53ae29884d2929325445ee803500d61e8c3f08951183a2f7407e85bf02c60f2c0ad874529d641c4a898949181e171c0e591deaa431d0c3a08747141204144b1551f85220a6a973c74125ce25443a1874716fe547c2c885c723ce23744708b850202041c34686870492199c00c879f00d62f72a8fc9510e821d145a88c530796433452752e78b7e4b9c27e551b81a2214a973d51b25ce02fc396872b1e460a2437d86b4aa271d043a39512aa3716fca8d551d8efa1ddc32c551b9ad2083ca8bd51709f55466290912eaa2f1df43bb80630cb21564060551584464e5aa32c72d28c9544e4fb87410e8a2d440828958aa17257c0828b5aaa132b9c3628aeaa6af1d0c3a0874516c62db45bcc6bf16d12d9e10a935696a7091c74749f38e861d144f986c30d8a2d7a4f9c7430e8a259e5b086c116cd254e4b386bf12d525464a88741172125462df877d0eee1d043a2874716a6254457889d1020a4f6c49c495181fa2d4c2e385bf0efa1dfc3bb8b7912a6058c0ad83cb20e2070477a895092a71d0c5a985c70e8e5424362925913e6085c0828952aa132df44fa8217020a255a5bccb530b8e16fca89877d0eee2de410b8221041e1964a848e0a96f31d0c5bc88f712a21b04a858b7aaa27171c2df80fd0efa40744a894eba9d6058c0ad83cb20e12d4e3a28b52aa231df43bb9020aa1f05d43895021837e408480e550d81b6071aa85c7771d6a1c4c37a82129ad31df43bb8b4b8442198a4f8c0431ad125463a2874712a227c40828b4aaa131d143a388c310be041443f55078c264112a82cd5f1a0a0e246c452978846374422982a7252d540e04282eaaa031d1420e8f94a9ff092c8834f2d803e3cb20bac55d02e9474e28991d2a9fb15742aa8fb2a8ab07aca2a54fb8e8645d263ec0cf01a6035c63e42038c82080aa7cc057019e0bbc05554f7805a009400f8411269d3b1e7638ebea9eb1d143038782a9e717442d5534181c607349a054e98c0a18440c4549f8c2a527aa2fc04f0b454b1696284069a1319d4a2f4cbba9d2342465d54f181d603bc2fe54ef8c2a16a27c0c3bf1f0153b63778fb2a9d71dfc3be81c0a9d3066465d54e785fa09f29fdc73527f547562a791d4a9cb184c2d554e387be37da65dccbb032632ca684c1971a115386019807aa9bf039c09b54dd81ce05baa6dd3b9018142d685a82c0a9b315542fb9128a9af155489454d5839a0192a69c5e30311534685a8e289d8f3b1c19154cf85fa2122a66c4850a8e136a519c74f0e9a28caa62c01d2989532e0f58186a993014401784b5295532be0398071195d531e34794aa8fe7326464987f3192d531601584ce9d47073475181349b0335541c48d808f5f20543d754c38f0e198a79bc0d51e6d53062a9849109dd52fe00880171ca552f62a886eca977144c7df54b996ca17445d054b7824a0e0aa5ac3c507660edc151843b06863df26ddc0cf1b763ba2a59c313231552c60288ef704e152be10a8417272d52b629f856ca95701441384f8387b2099ca55837b0ef63e0c34954ab8e761a4aa54d40d005e04441be54a7851211328e0c60d0f1647029c7c6c5271d52963059036a947155428d54678e8e519aa50c6750d69527e6eb85a2a93b0a9c79a549b8f0216921dec4130779526628c85fa9d330d143c68e98a92f0f1c10a8470877b0ef47c0549580a25102a49c5e51a1551ce351869d1b2546b617891aca87b077c0c35175836e45d2776c0d71dd939860f18e60946f06ac0c44a35946a28cc6e68a36a4d7035c192856d106620128ccc03501ca064c066816f28e63ba28a2c1db0b6250f27e6c54d1ec137e62a085b51ec136662a3848509b1364607281cb02dd363e31f81d123bd3616078916e8f7f00d43df446983a604da22ec46908ba1e0a6b4c47f0b22129267dc607233123666ad83891b090f86212845281730f8405c48cd848e0a82443c6751fb502e648a914500be02e40af83e107c624521f0c8e3244e23da05cc0b911c60f841f18fed12290f8647b806300be171448a8d6902a216c42d7863f19f502e646688e30ba623dc02f80b90b8a24541f0811f1bf2058205cc8e3017202d431b8d8f110d233647180fd11ee415446648c78e7a100a443c06300be340c6cf85b51b21174e39a88870ba649ac47b8d991f99174e2e98df9110e3f342df805f07c60582443c5d3118e37e447b8fcd122a17142df805f10fe056c44380fd219623643ad888c918f3f3448a87350b7e)) (q (ReplayFast.packedGroup 6 0x37477c553f80c20e9c39f8f0b01ea375c2c354178a7e120428350c98616325c039830519320c4c656805905da035c2a28705219148be382922ea3c732341d48c9ca11b31dc65580c3006e3ba43ce87a5211a200c64c82ef058a0c943838ca4a11b329484685410a8a32843578caca11b03746488ca5018602cc05787c5102e00dc34c807317c2478c650908d10a2563c00a87a30fc254fc05282f905f6327465686a70d5a505c64685b9026a32a41c291d90c6e113cadac63b0409505e1d4814301e6505aa9fc0571cda212464681cb039e323c64e83a920e1478e06e8c91194a02cc01b958f0d32091c3ce87a50f4e399441b88332b6a32543578cad19561c0436391e32a7e3ef465355b5845a0bdc13c4f85994a56d40618c77194a03746488f85192a01cc05980b117c256e465095b7052239b417c8c9d07460eac9bc55b981ba324463b81cd00e6015c65280c3016602bc03385b91d7e32a43ce87a70f42212441995a505f632746568f570dfe3b7e76f8636ab6f00b405984eeab6b14fc2a095b3994653046504f8580e6073417b8f851cda397c1c285430a8a326c64e8ca9195a3c5622f91d885530bbc1628ec71e2a0aa2acbc1d11922565c63b55b1902e560c6ef8dcf19421a6426e4ded8a8637b2ad7c545194956b60f895ab8da254f6a9e8638ab53326c14a8c92ab4f073c1798848ab4b01cc17c8e80a9cf5684a7395a38296326a421c5410a7e150c2a28ca1194632a46568843298156860a78c9a9cb7396c13e54e782c60e7464a8c77070a028429e8be102c60e841ca8399193a32942a08ca11d864de43ce86991cca539aacfcc9b073a325283fcf0b20fd567664d839d1919566e26d95998d3e32aaacbcc9901ae00dc774879d102e55f4656855d0aae32a46518d990b7216bc646814d194d56568478c772b2700dcac75591806e3eea96ece0925b9563e0688ee8ab1b035c383856eab1707dc6555589873a326aac3d379194156160ef8c90ab070e5c64d4e5380b61eec7298827002e14228b4c07322d1560664b906d191d41ce06b82ff23a91b9634e87e70fe2203c381869d05e21b927d2c7030d3a0bc47a9800f20e609e27a9c2f100b64322418c7030d3a029c0e482f1194a07dc65080630aa620c47a98c9d1f4a420cac04f5383ba075465485f7191d20c638186330a3a15b47a9883d10613e9665281f71942154c03183170e060bc41398fa5191e072c0e98c91191a052c1514fa58d3a029c2fb8ca903b607446468c9101e23e948529581992e1f9c839c7f1101e1baa7d2c0b104253e36001800f1f19210e0f2855900c61bec42180c09dbb01d429f8068908707942ac82210c6d20767618c768ffb3b7464641f78ffa41cc34d82f50e0a15040fb881d09b507de38282f50d3615040fb84dd103b207441e86ea83ef1c1417a869b0a8207dc42586ea83ef004438282f501ae1a6c2a0805d10861b247d2880f108e1eec414856f03ee18842e286468ffb1a6c17a87050a821ff442386eaaafb326417a80d723aa3254abe957f852a326aabecc9919561a6c382854101ae324c01b8ee9211a1e943d3883710661b24913856eaaf715046525579aaf2052c6485579839641c46475577a2623282abac70119490fce1f9841d1c5155ce20e8085038d54b608f903e9a5f19046974cef867654b265dccbb19dd558e35794c12ac555c65688aa5084629daab7ca73159e108c551556da3160a92ab5cabb1596171c56a5569936e4ea69d489a8aacf03340ff4e1f881e387aab2cbcb08a22f3a55ccab9126604144e541798c1605e2ab1c6af0ab613bc24a86daaac3185c2994cf9aac233e42918ca4aac3149428f8ca29e1f034478794ac847f00b411f869309a52eb65a08baca33715048cd555f81c639caaaec1b32ab1556e02884d29d5b03147565559808e04baa75c04b0e861d14a755557809e04baa75c48b29d552b628f94ac9def1d0c3a2801f1ded3e1e0e98e150fae1f8409b8f8702dd55560688f0f0add554e0f480fa9d433a842b654e38306469aa50c6ef2941530e40c8fad288f005426c4e1f9c3e07a420053f3841e196a8ddc20f0cb940ce39d86cf23213d3e12391889a5303dc0c34a9594b22a542118aba9a1b2a64530842315851db63c291ba8bdb1bcc38a446b8f0a17b4a7187850e8211ac3c1871b0e261bbc2f68df70eda0a5c3ac87371e9e1bc48ec90330c0a4fcc31c81eb28aa2abc58b8a3d1512250c580842302ce343469450338f0a11ac2f6876d0eb21cdc38986f10e360c5c31b9455206511ae45f87850e261bc475a871b0bda1db484f8df70eb21cdc39a83170e821e0423594c3288e09bc31b81eb0c021b442049033947a2abc8198a888bdb17742f68f7704de389c2eb85bf15de2bec570928116214b0e1fa8f328bdb1e1438986f11d6a1c6c45f85ed03d64b0aaa7d3a506fd17b63c287130de21c6caa885dd0bae18dcaa785ed0f02182426592331fae19bc7a682d52836515414c935a8bdb1e1438995510bae553c2f655518bba09baaa7c5130d9a40c426545ed8c021cd48db452f8a5e17b4a6b53c58c22085c9e2554d86a23a3caa5c6830e513e760b18f9d02b555269449160aa8f0a2c151554585160a82aa1c5d5097a13f280ec5cf203955062e791a09ecb177c9c14d239eca1b62686cd230d3e34323b7c77b0edd) (q (ReplayFast.packedGroup 6 0x3c4ad78699195a323c0ea8071013e1ee441e86ec867b562407a80f300522f84148833d19421aa635486b10e7d0cf65f080f501e600a414886a7195a03c4647809f09ae0cf463b8ea30f9e075c654855519463294856957c9d4711a465247cf97c21a9c63b8cad0a9e1a640388798867b31dc01182750182030c5f080f501e600a414886a7195a153c34c80f1191e01c404f8799004609d406081d7039632a4648908f213e55f204fc02917c20bb419e8ea3195a42bc148809f191a03cc07a86a6813f0bb401182751d4632b4014833d215e0a4437c80c12102328405280e1013e09d48be8137195216d431b8ca70ca6573406f409f85da00a419e90af05221a648408ca10152027c3e78e15103e1e8c8d4c4db001245ee7748c76a15f0cf4ae68c9905e65722856cca105220a4c34c8c932b2231da840c33d20723a8c65650398056571a751c33d05ea3eda70bd125194504e609c8e171b311a9e353942e8fb318e4654433d992a0bdc64b82fd193a0cf41fe8ea305fe32b413a87d91f5b32a47c2d5ad0b0a18e23eccc9505ee325c17f8cad0da2328c17e8c9d067a0ff464783e505e232647518c770046428c64880a901c2179489287d50fb21e84413850900124f2a19ecc9505e2326413a82ed1d460bf464e802301820bdc64b80291c520cf47fe4ea3992a329417b8c9705e2326417e8c9d05fe32b404f82ed01c209d45f0855d19523e142268e6108920e141b18c91089e117c367864128320eb47518c8c9f0b0bfc65685571946156c65084850aba32a417b8c9705fa327405480e107ca0ff464791250faa39fcacd4ec783b607446468dedab463242407c1d11bd91bae34e82ff04f21fc440786ea9cfb39943ce8ebe9cbb1a64357885119411fce2a283011d01188e17d82aa89d33eb426c4275994a11a413a854319523e1463b427598ee32942348623192a09d40388003001a323c0f381e9191a32748d48f9a84eb13a46488ca508d209d43118c9503923e140348ca905fa0bc43208ec30f461f84229820489d3329423482750c4632540e481df03c631dc6478c9d00e20bf4034446981a231da13acc770d3239f465081c9017a09d423484e9207212246518c9f00ea420213ac623192a0bf413a8c9d1cba573a234c6990fe6329c23480031d8d1fce73e8ca1039213c464f80391d7a01d43f9508180723af273ec623192a39f464681ed193a0bf465281e11922035463b85410f2a1a8c6568ca51cfa32340f08c9101aa079c64780710392188c64a805b03da327417e81ef195237b437f80bd017642b273ecca50a82188c64a81c91cfa324406a90af0b7232a40f881eb193a323c84082fd071201c473950af994a39f4648854101aa019c63b4e7d994a15043118c9503be07940f18c77191e32a464e80d10b7239f2856c6990df9397672e8ec288d3188c64a8f8519523b0c3ce87a10f8a42b464e81ed03d2323464785b1210211a2763c623192a016c0e48e6900e2323c0f381e91d8d421e33a86d10d693e163118c95039207bc0f88c8d1e43397c64e4ec78ffa32723f9d4c11945188e7db86230f6b033c63b4623abaa072464d829518ee32ac64980572ba64b743d28ca910061fcc64e82f3215e328c3118c8d03c232442288f212b96325c3688cac8c47326c3f98c9d05e631dcae987a5100632ac96e8ca90f42015cac28295192657543e887c51d8e1ed46568c9103be188c840832322fa0b146508ddf192d1fceaea87c52b0a07240f681e922f632348408ca11d8e04dc6568f85210d188e0e481e103be078c3f98c8d191e420464e8429084604dc03881730c463a028bdc1c903da07a40f88c8d210245ec65455d58f3a574c63b55cb85ea572aae9cfb72ba3033c7615585aafe324cac28fb68fe707840ef87f2ab0b31dc01b8385019e3ba43ce87c52b9e326c1ce8cab191a3b643da9585191d573e0f681e90fe71fcc64655c9ab063272ae0c5431d794b760f781f103ca32343da8c909e0b16e426e4ec79e0a078c7638c909e0b4b740388c8f03be3c1464852dd98ee32741808f051922077c0f28c8f1952154496e803719260a4cae080cf19314b760f28ca90aa20c0402c81c91cd2033c7dbd5cd19313c163da8caa9d8f07c4654855103d2323c03881c9017a31dc06695c925b91ed6ae687b48fe7399c64747b5ab9e32b463b80cd193a072405e80bb19320bcc2288ec7070a39ec40588031f6e3c1419483e505861bfc6f186fd192e1abc1f48ca10fe6323c3da81eb19513b1e63b8c9d08a20bcc066957f192600dc76382c5192e377c6e78ca10d321b447dd8ca2ab9f31dc0668c9d2b9a32643818eb3100255fc3d08ebf1925573614b8c9a8f6b03340e485b90a9a1ed417982931931572e3818328ab8301c40e495c11d794b76a1992dd1941572605e80af016a0bec18082f5192e327464c910303da0a5c0ac52dd80e242c475e85b10072329c7de8c9e9e0f21240038f068dcb018c060908306220c1c64b8c950dca3262375c2ff0a7a1baa846c0d11d793e1611d8c970466324c0128f850d5e423496e8ca09f0b08ec64b8233192600b401295c5194216e42da8ca9194e15747048f851e06037aae3c6af2b8b156c27755c383da050aae0c0372b5146c634f91b0ab7f159410295bd8852114aaddc5b5026a329c0e68157192156e620c8e3aab6f) (ReplayFast.packedGroup 6 0x3041b180fb0b0a4ee213fc329191a01c40e980e1013e39ca050c069194255ec7518699065232340e9807100d2328404f879918ed01a61948c8d00b2027c5f084eb0d3202840348c950d5e32b4655827f191e01c40e98ea30f7220f4ae68f51193109fe07b80f90d5101a663b84eb0d3209fc1c28329191a0e240348c9d193602740e681d31922323c230906d192e1f9c7328ee680d30ca4646827f0712327404f84eb0d320284373838504ea326c0348c9908be112a034cc77014213ac34c809f0f6a3e3403446e7860e0c3464c8c970f6a45a2050cc770dce028476146e78a7a09fc1c28329191a1e747328ca50a8a150c4218cad19521b9c64a838910a6327464d8f1501bd214e275869904fe0ca4646802304ea0e243f38c9d2106325a275c02b09d613ba418c03908d23c3c2b68ca30a3a44723e6c3fd192d1b9604f8dcf192e01cc75e44eb8652323404f80e10a7a15642a98ca9194632940ed807508d2206465284690652323402c853d0ab232a40ed809f0aa6328c03a88490f3a00ac2d884eb194e13c464f885318ed09fe13f855919520ca4646853d03b6329423480e1013e154c65180751ce509fe3728e150f4631dc3e68c9504fe32643f8c7b51d851b9e2a286e684ff09fcad786e68f9b31dc3728e150f461f3472a809f10621fc464c80a104fd1fc604f87f11dd120c67da87f1800e09da372c329191a00ac13a8be1106232746f6809d014e076c0e681d31952324464780f701f21b9464a84ef0fe21a948478335866a32b23f8c27f1932027c015827517c213bc34c86a504fa32b43f8870510663b7a372c3110dc937b61948c8d01c204d2418c329191a03840ec81348faf3e34738427f8652323407087d706120c141838303195a325464e8c9719561a7413f8e550f9a3e6a3ebc329191a027c070802304ea030406180dd18ee32440e681351ce6385400187a31dd11b96011827501820ca4646802b17c2076c0e681d3195232446478fb901ee1b92376d5cd19291b9e81c8cac8dcb1aa4277454b8faa1fac117833d871209da194c02b067a32b42a592dd06520cf46568313192a0c3c64b822f013e1b94acc82788dcb0ca419e8cad062632540788c8f062a32741878c9707d208bc04f95908a970ca419e8cad062632541878c97062a32740788c8f0d32566a19ec329067a32641818305192e32542a587e90dca1a643f346e58a961fa4194833d19320c1464a8303192e08bcabb8329017e00ac277454b81e2323c194833d19320c1c64e8303192e0fa41828c95045e027ca17433d867a32842a58c95065202fc015828909dd0cf62a58c9518ee015c0788c8f06520c4464e87b5067a01c404f854f0f72200c37284511bd91b963da95cb1955152ead7833d0f6a3e94655433d865202fc05880f1191e027c011809d03ae07546548c9d1c120c446568c77192a0cf48ea8ca0867b09d419ac6e519550ca60118275067a325475780c101860ca4656833519461b9c64895b71932152c4188caa8a97008c13a8eaf01821b9c648908f065232b4adb8c990e0a1514061833d192a03c464780710a963d4a373c329195a56bc373454b8a96328419a86ed19451b9e0788c8f0396152c650833519461b9c376c69929811b9e19e8c9500b603c46478071013e008c13a8eaf0182030c3dc883d065232b437395751955152e1948cad004609d475780c1067a325404f80c3075b475463b4335866a32841948cad0a9613fc01182751d5e030406186ed193a0cf464a80f1191e03d404f80e1005613bc34c87d72a7a32a219ac329195a0cf464a86a32b650ca601182751d5e030406186ed193a0cf464a805b01e2323c03880f501e6027c0158be12b92328cae78329215e1cfc3679033192e0e141178e510fd21fac73a88231d020abc0b4958486533abcae786fd0dfe2f8413a80f101e603d43768c9d2b92328c01180c10186323c04f80e1075a484c226844b07ca113c19a8c9906521ffc3e991251f59573e5f0827501e203cc07a86ed193a572465186990d4a56cc65055c98d9a1b44909873eab67008c13a8eaf0182030c19e8c95013e151c3ca8c768faf016c03881d71ce202ac1c287d7089a56ae1f29124ab0b19d4ac255798732326a909c3ad23213abe75186ed193a3abc64d83992af13abe0788c8f067a325429e80711ca7027c02d8e810f422072376c33d192a016c0788c8f00e2027c0ea86ed1d46394c29e855b0aba155c3dd8ca11952328c41385e51d5d394e3768ea301e2323c0ea833d192a01c407a80f3013e09d45f092130d321a94650959b192e56ac3688ca9194615342f28e52ab37027c11783e90fce56463f4942f9cea0aba909c6ed1d4603c4647833d192a00ac857942f2426328aa17c02b0dda50bcae28ca11d4603c46478071013e075419e8c9500b642bc3dd8827090a09d428485e30c7150be3768ea301e2323c038809f03aa0cf464a805b005642bc3dd8827195250bc65185e52b0b142424292dca85f323c909c05b0da2484c64b52ddab8a3282857d5c5210355ec65047cf8a863292376cea3195a1bb40788c8f00e2027c0ea833d192a016c3e787b9107a420465490af23531a7465550af813e52f2840c7cf00563d54650833d192a1a8c02d80f1191e01c404f81d51d021e8473f91a88f9f153c2a595b28ddb32b419e8c9500b6))))) (q (q (q (ReplayFast.packedGroup 6 0xc441487ea83ef00dc774879d1d1641da09ccca500c2027c18b8c7704ea32ac06083ad0dce32840fb8cad0f3215742ab82911952328c1c284df2b3a16e409c8d99000a207c3d3958e875b31dc655809f0f6a002413a87fb19421abc2ac8553195a32a4651828b050a050c3fe83ac8ff71a6463b809f0f6a07dc65685570ff51ff60ed8c8c8ddb00e4787409f9932027c65546eb99f21204234d58f045f1e744108506813f1bb404f82750d3a1a7c6568ca102e70c24779409f98ee08bc02f806100c632347518c951942027c23488950712327464d8299192608ac01b8ee90f3a205c732817304f232b40548f151e0a32a2234c22f18ee018464a8ea3070a11a464982991935027e63b822f00c6018464a805f1d4646bc04f83850eb60edc14c8c9308d339f4a92409f993608bc234806300c21adc63b8ca100be323478a8ca90a9a027c782446998ee018464a805f1d46327417e80aa845f1bb42348cad04ea08bc3d88c971d461f9c732879d103908be17f8c770a7a3a8c3ca8ca10ab2154c6528ca919461c0476e86eb03ae07741178c8f193a325c1fe90990456324a234cc7704ea0c2465280c108d2156c2ab8ca10ff7328c76a881f0f4e20723f5c02f0912124464f94ad19451f6617a8e808f73150478e4799862e32b42ab8ca30aba32a403a805d08d214f4119823b1926325c17795970f721fec83b46e799321c1c3da86e7046608ec6498e79192d1b9e2a98ca30ab232a42ad8cad0f6a002414884df075a31da26fc1db03ba478a1d6c05700ea0bd429e922f1d7a424c01884891c210ea6ae68559193213bc2448c9f007212446518f0f06531c1c655427f801209d42da8c8d0752050a0b9ce65102e44c400b907482671ed478840ab991a07643fe40a1a14a323a04fc81b103e38543d3917d000a01aa034ce5f192900260348ca12af63a8c0508009192a01a46508329191a027c0998c91039a02aa099c0691942002464a8023026632b40b98ca902ea326463b9599235904ce0348ca100123254751809f07590286751806919420ca464685b5194e002464a81731952028464780e104fe07340998c910ca61b9463b854b195a328c3518485194a214440d8e152b76326a13fc009192a01a4650827f193a137c183830d062a326464b8cad00e608bc89b44df8dce00247298c9484ff01a46508329191a002464a838909be32b413f9599013e00247388c9489bf137c0048c9500d2328404f86a31ce21b9e0b98ca90142323c011827500ea328c2aa85f729b5137e0b98ca90142323c13a80bf09be01d465184eb8bee18e226fc009192a0ca46468059013e3a043f584df195a0c3c7288c9689bf01a4650809f0d4609f2004c173195200241858c9700e6027c1828c990f6a0ca46468059062232740ec87bb104e13ac42487db017e09d426f8c9108a20764ada863089d7028464780691942178c2fb91dd1945137e004830b192e01cc04f830519321ed41948c8d00b20c4464e81d90f76209c05f81731952028464780691942137c2da8ca70ca6152c7018ca30bc6477226fc009060a32643da8329191a0c4464e81d90616325c03984de801305cc65480a1191e03e407b8329191a027c0708023005209d45f08ea3001213ac65686a704fe157414880c1070a3a1c0e681d9192232749dc8637030a089422444eb994a31dc0348ca12b9a55f2004cc7700d232841948c8d0b6a329c652817319523a8c0508c8f013e038401484eb001207340ec8c91193a194c2a58ca30dca32b40348ca1194a3a8c0148cab2b0607dc8568c988dcb1574781454b8aaa54a2275c17319520284647802b04ea01d40018ca31dd215542fb851b0f4e18c428e88330c7615aa004c0591ce61eec75e8385103e0024148869910a1137e04f80e1103105ce7518069194203841948c8d02e6076c2dc809f11ca3a1a0b9c173192a0ca464681db00d232842dc809f070a573464c8c9b0f6a0a5463b8c93006e3ba43d386e51d7a207c34c915c82e73a8c0b9427f80e601d464b86d1194505ce1948c8d03b601a465085b9013e02aeacc8fc3297e137a050c173015632b40508c95065232340e9807100d2328404f80e11d4632942a08c9b286639cc654838507123c5464e4173815632b41948c8d03a601c40348ca100b2027c64c87b50a961eec40f81730aae15746518ca9090a16e426c417399320ca464680a1192a09fc1c48c9d070a05cc0b2802b003a008c13a84eb0652323413a8165015632b464c817304fe0e140508c950712327464d86e719521ed40e9809f00e201642a587b30fa6038413a844d0da20f9470b46e7804600ac00e91d9089a11649a28f85080d152e1948c8d0142325413f8389193a0e1464c8173015632b40b28069194200ac00e802304ea151c65186d109d711349a2919084ff32643da827f00d242020b9c7b5015632b40508c95065232340e980691942027c0708275017e0c541878c9d192e0e241f4854b04fe05cc2a685e30fb102ae75180691942153c0508c95065232340e9807100b2027c3dc8e5522623c1c63b40a19d46059405084eb065232340e9807100d2328404f80ab195a32ac63b869b0f3102ae0388329191a074c04f805902ca028427580ab1c2a0384014831305220e1409a44eb80d232841948023005209d429e854f0a9a32b465483130522) (ReplayFast.packedGroup 6 0x105c23b40a38ef25162050c0d51efd027e5858b13161a2c62034c04b288100c637e85570db5003e2868fb2801b14c43cd4007800e3254ae6800d001d00261fe90a520d6063c3059572800f326c00482f7192e0bf464e82ff195a001c65282f11932027c6468c77001a324405480a50186117c0188c93006e3afc3d187a70fc220cc0348f1520da32a464786411d723b64adf912e80d300246558c77000e030c0188c931d7e1e7473282fd193a02a40598be1070a0e6c1c8952523621a64ac3403180120bc414c8c98801b002400380dd19320bcc64e82ef192e0bd465682f1192a02a404f8c8d001a3284018879d2b6209fc2dc8ca70dca32a2018c00701ba326400482f1192a5654ad4400d80120bcc64e82ef192e0bd465682f1192a560c6ef4009800e00240068843211d0036006800f81be001a006c00f0012029c04f8c8d000e030c63b95af194a32b42a1800d1952325464d8f151e41003e00480a7013e323400380c318ee0e1400787ef1929003e652800daaf6328463b85430a8a32a465686af0751002604f8c8d00620eb401883990f3a205c745809f191a076c65481d3191e003c0348c95001a04cc64c800901420e8c1d580a3194204e46499077192e08ec852906b07e60baa09cc007211e027c64680ad18ee00245f08139193e37e4653957d0dca32b2051c007211e027c64681db1952074c6478c7717c20ea47dc86a88143001c01883990f3a3a2c04f8c8d03a6323c0078069192a00340998c99018602c463b800904ea028c64b80a12b51028e852821920d9028611682a88063003c0348c95001a04cc64c809f191a001c0618c7700ae39a40188005007200dc7398c9f19260e141ca400d813e323400380c3016231dc004827517c201cc03a80710146000c0068c971946323c774823b07fa42943ce906b031e1f142f881352ae611746754069801e027c6468007018602c463b800904ea01a4649822b07321e743d18e8b1cca1f8413b8385193609f464c82a9192e09e4227846119220734ab38e6d032201c4050427998ee09d40348c930456001c06180b1001e0e643ce8e6504ee0e14745827d19320aa464b8279013e323419a906d228e074c6474069801e027c6468007018631dc02b8069089e0e643ce87a306521f8464881cd2ace212403881a08653118464d406984fa3264007809f191a001c0588c7704ea0cd403481d303b607346478ca91922423c1cc879d0f4e39944198329194241cc65691d9070a112472887cc8653001c04f8c8d039a324484781db1952074c64780b3015a31dc004839f193e0ca4418439f80a21224017822904f21a647914399800e030c40e406980d2001a19ac09f191a001c0618c7700e601c40518c97191e45fc3f7427d801e027c6468007018631dc06e8c91039a1fbc64d838508be04cc03980712b0104ce04f8c8d000e037464881cd00d3030c63b805710923b9a007c09f191a001c0618c77193a07640348fb7000e030c63b809f191a32740ec80690266027c6468c9d03b231dc02b80070186003c424879d04fa327c19a8031006e324c1cac233000e02c40568c7700120a4434c802f288212246518ec919410cd604f8c8d193a076463b8057000e030c0078e6884fb31dc01c8334801f327404f8c8d0006003c13e8c93066a1e74732833d2afe325219ac007018645ea13ec317048e0a7c0038c9d026609f4648908f00e6325c6e7869918ee004400380c31d7e1e7440b88471cba32b47a88caa84fb31dc0388c8f0006027c64681d9000e030c004827508a23e7c75f81910f3a061c40383e5086104ce64e813304fa3252185c6530a9509f613e800d00060e1404f8c8d03b2001c0618c77216e3ba213ec09f191a076400380c318ee015c424879d194a09f4a8d8c9e84fb027c64681d918ee001c06180ad00122f8464d8393073e04e464980371d7904e6119907e8267027c6468c9d03b2001c0618e5f18ed027e00482750286567c04f8ca12b3204cc64c82f118ee027c650800904ea050ca73800701861e52099c00904ea050c0999579193904ce04f8ca1001209d40a194e7070a04cc64a9599000e030c63b82fd01ba32440e787d68267002413a95890285027ead0800904ea050ca738385000e030c0598c7717c2027c64c80dd1922058c14b839907420e5464a8c9d26f20bf40e786990fad02ae2e285c71565027e00383172b46037a003c30b194204cc00385591d8e32a2003c30b194204cc0038c8d03b2327413a806303b632a47048334800f3294055830b1942027c09c8c9505e231dc004827502860e1426f879d1cca09dc13e80070d3253047918ca30dd6327a26fcc770fe2027a099c4df192e02ac1858ca100c6027c09c8c9505e231dc3da805704ea04cc74080751946154c060830f195a1b9c34c8f8c8dcf04e464a91a91215137e055809f027232541788c770f6a015c0398e81026731dc099809e875b073464840ab994a1f3c654809f0272325417887b518ee0eb40558c9d0616328403185451c1232b21d6c00904ea539c0a1430b994a027c09c8c9505e231dc3da85412b321e52147c5ef031104e609c8313195a027c65287050a8a0c2c64b80730622327417680610f6a31dc004827503ee324c119958b19420eb465483a90d320a3c0a18c8d03b243221d6cc7700ae00240ee95c11092)) (q (ReplayFast.packedGroup 6 0x4e2e1ad90469e431d6479053798c2a16aa9aec29106260c1438b53578a42213a6bfc7010e0e35fa995c72f0e6203ea991c5e126372bc46d044e9a2c213421d3c3a724f654fa008d4c3002213a265ac06f00ea32d22a7c5f30aaa50e226ec54f09b90c9e2a28326a5c7103c20052dd8b9e18342d552ad9bae16a2952c4a10a594a060c580fa892f125c72f527b8e7e496e2c2925aa4e7085c30886eaa4b7160c0174497892e519a91bc3d308e1422601d8197211148be2a287050add484e06e8465069547ee33181e50cb1478e8088e529c0f16747034f4f866a155c7ed4ba7862e3d3a5c6cddb174e2e342e08b6ca3bb2ea45dd91d5942a48845b751c9816602bc31b51c39b9e1b5a003cee91eea00d400351b1881e0adc17350ef883243ba8d6c58501f53b8e0388ee29a5316c47c243fb83d20fec69451ab818a47528d4c61d15f53dbe3a28f6ea337043c0de51999b4e51cc6af519193f2170c4f74dc18a8a48ba6bdcdc10e0635ea8c1cbb917761afc5da517f935e26cc35f89aaa2f7145c2ff86011c121ce436e516d8e721b528b4c1e10285457e0de81c70c16510a8aec07305de3a02667c07300de333a8a9c78b0c1e452e38d853701b63b3a8a3c73d0afe16049d283a0a26f1cdc39d86b49d9f14dc7678532a0431e043bd85db204144c62ab9128a24b174492f91a0a21f0d8c3fa43a38baa0e8a870c2b50cfa0912864c4211c6142de0b389d4a15f07ac0c550ad8dde1c4a6c7c2ef01a6363a852c5570a3542860158021025d388e00d80231c4542761538d08a1274c6c3b150118df63eca739d30d26b9388e097815e9a83094c130802e9a6b388caab4d319ce62dc24eac4231e5525864ea89d6927f24fc69887031a8124fe38387011a690bf639d836326b90be617e82f91a991f9e0b290108f9724fc4b043eb9e560fac7c287cb0fcd423e07995c2992b3254300508181ee063283ac75514f941ce0898123005d031e0e580c6a0db072c8cc4ab387ba2aca19ec2fd0679417606a919a8a1f143ca65505980e653e2776c5451dd93f0e39c8fc2a087151c8a950398a3e505a3ecc3cf0fb13d862a08f6084d7106413550338c264eba80cc3d722d908e611c94c693e727cc9ab4d698bb635a2730c3071cc13f362d78fcc9b23064c6c84ff18c0e3fc2429c1a510a532be0378cae9c9f079c727432781a60c9a31ac5550c694026208946ca00f0d8ca0c4fe78eae1ad27e7c5d120b13f0e2c194529f7318549394f17803a3c5a7dbc60f1de93eb61b093229f4b383429b4fa19bc60a8a7cfc6d50db6156c8e44f9baada0a8a7cac0d91ced3e3606c91829c6b013471a40c7818e54ea7c2c1d329bd3dfe2a4851f0c8214149de8eba9ebf0b1ca70428f8096122c29884ce835b07ac07581ad051d116e22d84670f053d7639a91aa8deb1bd427292ac9ea71e2c9714f519f42469279bc5c31c493cbe2bb915120ba179a790c5d7221d3c762e291c286931e341a4871a9e2b13f479184fa9e1f107481b4f078afa22c2782c5df0ed93bce88c8f5d0b493b7e25685a29dbb17447f24ec981fa4e2a763ce0d0a653abe2ee83e30ee93a8e3a187829d1b07a40c54e69819e39a2744cf2f21f92136a42884d1ba13a1e18982a28ff71d143fd4e7d8f16183c32f4e798622373c2004e73820a0672738cb9b02ce25b2736c06f00ae03148af4e5f878252a40908e3a9cbb01e416948318f021de41ec88309cab19bc01384b989721a42729c6db0daa0c3c37e4e518f1e406270bd50f0e3537b630985a29b1f01cc7464cf986a20dba188c311052133ae2b2870e8f5f087c64f403f807e12943d7807c995b544c3444cab85ee1ce4a5d4ca984f21ad2653cb1d1612171457d4ca58c2a071c0de841128e1328e6db86da99431b1458e4c9f868611ea033c54100cd32760e682008e231c443c14c9b8e760d8c1b0935c993312e434b4c9780c6507a64ac187031a07ac2fd4add8a4a1a1456e4c93805200b4919900709a132460278f5a991f036404c4c8d80963d6a63bc423155d12a6342806b229612a25f0cd8f1d124f2a3eecf370fba3ca23dfc0e50f7d2c4e0e1804703812c36026804903892c2e03a90e09567087c0b04a3787ae183409285a50e7a15fc2c0954e9327103c15b95331c3249ea44ac0eb0311214e07581df0311210e023809490634d6c1be43c3878638ea413c6db05d2155c895481f8c5a05e240ec02d05820c3c8c748199fe61a52403c2b7081e0ba23fec78b1bc11fee3c590428fe315fca0a47efa9da342431991388fd751ec9878ff321ee47ea3ecc5df0eb21dca3ebc13f06be48da3e7c6ef110d1f363798f5e8f8313148c247b588263f3a3ccc357078204841bf479581b60a8a375c41d03811b9e20c825f1f011b9611086608a9726cc4d385651325137e0308313254911de2aa909c88c718745c74461881611d222fc78108e910c60f5818e875b1cd439e83b487531d1ca3c439186be0e421d1c4b729c90e8620d8fe6873f1f04085439188220e421cdc34f25123f5a1ccc5c325010e569f18158872340249f0945526910e060f88636866b0adc36d43298736118c22542f78a261b6a135c26b025a0e02154c7790a6509fe0ef925b22c603ac995427d88221d147ca42798e761ccc1d942778a8607744244275862a428209cc0eb146d04ce06987d8814f) (q (ReplayFast.packedGroup 6 0x4f6a56dcadb15fd3bc61a18ef0927325042e18938874f036c04c401b80360e9a875c01b2559435600d91caa1a7006c90750c7803649ea861c01b24b5125e00d84969c6b006c71a50a38036451a6a0c01b1a8141ce00d9072a13f006c8bd5021803640827cfc01b1f3d39ce00d8e7285fb006c17e4e5f8036397a70bc01b1c2d3bbe00d8eee9947006c6514a37803628da40cc01b1031326e00d8c9a88ef006c23b4c938036324a841c01b232d1f3600d87cc80d3006c034507f803641fa823c01b292909d600d8274a08b006ca9b502d80365092814c01b2a693fce00d8ff29de3006c7785009803653227fdc01b293d3fde00d934e9fdf006ca88432d80360cb27f5c01b295105d600d81748fd7006c3f54fe580364022109c01b042535ce00d8d729fbb006ca204f6780363d9a7e0c01b28093ee600d940c9eaf006c9044f4b80364e92734c01b2689394600d8fb89c47006c87b4e0b8036440a3d8c01b0f61382600d909e9bdb006c8414deb8036428a197c01b065d375e00d8fc09b8f006c7f54db7803638226d9c01b1c15340600d8dea84bb006c12e40c180360302017c01b005d33e600d8dd699b31d1ca194c7986b20f5c8244a859d9a432c12380fd10c3218495d906095071a047ed490796322b7c4418907160d243e0828e3c92133d2c2ff49078aca36ca482c165054e3f4a480c4170c2e411247ec24b195923ee54186c5150923de2c8836c85d3024417443eb9fee1d8a1c7c35508461d3ca42921d07d60e3a479d36515c9232603b81bc917f441486948bd881e4d7245dc73b06be476436b48b9856e4c4c19a48b7a7122bea457c01b082205fc8618519268d227ea2880db0695225e28982f70db219d47ab488b8aba18da441caed278e2c3a438c01b24b65264017485f882240a242cc73f0d03006c6db45d382220bfe00d93ce822b18243c14107803609549d2867b24f502e611391a4815b02148d84063803655640178dd700c312c46f6405f8036049c08a40558f12104c9ad837a80370154a47801a804b0bfc8d5402388fe129200dc02318f2015419b887107ba0184150801b04ce220c1238317059a0a9c01280fd06de33e41a7889f20c6225a012c05507ba0184150801b04ce23ec05c401b804631e402a8345121e0cdc1ee80610542091c031801b004a2404138841300be16fc45e810710be23242ba859501fa476c1be91af120d017e0118dc71179008e02a868100460f4c82388f311ee371c45788b68047008c63c805500c2006c012833707ba09c415040238d0231e4056805500c6018402f802300360d141ee948b283e23cc2328215025e174c1d88859227622ec44588b90d865412056c05500c20f4c056468198f222fc02a83d30b7e0184150868129124c0c7f446818d02444c484468184ce01541a2890511fa1a04482c6c10d8a241245bcc7900aa01841a282a11176091c133938f116d32961e9841319071e3c86a48fd80aa0d1413388fc917f22fc2ed80b898f3015403091fe915f171c45749158c1e394247dc05500be088c0ac43a182560e8439e85a491e7015402f822302c1238e30c878291bf1cf48d048cd8c0a407a461c607205922a62f1851a911b099c7eb461f82564de202ac0550796187c45f485980c6175487546818d8623ea30fc6810c3e216444688c90e9e3fa46e3488d8baa371a43fc5d5194a3f92430c41d01220baa340c05507ae238c30f8681017201541f1805f0bb6085c0ad80fd243a432c441485f8bbe237a340c61f0d02217c02a83d7242e21fa340c6811fde187a340c61f10b2218402a83d7242e220a30fc61f0d0121661f180548d03223447b805507c6489c44b46218d02164a083c5d5024a507a05ac11d22c502b613382a080ab0154083862111ee02b491388c2815b22fc05a80ad00be1754a0f8161023e089a310c8bf0c3f176c6e34107a286245202ad143122a015447b88bf0bb6507c07e900f11c5015666c85c700aa041c89f87492045041e7f6887e80ab22fc02f836911e603f464185d302be16fc02a934d00c2017c1db834d10b1015645488f300be03f40ac81f500c234044549143117e23cc641805f01fa23dc0ac815f0b7e07d432388df18f2188430f810700aa225a42cc8cd06d5015642c805508aa115c2148e6899b34c0c8114c8381fa176ca0f4c8183a2080263cc06300be31e42dc8c8091e70da42c488bf22863f7447990c711ee017c7fd48f39152450c45f8fdd06d2162402f802311be05840af8e2303ea55740c8821711e6320c66c932f10a93feea1b81609fbb16fc7fd88df0bb6415447b4d019fba0ec246cc8d91a01514e095841b29de510e39e837ca86f085c7115143a28622fca2180b5015a017c2ef94371ea1510e2ec80b8a86710343fe501d8c1a40729c5c2bf080d4d860279360a6bb0adc80984050e760d7c0f88ed31fb54c5e2be8ddca16b1cfc1ff90b4a6071d343a7888c9fff411c2eb85d507ba104c71d938b262e4d747ff9303285f2c6c3628b109fff0f742098e3b1c5e0d147ff92d3041a529c1515317a62e4c0e82385d726054c5e1ee90470baa104c71d8a33262e411a3d7c3dd0f5d4d7604f935d068a0a8a823c12507a6411ca0fc05f02bd411e09287b5208e1cf42d383d31c5e0d749c58745292a43bc39d87370e7a506636a86db061e42d29d7c0bf0899) (ReplayFast.packedGroup 6 0x144336875b0036227499d828d176d006e028866d0eb61d0c91984cd20361784244913b20f637f400d839302bd23ee47d83ae9c7f02cc05e822691f743f433684b328290ebe7918e3f11f60ebc2ad8b109e470ebc47d8e3f0d822c5c2adc78b0bb613ec27e8f230ab61c4a7fccff921a14d3ea6084f6a6273c2c7c884f6a48317142e38b4c9c7f4c4c5d0931324821d2c71f8b86a69b0cec8c4533d895a3f02989c6c1248323ec9205303a186180a979d4c11f3d492e19d82b721f149065c592271749480e5c585c523474c643b2510b8c0a1e0a820c40b086a4eb27f6c5d509f53e7620b92f29ea71b0458b4ea78afa181c730cc9501d6180259ec965135a01e459e4ca98096071a135d5410b52181c137425984d60962646c7450afa1cfa5dbc74519f240b25d1c5fb0efa1cfa5c4d11b09ed2e0e15982e496fb10fc22080c0825b04b499e4b5f8c6e07ac3004aeb8a66323429b4961a8be16924abc78b1ea6385c940493993f2489c50148fb875e21fe145875b294119e60f880c0875f19e436283af0fe31b045db46218d821b145db43af875e18840c8887f0cf21d7c49c83cb05161d6c5c08b5f12c21d1c1ab8d0121064c4a3e5c0eb03190ebe1d791a310fd0ebe310819110fe19e436283af16be2bda1d7c6210cf21b1443f819105161d6c1e58b8116be486c57585d10fe2493c82081232106505424483ae8c431f2c43f86790d8a1d7c6548af7240638b42df906f12c221fc8de878f0cf21b149e6875f22162bfc47d86212a111f2e43f86790d8a1f2c4ab8e6115ed1f2e43f87cb1cc2492c90e95088f9721fc33c86c516be1f2a43fc6790d821b1443f8b89244e2e8a5acc55d0612030243fc87f285d27fe1af843524824a8a43fc87f0eb60a2c9d183cb1702551c1508b831e9635047538df1069602bc4ff87450baa3e7427e859d1c6927fe33c86c51fda2df44ff921b16b13a9e9d1875b07960a2c5c082a11a823d2c753873b047252d427284f69fdb19e43628fed169e48844fa4fed8cf21b143af8b8d1fd918861a885750c412b1e4ff922713e921fe33c86c512da1d6c14583cb17024e8c1508d412a8e2e0c981919d069637c40578ac7023e21fa981c75b05160f2c5c093a305423d2c9814ac78cf21d6c14593a326992afe5639227157d4d363af86c5171a0f2c5c082a11a823d2c9e84275844209d29a3c21702c14d161e58b81054241fc0178f9109f14cf608c802e8cf32ecc3618679175d3d5611185db09fa13ec3308f5509c23c8a993c3c5068611c2230c43508c119e633c91ad23471d7c49cc93919531d6c14583c51702088c9d18ea70bb61ce439682a11c6a058a5afcb5f195119e63af8939235a19e4654d3a305161d6c1e58b812a8e0a846a08b8306961b969dc86e497071d6c5c146798cf246b45afd3a305161d6c1e585db2a8e0a845af8b811e9635048d181631be22e0e183830919512e061b1932696bf1d142be90f3022638d233cc6790ebe027c8d68b5f170646b410b83cb0bb6058c07e811f201e2d825afc6c317021b0c10b83cb0bb6058c07e811f201e2d7a885c417043a0f143c78475087a10ec885847aa4971fc476e510b8686442c06046798cf24cf2885c4e5221636dc9254679a37a41bc33c533da35a1d7c49c8e618796085c145875b2746176c0b181610542046c087813f1eae420c0178e9d075e1ad411a83151cc213947b480c10cb605fc9dc5303a37a19e28d6d3b51741457e0be91ac9e67047c2ea8b668cf30a2c3ad8417042a0f1caa382a1066e3a9c39c873b0e5a19e413c83b71c1e475c09e811b22bd3a9e1e393029cc30a2c9d1954705423ccc1838e611d4e0d2c8ce919b1a8146f621a83c523794c4e1d78f9128294c0e3ad828b2a8e1ad419883430df24c0c21e80c0a6070a8c1d88343027e030295dc28304aa0a82680c2650f310f0620c835726de0f04680837aa55b103ca404225844a327a56bc511055123ce4798ad6a4f7146419a4f2b893a15948344ee19ece3fda653c3dd21ad28de1398b1c871f0d74653438d8dde4092139ca3d23fe0e3c5448b1104e63ffc4ec833f255e2642139c74f283a2bbc588944504e610841a282231dc109ce1aa874f071a1d8413986c1162e0d14111951507ba11c414e82d91a110e3e1c78a2124f628f45448943155e28dc7188b08946f2abc4a18dd90b7e11547958a370326432c4ec52818f16482293dd1cb284548263078662871f0e3ca5791fea3cb146436a4ca78c22085c8f2922a871f47fc51e838f2412329c6ec525b883a4a621c7ca3d15122c44577838f155d483e20e80910c2e070a1c7ce97071d48263c58afea147428c2d250d78f1e435a8ffcb1d146724e451951cba88a2bba650c60f075124e65888ca1163524de49c893694ff1be437d80c0944346ac53f8a2098ef49bc3b24a7fa35631dc53f512d8df244b42a98fb2a3572a242118a3ca32f15f497f517b82ca0fc28a3c7452919450e09e9280a27f174451b5113893a03f499e4fff824a3ffa519ca330ec5441667c85a4960b489c5824df586560ce40604d97816237d26c5c0d11f750cb60bb832c99a7365c6c585210a3e334a6c5cd8b0a4a33526cbccd71b2e148c6c651038c3a192212cc25919f12a1e0b1815f040e050a174c41d05d123ee47d8a86a1ef0c2474347f18e721fc257fc6150ba2)))) (q (q (ReplayFast.packedGroup 6 0x18343c591c109e647ec2234dc79b8e2c4a886d10d0ec14bae1239106a07f4d2c3b15015893a14b2528d2eb14a119ce2f08d5a89874054261867304da43aa7d1cfa3207d4d5619795030181409e1eb9026a4632d942e18b8696434d5459047e7a4621f9c8fe545f9dde1c625c1c02d067635042078b8295ff1dec57f538d9c2646cc123938ca8b343b47ee93fea88b099c64c5441860a0a429a0c0d5268150de9a587608ba70d642e942118c0a08421c7d06f071d4aee3af8a32a45f0efc95d42738ebe09ca844c0cb2111484e06b922ea0eb1d3483a4f5f818a3d7a11fc233047d3d8e06a8f62840703541014067819a019a798c4131e61217e305885e9173103c45c43a18c2a0e82703c48d1c0d19c618392128a1f182428743938ce20e4a65ac0711969423e1d2908ea06715fc8194827904e1b5a254c03709512c2e02e8b0a801307a40044f8781ce3e1aa19c55d2b59370617a8dc09927007c649542f81a6569a050c1d1014108fe00f823e9ec715047b1420383a2080a7ffc11d26d13cc61e88f311ffd47ce04491f2a857126c39a86b8a84b3c2c969c04f09a511361eb8413089a4b4a9d2c73d0b0215fc7a5837ea483099402783828f831cf481987c09fdb04b47a583828f830d6c09687c11f713d5e1eb8fb91ead325e2ea815f281a07843a3924101ba551c15193a513ea3fb488c8c970d51508e25f84ad025a33e4aa04d7fa4de1d8a6bdcd7f1af5507e14282a0a6d338ac30b936894b7171452d541d8c364372715c41707ba38aaa06c3d702c54da610a8417289a056404b90710f5e1de49a84f579fd600a417f4bb384ce4da41eb837f02221faa3f8c7f1176529a67ab8a68a6d31cec1ad835d1c464da2832c2df20c950160b093cd2b85174e1eb840d0ba6458a9edc3d7044632948d281ed29151ed613281210f694f5e1eb833704be0a929e8c5db1d3d4b8624e928e9d3f1e3c74f52cf8f1e088c7db49e9863e39724dec9bd25c227a24dec5c7259d26e64de85c7137129d600d8a6f0d8229d2653c415066e329a9e7ca690b8a297a9e6c16301d2058250ec34f1439295600d8a550d8a29429e3cddb0d8a464a9d6c1e91da54e9625f89f4a73333e476fc5d50b4a175476f9072a5df1b04ab84ab5956a171c977536789f613f427184d2a607060c981536583064d942ff873d28a94d960c1860093fb4bfc4fe5347803629cc3608a76a4b312dc9a78f92a32749645b2518b868a0a94151918b0626464a9a2c3fb03d240fe81f837ca14704ac8514f8f897e12b47dc4a87823e17544588581150d049e3168eee80bf049c132825500bd343653685c714b1049e20d8f8f0706049c7dc405f8836017c7dc837c899312ac27184f6842308442644a95952a4874686533b88462a54976c5c7153d4b369668a6ca4830f5c9204a2f945e1d3c055c0ab0ec9490609285d502c6057c0f082269dc3102c77051a38f16407470b91c0937726f491389baa343489c4b94a6194da489c530515f94ca489c52d50d187ba0a925dbcbb705c9097630a812b28c20e842d2858104b940961ee8e889d4f3a9c8174fe99d9a27627efce7115513d5e9138a5e9e63099ca5b4e898c2a105c08f8e2b842a0e5237bd2ed17290e3e1eb936d023a0e3a226c44527ae083422686f720492dce84186b496d7054c0aa8474960b02cc1a54af7811214da57ac049009a071a32fc213038d0ebe336913b09124cea1cbc2a5072e0a7a17eceef0e35006e17e83af2a86006c36182fd075e197c25a942b162d197e1d7801b0d864d9a00dc01b075e3ddc17e889d261e3f5c1348cf9097a2bdc32f8b0493eb175427e42fd9e6238ac36183af1fae099c17e8a1092ab3cdc4fa42fd85fa38ac36183af1d122daa17ece2b1e624c641d78f77093a3f5c123930f0d862bd43f582fd16e616fc92085c324162dec1e5813d268e25525b9cfdf027a45442cc8b7301fa04148af895495eb1b0c7ef8af49e630ebc744cf771fae09a4987866f0e861d6c145912d22763ef42448f57268a505264dc611193538ae00d8b6f003648745c74c9b8f1e38aa49bc2671f011bd69878269005d11668688764851b1164798401b875e006c3c5828d1d6a06fc64d855b068e1fac3ad91610dea0a2c14c93a50181197e839924e899318b432f428d875e006c146889d09924c3c67c942b263241cc7f491a0851b006c3c591f5075e006c3af802726ca4e64123828d1d1224dc4ec920b15dd24de3af89369d130ebc74491a2a74b05041db53999fae0eba723c78b1c8d4d96987878b0e86492438d860f22a612641a283470aae23ec7eb901f0f9a099c14c841f02822df4a3b4e898eb643f4336828b1d1212cc99d52f3841e056200dc01b26ca0ebc33793990b7e3c5405e92f2a7334d948d14b258b8e2c929b7c5bf23454d9600d83af0fd600749878c9b0e8643f43ad828b227613c49a252f39e2a13ec05992f2a6bb388c7f9cff30d214346390874b06d6284283dc4bd267d3c8eae287129bfb04fc22083b0957b0f1c21e813f07612a3654585c515192ad69cc8b5c815702ac55e85c315690a3698783bf06ae099c317869306fe19c4096945c80370ebc98783cb051a22742649073005e04f40af85bf0036468a146c75f05192ede94e82e691f700bc7f9839389661a42146c01b15e2468a00dc75f075e009c87e916111f6) (ReplayFast.packedGroup 6 0x1fc602a83d307a20ddc8b18e130ba64dac63c8f3108261d1c3619405043e3d9c28a87f1095636523f8c61908b91b0e1ac840108060af4838827f02c110de3f886c30d8a2eba1e9c3d106ee458c2e9936b18f21ed402a815307a648dc21c84371f36138c77282a30136037c5064a35936e2d2494f896e8f5f118c36286dd970e3aa45ca43d380aa177c798837707a216fc70985d326d631e43da833106860a4c1e946b18eba3c2c27b444d8dee118a1e9c3170cf600b41ac841300aa1d1c1e9844d1ece116c27085151dca1b5430c86f90eba3a72226c67b005600b41ac8747080611343ae8e9d2242062405e8e52889b19ec27186b70da250ac24e916301fa16649c6899c87a71004a4086d70df23d9a1bbd2d108260f441bb8e3b02223e0412a87b5005e0f4c20983771f020f443738055089a3e8402a83d308cf19ec35886da889b0cc41a18293157a030421dc4e109f50f4e20983d106ee38ec0888f8104aa1ed4017841307a20ddc71d81531f0209543738055274619ec1e992371c5210eca4043d38cf601541bb841307a238ec0a485bf07923cc407e8f8106ae0cc41a18293076e2af47ae87490182138428a849b093a508400d876086ef1ed41e883d306ee40647ff43d387a211348c5437787a60ddc02a83d108260df41c190ef0f6a3d5c7d09411092219ec36b84671d0e00c2233c7370cf62d9a1e9c37700aa0f4420983830f6a119c7ab43778f6a104c7ab867b005a01541e883d304be0ddc3d7846708e611ec7428153146a1ac62488e9486ef0f4c1bb825f0f6a104c7ab867b005600b402a83d10e8e1e242339411091614648908515031a09bc3ae86b129520a8c71486ad0dad119e33d909908ce1b6c271948488cf00ac0168331213251da1e9d3d70f6a104c7ab802d07a2119c3d7948f0662512c59c9467041a03043da84131eae0f4428a86dd0df20f4a59cc3d108261ed47ab8b3908ce1cf407e85bf16d610849d7934520ae0f4459c873721b652fc5ce8b91175625bc46a8aaaa97f3cc402a8bb3291e0cc41e887b508263d5c93790bd07a6138c27b849d0ec21b142cc8b6488cf2ce439b873d0f6a104c7ab867b005601541e887472832124424585190a2a06341378467295213e2a5ac2c1290152a60a981492951119e23382a4a95348dc0f98ef0a94f11cca4fc293076142f6554896d173642f453d54998182139427d548f87a20a925b3c6b916ce521624584f6a8c3144436d54438aaa1b6236ec67b0db9504633d86d50db60c3c6d05375a6ea17f26cac2a91b2a14d2358c2a30d6213e29edc63309e54dde2df8c7697332d145cc8bb1229312845b650e38d7e1b145dc46f7a1c6452435f86f6a2932e5c30e8b8aa1c72e9435f8ba097332db48a88b98a147138c24a93f6a1372eac5ce861d17213a7e89c849a9d2b122c2794b679bc6368418986dc87a7438c150835b0521015602a8b670f120f4a5b3cb6700aa3a543c783d29d2b3cc42f04e019c02428c2654b6780aa04745b34b0796322b7c2b28b069c03185430b84ca87a7085408e83d280ab3cc402a4da1a12e1b6a66bd2410916335a65ece0d197936567418e9499af3ee4a304af9a886169a51dc5111ead28d67b38e290db524568468ebd018a335a188c3110d3a1a7c6ca43119aaa1a6c6b0405586220f4415287b506220ef459c835b06ba0f4470983372896236402a8a3691b31a5c7ee8f4c86234b4412a87b507a2104c46c90d705460c442f08af1122a4ddc10f820d1eae00ac5068f9b1b9e0c4c1ea4a0d94fe0a247d985150181245620983d104aa0c44133954715f10c463c483c921be0c4246cc26707a2104c1498a35122a2834111820d08ca2bc4a088377028a368446c92bb1475283648a8a350526099c1e8948b02c60ddc506878f08ce2bc46d09071234e28da6d0c2671cde2be604f8da0941b0f4448a93cd29160cc412f82550f6a104c23a940503da11847148a0d1d3e196c30283d528ee1be431c4a0d87a224540b1841308ea501407e8a3515e2368400d8af8922b099c51a831704be091c2f08a0d122a1e3c65283d309960ddc0a4948506620a4c1a1825f04aa1ed41e8841308c22af41db8f5d259238a43998f570182145424d8cbda1361b7251ace830686099c3da83d108261e241e490df27b6436c70087350e6e1ccc7ab837d08fa054c5b58a352932132c28e918f2292394c6db8dc50a7a523c6428ec31eea033465e54998936426c36a549581a23b0a51ac4211469523e3ce88210a0e366a51ac4ff0a32145451a8f671512250c85e8b00a91b146430c54898da21444a975485a576250456f8e5d131d520601886d6a8f70c3c160547980620f52a3bc3d51bd200c433d8e1087ab1a0436b405587aa01526c0c04f09a10f4e1e984131b0211d2a08ce3b282151ce6c38d0307123572a38d09b09355046a08815ea8db0d740a15467a80a11d26d0c3d11b414dde1e9841321ae48dc2f094049d3b1d1c1ac90c69cdf1d6c74e4af995e22be471e8aec9b8b2c048d48b089b7f2bbc5888ae126ee2c026c0c37d211e0562188c2a3062211ca6bec0cd040931ee6c08c7a844b1e3c1124c9f9cde327c0494d7b9af637146be87051b7d118e2318ba8a8c304b41be53dba1b217749ed446388c62e6a742c0bf1d094ebe0f893af07010f6e3ab83daa6971e6c9dc865aa383)) (q (ReplayFast.packedGroup 6 0xd6c2c5818c89c312442708e528b1700f412f94b70b160ccc2ed841326cd162e01e825f296e41241ad84131eae0634152873b0e7a162c7d9849125bd162e28784cb2912126c6ef82a08a1f54bc1724333807a0ccc2878cef04be0cec209904906b628ec15894ed2a3d143e209803d06663d5c82483a9946e12ac39d873d1476126c27084e31ca50cce01e825f1d0a104c01e8f5721de03f412f94b720921cec39e82250f220ea430c85190daa0ccc2878e53017a15747d186028a1f1b6c15384e309364d9c24e85bf0a1e29cc5678dd11545143ea10926f0ec21b142cc8a551522374455b4333a0921cec11287910752186428c86db0daa1cf4265849b1bbe48d201ec03d20b63cc401e83330a1e156c51b450f807a0ccc1c1c6ef24910cce19984130e8e143c133838306f6044439e87370e760d6c5b5450f807a416c2878a21176a10dc8668a728a1f288401e870b0a1e17643ba8247086e162a4b3c96716d9162e346868920a21c743928b410ec2162c3b9477594420fb41bd458b8b1612843ba905316824334523477596862d043a98a4a8a1f143c01e8775146d1c2e2e8870a944300f4287870b08264d9c5104305854a0c141504a218a1e37fc51b48dfa5ea165a3b9d0cd14b11c2e09288de8a1f00f42ee85db146d104e13290aa87db0d6c0c6437da666177c3b68d95234a38fc78a418d854a5104150403d807a0634199c33307060dec090873d0e6e1cec57c403d807a089499985df0ee61db439b87331b2a0dec8d282551b2e52d20c6c50f007a0fb46ff8a211f060df4265802d005619ec209870b15ba091c01e876d1bfe3e0c112818d162209bc2228a41089a349c7ef86bf162d29068288b168e1700f41f6837b0e6e1dca1f6c3ed0a1f2cf41c1837b022204841ad802e87db00f45108f8306fa132c3a3802d0cf6290438583ed0826143c56ec5190b06126a287c5bf16362b7458443ed8cf600b411284450e8e1d5c287826f163637141f68db11b5a1ae438382931af11c2e5108021007a1d1c1be8a410cf60dec39e87371ede3e0c265870a95bb371486e8ae08e1709bc7c182250042026c015802d088a0a9418b944b07aa1b7c58d8dc50e1a1c2c6a58ce115ba36a2510c22514412cf612a82651fd5290633d802d0f0a2ebca46878287db19ec7068493283100f61f683330079119e5d58b9116924e245b843ed807a4ac41be83ed04ce099412a8247044a1114233943114823fac015867b19124d9c5da8bbb21c61a348ed8b4094831d1c7f5802b197a063484d826f1eaa349c67081531f41119e01e826504aa3fac69283ed007a099412a802b0cf632243a3837d007a0954133826507da34941128445256229042338b3d2326337a233c67b0a32143c23386d5061e52d259ec03d04ce0fb46928225088a4ac452082471a92138c27c849d167a1a326a4c437207d34961128445007a4ac452083ed04ca099c12a87470b7e3fac66fd26f005619ec3b08cbd167a2ebc7ee849109ed2cf613790bd0f5e1b1459e8ce0997b19ec28c90c30a1e1d74a0c4a4186fa0fb401e826704ca091c1129377148132265d78fdd092213e2520d56f26ce55c475490508a1f19d428c8cbc8993143c7f543ed807a099c51b433384ca095451d82910cf63faa148c6db28f61b5201ec37d07060dec090835b07da3fb401e82a505420ccc1488a4109923faa520c37b06b60a84152833305221cec349838302424d9a01ec03d044a50c41be83ed06f61cec39b873d070604842228af91ede026c137909b1b5e3384ab48b4900f225ba01ec37d1fda08945d983ed06f61cec39b834d0e7a0e0c09080fd15f23dbc04d90811ffe00f468693c7219900f62228d491a4a337c644803d00d61e743e28b3d26a6403c2cc90b91f0a128485f8a409fff089463b8d0d267655aa7f6c37b06b61cec39b873d07060484088874716d628da1f6c37b0706048407e85bf02a61cec39b834d0e7a31dc57c82252862111404d83ed1ede426c1378ce11f4334f40ca896e9edf1d1ca0c8cd78a323d5a1f6c3ed153a24bc8fe8a8096d71a5c7ee941895f31d1c51d941886fb08942228125296e0df412a873d0e6e0d7457c8cd728623fb48198b6b256242047aad09b04de349c67b8ce1032e25ba66bc5d70b4a1de43b84af9824a52dc13382550ebe2be42ea8a3695f30df439d87370e7a1d1c57c8cd728313cc61339412886f10dc8c14ee5aade50c48f095709d5355bc97794309d2b1a0437793f69d0b0cec1524305860a0d2a6cac0bb16723e6a46fc8df06f932f636d90110581329684c82a286ef0d647dc881d06ed325668494ed0dde516a483ca33120d2b5e2588ad71edd2ebea0786d496d700ac3038b678a32325259cc0bb015e0d2a506c18920791fc605d82c11a1248e23dac34b2a3d13b66f1829a882713b4a1f8cbc87a329fc506913686ef1ceca308fb8844b104c02a83d106ee176c1128223194a435c0b0833103da52647aa4461971a2db45d89285168910ee3468bb487a749bc55a876086ef1ed402a83d106ee31e49b585d31c26458c016802b0cf64b441e9843520c64a8c15e87f104fe1464a718461043e10ec8694461a0c60af421a8461264e1de406086d50aba21c213fc27f247e05823f8c1530292527c23843d380aa0f4c82683770ba619ec01687b50fe23a743ae84e309f5) (q (ReplayFast.packedGroup 6 0x103420c874706ba0dcc3fe82a31bc61b5c35784f68ffb19d484c8b3928a21b5c6f9815909ee4464352435d807a1774112841908360dfc1ae88f30ffa0a923b8d4510695177601e841906f20dd4a0f840d0cea1d1c15282a128961b5c36d811102421ab405cd121005d02de01e80b9146602dc7c18419081a1e043bd8747144217743b887350e6e16941bf826509a102de519803d081a28dc13380b6946700f4519877b1bee02e42ee8a3286b70d6c1bf4a33807a10343178a3689a33d6c26884ca946333e49274a219f06106420681251466132a140d40b234902de7eb80b680631b440188281048902de51880b7007a106420684cb14420dfc519c6771b0128c605b8a21024a0dfa510c03d08321034112835b8e760d6c2764a0da3860a724a7d3a50b5102de05c80b7120f00f4206888d146d20c640e829a8eeb19d48088da0827704ec7d49374817300f405c82670eea20c2268c4d10e661652418c24716222c6c8ed8b168f97133ca628fdd0cf613ca3bac267081a1dec1ed8a36817320c41bf835b0e7600f420c840d044a02e4276c775296a1b5ca2884ec817300f420d84190f9620c41bf87c1044a1dec1ed80b891e7365c6f982a4906300f43e58831044a1e04206841b08320494090811111e61a0414d8b3928a2050ca5a881d1be605840168d811f061782479cdcf0d020f54471c313290120c601e840d0ef60f6c8b08a368173178441880b9234a0374152483196720a9240ed3210a751f2e01e87cb0ef620749ad837e903b00f43e58f830ef603f40928aef066637da3fecb39028605623e5cfd70f6b00f42068a368f0f02fc0599481069608ec14d470b8e1650023bac4c904be1ed4189829a8e17025c057818e872b12ac08ec5112ac102d654a9430807b02d401e8611023a085c1ca40b78f0e0f6a05ac03d016a02da361c17f0c16160c28c86008d6302fc93645998bbe0ee22c5d0cd14a102de01e805f007a40643a380b70b161254249904b0e6e50622c5c49100bd123e2cc91010b2502de2c580b7007a1ac4920805f005a00ac247945905211ac69f6805f0cef19ec2cac81d28c1162e05b803d0a22017a2bac0371b15142654f8acb084629b2279ce53017e52d2264c0b101661bf205bc0b7007a412c39d87370e7a40643a39418882719ec5d7430f8cee50aa12fc309069507ce87b86fd160a3e6a05bc03d016e047480c805f004220c49a8907100561464a378158816f00f405b805f091607cc01e805f0916514ca4285e083e713cc51b403d8e8e00f42e9825f061e07cc24482a91bc2089401e8c79061e097c2e981f30912458c2848e910a6907ce187825f007a174c0158359044a07cc3078413141a050c2c185fb099215d48c791d921aa10022bac22102c1132612f81f30c1e0c3c01e85d3044a00ac1ac8413141a160c2fd87470ca21e0a209c03d061e07cc12f916318f23a4470241f3861e097c01e85d3005a31e41ac8413044a1424a2a9303099207ca284c02b06b2283430485830bf618dc2ae918e899300f48b185bf061e097c07e85d31c5e19ec264873509361274255859915dd132601e85d318f2097c187835922c63a443a38f0b0a690f465b7938f16c90ea615e9460861f097c2098a3a84bf00f42e983590e8e097c18785d90992097c18785db09f50c3e1d4825f061e00f42e9802b06b208943a383d1207a53a480f430f84be0ea482d878b007a458c07e85d3005638bc1ac84130e8e16fc187871325423a521e8d45527e50ea601e937104be384c1238c79044a416c519898f12822b7c55689e91631097e01e85d326e238bc63c82250e8e097c1d48e3906fa1e1439a87330eae132c3c186190e261464a3843a9807a174c1ac874707520f44264c49321450f461d4803d0ba60d643a386b1007a097c70986ef25550ea601e825f0ba60d643a383a9099200f42e9825f07524dc471784cb22c603f41e88af10cf616542cc90b90ae6126c28c8ada89931d747c843d195d22bb45738e9714610ea670985d30dde4aac24894ec861f2bb46ec8a3084bf00f463c85d3005a458c9b88e2f06b2089412f8e79061e0df407e8d9505462bbc1998f5101ba4692199c5bf0b3216542ba8ad909422bca187c03d0ba60d6412f93710e8e47fc3ae931284bf089401e8c791c5e458c07e85d3005a0d6420987470cee097c1be87571bfe3a7439f85bf0ae637142ca88f30c8a2b9212fc03d0ba600b4209867704be3a742f1833309c64dc4717822518f2458c07e8e1308fa0d649b384f70b7e054c0a4849d09160ea4264830f285a1ab42cc8b5d16de253c55d81fb127d0c3e34c8b3905264e6c35b8401061e0d2c06191c907a113262cc8a5514ad0f46a398cff1b6a14244128e7f0f42136c7618c7a875300f42e9833309c613dc24e916326e2104c71793670b7e00b433b825f1d3a1d2407e876128410cce01e93711c5e178457884cb120d097e01e8e2f044a1e443a388e283e71b0c0f19404807b00f4824873b240207ca05cc5e1017107ce209803d07523d5c877904906b6097c19984c90f9647cc1128445031a37fc1e88153029255440f9450f8bbe4e121d4c413007a097c28790490e7a1cdc39d94b706663d5c1d4904906b6097c0c643a9a666132c1508e9f1c1a377c36a4333807a1d1c19990490b161ff420983a91ead162e01e825f2092) (ReplayFast.packedGroup 6 0x1a541eb8031202e09541328cf90baa09d234ac1250d291af6141828729691a561eb80310dce223471d90170f020954132894f0d7a1f2a1bdc7350e6e1ccc1bd87810d2a39849198fdc920f2e145b19055173d23663918bad0cca236434448f3a2922d1246ccbad166e1afc8a447238d161c8c332859716d122de5cc88b723b62eb245bc68d091e2de44b344cf8e7219ec26785a8916712fc46148978dae1b6433d851a90f754c4023880690af16fc1128af120de340427e922f1e2a12ac71f93cd1c211ff6149887a8fe3430c2ee47c19eba03ec74683b08f6b1b4438b47158e3612ac154470b84ca095411287150e161ebe71d837d027a2e0445983b10e664b0c0f4906b0eeb1f3436b471584ca095414986f70e1704441be46f790f638ea35ec4cf298a3f7420946b796fa100a354c44129c51a9e77e84d3208e104a24ac357076e3adc24a46598f021dec80286d122950df63408595005d0aee340837d0e6a398428c8517005e0a0c12282bb0bba0ec409f8eef0535177693094270bf9176601785191945106634091e5005d0dce00d876284eb526c71d41ed847e0f5c0f683730b7e049471d8781274a16920f6c373047e0f5c20c828b0eb61d1c33a900706ae0ecc96481ed0b7e1d7c68084951e96041c9d18f9115e21af437c8a7f277209d432d449586ae0ecc1128e131d4a0a6a225c2551a023d5c0178379027a43d220cc23f07b7006c89e429d850e514414e43d184aa430c5b38f4a87730f449ef437da18e0a0c860824486ef04f40af43758aba394a1b9c23f00361d9a1aec51304aa0a4468083570e8e041c861813d28ea402ca688896859f27541678dd086b74bb4546430580961c2a096c40d15ae04b2167c2a702ca32aa05ac407016a225211fc3d7006107ce337824511b104ee03c82ce816f100422580b5880207a4203403d959a0c7c4d540318062099c8b08494806300f40f98031204200f43c081f30062089420684450832106c3bd837d06ea08fc38d9005068e3b3c2ab80b5027612ec25583770a260c1414980b71e2a09bc2df94092136358c6d88dab0d3e2ee2182c031007a07cc8028781060a1d1c1ae81110b0e3a5211fc031007a1dec0f980b5044a106c20c837d0f020c14206823f06f209541b9875d0e260dfc77e835a86ff02dc27b423f86ba063415081110242373c11f83d52ac613da05ac03d016a00c21bac225007a106c20c81f306fa00c42068ee5016b106420680b504aa507a0f9c88d03e6416c3da43338f9a517a0f9c03d120e3e0c20d83750ef60f6c0188e390e6e0ccc1bf8247077216fc3c081f31d0613b429d849d1622123c57744ed96122bbc58888b715c10cce01e841b08321dec48383db1f060dd401883b90f0203f41bc812125b206340498c930a760ccc5774495a61e06321bac03106ea0fb62eb83b886eb00f4018812506ea1e0420c841b0ef61d1c1f6875d274a1f0439f849503e60d1c76744958d9a1c4a1f6c03d0062103420c8c9486eb00c40928375007a1e0420c841b081a08943a383ed1e5a53149d2913f0b4a175c64a875d06b61cec1b9941909da12540ac44ed9c7e3c0ca1e8cfb225112563f8814287db04944a7437584ce1a4c39d837e86bb0fb41bf435b8e8e41fc1bf41f38e2a3a1c7cd413b8e3614ec1a38e830126007c0c640b7a98257140168495175d02d63778d0928964c52018c03d081a106c05b813b0bb600c40af8fa902c6083c3c08305016a2ecc1ae84190ef60d6c12a82651e3213cc77e80f51c0a52ec32c850d0c7100c601e80b702760f4405a822506ba103420c837506f2013c08884ed0d021e1c72987710062283209dc03d016a089420c841b03e60de409d86f702c504ee112803d081a106c20c80b717660df405a878103e63b941b9826504aa0de4222813a83e7089401e840d083202d41ae835b009e044434081f2860b04942ea816302be078477940b5816e08945d9835d007a103420c841b0f021dec05a85db0bb20f44182837904ca058c0af820f1f52526405f82890546426412f86b70912134c32c8cab0c710f462ed87810ef62d2a05ac03d0ffa0dcc12a8379083602dc112835d083210343a38775208e02d427d816302be365c6f980f50d520a8a05ac03d083602dc2ee840d08321ff43ba8225176609941ae848b09a6144c2988255208e1d1c1b9867506f2091c3bd83db093a11141b485bf016a1ebc6cb8df3212e0a8c36b86a70ae603e47aa859307a11ebe137844502b23ea407a88570e7e426c3a487af0ec11ff6112803d06ba10642068305054a0a8405880af1be20a146f187fd06fe51b40ac47fd809e044488f90830db517761128125192d13ce823868109e5176605b835d095a3e3ca11825506fe507c096435d816e089401e841908360d742ec837c83e707cc36b8de3194a0a821aec0b7277e1ff401e835d0bba089405b841b0e8e0d6c1b9875d281a38fc9be47fd807a18bc3c0835d0bba089420684450832106c1ad825504ca0dcc772813b8276056437bcd971be63e6a09dc75d0b7e1d1c1b48fa9029a1ff439c8681027609bc42b909b08c61bdca1b485799ee34f4693885719151ff6a5a873f017644621adc03d08321034112835a8bbb00f41bc835d044a02dc206841902220484276802d0cfa1e1c27784f689db1a04276435d8cea00f42ee80b7044a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xcd4729855d017a2422148c40f056e209a141d5310096201a110c20f04421f3213fc16322d2057a13ac51322b2099e2648ece84cb166c9fb425585723b82122c78f221508fe30285fc844b01e44cd41f3856a209a0f6c50d01810486a608120825b387c0c44121ab8a1b62088cb0d26a1041e024906480bf18742f340318e8e00c402f840d06b208fc1df875b05164b2471d8f8101d2095483f82ff092e3e4418740b9a8020c149b1405f806208941eb823f06ae1d6c14592c91cde34045c0813f0892420c18a86b4806300c47c181070e8e08fc1ab875900be0494680850f02224ae4648922f0171017e018823f0eb20f643b78e3a806300c4206823f077e38ec1ac8107024204b402f918f0a221bc486781ab010e1ada096c23f006204840838cd9081a3e0413282550ba6463c378812d0d52430c31b900a825b048408380310ba6463c378867b0752103411f8f8104ca28ec1df8cd904aa38ec096885703da09bc84d81f308823bbc38a85e11b3d07ce2e98cd9081a3e041df86e7234e09fc91f85e107620a4c38a412180620d649b68031047e07b420689370dce3e041328247020e174c51d918f0992024c29a849d09560dda05ac2b7016900c601881f3047e0efc37381070e16099c08381f3047e1b9c1ab8f81022204841be8681050619641224267820e07cc11f83bf0dce089480b825504ca1ebc14986f683e7041c112823f0dce0d5c1df81ed0e8e0a4407e812503e6044409086810d7a16547ab8f4b06fa1e0414e826707720a6c3c38de9103a12748ac82750576237c154426789a220c20f9c291024a041c11f8357077e1b9c0f6822504ce24dca22862f0cde1dec3c0849d098e1af408881f305b203f44b342d98d7a0b6459c829a85b33ff41d881450292198a148c23f077e1b9c083901704aa0b6428982910e660d7216cc23f077e405c132835705fa1ce4399868105b2450a17ec23f077e405c08383570dce1af42ca8f4b027a1f0216cc1412aa60eea15dc94d12b241544af42a996a22d5446a8b5a84eb2a4c54b9055153902e605c82a8820f041c018c3d7006108f618a85dc806341bc018411984265132083c23d02320f5c01886a91c26099412a9163081a1d1c08388cd022210643788eef0c6e48b4438410787ae00c411e8e1304ca095408c90c306b210343a382d904ea1d6497c81070cf60614814844125721de49ba427585b209d408c83d7047a458c07e8e1304ce091c1ac904903da174c17e82a705750bf628c867b0db50b661eb823d1c26099412a811922c618142e981110cf61464438862b1ca5046611e83d722c60b6401887591c260954132811921b2143c13384ec8233046467c868125f208fa16cc1ed07ae08f41ac90491c26458c20680b5054e091c51a42bb857611845d691db120d09fe1ac840d22c602d413f91a685771c8c59d8963253e26aa13ac3d71c5e08f61eb82bb047a00c43ac850e847b0f5c018823d0f0209d416c8f8104ca0d5c3a3837f03da0f5c01886e7047a1e0449b82750c0e0b6407e8f81048e119c13282550e66335c5d7423d85b203f40f6827507ae00c437383570e8e223409282fd047a091c12a826506f2119c80f90c307a2398478b94f10a2e0e041da423d8e8e0b641eb803106ae1b9c4468275024a0bf4a1282bb092a378c1bd83b5047a1ce49a786da847b03a43a38e610f3208f21bdc287050608943cc87f085fb0b6413a8125111a1cd4730851925a6530427b82ba85b30f5c13a82d905fa00c480b82651c761e0409e83d085fb00c480b826504aa38ec3c08357044a0edc1da82870fe10b661eb8031202e09d4373826504aa38ec3c082250e660f4416c813d07621ff435e42d98f021fc416c952a85770f5c01882bb0eb209d41ab874705fa0dec132837f8222041a1bdc0310eb24afc1ab86e7044a3e0424a877b0f020a1c35e91110e7217740a483b485fb0f5c01882bb129e38ea15dc2fd022207b41eb80310dce09d434a837b1a020aec12382550f96106437990970bb10aee17e811107ae00c413a8d01044a1b9c1ab87471f021e0415d844a85fb07b41eb803104ea1a541bd9017048e1f2c018901704aa38ec3c08d0106ae08941e890c30fea04f417e873328ea4bdc5c042fd806238ec3c090171a020f441ab825521861fd40c0877b0dce2ebc28b82fc86f734041ab874704ce409c088881906f63e2a1bbc09f087509d61eb8031141a1f64506837701fa09d41eb80310dce22340f6837f048e0954132837908ce1a9c72f88b70825119e46c8bb486ff0f5c01886e7141a0ddc2338d01022250a49178681005e512c5d786d709160dfa233c3d700623e0411281ed0dce223413a8a0d06ee2ed468081110d021af414e83b908cd28361bb83d700621b9c510825504ca0de450692bf022228cc1438de30d0251e2519c1110eb20d5c3a383b31c52397c34091210db528861eb80310f320f5c01883770dce283495f8759092a1af40888680941b07b458e496795e25082225c6810d7a0a821bbc27507ae00c4373888d1c76405c3bd825504ca0ddc353844b06fe1c4a45bc63309ed13ce378871288970f5c01881ed1c76253c58e437784ea0f5c01886e7111a38ec80b8265129e095412381ed0f962ed445b85bf06ee112c279868109c213e24a7c77b25711f2e04f843b175a41445da4275824a) (ReplayFast.packedGroup 6 0x35fc36086c502ce18ba353c6951afe059c36282a912da1b044b48d09054e24d46e8893082cf1b1453d835d05521b0433f827312561a9c289816709da29dc3778717062e4b32276c957070613b42df928314a5059e50c8a29144a0e0c0b38a271d56288a353c6c129da3e4c52992c1244225e494a8a668d2b0aa46bf86c50d8218bc50a86c1139a284468482a71ba22722317c9c1137e0e0c4dd458b86ce35021e8c50d0db10b8620782b72312201c224808f1cd23fdc35883d085bb0adc05b41158f16183c28981151c4e14dc025808905c20b7438c8cab194606043e6438d857e3fda15cc74f0c5e47aa154c03105521b141ae867f05720e342c58ba9171e17149f3458b8f1a4c7413990ad24b10e3615486c10d8a0e3496891d517510ae61ae867f1c8e4b3c95d42a980620ae434a90cd0b161a9c154458b8b161a9e65382b929fe26744bf921712390aa64958d0d0552296208ac6090a260454397872d0bf63efc8ac81eb15ee1f3234ac35d0c261a9a2c5d0cd0b1518bea7f897e8b1726e43b3450f8a26454a276c4b706fd134615b8fd51e9e41e47b3435d8cfe0d72263c2b7110e1bec05b435d80620d721bfc5cf06fd0d7626384d10d2a1b143178dd906ba143c598435d88ce131c27684d10d2a1b04317858b06ba3762287c5c51651134627684c708ce091c34a86c509a23b3452444ed93ca131e26384ed0a1e119c12391070d8a375435b858b848e53b46ea85bf1d9a0dac1b8872501fa1a2c24e8dc91a1a40bc9ed450f88ce091c8f08ecd0b1513b623384c723c213b412391072576165428744ed8706119c1238dd50b7e13b492486f11e2913b67668a38898f13b434a86c523c228541c184c68dcb375435bcecd279d1ad61a88a1c871b25a41c6896c8d2b4bac233c0310d2a1adc7eb8467244e2e82354c79f00d51a567eb84670d2a006c9968b868d2b119c15d8fd70d2a1aa435b921b0dce1bdc385863b0ebe52e45b284370c1a19d458891970dca432c97f80fd0e6a1cf42d584bf14620a1414f86b521c2097a385d0cd0def119c7eb8a728dcf1a543548fd708ce1adc90d8b650ff6408458846b79fae119c5c346a99fae119c505469588ce3f5c4b24659897e16aa24bc01b22c9119e018849708ce2cd49138b2a88cf125c32c860d08ce006c34a86a78ece0fac88991648d2b006c99689dc8cb300c424b846700360fac32c869522ca04143b1874d163d1a564ed921d13b9196648f8945266a45922d3cfd525ae462224bc0310cb2119c2d384968d0719d481645a780360fac8b2849d01fa1a0c3b187670e9a16fc2d585a70c1a1cf45bf931912b6432495a4683803619761f584a127d11966233801b0bb348943b144978576119c00d928b0ec512562f1863288cf119c2ec8031092e1b1432c865d0d061a5435392af092a1aa409686c51c62108c55446a9a44e267a24ac74f0d8a2464096892d252e1e0424a46a78d8a1a543a7875f23ba408c4a546958d8a2ea2341c6c514d1197615d86c5157d19663628ac68c5f290c9138a3e8bb3125c36082bb08ce3f5c27685d90cb21d3c3608765255e1974377862f156919763af8ba512d226c4718934d1d51196615d874f0eca432c2df80fd15a253b427f8ab5159640bc93f462fa55212522ecc46714c1174e8d089748b17299c9138a5c89db00c449c449788ce4334530446788ce00c427684970d8a27843628a49128e162c591860d27ca12522c5d21b1651125e24b84ed806213b436293e50a1e18342c584950d8a29ea2cac37106d603f4392938125b9162e3628a148a1f1b142878b6f094225b490b8f3714bd14d63418ecc8a1f27ac250895489db00c47eb83eb093a4aec27692dd01fa459415c44ed87d612843b94495869e4bfc2b9954b1d99119e233849489a31b041c1803113be291c94a92af1329119e3c590ad0d82131c268934d08ce29da268c6c1057606fc56895711c81131e0188a10892f43345264495870640fa225c0bb061a1dd21dec66527610aee15d8fd7235a112c36086c5077a125400d8fd7092e0e349cf44978d824d1c233d2af1361112e23382bb098e112c24ac33721a1112e24b8495057600c41ee90d105420c5c1d3828b09a243344bf844b1255134650a8ceb1405131e59a85c51655125e23384970b8a23445c544c1806227e224bc2bb11a22e9224ac34521a1119e3b3801b0d8a4b449f343bd806228541c68a10876f3c744fc42bb85760ef47eb84671f9e0eda233c2bb194e0ef47e7801b08ce46443b3447b8e0a49aa15dce471fae4aec111c22307ba1e3c2ed82ba88cf53fc8b2899d020a2472230c0310571112e1258079197d0fb61f183ec84231e3c10844498cf65182030c57f00c110ee1ee9368883300c47074063808e018a209c0d5101d0f661fc88ba87af02cc84f43d181b641121dfc58b0ecd04b615b9531050621ec00e802111860eec39d812d20250eee19a8f4f0a350cb615b88b92a724ab42ab832c87730adc7ed8e1f14fe52021dbc9651416006c5b2923105510ea62508aee86ff40ec8e0437d882e45021bdc21726963ec2029c08b00a50de608d8ca886ef18ac28b8ff086bb2c9c2e28b2e861f085423d43058c2a0074094940085ff18547ce42fd898212bc7f242d9857e35ca15dd46705021e0432e42b9a3d61d8a154c10522190a7628991590c12)) (q (ReplayFast.packedGroup 6 0x4647bb823502220bf484c86cf0e2d044608c82351eee388c186906b1c520fcc22c86f102221de438d81071bd6466a088cf771c46014433787430f061aec0888711249a0ca405781e327650ca6769832907560a8a22cc7130ef2043c0884119823218443c585ed08223a8c353821715e9046611a81191ace0b0208cc119004e256c08c82470ede1de430a827d29da00c4578845915da220c2478b0e8edf08d401891d70ede0af420889670de2197a4b3c2a70e2e0c5c12382cd1321256e08c84311caa1a9a13ec6d10e2504660188785023217b43a08de504fa406c33792f912b3091c7f48a3c8bdb08d416090990bd9046695f86a7009201343c2871b1ace1c4c14c86f102311a9e11a803104e11a8e35386a2853b182414e82748f0f404c39d83348d4f104430585130d4e474c9b287390f0d255e1ee904e92ab4b1c166494f823e2bfc10b8fb09297047ca7942d3863e0b4a4a3c937277a14124a2c5251bde1ee249fd1cb16390326064915c926f14fc28f8eba8a9b1f1440b85b90a9a511c8be493580723ba4a8d80cd1a590ea658883a915c124c6a349132875b030477c81e3075924b63059374925736246bb8c871b26368c66e82f30a9a07747364927927e34fc6a187051a6524966db93f51b65247e3378221289d2476a6093d92ac123ee987849911f5246e02492e88d9f1b3c368941a875f1d6c14583af1eed24663ac90fd22c219b43a0828b2276401c484c4890de9237e4b28a0b020a2d9246cd45128ed02d633d927b01690cce9bd8aff28c60cca468c7cd0e2523364cd81051235230e9bd81f291770d7c19d91b11faa404c15b8085088222ec3ba40ad86be3f54809843f11760ee419c80ac917719ec0bd86811a82022c40348b78112037a459c64717551fd604f87f489c304a425f94ee89371384288849a915f04a4459488da5964b241d88f5d047a44da445cff51ae513160308fc1098a04a42d5487b94261afc50745d380621d6c14585d32a8e551455e8ef109ca4d64a5584f68d6f105c10a86b690e30d7c7ea48579322092c4ec48319402479c4f64827969212845b8481d960e027c6e1445f8ef2117a40cd1350b4512c62bf84b0901f2e0c01747fd8bae37fa3facb1520a21fd44c747c18f8243ec4d747f58496275a3f8c57d26e91f2e2eb8e368f83453c87d8a0e8f5f2c94590476f809a09c23b0d23f2916214c0af472594fe1b5a38cc34b1be25432159c2b329ed174e3ad828b17024e8c6a0954483e7185408f841d267e3c1c45884bf095a1ce42c08cf90ba607ca182c08b060912ee04784bb1bf514e60198dba896312c48c7851128e10e3630984490962144416d853886f74cf47fd43338b9e4cfc08f837a859f184410b8ef485730cec8d8420b84160b3c08a833b21f21ed49ff421b81ba434a08ec411263e04741c6420b859e19fc199878b0572255c85685bf1bb24d1a0dac20b043606d215cc333059e045410b92810b7e00c415c876086670b3c37d81150cfe0ccc98f811d1ace1c649bd8272823b12c408e4719882239a416c80b68e173b2c761433398ee00c438c41b58ef606d4867850d066510c630b808d24310b3e38581150862107410b86b720c2043c34082ce886319fc95d81150df61c2c9e485bf042e48243bd93f90d6e1dbc01886170cfe0e543d78681005e1c9411a87990dae4efc29891d903863fdc2184725a79216fc38586fb022a085c904877b0d6e0e5430b93f90ede1ebc0178681277e13ec2ac8725113e14c414f828506e91ebe08786f702b6393c0e042cf883a43b49ff94590a260b3a3ccc271046a3c923c3ce050daa1b6c04390d48f0305ec203476f8a2618ac3168e05010e03048f187390d0205f4a5d4725a7de18e21bac3750da91c8e288802e8e3326f468692af27511a8e20886a70e721a8a38ac60b239e21c237dc67f022a1bec10e8417272e38b42ed92ba8df70454a578d7f0d8a045481286fa8e1704546bf86c50cfe4aec9bd86fb9bb64f2237bc17b021e0702271c50d2ac1138627184e08dcf04a48c346e599f22162196c32d23611ade08d91868d4f144c9f041ed8dae1b5415e81ec8d47185c289915923a64d94445462f8c82313a2e9c3bb28020b6c36d86d70aae50e22cad3eb1ecd0c3e20b83dd061d143e7108ec91d2513b679694c500d10e361c68fe4898f18540bf88af02524d8446142cf84a607ca08ac03102290aa666486a319c904566bf82cf055204541ae84c709da143c94d82e08a1f1b149ce44ed9afe1b141678a14898f35fc33f82cf05521b1408a86c106ba18bc4938a75098e059c4bd44c78d8a19fc95d824b25821b942ca8a5482cf103c15b82e102ce131a167c115059e1bbc3e78d0924920a9c38b831709da24e495789a924ce2682276cd7f0d821b1431790e70ba50b3e6bf86c10d8a0d7428784ed059e2e946ec85c5171513b6317892509da299c9108a530c4312dc4fa450f9ea635fa0b3c4490b15045608a81671afe0aa4362835d0a1e2b4c31086951ce2275234ac6c51551188633a82f7054e3744554450f822a18846bf411582ce0aa408a8d0907060a9c2878dd1153e499c54c450f9596499c561411585520d746bf867f04e61a9c34a81670d821adc08a8aa5216e2e5a167c5db12ad045636085131f2604541678a8f24422a6a08ac1150a1d1ade3608ad082cf) (ReplayFast.packedGroup 6 0x354c6ab86330bc618942d886199f7a356a2a5cd591aba150c06180b30162152c69595b718fe353c0198ee90f4e20cc2f7d58d1abd154663f80331ab2150ca8c454b80de35646ae854b0142015c63f454b81861e7479c8c7e8a2733cc287cd57099306440ca8d0b01d6460223ccead058e11ce3688d4c88df3dd463f442f8a264ffa1edc90503890e560bf82b707290ec68619407005d0e9e9088a12872b22f48e843939caa50ea1bac45503ea143a013d07b004d0c4e92f81c085fb033472b42bb8626373ca40429d9252041452b42218442196a13cc5af1f9a206c40985ca84eb17dca51426790f6282211cc0731ee5087e0668eb11d8907b6380856c8353178c137409f9de20a6a012c40b086a0f1464191bd2082418c15f8435079200940d481ed0d6e3f941c98395013d07b60d48025078a418c15f843507921adc7f2811d072a4c8a0d4d2a3004a05dc0bd92e708160f2482081a9078a46f483182bd057e274421a83e5089e07b423a932708e21de4060821f227a113c1f283c9081610d483192a313a20afc15e9041237a0f140d4802525ce05ec0f6932708e211d43bc81770182087c84d826f1b45087e00d8031043e3ddc04f8b3719a6429c8eb8021054213dcae3855921360bf210fc01b0f36071c027868106ea426c6ce8d9b19b62c1c290935d166d07b610a8025a37a0f6c21a83c5004a11c423c81ed2546077c0fa83c9208206a48de803102ca418c15f821f0992435413a93171fe23b7c84d8b071b39087e1e489d1078a10d4012847108f207b4647803103521b545a48cd304720a920f6c1a9078a46f482089d104ce1b5439989ff22e203647674025879206a41e2803120c60a9c4e892a3086a0c5c10f802504f20a740f6923f240e0a4c7eb842e853b366c1d38cdb169214846ce427993a20f240188025068641040d491bd20c60afc9518fa720be09bc80685ef1d9e2ed43fa8edf086e209c3e04025843e0d0c0d483c508160d7c8de904113a24a8c00d827928aa417c778855904de17bc76783a705760a4c6af8c871b4e364c0128cdc84f3006c1e28da2843f0d0c0d483c508164a8c21a83c90c36087c14983b127f609e46fe923f0bf63fc43bc8f9f08ea0a740a6801b09f64c6a10fd1bd043e0f6c14e41ed83520f148de904103d90a7695181f50c3606a401881650792426c7f8827483db18240f6829c886723344b8427592de34c450b421f8c360d0c18b81a9078a102c8209063054e274421a83c908ea1de40f686d50dbe3b3c1d382bb043e26cc2a5870c843f00c410f9457169201e449090e71fae258a10fc95f02762cca0f6c7390e6617ec4ff41a9878a46f48209063054e2744951843507920f9422786d30da206a43bc878f22ae11cc0f6821f08de0bf418b8031070a3f5c217801b08ce369c6c48d3b190e09d40ee8433019a48fc4058e7b1a0910be50b8bb521ce26da17ec3851b0e36946a38d39039e0c0421788090f42321401b93ca843f07b423992a303521e3c8ab83c52082418c15e89d1086a0f24238821f21a6143428b80990576426c6a38d9d1aea336c165854a83db10d4a4b92a302f6418c15f81771de2145401785530686102c82086d103521e3c36981ed08de4b9c2398779237a0f247eb82fd0096446c0e342fda2ae0f1427b809f05f911ce0d4877920c60afc4e892a3081611cc0bd90470aa211bc57a8f770d4d15462398435292d11ce95181a90f1e455c1e291bd20c60af44e88435079211cc23881f51236530410f90d30a2e1d8449585bf0036426c4594473878a4a8c21a8293076237f491f85171de106a6831840b0da20f1415e92a3086a11d423981df06863bc423b8517035248fca5386188353102c1e2843508ea4a8c1f283850352445462a8c51189e312462987010aa1186621a840b078a11d4951847303be3bc428b88530a1a418c15e834308ee46f482083c9057648fc4ff922902be320c7eb86192136175440e455186021544406843284330864060411982321a4a2f6c12919f1131e0f88dec898b1d8c3a68afa8523374c3b142838cde386415b869705220bdc14142cda122419c16644598eae4bea1f9c3e30ff90ca64ec827d9d1e2a22135c26d04b600ba11fc0e322f1086e7348408824f1e2c38d87131d6a155c36686910d2644a402881270c0a17dc10d922a824f049c11f82572185081606a856f040a0c6c229423b80ba01d42a38e80822f19fc3af827d003619d468494ed0dde0ca4a5086b30476124408b820b0fdd045e6468117146e10441fc84c6822f15f4270837b005e1c54278811704d50ca63a4827d06521d9205cc615205e4edc9bc858101710eae12381bc84fb21fc13e42fd9b8a368a13ed2710b7e1bbca768d0904fa0bf2194c5bf00363424a7686ef04160bf617e8e5104764c2ca50873511610bf630a812912c240bc39a87ee84fb1854262801f005208ec5b9930b0e6a39120dec01b220d046608c80a308621a9c33784b88223426c37d86dc81470444353811900420144051878504fa53b479184f681470444353804d00920bf40288119014613f427b885f0c6653b49b740a385fa0af412382a70146084c37889b721ca1c5a051c2fd02221a9c0268049014606f40bb871b068e234217ec1110d4e012402690991bc617b405182fd02ae0a8a17ec1110d4e046402884fc8223))) (q (q (ReplayFast.packedGroup 6 0xc06180db01b231fc6a78d2b00ae1904079908f1aa211c422882f304061f6c35d82770cc22292079cd590012357406c8d2b0c82030c67e8c9d0fbe1e8415640098006356406184191a56058c0048d5318fe24d401c879d0f3e1e8c3e887ab0fc20d8468583571e7601941008cc30c76036c70e8d4f0bc611440b78d5101ce03ca1abc3570d490d860048d53083231fc49a879d10420d840018d59015e03dc0c4916f0a1d0d5e0048d53083231fc49a879d10420d8469580031ab202bc0ca83571a16355c07b818908fb178c2824361832200246a98d5918fe3dec3524009801231fa0b1c1cf039a3544079d08f19f9002620c8d2b1ab202bc0798cfd039a00246ad8643055a1e8c3d387e11066477c0b18d570d4a0d5e0cc85f282c7356429f85ee81bf41b46854009883234ac0798cfd039a015c0018d590186471c6aa854101be036c6a78ec50f4245746a68241001201d40388d571a1603dc03440098006106469591c71aaa037c06d8d4f00ae03cc67e81cd1ab215040618ec50f4245746a682410e7a02bc0b18d51026635841fc943301ee445c0044163883234ac8e38d5501be036c6a78d590a82015ca17879d055903ce02b84191a56000c6ac80c3015e423c07981431aa20d841ab8cf302c600d48e38ee91aaa1e742a080df01b601a46a78d5700ea50ba1abc003015e03cc0a1835706c20d7c8478d51083234ac0a4911f1ab611f40c895571d4e4ee223ec1cf1e8e356220cc47d1aa602cc0588e091a9e02bc6eb8cc318fe000c39b873d1ab230b47ba879d1d16106428e85211aae122c13a8d0b096a21540cb8cf301da013c0178e350482351483b8d4c896b000c05882c305960b1c6a28d4d046e014473482c088333dd43cf87ab0066000c39b873d018602c46168ead22d601f416182c708de35140c88d4d1a1608dc02884190582065c73484b506b24284679447d816602c47048d4f015e375c6618c7f00061cdc39e8d59018630b429285131a163dec756819705860b2c6798d4501da013471a841908fa19fc8a64513815e02c40598dd7198635642928e091a9e31fc2378eac8a1f178c287446f80061cec39b873d016230b416182c708dd143e2828d5688df42d46a642ad9d8a31fa097c191006204ba0ffcc7f006601bc0618ebc8007000c352417189fa3832001c1ff0166000c05881711a5638246a78c7f1ab23dd475687a7058e20cc6a68ed71ac21b44237823d8a7e355a0ffc0b3000602c40b88d2b1c12353c63f8d5903fe35842a282f50e0a3dd43ce88470dd107fe28e80031ab214846ab85251aa6122c13a8d0b29ae153c29780b3016205c46958e091a9e31fc3688d4d05de0b1c0ff86e1055907fe61683e507d2354422e823c82e331fc01981711ab6000c6ac864327961e7c3d187a70f561f8441980c71a16144c6a9850f0a3a14840ff450f9ab2030c057915500fa15ac679853f0a1d144e63f81711ab600cc9e587a710661e7c3d58d590c86000c05785251e7624dc8aa85128be713246794473912a342a0b8c00308e602cc2f98d5501be3c0c69540df998631fc0198d590a8216fc06181f50d9e037c3d687d50fbe209441683171eea1e743768d5302e215ac063851d0a421bbe68581ffa9b2355a0b8c06f1ab2150402e80c30c7638742f186ef0a42355c2fb8d0b032a072c0ff817107c22122377c0c3015e455403e90430a251bb67ba879f0fca1e7440b80330a4a3d848aa8e3d004511ce06c8c7f1a563b146ac80030be6355406c8d2b01b6353c2a080c301661e943d38803106611cc2b7863b1d660e046a8447381b6353c2398d588d771084228942f08e2228a2f9c5f30d4b1e5466145f38166000c6af91c71aa6356406185250d76353c63f86ef03da35842f994c11aae52b437f8de883db15140f645f39aa6356429280770006030c61686a50be6355c29f856b0c7647222f9c5f30a9e37ec70e46bb8006471c6a98d590a4a01dc61680b31abe0c5c3838c7f01be11bc3298e030dda15146ab8d61298217cc352446f9ab2030c6af8f750e0e4212001c0031ab235743208d2b01ba0a8a001cd5d000635543ca8cc30d7634ac06485511aad032663f803308de35642a1912f01ba353c63f8d590a8614943688d531a9a0324370c6cf0fed032616382ef00ba0aac83b82291a8a411c36780c903ae076c68580f119f91aee63f81d11ab2150c06180b30d9e20b441d856b0a3a14842928d571aa61aec894446f9ab2150c0618c7f08de1b366ab85210dde15aa237cd610d9a353c63f80dd1a5601746ac846f0dc21bbc75c46e18d9a353c06e8d2b03a231fc6ac8543018602cc37089451aa61b3c416883b0ad6189c28e85e3225111be695806f1ab202843ce846e8d9b3564909882d0d671e8423744738e0e357a001cd5d00061acc6ab86cd1986036c23946cd9aba000c3668c7e88e7353c17a82ef08e63582377c82d0d9f1e847ba46cd8d66355c0528d590a86030c7ba879d0f4e20e4419856b0a3a18cc35dc5e30c4d1ace6ac85430bde20b43d086b31a9e036c35bc46f19851aceae88c7e8bdf3564061856b0a42330c06d85ef1a9d000e6ac8d5d0a86152c66180db01b2353c2f78c7f1a5635640618057105a20a43d080a100063ba22a5cd591aba150c06180b300de152c67e805903b621243dd8829107e15ac28e85250a42) (ReplayFast.packedGroup 6 0x10a417c94d50322065466182d71c91019e0a98d2b029233f40e68c7f00ae356406a854100ce16e42db8d5d0336013c0dc8d0b00e206ec3d687d51d0204cc6a7827919860654a6e908b0bcd04ce001813305e635846db8d5084f331fc02b81531a56052467e81cd1ab2035403385b91aba066c02781b91a1601c42a081bb1d020a84762879d0f8a399c18b81cd1d060644ade821e83773c4463f41b99abe31fc02b915703d6355c7888541000620b411d82ed018215746b081ed04720bd428e85211a9a353c8538cc28337135c27b80648227000c28e85251086330a032c19b00ca054c695406580ca06e40898d53000614744218cc30a4a35620dccafb0226354c0dc847f06c106e60cd8c7f0226354c01c80cd1dd21e7c3f285bf01fa38f4252406598fe09e40898d53032235640328f7b198501960c881b9035606ec685903700e2072c58d80d518fe015c01c951b00ca1e743d1844f0fc208042b1884905da0c6c6a7919d054109e60cd80230bc1066e011819b15e2356a0cdc1131aa6066c6ac826f0bc631fca8d879d104214146ab85551e02502c31b419b9aba1d7c6ad8279033634aa13cc14519fa16c457d419b8226354c31f82791aaa38346ab8c7f1b8a178c7bf8d588227066c0118d5b0226355424e80fd1ab22bec2da85ad19fa051469586430b2e2b920cdcc7f0046054c695814919fa17840898d551ab2019c2dc8d5d08d62c6c6af87070e02353c6b083090aba417c3ab8dbc8227013c0118c2d1e1a044c09293d90cda49343ab8af10ce5049601895568227043c011804f1e1a122401789091925008e07e85890046356c08981251aaa0ab467e8c7f05de12241ff811f02c224ec0fa83a50b9220d440987c50f463e147ba819a874b16c41d243ff824a355417784891ab2008c6ad81130c7a0e967a08d5c85df31fc6ac80231ab6044c0928d551aa640ec17782c1aa361e9c419893706ad0ab60118d5b1ab2044c0928d550582357431e811f1c1a0ab2160cf432076386a156cd571aba3fc457e923f292504960118d5b1ab2044c57d85b519fa051469586431611048e7ba87a30f4e1f8441981230b5e16d46ae8cfd028a34ac32180c71ec6342c29082751aad048e7ba87a310261e743e282ad0b92355c321863d1a5635740a28275058233f2089c02309f6044c0918125097a3fca092c02309fa047c0928d5f0046356400184b70b3a16842568e77198631fc0658f750f4e20cc1d294c12b8a355c6b0852103d90e9663f8f750f46204c76f8d5b0b1230b42728fad074a357431e85cd06ba27f453243a59e020a02177c6430c7a34ac59f8d5c80471754011851d05dd008e6ac859f1aa6162463f80392a361e7c3f28023094a0d866aa848106af38346ab42ef8b3e354c6ac858906ae35547068c7f1aae00e4a8d851f09020bba1abc59f1aa635642c4800308fe047c4218c7f198600e4a8d852505df36e43cf42c19f0a342a156cae31ee90a6e8588cfc846f31fc0388c2d08ba11b46a88d4f05e64232101cdeb054507fe18485571df105d60658ea100f904be29287ad104a20b44278eed058e35846a686d1282e355a079c14d19f903b62a285431ac205d46ae403f8a4a00fa064c5210ad5000e00186a48013015c0e8854322ba1e847624003801235740018d2b1ab219042a180c301da15ac41587ab019201f40198c7e819303cc67980031a5603240578191032a11ca076cd590a4a03b46a940f39ab200246ae80031a5619042a180c3007606641568d5301da4e4403e40ed81923564059851d0a4244a46ab40038012357400180b3015e02c46eb80dd1986353c0768cf301e61f5409782c3058e11bc6a68d0b03ae0904160819701ca3c7a097c0f30f5a02bc05880b31bae330c63f8033019235640618f9726ae01fc6a98d570a3a44a2079c0af016202cc6eb86b3198503b606480091aba214c68581d7000603b411b80af016202cc6eb8cc300de31fc01980dd1a9e35640048d5d0a863dd448a879f05e60bd417787ab1aa235846a683f905821b4416193571aad03b605780b10166375c661806f18fe00cc06e8d4f1ab200246ae85431a8a3dd448a82cb0f3e0bd417787ab1ac235349ab86d11aad03262f180c901e6342c0ff8cc3032a065c6958cf301ba03b4026829a81db000c2f180c901e6342c0ff8cc3032e33cc076800919f604ba0ffc00900061cf42f180f319f6180c68580c903220364695819319e603b402395590a323ee2079c0c9032235640048d5d0a86000c05780f707f6061c6a883ff03ba35340798cc301b6036463f8d4f1a56416432084510fc235f2079c0030192064407b80af030e0ffc6a6807307f6354417c80091aba077463f8d59001235742a18033211903266ac80091aba03cc66182031a5631fc064863d1ab607fc0a68cfd06c253741ab8d0a86c31b3c3ea435781ba353c63f846f10a907fe0048d5d0006075c0ed81dd1a1633f46a883a520e103261018d2b01e6330c0048d5d03fe02942a585511aaa03246ab41ff818635640048d5d0a8603cc66182031a5631fc06e8d4f06c20ab46a980030c4a0d5c67e908f1aa20bcc0ff43618d9e20ea1abc0091aba02cc2dc85b10c323552156c52527223cea101c0091aba07446ac8641018608040048d5d03a2356432085430fb6058e41c862681e735640048d5d0a86)) (q (ReplayFast.packedGroup 6 0x14843e888331aae046c6aa85410ade18ec0928d5d22ae535c68585e31b22032469541259d7215340798d2a823713c47064113800233cc0cc8641008903260008cf3032e03943ce879f0fa21eac0b7800119e6065c00181d703aa35746a885551c1637ac06440e981c616e4314917c80c70654aaa4061800615bcac687011a9e05cc6b04059800233cc0f781e503d633f46958d0b0326327201cd51b1d9624da019c55909d5002627e82c08003000c0008039001200cc6a980591aaa018467e80e91ab2044c0318c7f0266046c66185430a7e3924aac8d5d1aae051424883c10501018e81d81450cb607bc22340619ab231fc03080591aaa00cc6a98c2d023615143558d6080c304c4030800902c101860198d53001200e40008003185a01846ae865503ca193c6ac811318fe04cc08d8cc30a8a39244218d6119420b8c86a955d1032018a030c0611a1600246ad8d291c2a1e8c63f80331aa6048ea8d8d5880c300cc6a980611aba31fc6ac85430235018601c81eb22de22546ab85e30066354c000863b1ab2251c63f40599ab200cc6a98541023631fa019cd590066355401c800300b220b43d080611aae1adc298884280b300cc6aa8059024600242a080010c7631fc068856b0a3a13eca2e4123807200c485040618012356c01c80010c7639fc3d08d990b6a33f463f81451eea34ac0978cc280b3002401c800300b200ac24580611aae39dc6618521026631fa02cc5891aaa31fc068816d01a200246ad8541000218ec092856b19861474091404f8aaa528c895851d1986032c2b5403398fe356402c8cc30066013c24480010c763dd43d38833026614742908d570aa618cc09b95550dfe054c6b081958e02357a0a9c4890c76000c6af958d1a9e0c24060821104be350415041378006150c2a28d5d1ac218b453f84ee82673dd43d388330f461f840628039000218ec2b585430a8a14fc6ae8d611aae45bc23c8d0b1a9e031c0768d2a80b3356463f80d10e160492027c039000218ec001804f1986210c02c8d58824b00e46ac80031086000431d80d100cd016663f80d10249013e0748cfd01d6342c0e9807100b200246ad80010c76000c6168c7f1abe35640628f75009e1e740ca87c51a5634a46ae81e50ab21aac0608d6105da3dc2004c001026e002409981531aa6167c244945d0c1e3e920a9cd59026604dc63f811b0a7e0d5a004c001000600e4421860f026e00242e7859f1d8d002600080030072210c3078137001214cc2ed8e0c801300240238137091213c427493d88013000400180391086183c7248c7f185a3a0c16d815305c6353c6a68d5d0cae31f46ac80091a5504de0008c7f0c7635540998d590a82034408d8d530b3e04dc28e856b02db06ec41641538c9a194417141378236354c0688039000218ec0018e7728ba330c24586cc8267176c000411b8072000431d81132a363b2c75d40a181421f7a01ccc7f0072330c0d98d2b0356342c0e580010c7606446ac80d51e89019e28e8531047a15aa01cc001032218ec01c8d5318fe019c6958d59008b03147ba80450f4635743f08c80819335347af8d4e80cf00e46a9819100020694685811b18fe18ec6ac804f1abd01960e987c50fa22124733816d05da10b41c283e508863542027c1d3006603140118f750a3a14843ce87a71aae1f4441994dd0bc644a4898853d1ac21c042b74039832231fc7bd8d5880473dd40628f78800b26f441840018072000427d80648003356400080391ab6190c6958005009e3572000cd590046051467e800101da0a8a000c0051aba008c01c8d5b000216d46aa804f8ab23c02000c023000a35740018c2d009e355400081d903a6354468581a523ee06b422e404f800a35740f280671aa6013c6ac80030912156463f80d101820bb48588d0b01d606947cc91f704aa00ba000c0391ab6356400080c90f3a563c63f40c9902e1f1426c8015026d008e6ac8d2b01aa00146ae80671aa600e463f8023025e330c7ba804502c21e9c0f788330992355c29f80c8825f03540018843024b14742988d570a7e3d22011cc7f1ab234ac0028d5d00ce354c0c880450046330a022c0d500663dd43cf87a30f561f8403e908b018e14743774023832231fc01c8d5b1ab206ac68581cb1e8d001601c8d5b1ab2008c0c88c7f000a01146954005800a046e0a28cfc808b07447a34005804606446ac85430072356c31e81db0b6231fc02287c5023604dc695800517c1008e6ac85430072356c31e80231a56051467e811b008a31fa08dc5b103b61f1441c8d290c4a342c2f18852808b03447734023807201140338d53004603a409240a981aa1c2a050cc7f0f42546a033c49d007213f4032404583ea058201ccd5900ca000c2df8153029234ac63f8cfd00ae019c6aa84f11aa6357ca8d879d0f4a1e844108803014235740228d0b00e200e46a78707025e3acc6618d51008e0c9c6db8d608143546c3d388330f461f8406a86410a86327475d8191022501162ac915703d6355c23e86308073546c3cf87e50f3a1f1401c8d55039a015c06a8c2d00e2039c7c28e670eaa02a405088490a8a14fc6b08d570d5612440998019045200bc026811b1a8a044c0224133890616ea054d51b0f3a1f1473387a710661e8c3f08039039a000c17680a90266354410286411aba156433c41338006) (q (ReplayFast.packedGroup 6 0x546c3d187e10a82017404c80091a5603540008cf30006016406082ed013a13ac685409d80e2072c0c982fc813300246958d5901aa001c6a980031aba150c0e88641002e08040c8809518fe0084a8d851b01271e742f18162802f001c0508d528013001c6a980031ab231fc02b80d12a361e7400b8d550aa60024060847721a6078c6ae8d0b1aa2150c771806986020be43688d60801300246ac80171aaa154c0a68cfd000e354c63f951b0f4202ec6ac8c7f01a2015c00182031aa2076415180ed0f6256946a64017801203cc2a080090022001c6a98c7f2a361e743e287a101a2015c001917d1aba194c8ab84771a160bb403881d31d0100460008cf301c603ca003c009000233cc0088cc3023635546ac800b019606640cb8d2b1a1631fc003879d029a33f42a6830b1ab9004624580090a62012c00880170baa134a00bc04b000614c404a80692256182c00b40698012356408d8d5518fe03440dd884b0a82357c2ab8d6106221c043714017800614c43cd930d00d200046798c7f006a35640688ee90f3a012c04a912b239e05f406240119ab2000c298879b0096025424584cd051e19fc2c4800119e631fc01a819105860344774879f1cb21e5c08580e1002609ac1278d44801300440048d5c8023000467980111986356c00b851d0a6235646a98c7f2a361e7c3f289f102e2355200bc555000233cc00b8d0b01ca00446618d5b0006024c6a980c70132025c0c8802118fe3ca43df851b0f7a02742f18f3c818f000467980931aa6155400b8d0b0022330c00182c3018e0084024851b18fe35142f1906d1a5611dc17682b11a9a08b415587f70f42048a063c0931aa6000467980171a1603940088cc31ab6000c04a81911e521ef40638d2b036e0312063c00119e6356c00b8d0b01ca072c3ee8d58818b10740c8854f0aaa342c0008003185a1bac3c1847703ca19541588d4d1eda35446db9375112d024e2aa80170022330c0008003185a1e6c2978e77083a1bac3c181e50caa18da01dc01d06ce404c04940178022330c0018d59001235742aa85f703d603041768017032245bc0c5801d01ee02540498fd50a3a0b0c6db83071ac2353c2a2847a802f35646ad8011198600246ae85550bee44ac6a9800119e6164402181eb0006030401d8cfd01c63ca43de87c31d16205c40a8df91aaa18cc28e84a5002e031485781a71a56190c9a040c585da0f9415e82af1a9900ee0048d5d0022330ca1a8d848013356427f8c7f01a20022008c00119e600440228d2a8023000467980111a16065c005401189fe00ec6ae85f718fe356c0638d550aaa03146ac800b03223614701801119f9031e27f803b1aba31fc00080c71a16002c0c88d8502bd031e248800119e6065c09940118b6a15040008cf3000630b431d80c71aba17dc23b86550c9e42bc176801103b21e0c1fa8d50818f15040ed80e8809f000467980458332002a01dcc7f018a002200ac5590c6614740008cf30c7201640f581e503e21f6c3f18d0b1a56354441981931eda35646a686d10ad615146b040099ab6355c0008cf318fe00d46ac863d0a863ba4aaa879d0f46205c409803b002a354c7e680091aa900ee40b863d1aae154c2ab8d551ac216bc38084dd0d421d8c2e540159ab6356431e8c7f0a86000467980351dd21e9c419856b0a3a1e743e2914519fa015c00191290bc640bc00a80c105da3b8c68580f10046132c91990471fad008e63f8d5b1ab2000467980351dd21e743e2914519fa00543d388330c7a150c27d80611abd00560008cf303c2079c06f8d2a80170a8c02782c318fe031c1508051000233cc02280e51a16038c67e800b01c200546ac80cb0076000c0118f750a3a14843d08d5709163f7413a82351aba35342a181131a5607fc3388d611aa2077411c404f90aa31fa022c0c7000233cc01d8045009e122c63f80231eea14743cf8e590216162406482a100a213ec26640c9800233cc01d80c7009e31fc7ba879f1cb204241b4810b0b121e743e888550586008c28e848b0aa618cc15094b10d1e0a8c2f1800119e6000ca2880c103921bd489381811a15013e0008cf3007635646ab8521004631fa022cd5901960004679803b18fe01146ab8f132115011663f85bf018e3564065800119e600ec03b811b1aaa001c011879d0f3e1e9c3e287d11cb220cc08580451a5604940278d5d22fa03ca027c001019601dc08d8d55000e1e9c41985410916194c02791570191049608d8d550b7e15940928646808b35640008cf3018e127408980451aba18ec8ab91511b22342a063cd591aa63dec63f403f8492476a00acd5901960004679803b025e356c0638d530b223cec01f87ad002a0e7a063c6ff1ab20004679803b018e355c290853f02e9031e0978d5b0dfe35640008cf30076031c6ae863d0a8604c2063c12f1ab635640638d2b0c86011463f40c7818e122463f8133800233cc01d8f750046147431982750193178c0648d0a818f04bc6ad86ff1ab2032c0008cf3007601dc6aa854102ea14742908d570916031c695813304ea535c68585e318fe032400341339ab235542a08d5b0dfe357431e8131aaaa31fa063c541000233cc01d81750a42355c28e80cb0c86417441787e10402031c0e88d0b04ea3572097c6ff1ab2032c0008cf3007631fc7bd8d531eea008c3ce87a70a3a) (ReplayFast.packedGroup 6 0x41c465d8765128101661889198809f1e0c3988400808b2b545d581fb12dd010e53f8886807f29e435f8a70807317e46ee403383fa4c0432540238cde0cd412d826d2a661464017401788ce0eac1ae40158c2e107404883db05d1004650282668017033c0fb400781160b9a001c60f0c22119a000c003000233cc0038d57002a34ac0058c7f006a00e46a984891ab20344774879f1cb2005c28e852119861e6c7ca8191036e012c7c68d0b01ca042c2c484d300224c346ae83b1007d004601c8d53002235640038d57002e1484661804b0a3a00546958f8d1a1631fc06880330bca008a01fc0151a56005c28e80391aa6002c6ac80071aae14846618f950912012c63f800119e600d40688ee90f3e39640c88f8d1a160394085858909a653ec3d388331abe14fc0198d5b000607942ac86550182018470d82ed0b820a6a00bcc7f000233cc01a8d5901a23ba43d38833000e355c29f8d5f0066356c00a8d2b0ad615b431e8d5d03ca005a01cc00119e631fc01a86a9000233cc0198d5b0b2231fc0038d57090200d46af84a91a8a005469580030fca3964252851d0a46330c94e8191034e01147944033802231fc00580071aae13c46ac80431aa500466ac80071aae00446a98c7f2a3600e43ce879f0c762084019850523523572008c00119e631fc01a800b0912139c99c8d590a7a15646b08d5d0022356c31e80628023002c24484e726724f6400a8d2b0022053400585591aba31fc6ac80d11ac214f434c800119e600d40038d5700ea33f40ed804f007e353c17a8ebc809f31fc0688d61000e355c03a8d4d05f6448c41e94bc807f002c2ac8d5d19fa076c63f80d11ac202f405f8057002a34ac0038d5700ea0004679803f0f3a1e843e287d10fe608fc6a8838508ca3a6c22195ab1a1500fe63f80d10002456c679400b98fe000467980350016001c6ab8c0f1aa9002e6ac8d5500ca356c01f80151a56002c63f800119e600d40f085ad0b66001c6ab84850a8e017403a80d100ce3ba42e0879d0f3e205c72c94cd009e050c070879300b20432027cd55007e0054695800b18fe001c6ab800119e600d40688ee90f3a1e7c3d588210a8e013c6a98485027a01a46618f950a3a141a034c0151a5600fc0f08d55000e355c0008cf32112148468594d32085019e00a8d2b000e355c0008cf3006a034401c8ee91aa61e9c419856b0a3a14847ca8cc280cb0054695814d007d002e00a8d2b007e053463f819100ca002c6618d590096013c6a940659aaa356c2d78d5d18fe00546958217002a34ac01f81e100ca00fc07a800119e600d40c880151a56001c6ab8d55090a017403a800b1986069c6858d5901ca03440278ee91aa61e742468793045200ba032c191002a34ac137800b125a069c66140598cd60d4c394403f98fe00fc0008cf3006a001c6ab8d55090a151c2348d58809f001c6ab8043aa361e744109038807f33f46ac851d000e355c00a8d2b0006148428f8cc31aa6012c7ca879b1f1a06440db8d0b007e034463f403f83a6000467980e31aaa005469580071aae00fc3e387c90fa608ec0b782ed0bca35740f28dd70aba358417a82fb1a9e0b5c6a6403f83a6000467980e3000e355c6aa854700ba0054695807522fa35740f28c7f006a3ba411b80650f39005600a80431aa500560038d57002a3564320803e8087013c66180151ab2190406a81d1000606ec3ef882d00ce080200ac0071aae005429f8d58802b024c6b080431aa2073c00a8d5b1aba001c6ab8075000233cc0018c7f006a03349e580690f460be43f090d500b2190c6ac406980ae01a2049c0431aa20c040e780071aae01d40008cf318fe015c01a8e6a80d3392c9e540678322019c73b404581ca342a021c0151ab635740038d57000233cc0018d59009e03543218cc31b6e358463f803500724f2caaa8d530f3a1e9c382804b1d1620cc6a78067012e429c08382c31a9a35141168622802b00546ae403f807231fa019c8230352141200ac0071aae00546aa84850a8e01740008cf30006356463f8d5f01aa00d477481bb0f3a1f5440b87c509b60c446db8d51039e56946a690d503d607bc6858cfd01ca064c78494d51ba204d200bc0030e0e1c046a78b591ac100560038d57238e354c2408d590a7e147c63f822f2a3500265af826e800f000467980091a56001c0228cc2800f024c6ac80091a56001c6ae86410a86035428e8098800f001c6aa80091a56356406a800119e6005c6858c7f20da178c7608014802f07ac0194007800233cc0048d2b0142342c0c981cb01ca01c404e80170126356428e80071aa6000c01f82ed018207c40348d50807f150423f805d01aa010c4248e811da2398c3de88111cfe0424253803f0f71028600b809d03d613aa04ec0931ab215040048d2b01aa14746ae8641013315ac0548c7e802f024c6ac8541001234ac06a851d000233cc2aa850b1aba005c0e88641040215ac0c881931052342c2a6923f19f9024e0048d2b000e354c0008cf30006356406a8099017a14f42aa8d5d002e074432082010322064c04a8d0b18fe0074a8d80930311026604c80091a560004679809d1aaa18cc88e85e31a1641b463f409d98fe35640038d530132186c0048d2b000233cc27f951b0f3a205c3e88f61013a18ec8ab8d0b01ca072c0c98dcb02dd02766ac80071aa6))))) (q (q (q (ReplayFast.packedGroup 6 0xf340dc81b300b201c403a806f19aa346c0d781ab078601a20dcc1b30eb201640d6807500de01cc0dc8421038a0f3466a8d6b034e378c69b83b308a20904a258d70838b01c403a81bc837301c403a81b9037b0f3c68d41b980ea01cc0dc9263079a35aa0dcc075079e360a0d9c8a1115601c44ea889880d3226c8e6887880b306b402c9157115621cc034806f00e64afc0c5cfe3122101a645088ab088a2264211807107c6346202cc05900e201cc1f788a080b301640d98069035e06ac0c541b59a5e35b20c5c8ab1142108c44c83c3031501a60de88ab1142108c44c4059835a1b446f186d300b23f9c48594c11ac901660d680590da61b446f18fe71bc6530403440598da606b436881b30e8206bc0d892a70f0623e444f8059034e249c48840598da61b44953889f1bc618fc4888d7b0ed61da42ef90871c1a016448541b383661b440d681b9036a1c4c48841b98f0a24440dac873205622aa0d9c07100e6345447c807100e632bc68887410c8218f46838d1322ea01c4039876b1a1d06b60d981ad037106ce0d981b502ee081c90741b5836a06cc20e86170396483c0e2807100de054465941cb836606d40e583fd21f206f49e941cb856605ec0da81b328b210c440341b3839618540d941cb835a400a0dec06f00e60f3c66641bb879a33520d6c42f035906ce78781b2835b23e43058f0f035906d620e81b50f0a5404a529002837323b4038807500e617ac80088a0836f1a0419a41b5812206ce47c81ad80ea01bc4888fcb11810696042808b01220e540bb817b056e4624021816d0d022362072c8ad1b8a03920c9c19321d2245a0d1c2b70b29066e475807100ea17ac2bc88e08327066c0c981a311d601d46e688e0834723b482685d700e201d47e28dcd1189066e0c9807100ea239c0cac8d30af217aa0c9c917032600c482687890e8206541be85df10b90656205878929ea065493a88ce832b41342ef887c80d3242c037807300d2066c6608cc50da21a6c665406992160654037807319a21b44034419b80de1a7434f8ce70da2333a0cac07500de338c6634193806222840c5d1cd111104ce0188884815719fc3af86fb022a082c055810d0266005c0558990826704248e294c51e5a28dc08d828f208e201a08dc2b711721e1c9d686d882131ce42c0857d0afe05b41dd8109005d043608680ab002e19fc8f0898d25762c0c3e78272821b04342e38ff90156082c570410d8156005c33f92bb04e6262c8f087cf15d102ae37d810d145e1bec086820b022a005c05581f3130d02ae91386fb021a4d0c1058115002e26140f980aa821b082c08a8017021a046c0c9819a8237045408681950316005c0d281a30266268c2bc80310e9e046c50141a5a44e068a0c5c4110315068e099801713410656086820b022a005c0c9819503e626020cac193021a082c08a8017032a066e0f98972832b005c3a78e971099064e00b9227135204ce086820b03e60452086c20b07a604343d793d4821b1b14360810d0732489c5ae410d8266045400b81931516293c4cb84230062107408689e6832704cc3af84a103261c7c68685c7171a374484e8b7a832712841ad871e826704cc1cc84a10ebe064c38f85c7171a1f3c5bd4193802e4ea438f4133802e2d749138b4d169e1f3c4cb41178d8a04d200bc0170416006ca7f8031076e280a00bc01723c204cc08b9202831722bc361817f05b206267348406822f04cc0c48031244e045ca7f85d8822f045c3628b8e826747840c48ba5022e2ea436294ff026506260188ab525e224e20c0c6172ac214ec046872282fb06f408a417597f22fd43828bfa82e728244f689e3091d05c68dc8cea82df3f2442d416d805a19f415a86d7214a1b6a0b1d0751721054e7b38402828b016ca6741418956126a09bc6bf163504d60188a1481f7091c07d41338062280a098c6150c9219140fa85bf038e4de403b9014825f254c4b14127878e174a092ce9303263882091c17b08921a047fb93ad0dad046e1a787290a6a4332089d21d15f504362298e8f062e091ca4e82e481d3091c0744007883a001a084c41d0609041e20886f681f70f2caa240f786c651aa030c74b00c103d630a894a801f1be400740f3808e327a076c66f099d03a620e935481cb2c6c2b28d9c81c32c44067ca3d01be033c1af874321b21d641e6930f0cde3f5c7bb92f900ca431c83f8e0701ea3714137900701f233d468182931a3e321476d8d7481bf2c7400d84c481ab091c7eb40cf9fae091c13e40cb856e1cc4a3280c481932df443840c7888a031620782dc81530f3448c40a3895e43f2050c77b0ef21c6204ec24b25a9026619b91888047008c14140938c26130a034c2a919d9019e99781a280cb51243494063853a270a030c751172101763c5871b0676018c06e805d0c1e1d0c236866f0f161e0c018869109321c4c0da84b311a2452c20f81e303be0182031c66f00ba12e43a1860f0f161e0c73e81bf00620cec34884990e260d141a384b308d623446db8e5503d6452c20f80618da2086a02ec1bf024e40343788eef29da40343378fd70db60b540838293213200c48bb855b015e1e2c02e82211c2e2494140405da0b62bec7eb866f0d22014405182430e86467c02e889d0ff6166c2cf90091cd20fdc07d814104c901762df866f0d2234d448f8dfd25e6) (ReplayFast.packedGroup 6 0x32c82685bf082a49a43c4929115de0cfc1ef860d163604dc0b88b0883bb01544ec80cb082a2404a83894315de041486583c91479075699b813383aa19fc018813313b1075658880cb03be26440ee92bf03a9077e01889d883bb04dc1de41d5a55e28f20e9d0df0195044e95f8b1a81bf215c194408b810a022c438835f16fa404c7a7817b0d01032e58e81d5019603ec95d40cb83aa2c4458e80df0df628dc055811503a60e3c3a280cb0226273c4c541d7823e197a0eacb1d01f600c451e8fd7048e3fa20d1c1a30cea3d3a0e9cb1104e602aca018114839f2c3413841cb86ca4e2a0dac10d272606d20e2c10d077d06f65608ab920a906ee90b895e83732a8412589c6836b464c3b2411982320e4a0d9d2bf1e0a00c43c291b70e66256434941b1881e365c71f90d3044e24c42208402835f0d044a841ad8cde54cc15b8f4d1ce640c20b8c171270d06ae05580fb86e61d34260801b06e61d343a58b8b03562e1c07d910680a7000c02984bb08cd014e1bc8052835703947eb41a791ee1a1a0cdcba1002e26a2072c24701c905161a6840880b301640a2419580b2557a0c9c05904ed062e02c8412831301646e0416f80b2398a07bc0592165006602c8018814701643d940a180b2212204dc0591c99024e08494ee80e7026c5ce80a314c601cc01889fb01ee4e0c1f187351bee1de498885a480e700c44fd809b173a03dc8268ac516022d5c0498b9500e63ddc24e93bb014101ce04d8b9d16022d5c01889fb0146298c5c98b7720aa03f4766824700e503de04d937f1739028e04d8b9d0fb22c0204dc0a3160203dc5ca90930036550c5318b570136376207bc0f7134a005ca7f86c50d822e6c1c18b9681ef424c00d9337172a1b1405592951735026e2e18b768127026c5ce8093165a0e645bb409381262e4c105801b24b9024e049878b0416006c01880f682bb006c10540f793f653fc8fa89a4812700c407b8b9d17361b142c489fb012653fc88389a5048e0fac8b284a101fa218459640f79602026e04d80a3806227ea050d28f12b9026e7828b9b0fb2298c86580fd07c6177c0398dff048e476c5cb409396ae25744fd8105173a125c08a407580ea0b241658c3480eb307c1638c2080e70f8c2ef933304fe00a40c64071a41a1c9c90a406f81fa0052032c41102fe1b0c33780650232062202cc05900e201cc037933710e501ce039805911321d3c3b186c5120501be037902b00e7226402c807312164784481839b01ed01ce488815d0f9e21cc07b92af0736240a038c3730e9a2392011c283048e0dc41b580fd069a024c011899280df0164455809b06e61bec03a807100620284051889311d201bc4368ca711de3aac46b406f80de01cc766824719e24342051c8ab00b2026c1b986fb00620284051813387360382051c0590136550c455837300621bec05080a30736223a051c09b00b21d941b988ab0b8a170c1118b5c81430284440409b81ee01643a6874f111e473402c874b121622ac8de88a080eb0164455816f0df604cc0c5840b00ea23fc3a1824511e2489c46d407580b201d4998890a80eb0164455816f0df604cc03a88d7244e4aec11188ee80eb22ac0c5840b00621d0c1228fd704d2095c336947d00ea181c2058691113a4024814818508721fc203ac0591fae095c13490c30cda51f4205875f0d22028c57885e100ea182425988fb250e40a4a7e838080eb01d4037903127c2026c67440a39fae095c13490c328fa102c038806f248a028c3f58e692052061421c8407125a026c65b8cb50a2e1b447788cb90e0632c20c5c16f02bb00c4038807302ba21d443b835507e102867eb824704c60284433416f806222ac02c801b11121d8c3a5890b237a05768e688a082674b4445540e580360a42050c06f00e60b4202cc059032622aa02cc15d01ca01640998fc910d5016603780731fc604cc0188059014205bc50140a181420f8c099815d032a23c40c583ed0eda38e49578b5d0b7e1ccc8fc924311dd06567e4815c831723c495f889082673abc05040e581ca23b403880750bd615e447240e582ba064c4558fc911f204cc450840f01ca02820aec05910c904ce8e680f780622222072c60524a502860cd8193114e0164431807100de06847e480fd11ea43cc4658fe1026501a62e7837a80b3245c0c98eaf07c601a447680a100b201a413780e500e201bc472861d19b6347c0d581a702b903960388075032902862eb80692005016603480590e821d641af818b01ca03dc05091210365028603a806f0376062c02c81b507fa06bc15e88ab035a10443a080750362069c3c1903701420f346c18d3708a235c20dac07100ea06f407b874100b20d7c3ac912101ca01a40c581b38da6161c97c40f780b2062c03481ad00e201d4037817b04de03dc39c83cf1a3632cc68f86d11a423474953889f08c61c1468b40f782f603da072c05903160afc1af87590e8203946b9802b0dc9039602c861500d209bc20883cd265240dc98f84bf01ca2c220d7c05900d206bc1e6807100ea01bc68d8cd502ee04e20d7c05903160afc1af875900d21d0489086d325f249342f685868317016403483cd06be1044203807500de01cc6b58ccd0c6a069c6b78073036a23e2034c059035a1a8c455841111f2529403488691fa221ba034d4a500de01cc0c540598366)) (q (ReplayFast.packedGroup 6 0xfe3a18741007d014e3d395d0809f0bc472d8fb48003000400a4033a0c22482000c72d006602cc05e80530e8a013c0358033017a02cc05f80010efa1d0c396872b0efe1ddc89684f3015252041a5809305ae0b5415b84f700e214dc77e8467031e4fc2038c4f70152024c3be87430efe1d1428a850d17123bf4a008466809f01ac2df8033009e02a48da807081531cb4a9140718eee13cc395912d0e82024c038909b18e501c63a0874516ea01c2049c72d0e561cc43978517174501c62c989f280d700cc27d80bd01661cb4029c5531f3d013e05e80b3017e176ca8b403380021cb40198d690bb63fbc3b8804f0066176c7f7877d0e5a1cac398877f0eee0cac6fa820f23763edc0f781eb02c2056c14b829908ce014c0e1810f21c2429c01793a12901013e01985db1fde35a400083170efa1cc43bf87770e82013c6fa820f237607bca2a8161079650c42298ad4809f1cb43b84033800201ac03880931dde1d045dd874117561d0c3a08bb50e8237d4777873100660f2c62986bf17724ad46f580a880671cac398872f0e5a186c3a0909b17460c5c3be877f0eee4f4c067804f060637c405491f1052e421c01940cf8e8e1d04a188453019b272c0668a2c8127024c3a28ab4812703ec63b407180d61d143a180930c6e01c40da4093800201ac04940cda55e2622061d17317ed024e3a0877d0e621dfc3bb863717b601c49e98c592862013c81e87b120e2030c603917318660a5c628407187963142035c0010efa1cac39887410e5e02ec03583cb0fae04fc62983b5003607c42ee909b18a101ae05780bb00021df43978071052e0a640358deb1efa07c40f485fd012607c40f484210e861d0460d8c0717b631cc6198c27181a033476280370456039c3ce879f0f4a3b6407b87c50fa21e5c41b838707163e142bd80df0156111412883e51e120db2035c7430e8a06d4067806a81bf552c1278acd21221b2a035c7430e621dfc3a0816300d607bc0f2945503d650c45e78c171802302c6178c23019a3b1407380370f3a03dc5da8ed90f8a199c1c38f3f1f0901ae398877f0e8231645ed8c33184e50c401b822b080601ac838879d180e399419e40cf8e8a0c5c3be87410e8e1cbc30d80930bfa05e40c180cf2862114c55d81bd1591033e805846681271d0c3a080ce80e302bc05d80010efa1d0c3a0872f0126078c70490d30bfa033c03840938002024c06f80718e861cc43bf874118923144a2a807081bf1d0c398877f0e8202a462485090806060c067d09b01561b72054c62f1829024e05780bb1efa07c40f487410e8a1d1c5e68c1517fe31446048c4f019a3b14320879d0f46280c5ae87c51f0e399c7c28191243606ea000c77f0eee0f740008ef1041a11d421e8223015100063be93d107ba314c19b83450e861cb43a080930ba6009400d80df1772313434f86bd0001024e6298343066e0d1404980cf01bf1df43a1872f298215642fd844d18a1033e5e68c4f292a1e9c419879d01a202f46298c4d09ee033c0148ef7028614745ff81ed0a9a31542ae8c50819f1d0c3a394ab0319024e05e877d0e5a1cac397869909ca1ae497282930aba137c2fd809317b631746138c690aea318a054c3dd06860cdc198844f0efa1dfc3bb872f1de20724106847507023df40f481590bfa024c60d8bdb181a087c7ac819101e62fb2049c7430e820442038d431015655ba019c7410e8610da00cc2b128a20b9a00ac0cb1d5e044c00a87cb01950056089803100e202a45888093006622d45018afd16ba0e1400a80cb079a0a2c6ff80010b7e08c48a890b904f6128c24f810100321fa2019c0930226032c01992b7163500ce089803113b2033c557807100e6024c1c280cb079a0a2c6ff9551000216fc57d8dc51b4608c432280331d561c1c2b187ed08a5033e0e980928153005405481130062274c1c280ce81530ebc08940718226032c1e680cb00e2044c05480710cfe044c0188385002a03844e94071802a2c5c06f80cb03be37fc2df813100e22d72098c0cb0226037c09881df051637fc2df92b90ef23f0c5578aef020a1f9a098c0df0062032c82685bf002a437c4e9807115d1037e00a80cb0e82037c3c490df06fa24f206fcb110226032c0188015162e250c95c828b1bfe182c3bd8fc3111a05240a68391038e551c15082df01bd044e065809321be2abc01880cb02262c6c22c80928227276451e834f06d6024c4ec8113128604c40998b11147a2a1442b413193b2024c5848113128604cc5888a3d069e032c570856506d6432c123885701fa107494b8a8902620ea426583e31b1904c620e81310c3646fc6e24133947a0d3caa48092822728f41a780cb241a0fcc5774093962e00560998137155e05c400a835f0b4e05c40ea8b110196091c8ed8112802b05c401889d903aa2c4409980cb15120d4495f8b1b23b648ec1b68247093a03f40ee801501260ea20eec03113b2032c4a1920d15de3c842eb87790b5505c651e8137155e04cc01889d902e210742078943151246ac09290ba82e300c44ec834f026e2abc3a981d5162204cc0b88b1b23b648ec82990cb048e12742c7857301fa4a5c5778a8929de46140964171806227647668247269a4a5c5444137819641342df878903aa04cc3a081dd026e250c1be91471b7d04de0ea8b1102660774570805513b2) (q (ReplayFast.packedGroup 6 0xcc0868acf0e8a0434049831f08a201c401ac7430e621c1c3818c5718da26b418a80c68067024c12380350e820004a938743007a0b0c0408033009e3b34538403381fa1d143a187410e8e27b4501807b03f600cc0b9404fa3b632b43838c311d9a013a049cc1d1831020676187a510061d043a287471576272c1918105014a0bc410f8c10807b1d043a3803d019a091c3a08747063e25f44b8403d8e861d0401e40718e8a1d0c0e2406b8efa1ddc77a405b8002002c15180150796016c035406d83261152035c7410e8629e40798a6e80b7000400594910e8e3b3450a40598002002c1514051979a01645df8051002a055427e405980d6016c02c406b80a2018e27e801480b7055c5e6405981fa01640288bd1006e002c5e382f100b62f5c5e1818b17b6018c28e851f0a4a2f545de8015001600043be877f053e0a8c27e84f7029e124488e8fd926563504958406380b22f5c0058bc700b600dc1788bc303162f6c028801500020a8c27e83cb07ba053c5e081cd03122f7c8ec8bcf2aca0e245154059806e01645eb405197ae00dc02880598e0e2f72028c03700a6014402c8bbd00c6002c5e382f117ae035c3a18745064a1ffc40287ab106601ac129806d0a3a148477e904717a901b63bf800100b22f5c01b80d700a62ef4028806300162f1c17883250ffe1eac402883300d60b9c9358eed0a7e2f7c3688bd480d71d043a38a150e861d14a5889991366147404092210ae1018e3a182c3058e1a9c5e4405997ba01645eb94eb17aa14fc029803700162f1c17880d70e861d14383926b064a1474400955b1cfe12245e9869f29990166a75805300a21d0c3a382c30f31014e005806a806f00dc0008bcb001630ac0008c412a4e30ec0aa814702a2310c5fe8c1322e60734229806c806f00045fa8c411796002c61595271d861e8c409879d0e821d143a3803700a601c41d380630126253461d83dd1572026c2b18e310856016204dc01500021d145ae85cd0135024e0008bcb001630ac0498745006e1d1c3a080630002549c76187a30fc21df43bb8c3b07ba2ae4229917308562ff422b814f0296080433181051405026e2ed8c4281271d043a3874500022f2c0058c2b2a4e01ec6218c3b029e0f745fe8ab922e6114a03fc7430e821d14a908b6280e3014c01b800118822f2c0058c2b2a4e00543bb82cf061e1d040c88ec30f461f840388ac914d6114c215820108ad01c60008c3b032200d4761879f1cb201c45fe917301c6042c03d8c4302ae304c22994d480f717044a440718002053c0a58c430c86304a029c037002a1ddc02982cf0e861d140868b6514e600446ec40538e8a00dc3a18747007f045446f403780020f2c61d40118b862522005c03700021d0c3a0874700163104635801101be00fc073805304960b145d88c37063e373c1e28acc80a7000401b800b18d600fc14a877f00fe014c172403f989e002e01b807100f6002c02987430e821d1c049801101be2ee404d83cb1d9a00fa04dc0df0e8e1d0c3a0801100021cb41258bb10e0e1c044718c46812700046228c29058a30e2005c07b006e002c029c3cb1b9d002e00080370efe01c4172807f188a30e4029800b185101fe3a1874101be45fa03dc07100020a92038c053006e000414a807118760a5462980df04661c1c04982c300f601fc16d8c4917d20bcc29c40938e821d0c5d8877d0e8a1d1ca5591d7189614ec479407f8e821d0c5d889f30e8e0044123877d0efe3a3c55383fd056e26cc0e792c1025d01ee143872d290101c601b872d1b9e52cc36b405380a60a545e64053806e2f7406f87410e8600045e58bd70e0e2ec448687470022035c3bf82a5178a024c9e0824b05d60b94a758dcf17aa0e5c1ce853f179e2f0417981d9013500de0298bdd0002033c03880530d321dfc635803718ea1abc62f807f18a60a5403d4037851600da067c28b00e2014c06780d10d5e31ac63a8037806e30a414a8c52806f00dc3a087470e0a285417a87430e8a36ec7da824b0f4e2ec45b0883327ca465490940d1819e0a1403880530d321d0c3a38c5f25ca01fca558c29006e3ed43ce8817299a3194368800b1871033e0298bdc80ff13dc00a407b85d630a4a7580371f6a31947758ed480e3014c0008c4480a701c40008053052a30ea038c0710002014c5e58c41002a1a6461095930f4a0a2c41b80f680e300040298bcb1882005406886990efe1d043a28701188e1abc61e84f709f615042df80cf052a3ebc6109593006e1e743cf8fbb102e1eac3cb8c3f10a253ac2438be705d61b44038824f049a01fc03d86c5242a0892067c0011876014e34c80e100a61c0c3838c6d0d5e313c62d801509ee0004a9387430efe0a5407380371d7e3eec3cf8c610f56122ca758beb05d645ac77f851d0322446c06740538d32038400a828b00a603de36486c701e71ddc3a28115059e0432029c84500a5039e6128295189d038600a828b17ae1c1c34c80e127ce2f645eb870700021d0c3bf87410e8e1b245d88841102e2f3414a8bc501264f0427882eb17a653aca668bd481c31df43bb87410e8a16fc27d84e5171a47ec6b482890181037e396801b0576470a067c4670e861cac3a087450e8e002c165843322fe44e45f94093978a1a145e84075935a1b144da4071800201d45f38be3058a2f92035c001053d) (ReplayFast.packedGroup 6 0xc90841798006278a0bac003160d05ce001909a82e3000ca18416780062ae20b1c00311b90586001891282bf000c54b415d800627da0adc0031501055e0018ac882ab000c55841518006257a0a7c00312d5053600189ca8297000c4f641498006269a0a1c003131104fe0018ad4827b000c5dd413780062d22099c003155504c60018b90822f000c5d54115800629f2087c00316e103ee001898281ef000c50f40f580062a4a072c003126502ae001892e80db000c4b7405780062db201ac003136d00460018a1680170ff493140038156000c07284668007000c01a805723460052001c2470156000c036801101f6299452d800a806b00d4036c0ad00ad00d602b801701f602ac233824701ea01b40018011006a248c537897713d2291207ac0ab01ca119c131800301ea004407d915e81eb005405580e508ce098412980570c1a4e62072c01700ad037e8e78072817715f403940ab802a015c46180ab0176000c9da819a81770ccc02b40adaa860052036c01500da02aeaa1805680db03ec00180ab00ae005c2338247015a01b4766915e8017000c6ea800a815b3f3c02b40ab80ae3ccc00a40a1917602b202bc05701563f5c1238dd5014102ae02b80ab1fae091c2e180a101ca4d7a055c0a100ae03ec7eb929b14b1006e1e2801a80af03ec0018a730e9e48c43b2401d842a0f740ac843b1c56007402b40a181f603dc01891e880db00c40018a0a80d319d405880bb057a1c92028c06d1e9e0cd4a1c840f066a0adc05040178c420052001c0fb00a2005c08780030212045200bc0fb0006043c00b8467083a014400a80ab09c201a40b682b506ee207c6fa82e4802f000c129826100a2005c07d8069802a01a4055407b80f6037a028c10f000603ec05581150186014407a86c5168d014608780fb0df6000c08a80ab022e046c06180e3083a014439d8f4f225218cc00a865d0d8a4f943b285bf09f1045e07d8131026622fc08a80030156030c362811727ca3884aa6858d0ec904ce07d8115000602ac06193c327d104c607d8115000602ac061813114364954548413189420fac07d8115000602ac0618694825f184c875412b8a1a1bc42af4119879604f40ac815f0bb647dc71f8d97075a443a089c0c90de21c5a088c7cd07a10436309926480cb11246a040378bf601ca00dc4350816320a001c0fb006e006c03291090496000c35a836a80eb33ec03940658036045c230403781f600da025c31b07c100de00d867f00ea1d8c3a7897e803700dc07d8015278a02aa00bc24702f9000e01b80030822006c00b8611015200c44ce89ef22122dba00bc0171339006e0d5811f0cfe0ccc0254003806e019400d80030355006e20880310356085c086801b0d8a02a400a8a150bb64af407e93e302b5043e07d820a821b162407ac0310cfe03ec07a406580ca057497540658cfe00c42c494b125d6006c00a93bf015500fe032803e81ef00c48c840f58ece1d8c3b9871d0e421d3c53981a7138903ce111801481cf1e3c10e89568173106c095861f07424edc05c8e011f1e0962071c17f0c160adc1ca953927d60f5c7b340e189ea0052037ce8f1c42091c03740018002379a06fc0010d0503460008858819f000457540cd80020a32063c0011935030e000918c816f000422d40a98002407a052c0010e21028600092c481370004a01409380024e52040c0011f5901fe0008de480f7000483e407180021e0a036c0010e7d01ae50b83511555016e5be8e2880b321c415b80c91b6e510a02bd5c308bd012e30885d11dba253c10b80f515fe1ce4147804b03821b6c518865b057e17d2029c08b2361014615b92e3016e1ac418a88968033059c7a78fdb00321bf2027c49d06fe005201fc66f023100f69709204806f03ec08a402b881e21c415b83bb088210fc0158f6a806b045456740338cfa00a415f836503960bdc93c4011870a04544b28011006200545058b8724362d9498883a280230e1408a8467048e00c47668a0a801700c4505400180160004503400b8002002c01b805100ae549c02d80591d861e743e28839006607d40a881570296004418d803d007e00d4601806d180d00d60009527006a45140278bf8806b00d4619404f83b616c4854403f98ce3014637854303b6028201ec033007a07940548636807b0164019814b02ae05441ee83cb00b6014400a800b0e861ddc3a28747059e5474027803f0079013e000952717e205d45f791d9018500f601b805b0016014402c803303ea055c0a580110c7600f438380012a4e3b0c3d1881318e217343bb8015059e016403f803700b6002c028803303ea052c008803d0e0e1644005800129221a3201ec0012a4e30c46018035a2e61152008c0590066055c0a883dd002a1ddc3a087450e8e2aec01a8bf918ce01ec0088ab9059e2b2201ac05907ba000402d803700161c1ca4887430e821d1c01a8acd195a272a01ac74705222732019c00100160a7c019805907ba005403587450796016c01b8743048e024c01e831f08a2013c08680350389013e01b805b00b2024c00a83cb07ba01ac3a08033048e00f43a18745120e0c7c3a287430e821d1c1b8897113da280c8f381fb02e6123c9238920807b1d043a3803d1396495c516403d8e8a1d0c0868ace806701641ee801500d60f2c02d8051006e002c3a1874500a6)))) (q (q (ReplayFast.packedGroup 6 0x2e00280d50062007c0638615000a009c006816500a606ac9288a030016057200fc005004e01f42088011027e04f4766811506be025a002c07d0822063c049801f00a600c40028055022e04a49fe81ab025218542f4816516264d840fa932526f1015602a818e80b7092c02c402d827a424409f40298022092c07240058062001200fc01f0062014c014805b000b00140c7801100e604fa014c029005a19f4048405b831e01f40088cf9274d01561258010803f024c02d8621000a024c03f879100a606a402a891d0256024c002807f0f221044034801f0cfa072c15f817702464c1c3ba8087025901a6310809300aa046c002807f0f2210444458d730e72023408e811102590156002809300fe1e44208800f00d23424a7682bf0a2235cc10986e6800b009408a818f00fa4abc00280252049001602a8093031e00c4002815d02f2052a02ac09300b6188402a8010812701f40c78093022a4abc02c409386be00c40494097863e0b32049c09b018e01f40c78011027e04f447e92af212210dc9d58114812300bc15f83d50db6155c45440859fae063a039c073021d01f6003803480e7001c01a92af00e61084038811480e7092c766811500a6092c766857708220d7c038845508a613541b8836b03ea034c18c84a3093e03f408085910e420d4c039840702ca42547e281d10a922c2c0ca816f0b7a058a039c2a707fa232481a407186be014c2088191080610040b282a700e2063c12584d521ce425425084a3093e0c747e290350a921ea403e4071882201c4003803f027901c61af831f2122108420082a721ce063c337895480b7185c038805b0126003202dc00700e201640188035000e01fc3c8803f031e10440e5824b01ca4abc26a834d022a127420184071c86138c02d407182ca014c08781ab2129014e0b68052801b4a8c0038411039600340598215162643fc038800f0eba041c01780d1091a138a006c411000e028404281c3162601cc0068053010e22a406d84ff2546024406681ab1f123a2408740918822122c24880e11fb211c2006c4110396003404b812106ce0602039c0a1082202140e08b130386072c029807301b6024406680b70bda03bc0d3848d0926038427b85e0816f028469183f908222c4c08380d10d02394c36a86ad0545024620880a1010a070c5898073082207040e180db08e2051c7ec8ab280e7001c04b812100e31cf473480ed0029014e208813900e2024405b81cb00a601cc39e81410806101c017830d1b8d01ce208813900a6072c03986551626041c01740b782e6064c0d04091882204e403880a10122064c0d0819b0aba45b2050c411057a101c202873b2a55024609c80530822072c0488b131fca39a4017840701be47242634091810a1e440488f010341024604281390822024406e80af082202843da8f6881431ed42024091818211dc0f188c700e50216104821880a7054c0c2819a80170594755816c800f014c073808502ee05ec048800b01424f4c769800681233f54029835900220d3404280e701864a240d28806810b014c0428edd00a60714029821700a6184437580fd1c32063c0188011031247b408740858e7a404a029c08500a6104415b9013080a0d341ac842103460394982813e810b014c2088177056e19d40218f4f010a37d4173405388220adc048805300563f549568405069a1bc4379817701d20392048ce19012204dc08b813d039210dc15b80d90e1233ac36f8317000f001c5414091856e024430b807f249643e43c880b70659072609e8565022d06860b681390341071610b920e8103020476f41bf806200440dc818f194e459c01a41bd827a04fc0b89090837343a40dc80c7006206ee008810500d906e67e7810e836b012486241b3825e00da0d7c12f02ca066a0d6c0bb025e16920d5c1170c3a04c20a5ce250295069e2f1858680e717f403941a18bfe01ca0cdc60100e5064e28b80728307060c03941858a3201ca0bfc5f100e505ce315807282db05fc03941538b0601ca0a0c58500e504e63058072825f181c03940b984ba02e2096c61503ad04862058152823719ec25840278366009a088c0b10895036620880d881ef38dc7a840ed8cf6050205ac40f0169038e2ea85a28117043c90b811480b300c400840538056520a024c351069e03da015d295056e34240c580e3088200ac8d8880706820cbc14980590eea1f3433d86d90242145c0b98d6480574a5415b8053002e038c1af840f080e022c0968113009247240158ff1030a1464407402b80a60adc00b80e3011604b402482df06be103c2038441067e05b409c802b0e361de488285d501d9038e0298017067e1ac49ee82b90226038c08d81110a35044e94e812c82234f74010857f0916471404a403b881e00cc0478531005e04bc075803a80a70adc207929900a60adc0d68d090316063c332824703121a2a072c36b002103661b38780819310841af840708a6059407281670341014e15b840f067e014c0d782e1088204440644053856e1124029833f0b16103c203833b116e1c5c08993ac80a70cec0f1833f00a63c6c38b4053837e078c19f8053044e03648d84053a4ee0cfc10980530d6101be037801080cf07ec03340038006542a0c7c003176901ae001806a831b000c0dc4045800601120c5c00317710626001882682fb) (ReplayFast.packedGroup 6 0x4400392d1027a04541a78117026204dc00580010046000a007c00f002f005c000400f80164b440008117027a04dc01a806d1e5627d400a4007804a001a004c5d50afe33e48398658800f003c968800702ea0074093800c800f0034000801b025e02ec013800729fa0022013c001001a003c1e2801b017604bc00e875b01020a2c55e8b81004e4d2403a4027817604bca9681870b5213b417f401b878a006a00ec00d000251fc1d7401b835606a46ce400f8002003414583c500362af43ad8b81001e027c1c68d408037003400086210cea19dca0a40198356372a006c0010196550c0df80010196550c0c78031001a0cfc3c684f30692004401a824b1d1e04cc2058f671d31003601880cb0002550c310800d066e105409b81c9027a10dc09880110316063c332806123b6091c019922305ca04cc03b82a71df614a47e985730af213fc0d7400d886e00440c788fd0069001e05d81b28003000402c400386de091c0174001800e01b4098810f0002041482a8116800300046538001001a006c1b4800103720dc4123800301f63f5c0c6400d81e60002001c351001a0db400380010372000a006c00706d200aa003c00d000e04cc5a9800d00020cdc20b82e5054e3cd47e9842102ca085420b80a70ef20c4a006c04700a60054006818f23b6062c0028001024e0124878801c801b04f49688001801a000400c8057029e04d40be928f23de12742df8062803304fc000810f00320164036921f0265007e19081f908ad0066000806d003e04dc018800d0032009c0c780378022027401a40278062043c01b8c99048e009a01bc131002224fc4874027a416004200fc10f001a0004036801f0266487c02c401f827e006401a831f00f204ec153801f022a485c84893730021007e1af9091084246cc204928d00210006013800b02660004747906f00210006026803f001a043c09b8001006a00dc02c4001803e008420e8133006200440358e8f1c42091c07e804b062e00041728791054e45ec939404b804204cc01880111c4203f4747813f083a007c1ba84270096115c0fa81c7038201dc0b28fd3045a0b0c00f819100024cdc1558791031e1fe431d92a50fc215a4100404d8062004402680478cde011c9638e8e809b01340c780511d1e011a026c03100de011e0058132807f003409e40278016003401381bd0069009e09f81710266016420e801f06e90036013800d021e04c471285c1022d009e0878031002201740c7800d004e4a3c7108e8f00da03f4123824b006a49cc482925a804f01740068133251e0014036400d8062009c0a6800d028600840ad803f02ce388201fc031004e00340a18021029a2aec923805502a900360138031029a127401f800d02b60134747403f8062009c55d81671586415401f8156804f043c02c8027001a011c923813700ab1274250818f0d2e2d4c09940478062011c0134053831e01461258034808f00d4005849d008e0136123824b0d2e063a023c06b06d5009e013810f007e127401a8031009a0044023806c809b00c4501815102924b049059293031d00fe24e93bf0029009e087802100620044026803f004e41540af403f806200447108031007d013601080310022013401f8e20809b4a5454f4047820a019a021c0231c4101060b284ff0335004e72c8e751c423a3c02083510b12064483d810b031e004c0b592b305563f4a01cc42707d200e201ec0fd0baa06b2011c0fd004500e628185ea806f091c12580848047008c07e80bb025e06b42d485bf0baa12740ba852d0a4e066427f8151283a00da011c565270e440c01140338d122e9c387402f81320082015c131021e00fc82a4023817604bc97e4021803200ac003840f056e21c445c92ad1faa10141b38021004602bc032833b176d008e95686f10f9a0cbc01e91b080431bc415b840f05ca0b844038341014a00840bf4019800e00641af90130046201c01780eb009a00ca017c0232362201c14c802323620adc2078019260e201c1af802f02b203741dc8293290d00be011880700320d7c809800701e20984019402380320adc2078871000e01dc021802f2b72008c047808302262edc18b80c88047001c00c802f00860d7c80982b7081e4c1c93e8871004600cc07c80f100f65204399803901122df428681590362493c08c8fab019d00e67c6815880670d7c80982b7081e4c1c93e8681036e520401c807a805f0d7c80982b7081e4c1c07580b5008e00bc340803329021d6c028404387960066003801900620044045806c8043025401088a8807b0adc9718367081e101402188b880330adc207803d0e760d9c36d805f080a00640298043815e020ca6981851cd1006615b873b0dae3d3c207880723620a4c6f4833900321cec15b86db008601540c1405f856e00f439d86d71e9e1b6c20793dd07f60f64793807500a6201c8d882930032015624a91ae80a700ec089403d856e103c0628fd51c3e02c49e98315176e46c436c803b8a2200ea011c0590046001c036803d021d008e0188023002100fe0dd810e805b15cc02f80ba804f02ac08280f4803f04e4308801f004e00b408b8f2f0b8204c2016c615021d009e30b8136803f18440d581388017002c002811500620e6c008400d800e00fc002400b8062002c0878007000a01f401f8025005a10840088071027d)) (q (ReplayFast.packedGroup 4 0x1b4001818f002e04dc0b0801b000204f40078035004200c4099801100d60db47478019003a040c07f82490ae602ec212801f007248f2007c0050586003a004c00500da005c09b80010006008401a8079000e18340c7801b093a0b4c09e80a9081a13540084005800a000400a80170012045c018806b002204cc1b68e8f01fa001c08495408013008c0028003001205c4099801b084a109c00b8137000204c40b080150baa047c458906f035a00b40088013220614042b380a280470014001800902e204cc00d8425084e005c09b80010262058400a81fd0baa047c458906f035a00b400880130a02028a004c0050036063c0998017026e18ec00086150262058400a85d5023e22c405c81ad005a0024008806b035638cc280822908a6115479a802902d2363a007c00f0035007609284548037000c09f4019a24a0002007c03100da063c01b813c801b41a494f8e5d0d16035c33487b6801701b401a813700f2001c001813f084200040278117253e0a9c7e3816507d200c4099814501c9001e01a805b031d000e0008fcf002a04c40008007000604cc08b88d51e6601b2003c001002a000c0038031002217540da81ac80070034000800b001e000c33a82b7066a134422490791cd200ec0864003801e003433a833509fe04c400c8031001e) (q (ReplayFast.packedGroup 3 0x40988137000a002408b8045000e072409e800f220600d401080310266010c00840078012045c002806d000600040988015000e00d4010813311aa04bc05d80e30002000c0038035004204cc002806d0012045c09888d5008a0054005803d0339002e00d8017026e00140368009022e000c0038035004204cc000813111aa04bc05d849d0016011422a819707ce0db402c400b9f8e010429540078586001c00280030012011408b806d031e005c09b816100361154005930920d215840064009800a01b400b8137002a006c0008013203a0dfc0fa80090266115400c8035000e01e494f83e9033d006694a8013800a) (ReplayFast.packedGroup 2 0xe00540048001002a001400140019c6e0002004c5df0001001e1f18000800b00041f985d70009000e0008599000600042ef93331eca13ec39984fd1e2a530424480bf016602f47cd80f7069648049ff8efd25a609fa002ca871e2a02cc05e80f68007000496d80148003000405680170006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33260 : (runProg 6 (evenMask 217) (s33260,get4 s33260 0) p33260).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h68 h69 h76 h84 h104 h107 h116 h117 h118 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33260 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3547,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z780 u12 12),Z5401,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1495 u125 125),Z6198,(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R Z2346 u125 125)⟩,⟨⟨Z271,Z4291,Z271,Z271⟩,⟨(R u84 Z944 84),Z5519,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u1 Z1666 1),(R (R Z6841 u28 28) u68 68),(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2563⟩,⟨⟨Z450,Z4686,Z450,Z450⟩,⟨(R u7 Z1149 7),(R (R (R Z5686 u36 36) u63 63) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1873,(R Z7253 u28 28),Z1873,Z1873⟩,Z2884⟩,⟨⟨Z638,(R Z5226 u107 107),Z638,Z638⟩,⟨Z1339,(R Z5802 u107 107),Z1339,Z1339⟩,⟨(R u121 Z2119 121),(R Z7734 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u126 Z3209 126)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3661,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z802 76),(R Z5431 u36 36),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1553,Z6358,Z1553,Z1553⟩,Z2408⟩,⟨⟨(R u7 Z306 7),(R (R Z4419 u63 63) u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z5575,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨Z1729,Z6894,Z1729,Z1729⟩,Z2630⟩,⟨⟨(R u76 Z480 76),Z4950,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1202,Z5710,Z1202,Z1202⟩,⟨Z1928,(R Z7361 u28 28),Z1928,Z1928⟩,(R u57 Z2941 57)⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z5284 u63 63) u107 107) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1377,(R (R Z5842 u63 63) u127 127),Z1377,Z1377⟩,⟨Z2180,(R (R Z7764 u28 28) u116 116),Z2180,Z2180⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u65 Z854 65),Z5456,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1591,(R Z6514 u104 104),Z1591,Z1591⟩,Z2463⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R (R Z4551 u63 63) u127 127),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1070 u69 69),(R Z5623 u107 107),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1754,Z6959,Z1754,Z1754⟩,Z2668⟩,⟨⟨Z531,(R Z5000 u36 36),Z531,Z531⟩,⟨Z1224,Z5745,Z1224,Z1224⟩,⟨(R u7 Z1984 7),(R Z7482 u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z701,Z5324,Z701,Z701⟩,⟨(R u76 Z1423 76),(R Z5962 u68 68),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2243,(R Z7845 u104 104),Z2243,Z2243⟩,Z3415⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4114,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z902 84),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1638,(R Z6654 u104 104),Z1638,Z1638⟩,(R Z2505 u104 104)⟩,⟨⟨Z387,(R Z4615 u107 107),Z387,Z387⟩,⟨Z1116,(R (R (R Z5662 u36 36) u63 63) u127 127),Z1116,Z1116⟩,⟨Z1792,Z7006,Z1792,Z1792⟩,Z2832⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z5044,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u121 Z1276 121),Z5776,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2032,(R Z7596 u28 28),Z2032,Z2032⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z736 71),Z5370,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u76 Z1439 76),Z6030,(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2289 u107 107),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3609,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z787,Z5406,Z787,Z787⟩,⟨(R Z1499 u125 125),(R Z6254 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2382 126)⟩,⟨⟨Z289,(R (R Z4311 u63 63) u127 127),Z289,Z289⟩,⟨(R u84 Z950 84),(R (R (R Z5531 u36 36) u63 63) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1689 65),(R Z6852 u68 68),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨⟨(R Z461 u12 12),(R (R Z4706 u63 63) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u71 Z1165 71),(R (R (R Z5692 u36 36) u63 63) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z1897 u53 53),(R Z7297 u28 28),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z647 u69 69),Z5245,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1358,(R Z5808 u107 107),Z1358,Z1358⟩,⟨Z2136,(R (R Z7739 u28 28) u116 116),Z2136,Z2136⟩,(R u126 Z3303 126)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3689,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,Z5438,Z811,Z811⟩,⟨Z1558,(R Z6394 u116 116),Z1558,Z1558⟩,(R Z2426 u63 63)⟩,⟨⟨(R u7 Z316 7),(R (R Z4466 u63 63) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1044,(R (R Z5585 u63 63) u127 127),Z1044,Z1044⟩,⟨(R Z1736 u36 36),Z6898,(R Z1736 u36 36),(R Z1736 u36 36)⟩,Z2655⟩,⟨⟨Z484,Z4964,Z484,Z484⟩,⟨(R Z1207 u20 20),(R Z5722 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z7368 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨Z682,(R (R Z5297 u63 63) u127 127),Z682,Z682⟩,⟨Z1384,(R (R Z5851 u63 63) u127 127),Z1384,Z1384⟩,⟨Z2187,Z7773,Z2187,Z2187⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z873,Z5461,Z873,Z873⟩,⟨(R Z1603 u127 127),(R Z6534 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 Z337 7),Z4582,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1082,Z5636,Z1082,Z1082⟩,⟨Z1758,(R Z6969 u116 116),Z1758,Z1758⟩,(R (R Z2691 u20 20) u36 36)⟩,⟨⟨(R u76 Z576 76),(R Z5012 u107 107),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1228,(R (R Z5752 u63 63) u127 127),Z1228,Z1228⟩,⟨(R u7 Z1992 7),Z7535,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3018⟩,⟨⟨Z705,(R (R Z5339 u63 63) u127 127),Z705,Z705⟩,⟨Z1427,(R Z5982 u68 68),Z1427,Z1427⟩,(R (R Z2264 u12 12) u36 36),Z3425⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4211,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z906 84),Z5491,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1642,(R Z6678 u104 104),Z1642,Z1642⟩,(R u57 Z2516 57)⟩,⟨⟨(R u65 Z415 65),Z4627,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1127 u118 118),(R Z5667 u36 36),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1814,Z7023,Z1814,Z1814⟩,(R (R Z2849 u53 53) u63 63)⟩,⟨⟨Z615,(R (R Z5050 u63 63) u127 127),Z615,Z615⟩,⟨Z1288,Z5781,Z1288,Z1288⟩,⟨Z2046,Z7631,Z2046,Z2046⟩,Z3103⟩,⟨⟨(R u71 Z745 71),Z5375,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1461,(R Z6062 u28 28),Z1461,Z1461⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3632,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z794,(R (R Z5411 u63 63) u127 127),Z794,Z794⟩,⟨(R u126 Z1536 126),Z6298,(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R u126 Z2390 126)⟩,⟨⟨Z293,Z4343,Z293,Z293⟩,⟨Z969,Z5548,Z969,Z969⟩,⟨(R u65 Z1698 65),Z6886,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2607 u116 116) u118 118)⟩,⟨⟨(R u76 Z469 76),(R (R Z4727 u63 63) u127 127),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u71 Z1172 71),(R (R (R Z5697 u36 36) u63 63) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u117 Z1903 117),(R Z7338 u104 104),(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2913⟩,⟨⟨Z652,(R (R (R Z5257 u36 36) u63 63) u127 127),Z652,Z652⟩,⟨Z1368,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1368,Z1368⟩,⟨Z2151,(R Z7751 u28 28),Z2151,Z2151⟩,(R Z3315 u127 127)⟩⟩,⟨⟨⟨Z35,Z3694,Z35,Z35⟩,⟨(R u1 Z825 1),(R Z5444 u36 36),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1577 u63 63),(R Z6430 u104 104),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R Z2449 u107 107)⟩,⟨⟨(R u71 Z321 71),(R (R Z4478 u36 36) u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u117 Z1053 117),Z5606,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1743,Z6921,Z1743,Z1743⟩,Z2659⟩,⟨⟨Z493,(R (R Z4978 u63 63) u127 127),Z493,Z493⟩,⟨(R u84 Z1213 84),Z5735,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1957,(R Z7439 u104 104),Z1957,Z1957⟩,(R u121 Z2953 121)⟩,⟨⟨Z687,(R (R Z5306 u63 63) u127 127),Z687,Z687⟩,⟨Z1388,Z5860,Z1388,Z1388⟩,⟨Z2196,(R Z7794 u116 116),Z2196,Z2196⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3825,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z888 u20 20),Z5467,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1614,(R Z6558 u28 28),Z1614,Z1614⟩,Z2486⟩,⟨⟨(R u7 Z341 7),(R Z4594 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5646 u63 63) u127 127),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1762,(R Z6980 u116 116),Z1762,Z1762⟩,(R u117 Z2761 117)⟩,⟨⟨(R u76 Z584 76),(R Z5022 u107 107),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u57 Z1242 57),(R Z5759 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1997 7),(R Z7588 u28 28),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z714 7),(R (R Z5354 u36 36) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u84 Z1431 84),(R Z5998 u68 68),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R u76 Z2281 76),Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4246,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z915,Z5497,Z915,Z915⟩,⟨Z1653,(R Z6694 u116 116),Z1653,Z1653⟩,(R u121 Z2541 121)⟩,⟨⟨(R u65 Z424 65),Z4663,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1135 7),(R (R Z5673 u36 36) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1846,(R Z7072 u28 28),Z1846,Z1846⟩,(R u117 Z2854 117)⟩,⟨⟨Z623,Z5206,Z623,Z623⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R Z5788 u63 63) u127 127),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2056 u36 36),(R Z7691 u28 28),(R Z2056 u36 36),(R Z2056 u36 36)⟩,Z3120⟩,⟨⟨(R u71 Z751 71),(R Z5383 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6118,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2330,Z3506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z798,Z5418,Z798,Z798⟩,⟨(R u126 Z1544 126),(R Z6330 u104 104),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2396⟩,⟨⟨(R Z297 u69 69),(R (R Z4367 u63 63) u127 127),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u84 Z1007 84),(R (R (R Z5558 u63 63) u107 107) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1704 65),Z6890,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613⟩,⟨⟨Z476,Z4934,Z476,Z476⟩,⟨Z1184,(R Z5705 u36 36),Z1184,Z1184⟩,⟨(R u117 Z1914 117),(R Z7353 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R (R Z2928 u104 104) u118 118)⟩,⟨⟨Z663,Z5274,Z663,Z663⟩,⟨Z1373,Z5835,Z1373,Z1373⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),(R Z7755 u28 28),(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3750,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),(R Z5449 u36 36),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1582,(R Z6486 u116 116),Z1582,Z1582⟩,(R (R Z2453 u107 107) u127 127)⟩,⟨⟨(R u71 Z329 71),(R Z4494 u36 36),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1060,Z5615,Z1060,Z1060⟩,⟨Z1750,Z6931,Z1750,Z1750⟩,(R Z2663 u116 116)⟩,⟨⟨Z519,(R (R Z4993 u36 36) u107 107),Z519,Z519⟩,⟨(R u84 Z1220 84),Z5740,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z1975 u118 118),(R Z7450 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u121 Z2961 121)⟩,⟨⟨Z695,Z5317,Z695,Z695⟩,⟨Z1392,(R (R Z5868 u63 63) u127 127),Z1392,Z1392⟩,⟨Z2207,(R Z7830 u116 116),Z2207,Z2207⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3967,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z895,(R (R Z5472 u63 63) u127 127),Z895,Z895⟩,⟨Z1633,Z6590,Z1633,Z1633⟩,(R Z2501 u104 104)⟩,⟨⟨(R u71 Z362 71),(R Z4602 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1107,(R (R Z5654 u36 36) u107 107),Z1107,Z1107⟩,⟨(R Z1787 u36 36),(R Z6997 u28 28),(R Z1787 u36 36),(R Z1787 u36 36)⟩,(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R Z5027 u107 107),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨(R u121 Z1268 121),Z5771,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2021 71),(R (R Z7592 u28 28) u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5362 u36 36) u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1435 84),(R Z6014 u68 68),(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2285,Z3449⟩⟩,⟨⟨⟨Z267,Z4263,Z267,Z267⟩,⟨(R Z940 u20 20),Z5506,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1657,(R (R Z6754 u28 28) u68 68),Z1657,Z1657⟩,(R u121 Z2548 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z4671 u63 63) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1143 7),(R (R Z5678 u36 36) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z7158 u104 104),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,(R u117 Z2863 117)⟩,⟨⟨Z629,Z5217,Z629,Z629⟩,⟨Z1331,(R Z5796 u107 107),Z1331,Z1331⟩,⟨(R u57 Z2095 57),Z7702,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3202 126)⟩,⟨⟨Z772,(R (R (R Z5389 u63 63) u107 107) u127 127),Z772,Z772⟩,⟨Z1484,(R Z6150 u104 104),Z1484,Z1484⟩,Z2339,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3550,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z782,(R (R Z5402 u63 63) u127 127),Z782,Z782⟩,⟨(R Z1496 u125 125),(R Z6214 u104 104),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R Z2347 u125 125)⟩,⟨⟨Z285,Z4306,Z285,Z285⟩,⟨(R u84 Z945 84),(R Z5526 u36 36),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1668 1),(R (R Z6844 u28 28) u68 68),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2564⟩,⟨⟨Z457,(R (R Z4691 u63 63) u127 127),Z457,Z457⟩,⟨(R u71 Z1158 71),(R Z5688 u36 36),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1876,(R Z7254 u28 28),Z1876,Z1876⟩,Z2885⟩,⟨⟨Z641,Z5233,Z641,Z641⟩,⟨Z1340,(R Z5804 u107 107),Z1340,Z1340⟩,⟨(R u121 Z2126 121),(R Z7735 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z803 76),(R Z5434 u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1554,Z6366,Z1554,Z1554⟩,Z2412⟩,⟨⟨(R u7 Z308 7),(R Z4423 u36 36),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R Z5576 u63 63) u127 127),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨Z1732,Z6895,Z1732,Z1732⟩,Z2632⟩,⟨⟨(R u76 Z481 76),Z4960,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1203 u20 20),Z5714,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1931,Z7363,Z1931,Z1931⟩,(R u57 Z2945 57)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5285,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1378,Z5844,Z1378,Z1378⟩,⟨Z2183,(R (R Z7766 u28 28) u116 116),Z2183,Z2183⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3795,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u65 Z856 65),Z5457,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1600,Z6518,Z1600,Z1600⟩,Z2472⟩,⟨⟨Z334,(R Z4554 u107 107),Z334,Z334⟩,⟨Z1076,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1076,Z1076⟩,⟨Z1755,(R Z6961 u28 28),Z1755,Z1755⟩,Z2671⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5001 u36 36) u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u84 Z1225 84),(R (R Z5746 u63 63) u127 127),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1986 7),(R Z7488 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z702,Z5325,Z702,Z702⟩,⟨Z1424,(R Z5970 u68 68),Z1424,Z1424⟩,⟨Z2245,(R (R Z7846 u104 104) u116 116),Z2245,Z2245⟩,Z3420⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4115,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z903 84),(R (R Z5487 u63 63) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1639,Z6662,Z1639,Z1639⟩,(R Z2506 u104 104)⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1119,(R (R Z5663 u36 36) u107 107),Z1119,Z1119⟩,⟨Z1794,Z7016,Z1794,Z1794⟩,(R (R Z2846 u53 53) u63 63)⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z5045,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨(R u121 Z1277 121),Z5777,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2038,Z7602,Z2038,Z2038⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z739 71),Z5371,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u84 (R u76 Z1440 76) 84),Z6046,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,Z2295,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3611,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z788,(R (R Z5407 u63 63) u127 127),Z788,Z788⟩,⟨(R u126 Z1530 126),Z6258,(R u126 Z1530 126),(R u126 Z1530 126)⟩,(R u126 Z2384 126)⟩,⟨⟨Z290,(R Z4322 u36 36),Z290,Z290⟩,⟨(R u84 Z952 84),(R Z5542 u107 107),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1692 65),(R Z6853 u68 68),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R Z462 u12 12),(R (R Z4707 u63 63) u127 127),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u71 Z1167 71),(R Z5693 u36 36),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1899,(R Z7322 u28 28),Z1899,Z1899⟩,(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z649 u69 69),(R Z5248 u36 36),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1361,(R (R (R Z5810 u63 63) u107 107) u127 127),Z1361,Z1361⟩,⟨Z2138,(R Z7742 u28 28),Z2138,Z2138⟩,(R u126 Z3304 126)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3690,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),Z5440,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1559,Z6406,Z1559,Z1559⟩,Z2429⟩,⟨⟨(R u7 Z317 7),(R (R Z4467 u63 63) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1046 u53 53),(R (R Z5586 u63 63) u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1739,(R Z6899 u116 116),Z1739,Z1739⟩,Z2656⟩,⟨⟨Z485,(R (R Z4965 u63 63) u127 127),Z485,Z485⟩,⟨(R u84 Z1209 84),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7413 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z2949 121)⟩,⟨⟨Z683,Z5301,Z683,Z683⟩,⟨Z1385,(R (R Z5852 u63 63) u127 127),Z1385,Z1385⟩,⟨Z2188,Z7779,Z2188,Z2188⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z882,Z5462,Z882,Z882⟩,⟨(R Z1604 u127 127),(R Z6538 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 Z338 7),Z4583,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1088,(R (R Z5637 u63 63) u127 127),Z1088,Z1088⟩,⟨Z1759,Z6970,Z1759,Z1759⟩,(R (R Z2692 u20 20) u36 36)⟩,⟨⟨(R u76 Z578 76),Z5018,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1232,(R Z5754 u107 107),Z1232,Z1232⟩,⟨(R u7 Z1993 7),Z7536,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u7 Z707 7),Z5350,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5986 u68 68),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R (R Z2267 u12 12) u36 36),Z3427⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z4227,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z907,Z5492,Z907,Z907⟩,⟨Z1643,(R (R Z6682 u104 104) u116 116),Z1643,Z1643⟩,(R u57 Z2522 57)⟩,⟨⟨(R u65 Z418 65),Z4643,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1128 u118 118),(R Z5669 u36 36),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1815 u107 107),(R Z7025 u116 116),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R Z2850 u63 63)⟩,⟨⟨Z618,Z5054,Z618,Z618⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5782 u63 63) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2052 u36 36),(R Z7646 u28 28),(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3116⟩,⟨⟨(R u71 Z746 71),Z5379,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z6082 u104 104),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u76 Z795 76),Z5415,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u126 Z1539 126),Z6306,(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R u126 Z2391 126)⟩,⟨⟨(R Z294 u69 69),Z4347,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u84 Z997 84),Z5549,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1700 65),Z6887,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2608 u116 116) u118 118)⟩,⟨⟨(R u76 Z470 76),(R (R Z4729 u63 63) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u71 Z1174 71),(R Z5699 u36 36),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u117 Z1905 117),Z7339,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R (R (R Z2925 u104 104) u116 116) u118 118)⟩,⟨⟨Z653,Z5266,Z653,Z653⟩,⟨Z1369,(R (R Z5822 u63 63) u127 127),Z1369,Z1369⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R Z7752 u28 28) u116 116),(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3317⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3696,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z840 65),(R (R Z5445 u36 36) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1579 u63 63),Z6438,(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2450 u107 107) u127 127)⟩,⟨⟨(R u71 Z322 71),(R Z4482 u36 36),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1054,(R Z5608 u107 107),Z1054,Z1054⟩,⟨Z1744,(R Z6922 u28 28),Z1744,Z1744⟩,(R Z2660 u116 116)⟩,⟨⟨Z512,Z4989,Z512,Z512⟩,⟨(R u84 Z1215 84),Z5736,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z7442 u116 116),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,(R u121 Z2955 121)⟩,⟨⟨Z689,Z5310,Z689,Z689⟩,⟨Z1389,(R (R Z5861 u63 63) u127 127),Z1389,Z1389⟩,⟨Z2197,(R Z7808 u104 104),Z2197,Z2197⟩,Z3384⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3854,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u84 Z891 84),Z5468,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z6562 u28 28) u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,Z2487⟩,⟨⟨(R u7 Z342 7),(R Z4595 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5651 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨Z1763,(R Z6993 u28 28),Z1763,Z1763⟩,(R u117 Z2764 117)⟩,⟨⟨(R u76 Z585 76),(R Z5023 u107 107),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u57 Z1244 57),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2016 71),(R Z7589 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u7 Z716 7),(R Z5358 u36 36),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u76 Z1432 76),(R Z6002 u68 68),(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2282,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4251 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z917,(R (R Z5498 u63 63) u127 127),Z917,Z917⟩,⟨Z1654,(R Z6702 u116 116),Z1654,Z1654⟩,(R u121 Z2542 121)⟩,⟨⟨(R u65 Z427 65),Z4666,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1137 7),(R (R Z5674 u36 36) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z7097 u28 28),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,(R u117 Z2855 117)⟩,⟨⟨Z625,(R Z5213 u107 107),Z625,Z625⟩,⟨Z1319,(R Z5791 u107 107),Z1319,Z1319⟩,⟨Z2083,(R Z7693 u28 28),Z2083,Z2083⟩,(R Z3121 u116 116)⟩,⟨⟨Z754,(R Z5384 u107 107),Z754,Z754⟩,⟨Z1475,Z6122,Z1475,Z1475⟩,Z2332,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z799,Z5421,Z799,Z799⟩,⟨(R u126 Z1545 126),Z6338,(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2401⟩,⟨⟨(R Z298 u69 69),Z4371,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 (R Z1017 u68 68) 84),Z5567,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨Z1706,(R Z6891 u28 28),Z1706,Z1706⟩,Z2619⟩,⟨⟨(R u76 Z477 76),Z4935,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1191,(R (R (R Z5706 u36 36) u63 63) u127 127),Z1191,Z1191⟩,⟨(R Z1919 u69 69),(R Z7356 u28 28),(R Z1919 u69 69),(R Z1919 u69 69)⟩,(R (R (R Z2930 u104 104) u116 116) u118 118)⟩,⟨⟨(R (R Z673 u30 30) u142 142),Z5275,(R (R Z673 u30 30) u142 142),(R (R Z673 u30 30) u142 142)⟩,⟨Z1374,(R (R Z5836 u63 63) u127 127),Z1374,Z1374⟩,⟨Z2164,(R Z7756 u28 28),Z2164,Z2164⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3753,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),(R Z5452 u36 36),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1584,(R Z6494 u28 28),Z1584,Z1584⟩,Z2454⟩,⟨⟨(R u71 Z330 71),(R Z4502 u36 36),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u117 Z1062 117),(R (R Z5616 u63 63) u127 127),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1751,(R Z6936 u28 28),Z1751,Z1751⟩,(R Z2664 u116 116)⟩,⟨⟨(R u76 Z520 76),(R Z4995 u36 36),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u84 Z1221 84),Z5741,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z7451 u28 28) u116 116),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,(R u121 Z2962 121)⟩,⟨⟨Z696,(R Z5318 u107 107),Z696,Z696⟩,⟨Z1393,(R (R Z5872 u63 63) u127 127),Z1393,Z1393⟩,⟨(R Z2210 u171 171),Z7831,(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4059,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,(R Z5475 u107 107),Z897,Z897⟩,⟨Z1634,(R Z6634 u104 104),Z1634,Z1634⟩,(R Z2502 u104 104)⟩,⟨⟨(R u71 Z363 71),(R Z4611 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1108,(R Z5655 u36 36),Z1108,Z1108⟩,⟨(R Z1788 u36 36),(R Z6998 u28 28),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u121 Z1270 121),Z5772,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2022 71),(R Z7593 u28 28),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u7 Z723 7),Z5363,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u76 Z1436 76),(R Z6018 u68 68),(R u76 Z1436 76),(R u76 Z1436 76)⟩,(R u76 Z2286 76),Z3469⟩⟩,⟨⟨⟨Z268,(R Z4266 u36 36),Z268,Z268⟩,⟨(R Z941 u20 20),(R (R Z5507 u63 63) u127 127),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1658,(R Z6757 u68 68),Z1658,Z1658⟩,(R u121 (R u117 Z2550 117) 121)⟩,⟨⟨Z436,Z4674,Z436,Z436⟩,⟨(R u7 Z1145 7),(R (R (R (R Z5679 u36 36) u63 63) u107 107) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z7195,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,(R u117 Z2864 117)⟩,⟨⟨Z631,Z5219,Z631,Z631⟩,⟨Z1336,(R Z5797 u107 107),Z1336,Z1336⟩,⟨(R u57 Z2097 57),(R Z7723 u104 104),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3203 126)⟩,⟨⟨Z774,(R (R Z5396 u63 63) u127 127),Z774,Z774⟩,⟨Z1485,Z6166,Z1485,Z1485⟩,(R Z2342 u125 125),Z3524⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3551,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z783 u12 12),Z5403,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R Z1497 u125 125),Z6218,(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 Z2377 126)⟩,⟨⟨Z287,Z4307,Z287,Z287⟩,⟨(R u84 Z947 84),(R Z5529 u36 36),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u1 Z1672 1),(R (R Z6845 u28 28) u68 68),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2576⟩,⟨⟨Z459,Z4698,Z459,Z459⟩,⟨(R u71 Z1161 71),(R Z5690 u36 36),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1893,(R (R Z7255 u28 28) u116 116),Z1893,Z1893⟩,Z2888⟩,⟨⟨Z644,(R Z5238 u107 107),Z644,Z644⟩,⟨Z1341,(R Z5805 u107 107),Z1341,Z1341⟩,⟨(R u121 Z2128 121),(R Z7737 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3301 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3665,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z804,Z5435,Z804,Z804⟩,⟨Z1555,(R Z6382 u104 104),Z1555,Z1555⟩,Z2423⟩,⟨⟨(R u7 Z314 7),Z4443,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R Z5580 u63 63) u127 127),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R Z1734 u36 36),(R Z6896 u104 104),(R Z1734 u36 36),(R Z1734 u36 36)⟩,Z2651⟩,⟨⟨(R u76 Z482 76),Z4961,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1205 u20 20),(R Z5718 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1937,Z7366,Z1937,Z1937⟩,(R u57 Z2946 57)⟩,⟨⟨Z679,(R (R Z5291 u63 63) u127 127),Z679,Z679⟩,⟨Z1379,(R (R Z5846 u63 63) u127 127),Z1379,Z1379⟩,⟨Z2185,(R Z7767 u28 28),Z2185,Z2185⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3799,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z859,Z5458,Z859,Z859⟩,⟨(R Z1601 u127 127),(R Z6526 u116 116),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 Z335 7),(R Z4555 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1077,(R (R Z5631 u63 63) u127 127),Z1077,Z1077⟩,⟨Z1756,Z6964,Z1756,Z1756⟩,Z2677⟩,⟨⟨(R u76 Z573 76),Z5002,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 Z1226 84),Z5750,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u7 Z1987 7),(R Z7491 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z703,(R (R Z5326 u63 63) u127 127),Z703,Z703⟩,⟨(R u84 Z1425 84),(R Z5974 u68 68),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2248,(R Z7851 u116 116),Z2248,Z2248⟩,Z3422⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4119 u63 63) u127 127),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z904 84),Z5488,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1640,(R Z6666 u116 116),Z1640,Z1640⟩,(R u57 Z2509 57)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1124 u118 118),(R Z5665 u36 36),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1797,(R Z7020 u116 116),Z1797,Z1797⟩,(R (R Z2847 u53 53) u63 63)⟩,⟨⟨Z599,(R (R Z5046 u63 63) u127 127),Z599,Z599⟩,⟨(R u121 Z1279 121),(R (R Z5778 u63 63) u127 127),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2044,Z7615,Z2044,Z2044⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z740 71),(R (R Z5372 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1447,Z6054,Z1447,Z1447⟩,Z2310,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3612,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z790 76),Z5409,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u126 Z1533 126),Z6282,(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u126 Z2386 126)⟩,⟨⟨Z291,(R Z4334 u107 107),Z291,Z291⟩,⟨Z958,Z5544,Z958,Z958⟩,⟨(R u65 Z1694 65),Z6884,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨⟨(R Z464 u12 12),Z4721,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u71 Z1169 71),(R Z5695 u36 36),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u117 Z1900 117),Z7323,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z650 u69 69),(R Z5251 u36 36),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z5814 u107 107),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2140,(R (R Z7743 u28 28) u104 104),Z2140,Z2140⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3691,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z817 1),Z5441,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1564,(R Z6410 u28 28),Z1564,Z1564⟩,Z2431⟩,⟨⟨(R u71 Z319 71),(R Z4471 u36 36),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1047 u53 53),(R Z5596 u36 36),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1740,Z6900,Z1740,Z1740⟩,Z2657⟩,⟨⟨Z486,Z4976,Z486,Z486⟩,⟨Z1210,(R (R Z5731 u63 63) u127 127),Z1210,Z1210⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7418 u104 104),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u121 Z2951 121)⟩,⟨⟨Z685,(R (R Z5302 u63 63) u127 127),Z685,Z685⟩,⟨Z1386,Z5855,Z1386,Z1386⟩,⟨Z2191,(R Z7788 u104 104),Z2191,Z2191⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3823,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z885 u20 20),(R (R Z5463 u63 63) u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1605 u127 127),(R Z6542 u28 28),(R Z1605 u127 127),(R Z1605 u127 127)⟩,Z2481⟩,⟨⟨(R u7 Z339 7),(R (R Z4586 u63 63) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5641,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1760,(R Z6972 u28 28),Z1760,Z1760⟩,(R u117 Z2757 117)⟩,⟨⟨(R u76 Z579 76),Z5019,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1235,(R Z5756 u107 107),Z1235,Z1235⟩,⟨(R u7 Z1995 7),(R Z7568 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u7 Z710 7),(R (R Z5351 u63 63) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1429 84),(R (R Z5990 u28 28) u68 68),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R (R Z2268 u12 12) u36 36),Z3428⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4231,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z909,(R (R Z5493 u63 63) u127 127),Z909,Z909⟩,⟨Z1646,(R Z6686 u104 104),Z1646,Z1646⟩,(R u121 Z2535 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z4647 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1129,(R Z5670 u36 36),Z1129,Z1129⟩,⟨(R Z1816 u107 107),(R Z7036 u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R (R Z2851 u53 53) u63 63)⟩,⟨⟨Z620,(R (R Z5055 u63 63) u127 127),Z620,Z620⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5786,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2053 u36 36),(R (R Z7647 u28 28) u104 104),(R Z2053 u36 36),(R Z2053 u36 36)⟩,(R Z3118 u116 116)⟩,⟨⟨(R u71 Z748 71),Z5380,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6090,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2323,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z796 76),(R (R Z5416 u63 63) u127 127),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u126 Z1541 126),(R Z6310 u28 28),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u126 Z2393 126)⟩,⟨⟨(R Z295 u69 69),Z4350,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u84 Z998 84),(R (R Z5550 u63 63) u127 127),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1701 65),Z6888,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R Z2611 u118 118)⟩,⟨⟨Z472,(R (R Z4730 u63 63) u127 127),Z472,Z472⟩,⟨(R u71 Z1175 71),(R Z5700 u36 36),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u117 Z1909 117),Z7340,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R Z2926 u116 116) u118 118)⟩,⟨⟨Z654,(R (R Z5267 u63 63) u127 127),Z654,Z654⟩,⟨Z1370,(R (R Z5827 u63 63) u127 127),Z1370,Z1370⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7753 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3318⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3725,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),(R Z5446 u36 36),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1580,Z6450,Z1580,Z1580⟩,(R Z2451 u127 127)⟩,⟨⟨(R u71 Z327 71),(R Z4485 u36 36),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u117 Z1056 117),Z5610,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1746,Z6926,Z1746,Z1746⟩,(R Z2661 u116 116)⟩,⟨⟨(R Z514 u12 12),(R (R Z4990 u63 63) u127 127),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1217,(R (R Z5737 u63 63) u127 127),Z1217,Z1217⟩,⟨(R (R Z1973 u104 104) u118 118),Z7443,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,(R u121 Z2956 121)⟩,⟨⟨Z692,(R (R Z5311 u63 63) u127 127),Z692,Z692⟩,⟨Z1390,(R (R Z5862 u63 63) u127 127),Z1390,Z1390⟩,⟨Z2198,(R Z7818 u104 104),Z2198,Z2198⟩,Z3385⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R u84 Z892 84),Z5470,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6566 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,Z2490⟩,⟨⟨(R u7 Z343 7),(R Z4598 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1103,(R (R Z5652 u63 63) u127 127),Z1103,Z1103⟩,⟨Z1764,(R Z6995 u28 28),Z1764,Z1764⟩,(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,⟨⟨(R u76 Z588 76),(R Z5024 u107 107),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u57 Z1248 57),Z5766,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2018 71),(R Z7590 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z719 7),(R Z5360 u36 36),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1433,(R Z6006 u68 68),Z1433,Z1433⟩,(R u76 Z2283 76),Z3445⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4255,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z935,Z5500,Z935,Z935⟩,⟨Z1655,(R Z6710 u116 116),Z1655,Z1655⟩,(R u121 (R u117 Z2544 117) 121)⟩,⟨⟨(R u65 Z428 65),Z4667,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1139 7),(R (R Z5675 u36 36) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z1866 u68 68) u104 104),(R Z7134 u28 28),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,Z2857⟩,⟨⟨Z626,Z5215,Z626,Z626⟩,⟨Z1320,(R Z5794 u107 107),Z1320,Z1320⟩,⟨(R u57 Z2086 57),(R Z7694 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R Z3123 u116 116)⟩,⟨⟨Z758,(R Z5387 u107 107),Z758,Z758⟩,⟨Z1476,Z6126,Z1476,Z1476⟩,Z2334,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z800,Z5428,Z800,Z800⟩,⟨(R u126 Z1546 126),(R Z6342 u116 116),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2402⟩,⟨⟨(R u7 Z304 7),(R Z4374 u36 36),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5570,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1712,Z6892,Z1712,Z1712⟩,Z2620⟩,⟨⟨(R u76 Z478 76),(R (R Z4936 u63 63) u127 127),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1196,(R (R (R Z5707 u36 36) u63 63) u127 127),Z1196,Z1196⟩,⟨Z1924,(R (R Z7357 u28 28) u104 104),Z1924,Z1924⟩,(R u57 Z2939 57)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R Z5276 u63 63) u127 127),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1375,(R (R Z5837 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2171,(R (R Z7760 u28 28) u104 104),Z2171,Z2171⟩,Z3351⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z851 65),(R (R (R Z5453 u36 36) u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1585,Z6506,Z1585,Z1585⟩,Z2459⟩,⟨⟨(R u71 Z331 71),(R Z4506 u36 36),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u117 Z1064 117),(R Z5618 u107 107),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1752,Z6943,Z1752,Z1752⟩,Z2665⟩,⟨⟨(R u76 Z522 76),(R Z4997 u36 36),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1222,(R (R Z5742 u63 63) u127 127),Z1222,Z1222⟩,⟨Z1977,Z7458,Z1977,Z1977⟩,(R u121 Z2963 121)⟩,⟨⟨Z699,Z5320,Z699,Z699⟩,⟨Z1421,(R Z5954 u68 68),Z1421,Z1421⟩,⟨(R Z2213 u171 171),(R Z7834 u104 104),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4075 u36 36),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z899,(R Z5476 u107 107),Z899,Z899⟩,⟨Z1635,Z6642,Z1635,Z1635⟩,Z2503⟩,⟨⟨(R u71 Z368 71),(R Z4613 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1110,(R Z5657 u36 36),Z1110,Z1110⟩,⟨(R Z1790 u36 36),(R (R Z6999 u28 28) u116 116),(R Z1790 u36 36),(R Z1790 u36 36)⟩,(R (R u117 Z2771 117) u125 125)⟩,⟨⟨(R u76 Z595 76),(R (R Z5035 u63 63) u127 127),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u121 Z1271 121),(R (R Z5773 u63 63) u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2023 71),(R Z7594 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R (R Z3069 u107 107) u127 127)⟩,⟨⟨(R u7 Z725 7),(R Z5364 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z6022 u68 68) u116 116),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u76 Z2287 76),Z3470⟩⟩,⟨⟨⟨Z269,(R Z4267 u36 36),Z269,Z269⟩,⟨(R Z942 u20 20),(R (R Z5508 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1659,(R (R Z6788 u68 68) u104 104),Z1659,Z1659⟩,(R u121 (R u117 Z2551 117) 121)⟩,⟨⟨Z440,Z4682,Z440,Z440⟩,⟨(R u7 Z1146 7),(R Z5680 u36 36),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z7217 u28 28),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,(R Z2876 u127 127)⟩,⟨⟨Z632,Z5220,Z632,Z632⟩,⟨Z1337,(R Z5799 u107 107),Z1337,Z1337⟩,⟨(R u121 Z2115 121),(R Z7728 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u126 Z3205 126)⟩,⟨⟨Z778,Z5397,Z778,Z778⟩,⟨Z1487,Z6190,Z1487,Z1487⟩,(R Z2344 u125 125),Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3606,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z785 76),Z5405,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1498 u125 125),Z6222,(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 Z2380 126)⟩,⟨⟨Z288,(R (R Z4310 u63 63) u127 127),Z288,Z288⟩,⟨(R u84 Z948 84),(R Z5530 u36 36),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u1 Z1674 1),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨⟨Z460,Z4702,Z460,Z460⟩,⟨(R u71 Z1163 71),(R Z5691 u36 36),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z1894 u53 53),Z7295,(R Z1894 u53 53),(R Z1894 u53 53)⟩,Z2897⟩,⟨⟨(R Z646 u69 69),Z5240,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1355,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1355,Z1355⟩,⟨(R Z2131 u107 107),(R Z7738 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 Z3302 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3670,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z808,Z5436,Z808,Z808⟩,⟨Z1556,Z6390,Z1556,Z1556⟩,(R Z2425 u63 63)⟩,⟨⟨(R u7 Z315 7),Z4463,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,Z5584,Z1023,Z1023⟩,⟨(R Z1735 u36 36),Z6897,(R Z1735 u36 36),(R Z1735 u36 36)⟩,Z2652⟩,⟨⟨Z483,Z4963,Z483,Z483⟩,⟨Z1206,(R Z5720 u107 107),Z1206,Z1206⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z7367,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u57 Z2947 57)⟩,⟨⟨Z680,Z5296,Z680,Z680⟩,⟨Z1381,Z5850,Z1381,Z1381⟩,⟨Z2186,(R (R Z7768 u28 28) u116 116),Z2186,Z2186⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z864,Z5459,Z864,Z864⟩,⟨(R Z1602 u127 127),Z6530,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨⟨(R u7 Z336 7),Z4562,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1079,Z5635,Z1079,Z1079⟩,⟨Z1757,Z6965,Z1757,Z1757⟩,(R (R Z2689 u20 20) u36 36)⟩,⟨⟨(R u76 Z575 76),Z5009,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 Z1227 84),(R (R Z5751 u63 63) u127 127),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u7 Z1990 7),(R Z7528 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z704,Z5338,Z704,Z704⟩,⟨(R u76 Z1426 76),(R Z5978 u68 68),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2254,(R Z7852 u116 116),Z2254,Z2254⟩,Z3424⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4191,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R u84 Z905 84),Z5489,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1641,(R Z6674 u104 104),Z1641,Z1641⟩,(R u57 Z2515 57)⟩,⟨⟨(R u1 Z398 1),Z4623,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1126 u118 118),(R Z5666 u36 36),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1813 u107 107),Z7021,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R Z2848 u53 53)⟩,⟨⟨Z609,Z5049,Z609,Z609⟩,⟨(R u121 Z1280 121),Z5780,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2045,(R Z7630 u116 116),Z2045,Z2045⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨(R u71 Z742 71),(R Z5373 u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1459,Z6058,Z1459,Z1459⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3613,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z791 76),Z5410,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u126 Z1535 126),(R Z6286 u116 116),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R u126 Z2388 126)⟩,⟨⟨Z292,(R Z4335 u107 107),Z292,Z292⟩,⟨Z961,Z5546,Z961,Z961⟩,⟨(R u65 Z1695 65),Z6885,(R u65 Z1695 65),(R u65 Z1695 65)⟩,Z2596⟩,⟨⟨(R u76 Z467 76),Z4722,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u71 Z1171 71),(R Z5696 u36 36),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1902,(R Z7333 u28 28),Z1902,Z1902⟩,(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨⟨(R Z651 u69 69),(R Z5256 u36 36),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R Z1364 u28 28) u155 155),(R (R (R Z5815 u63 63) u107 107) u127 127),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2145,(R Z7750 u28 28),Z2145,Z2145⟩,(R u126 Z3306 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3692,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z823 1),(R (R Z5442 u63 63) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1574,Z6414,Z1574,Z1574⟩,(R (R Z2448 u107 107) u127 127)⟩,⟨⟨(R u71 Z320 71),(R Z4474 u36 36),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1049 u53 53),(R (R (R Z5597 u36 36) u63 63) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1741,Z6920,Z1741,Z1741⟩,Z2658⟩,⟨⟨Z491,Z4977,Z491,Z491⟩,⟨Z1212,Z5733,Z1212,Z1212⟩,⟨Z1955,(R Z7424 u28 28),Z1955,Z1955⟩,(R u121 Z2952 121)⟩,⟨⟨Z686,Z5305,Z686,Z686⟩,⟨Z1387,(R (R Z5856 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2194,Z7791,Z2194,Z2194⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3824,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z887 u20 20),(R Z5464 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1606,(R (R Z6550 u28 28) u104 104),Z1606,Z1606⟩,Z2484⟩,⟨⟨(R u7 Z340 7),(R (R Z4587 u63 63) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5642 u63 63) u127 127),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨Z1761,Z6975,Z1761,Z1761⟩,(R u117 Z2758 117)⟩,⟨⟨(R u76 Z582 76),(R (R Z5020 u63 63) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u57 Z1239 57),(R Z5758 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1996 7),(R Z7578 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z713 7),(R Z5353 u36 36),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u76 Z1430 76),(R Z5994 u68 68),(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2279,Z3430⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4243,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z910,Z5496,Z910,Z910⟩,⟨Z1652,Z6690,Z1652,Z1652⟩,(R u121 (R u117 Z2538 117) 121)⟩,⟨⟨(R u65 Z422 65),Z4651,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1132 7),(R (R (R Z5671 u36 36) u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1817 u107 107),(R Z7058 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,(R u117 Z2852 117)⟩,⟨⟨Z621,(R (R Z5056 u63 63) u127 127),Z621,Z621⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z5787 u63 63) u127 127),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2055 u36 36),(R Z7649 u28 28),(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R Z3119 u116 116)⟩,⟨⟨(R u71 Z749 71),(R (R Z5381 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6102,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2325,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z797 76),(R (R Z5417 u63 63) u127 127),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u126 Z1542 126),Z6314,(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u126 Z2394 126)⟩,⟨⟨(R Z296 u69 69),Z4362,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1001 84),(R Z5557 u107 107),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1703 65),Z6889,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2612 u116 116) u118 118)⟩,⟨⟨Z473,(R (R Z4731 u63 63) u127 127),Z473,Z473⟩,⟨Z1182,(R (R (R Z5701 u36 36) u63 63) u127 127),Z1182,Z1182⟩,⟨(R u117 Z1911 117),(R Z7343 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R (R (R Z2927 u104 104) u116 116) u118 118)⟩,⟨⟨Z657,(R Z5268 u107 107),Z657,Z657⟩,⟨Z1372,(R (R Z5831 u63 63) u127 127),Z1372,Z1372⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R Z7754 u28 28) u104 104),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),(R Z5447 u36 36),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1581,(R Z6474 u104 104),Z1581,Z1581⟩,(R (R Z2452 u107 107) u127 127)⟩,⟨⟨(R u71 Z328 71),(R Z4490 u36 36),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u117 Z1058 117),Z5614,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1749,(R Z6930 u116 116),Z1749,Z1749⟩,(R Z2662 u116 116)⟩,⟨⟨(R Z515 u12 12),(R Z4992 u36 36),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u84 Z1219 84),Z5738,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z7447 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,(R u121 Z2957 121)⟩,⟨⟨Z693,(R (R Z5312 u63 63) u127 127),Z693,Z693⟩,⟨Z1391,(R (R Z5867 u63 63) u127 127),Z1391,Z1391⟩,⟨Z2204,Z7820,Z2204,Z2204⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3868,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z894 84),Z5471,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z6582 u104 104),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,Z2499⟩,⟨⟨(R u7 Z344 7),(R Z4599 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1105,(R Z5653 u36 36),Z1105,Z1105⟩,⟨Z1765,(R (R Z6996 u28 28) u104 104),Z1765,Z1765⟩,(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,⟨⟨(R u76 Z591 76),(R Z5026 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u121 Z1265 121),(R (R Z5767 u63 63) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2019 71),(R Z7591 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u7 Z720 7),(R Z5361 u36 36),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R (R Z6010 u68 68) u104 104),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u76 Z2284 76),Z3446⟩⟩,⟨⟨⟨Z247,Z4259,Z247,Z247⟩,⟨(R Z938 u20 20),(R (R Z5502 u63 63) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1656,(R Z6713 u68 68),Z1656,Z1656⟩,(R u121 Z2547 121)⟩,⟨⟨(R u65 Z430 65),(R (R Z4670 u63 63) u127 127),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1141 7),(R (R Z5677 u36 36) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z7142,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,Z2858⟩,⟨⟨Z628,Z5216,Z628,Z628⟩,⟨Z1322,(R (R (R Z5795 u63 63) u107 107) u127 127),Z1322,Z1322⟩,⟨(R u57 Z2089 57),(R (R Z7695 u28 28) u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3200 126)⟩,⟨⟨Z768,(R Z5388 u107 107),Z768,Z768⟩,⟨Z1481,Z6134,Z1481,Z1481⟩,Z2336,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z801 76),Z5429,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1547,Z6354,Z1547,Z1547⟩,Z2406⟩,⟨⟨(R u7 Z305 7),Z4414,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R Z5571 u63 63) u127 127),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨Z1720,Z6893,Z1720,Z1720⟩,Z2623⟩,⟨⟨(R u76 Z479 76),Z4941,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1197,(R Z5708 u107 107),Z1197,Z1197⟩,⟨Z1925,(R Z7359 u28 28),Z1925,Z1925⟩,(R u57 Z2940 57)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z5282 u107 107),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1376,Z5841,Z1376,Z1376⟩,⟨Z2177,(R Z7763 u28 28),Z2177,Z2177⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3757,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z853 65),(R Z5455 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1590,Z6510,Z1590,Z1590⟩,Z2461⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4510 u36 36) u63 63) u127 127),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u117 Z1067 117),(R Z5622 u107 107),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1753,(R Z6957 u116 116),Z1753,Z1753⟩,Z2667⟩,⟨⟨(R u76 Z525 76),(R Z4999 u36 36),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1223,Z5744,Z1223,Z1223⟩,⟨(R u7 Z1981 7),(R (R Z7481 u104 104) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z700,Z5322,Z700,Z700⟩,⟨(R u84 Z1422 84),(R Z5958 u68 68),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2242,(R (R Z7844 u104 104) u116 116),Z2242,Z2242⟩,Z3413⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z901 84),(R Z5478 u107 107),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1637,(R Z6646 u116 116),Z1637,Z1637⟩,(R Z2504 u104 104)⟩,⟨⟨(R (R Z386 u68 68) u104 104),(R Z4614 u107 107),(R (R Z386 u68 68) u104 104),(R (R Z386 u68 68) u104 104)⟩,⟨Z1114,(R Z5661 u36 36),Z1114,Z1114⟩,⟨Z1791,Z7005,Z1791,Z1791⟩,Z2825⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z5040,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u121 Z1274 121),Z5774,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2024 u104 104),(R (R Z7595 u28 28) u116 116),(R Z2024 u104 104),(R Z2024 u104 104)⟩,Z3071⟩,⟨⟨(R u71 Z733 71),Z5368,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1438 84),(R Z6026 u68 68),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u76 Z2288 76),Z3471⟩⟩,⟨⟨⟨Z270,(R Z4278 u107 107),Z270,Z270⟩,⟨Z943,(R Z5509 u36 36),Z943,Z943⟩,⟨(R u1 Z1663 1),(R (R Z6808 u28 28) u68 68),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2560⟩,⟨⟨Z446,Z4683,Z446,Z446⟩,⟨(R u7 Z1148 7),(R Z5681 u36 36),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1871,(R Z7251 u28 28),Z1871,Z1871⟩,Z2878⟩,⟨⟨Z635,(R (R Z5221 u63 63) u127 127),Z635,Z635⟩,⟨Z1338,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1338,Z1338⟩,⟨(R u121 Z2117 121),Z7729,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z779 u12 12),Z5400,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1490,(R Z6194 u28 28),Z1490,Z1490⟩,(R Z2345 u125 125),Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33260 ok33260)
