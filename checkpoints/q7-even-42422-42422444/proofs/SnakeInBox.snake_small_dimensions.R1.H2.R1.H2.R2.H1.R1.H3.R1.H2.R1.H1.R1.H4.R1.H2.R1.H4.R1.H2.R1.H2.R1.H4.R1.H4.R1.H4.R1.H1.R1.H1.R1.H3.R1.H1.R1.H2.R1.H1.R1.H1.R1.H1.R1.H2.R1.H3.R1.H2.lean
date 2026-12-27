import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s23350 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12483067962) (lf 90117) (lf 90117)) (node (lf 12282290339) (lf 7231862342004387381256) (lf 12282290339) (lf 12282290339)) (lf 130305886871693) (lf 3342661)) (node (node (lf 221195) (lf 14227914836) (lf 221195) (lf 221195)) (node (lf 1071961176731410598) (lf 7305658333195195957270) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 53332287332377) (lf 12885426187)) (node (node (lf 14161240211) (lf 1130488178931875862) (lf 14161240211) (lf 14161240211)) (node (lf 12416639129) (lf 7969876236634862157862) (lf 12416639129) (lf 12416639129)) (lf 531485236082262086) (lf 10201251864)) (node (node (lf 8043618172539944263818) (lf 138002265882666) (lf 8043618172539944263818) (lf 8043618172539944263818)) (lf 14161633475) (lf 2105595) (lf 98961818452020))) (node (node (node (lf 1204359) (lf 12885721152) (lf 1204359) (lf 1204359)) (node (lf 12416491657) (lf 7969786148149640167432) (lf 12416491657) (lf 12416491657)) (lf 13893198023) (lf 3285391)) (node (node (lf 7526974222789667537028) (lf 14630568026) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3691421747) (lf 7969876227838769135638) (lf 3691421747) (lf 3691421747)) (lf 122610245066907) (lf 15033171979)) (node (node (lf 954848893111255172) (lf 1130494776270176282) (lf 954848893111255172) (lf 954848893111255172)) (node (lf 32438948806682) (lf 7969876242132420296752) (lf 32438948806682) (lf 32438948806682)) (lf 15906480301) (lf 105563585773596)) (node (node (lf 6375596059) (lf 138004682702958) (lf 6375596059) (lf 6375596059)) (lf 1630279) (lf 3178761) (lf 128654940913716))) (node (node (node (lf 4630814725) (lf 7516897352) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 7969885227341442498568) (lf 26941055131661) (lf 26941055131661)) (lf 6107619411) (lf 810733698323546123)) (node (node (lf 1302663) (lf 917606) (lf 1302663) (lf 1302663)) (node (lf 434212) (lf 108863999754272) (lf 434212) (lf 434212)) (lf 1008928926708908190) (lf 774702704563159064)) (node (node (lf 1253401) (lf 138001460477984) (lf 1253401) (lf 1253401)) (node (lf 105015911309487) (lf 999907981276201030) (lf 105015911309487) (lf 105015911309487)) (lf 7584202800) (lf 105564659515436)) (node (node (lf 53330676293657) (lf 630578716770140168) (lf 53330676293657) (lf 53330676293657)) (lf 1663051) (lf 3162391) (lf 954863184077553718))) (node (node (node (lf 1237127) (lf 112157703045196) (lf 1237127) (lf 1237127)) (node (lf 3288719403) (lf 7305793435686459179020) (lf 3288719403) (lf 3288719403)) (lf 52232775720983) (lf 98962757812235)) (node (node (lf 1187981) (lf 1130525561388253192) (lf 1187981) (lf 1187981)) (node (lf 105015642742935) (lf 891813892295540772) (lf 105015642742935) (lf 105015642742935)) (lf 6778806339) (lf 83569729404952)) (node (node (lf 32437539397651) (lf 1130534359360454692) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115624272048) (lf 7969885260326791331908) (lf 106115624272048) (lf 106115624272048)) (lf 1126035161941164210) (lf 94565516886060)) (node (node (lf 55528894341157) (lf 7305586267904576503816) (lf 55528894341157) (lf 55528894341157)) (lf 129207314768067) (lf 3260711) (lf 864793387868880954)))) (node (node (node (node (lf 286727) (lf 128655343566906) (lf 286727) (lf 286727)) (node (lf 12416508069) (lf 747672307753074696) (lf 12416508069) (lf 12416508069)) (lf 1062962225558880396) (lf 3260743)) (node (node (lf 1269899) (lf 123152013983830) (lf 1269899) (lf 1269899)) (node (lf 62126769446929) (lf 7305703369191469744150) (lf 62126769446929) (lf 62126769446929)) (lf 12691792317210438467608) (lf 13690830859)) (node (node (lf 14295474323) (lf 137998775959574) (lf 14295474323) (lf 14295474323)) (node (lf 12416622745) (lf 999895880608120874) (lf 12416622745) (lf 12416622745)) (lf 61030076604459) (lf 83570400722968)) (node (node (lf 18143888236557) (lf 138001058758704) (lf 18143888236557) (lf 18143888236557)) (lf 55530505150531) (lf 2105569) (lf 918833286875807796))) (node (node (node (lf 1335435) (lf 12885819456) (lf 1335435) (lf 1335435)) (node (lf 1515697) (lf 891813890416492552) (lf 1515697) (lf 1515697)) (lf 16040714439) (lf 94567060045835)) (node (node (lf 385041) (lf 15033204832) (lf 385041) (lf 385041)) (node (lf 12282405043) (lf 8191246163922941165590) (lf 12282405043) (lf 12282405043)) (lf 1126021967331868826) (lf 128649974824971)) (node (node (lf 954862087519273092) (lf 1130507970409906202) (lf 954862087519273092) (lf 954862087519273092)) (node (lf 1126004372998078618) (lf 882809992917844030) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 62129856929871) (lf 119857237147676)) (node (node (lf 10671579287) (lf 1130522266477199422) (lf 10671579287) (lf 10671579287)) (lf 98530627489893313900199942) (lf 3293449) (lf 864791188845625398))) (node (node (node (lf 1155205) (lf 6845923400) (lf 1155205) (lf 1155205)) (node (lf 26391299309580) (lf 8191327221019652587528) (lf 26391299309580) (lf 26391299309580)) (lf 14698569923) (lf 10469212171)) (node (node (lf 1695903) (lf 1130488177992351752) (lf 1695903) (lf 1695903)) (node (lf 1499191) (lf 972881979022753824) (lf 1499191) (lf 1499191)) (lf 122610177917086) (lf 819738701776470040)) (node (node (lf 48930482233353) (lf 138003205521440) (lf 48930482233353) (lf 48930482233353)) (node (lf 864796144299327646) (lf 999917876880851032) (lf 864796144299327646) (lf 864796144299327646)) (lf 679987) (lf 1053936877918814252)) (node (node (lf 87046201075363972919787536) (lf 828739306377019400) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 99739700883462732043010058) (lf 3293463) (lf 12214517814))) (node (node (node (lf 13745036271621) (lf 1008922871206690900) (lf 13745036271621) (lf 13745036271621)) (node (lf 3154468903) (lf 828747003898052630) (lf 3154468903) (lf 3154468903)) (lf 52232641372183) (lf 12214951990)) (node (node (lf 1204243) (lf 137998104789004) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925158) (lf 7969885242734605287460) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 128658095751330) (lf 7822338305145354944536)) (node (node (lf 85232590831888008332066826) (lf 1130507971215212582) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 140750441873584) (lf 8191327255104513048646) (lf 140750441873584) (lf 140750441873584)) (lf 2023607) (lf 123156845821996)) (node (node (lf 12148056227) (lf 738665108095631368) (lf 12148056227) (lf 12148056227)) (lf 8634058123378647646346) (lf 3309867) (lf 102260353335354)))) (node (node (node (node (lf 548899) (lf 112163071557696) (lf 548899) (lf 548899)) (node (lf 11879637129) (lf 7305658325498614562824) (lf 11879637129) (lf 11879637129)) (lf 7449731147) (lf 3195211)) (node (node (lf 80999653353768227677749252) (lf 819286) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879702701) (lf 891813891356016662) (lf 11879702701) (lf 11879702701)) (lf 123159866671256) (lf 704523)) (node (node (lf 12147957893) (lf 1130511268676403222) (lf 12147957893) (lf 12147957893)) (node (lf 12953526425) (lf 122058139484202) (lf 12953526425) (lf 12953526425)) (lf 131407546245347) (lf 128653061865496)) (node (node (lf 10537353356) (lf 1130514568956166192) (lf 10537353356) (lf 10537353356)) (lf 55531042086981) (lf 3187075) (lf 1053941275965440052))) (node (node (node (lf 1597603) (lf 1008922871206674504) (lf 1597603) (lf 1597603)) (node (lf 58827026571307) (lf 1071957875511640072) (lf 58827026571307) (lf 58827026571307)) (lf 15034073292) (lf 774702707851493400)) (node (node (lf 1187979) (lf 128657893703776) (lf 1187979) (lf 1187979)) (node (lf 12550856883) (lf 891813891624452122) (lf 12550856883) (lf 12550856883)) (lf 53332690034775) (lf 917515)) (node (node (lf 84023517438318590189256710) (lf 1130522264061280282) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356211759) (lf 1071961177267748926) (lf 35738356211759) (lf 35738356211759)) (lf 110620845065368920025317422) (lf 98967589650476)) (node (node (lf 14966579351) (lf 1130534361507938372) (lf 14966579351) (lf 14966579351)) (lf 113263053914246) (lf 3260685) (lf 1053942375476953142))) (node (node (node (lf 1613957) (lf 128649974825032) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 747674506776330252) (lf 130304007577741) (lf 130304007577741)) (lf 48384216547396) (lf 94567060389932)) (node (node (lf 1140957193) (lf 137997836435464) (lf 1140957193) (lf 1140957193)) (node (lf 34638307581975) (lf 972885277557686304) (lf 34638307581975) (lf 34638307581975)) (lf 53332622901280) (lf 102264782405656)) (node (node (lf 14563877015) (lf 137999715483684) (lf 14563877015) (lf 14563877015)) (node (lf 1581121) (lf 7969876249829001691198) (lf 1581121) (lf 1581121)) (lf 2023635) (lf 112161729380396)) (node (node (lf 11208532131) (lf 7969624018563054534664) (lf 11208532131) (lf 11208532131)) (lf 113813212455107) (lf 3178785) (lf 1053942375477182518))) (node (node (node (lf 79791760533807327459983364) (lf 14227783764) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468967) (lf 882787994900365334) (lf 7449468967) (lf 7449468967)) (lf 1777753) (lf 12483354682)) (node (node (lf 1237139) (lf 1130500272888872972) (lf 1237139) (lf 1237139)) (node (lf 9076653868811560468630) (lf 855785095410728998) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6778552356) (lf 8265096191712208519192)) (node (node (lf 120407194837147) (lf 1130522264866586662) (lf 120407194837147) (lf 120407194837147)) (lf 5033746499) (lf 2023609) (lf 128654404042796)) (node (node (lf 810742502000967812) (lf 855758700152094728) (lf 810742502000967812) (lf 810742502000967812)) (lf 5167988748) (lf 3260721) (lf 8633995063081749282874)))) (node (node (node (node (lf 1204357) (lf 8634058116775067467840) (lf 1204357) (lf 1204357)) (node (lf 1368201) (lf 999873890375516168) (lf 1368201) (lf 1368201)) (lf 1695947) (lf 3211615)) (node (node (lf 112711552868493) (lf 917590) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751766673) (lf 7305766419586253045782) (lf 106114751766673) (lf 106114751766673)) (lf 50033349713947) (lf 1053962168632688730)) (node (node (lf 14295474309) (lf 1130525562327777302) (lf 14295474309) (lf 14295474309)) (node (lf 34638576050203) (lf 882806693846089776) (lf 34638576050203) (lf 34638576050203)) (lf 1126029664987136202) (lf 100066027552796)) (node (node (lf 4228128799) (lf 138001998348358) (lf 4228128799) (lf 4228128799)) (lf 954875284410613892) (lf 3252619) (lf 123157382692916))) (node (node (node (lf 2483101701) (lf 119852807929928) (lf 2483101701) (lf 2483101701)) (node (lf 90068884478223274941366282) (lf 8191210127429340741640) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 15034073232) (lf 83571944226840)) (node (node (lf 1695889) (lf 835684) (lf 1695889) (lf 1695889)) (node (lf 12550824083) (lf 882802288551657504) (lf 12550824083) (lf 12550824083)) (lf 12913148743045081579550) (lf 85772107743256)) (node (node (lf 711652314142883974) (lf 137999849668640) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 11732412989545260630046) (lf 999906881764573252) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 131407344681134) (lf 100067101294636)) (node (node (lf 35736342732825) (lf 1130525565817438282) (lf 35736342732825) (lf 35736342732825)) (lf 40136939708425) (lf 3244303) (lf 112162400469046))) (node (node (node (lf 188423) (lf 954875278705459276) (lf 188423) (lf 188423)) (node (lf 129754184654988) (lf 882806691430170636) (lf 129754184654988) (lf 129754184654988)) (lf 14295916741) (lf 11543085067)) (node (node (lf 3288473609) (lf 1130511267736879112) (lf 3288473609) (lf 3288473609)) (node (lf 101717107859607) (lf 1071965570347876384) (lf 101717107859607) (lf 101717107859607)) (lf 17248821465) (lf 954846689523990552)) (node (node (lf 14563877001) (lf 1130511269615927332) (lf 14563877001) (lf 14563877001)) (node (lf 35738289045536) (lf 8191327250706466537534) (lf 35738289045536) (lf 35738289045536)) (lf 2056371) (lf 8634031084182186917932)) (node (node (lf 15235080355) (lf 6493929528659879837704) (lf 15235080355) (lf 15235080355)) (lf 129206375243971) (lf 3195173) (lf 100063075156022))) (node (node (node (lf 10268844169) (lf 116555749556308) (lf 10268844169) (lf 10268844169)) (node (lf 16040468655) (lf 7305649325995941199894) (lf 16040468655) (lf 16040468655)) (lf 53332287348809) (lf 981890277923356679)) (node (node (lf 10403111059) (lf 1130512367516958732) (lf 10403111059) (lf 10403111059)) (node (lf 12953526455) (lf 972878685722574886) (lf 12953526455) (lf 12953526455)) (lf 65428391780423) (lf 116558433779736)) (node (node (lf 120409073901723) (lf 16845832234) (lf 120409073901723) (lf 120409073901723)) (lf 15235326147) (lf 140753998905528) (lf 819754095744565300)) (node (node (lf 10847144907794593103878) (lf 999873890375434248) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 15906480331) (lf 3277119) (lf 12482953274))))) (node (node (node (node (node (lf 155653) (lf 1053944574500454458) (lf 155653) (lf 155653)) (node (lf 12282355879) (lf 7305649318299359805448) (lf 12282355879) (lf 12282355879)) (lf 15906480325) (lf 3162439)) (node (node (lf 352267) (lf 128657088397396) (lf 352267) (lf 352267)) (node (lf 1450033) (lf 7969741119849947774998) (lf 1450033) (lf 1450033)) (lf 48933972287513) (lf 12886040640)) (node (node (lf 12147957907) (lf 137998775877654) (lf 12147957907) (lf 12147957907)) (node (lf 12953526453) (lf 7969885243834116915238) (lf 12953526453) (lf 12953526453)) (lf 1925227) (lf 119856968712216)) (node (node (lf 8043618171440365453450) (lf 138003205521450) (lf 8043618171440365453450) (lf 8043618171440365453450)) (lf 15235375299) (lf 2056429) (lf 1053941275965325364))) (node (node (node (lf 1335431) (lf 1053947873035337792) (lf 1335431) (lf 1335431)) (node (lf 1515685) (lf 8191147077034557440008) (lf 1515685) (lf 1515685)) (lf 14966972619) (lf 3252619)) (node (node (lf 7527046280383705464964) (lf 1053962167089184858) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959857203) (lf 8191237156723686408214) (lf 3959857203) (lf 3959857203)) (lf 122610245001371) (lf 15033524320)) (node (node (lf 954862087519273106) (lf 137999044395034) (lf 954862087519273106) (lf 954862087519273106)) (node (lf 137451705688242) (lf 7969885249331675054128) (lf 137451705688242) (lf 137451705688242)) (lf 130307833036972) (lf 954848890426392604)) (node (node (lf 4228112407) (lf 1130511271360757822) (lf 4228112407) (lf 4228112407)) (lf 47834058006599) (lf 3211529) (lf 12080513076))) (node (node (node (lf 9463472261) (lf 704584) (lf 9463472261) (lf 9463472261)) (node (lf 24741897609229) (lf 8191246156226359771144) (lf 24741897609229) (lf 24741897609229)) (lf 14698586323) (lf 918820090991050763)) (node (node (lf 1433735) (lf 15704391786) (lf 1433735) (lf 1433735)) (node (lf 12148170917) (lf 118759604551712) (lf 12148170917) (lf 12148170917)) (lf 123160269373598) (lf 774702705502683160)) (node (node (lf 18143619768329) (lf 138001863180320) (lf 18143619768329) (lf 18143619768329)) (node (lf 105015911309471) (lf 1071965575314260038) (lf 105015911309471) (lf 105015911309471)) (lf 925744) (lf 918828887084433452)) (node (node (lf 87045020344130017658339344) (lf 6051162634893771505672) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 50032947060803) (lf 3211543) (lf 116560447045686))) (node (node (node (lf 1368199) (lf 13691027532) (lf 1368199) (lf 1368199)) (node (lf 3288719399) (lf 7969876222341210996748) (lf 3288719399) (lf 3288719399)) (lf 48934106488855) (lf 1053941275965161483)) (node (node (lf 11879456905) (lf 1130534357481406472) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322647) (lf 972878685588357156) (lf 135802505322647) (lf 135802505322647)) (lf 7181492323) (lf 1053925882802536472)) (node (node (lf 50031738724379) (lf 137999849701414) (lf 50031738724379) (lf 50031738724379)) (node (lf 1153027620231119024) (lf 8781541999571487998020) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7986798679) (lf 11543429164)) (node (node (lf 10773132750418740527108) (lf 7969669054559328321544) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8043708269824413548682) (lf 3309863) (lf 8043645209526441345082)))) (node (node (node (node (lf 286731) (lf 12483166266) (lf 286731) (lf 286731)) (node (lf 11208532105) (lf 6494001586253917896712) (lf 11208532105) (lf 11208532105)) (lf 1695823) (lf 3293511)) (node (node (lf 1663115) (lf 123152819290198) (lf 1663115) (lf 1663115)) (node (lf 11215908654132681342992) (lf 7969786155846221561878) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 15101272277) (lf 123151745466379)) (node (node (lf 14295670931) (lf 1130500273559961622) (lf 14295670931) (lf 14295670931)) (node (lf 1515701) (lf 107764488110122) (lf 1515701) (lf 1515701)) (lf 58830516477995) (lf 10201366552)) (node (node (lf 17594132414476) (lf 1130507971886301232) (lf 17594132414476) (lf 17594132414476)) (lf 46734412161093) (lf 2105537) (lf 112162266251316))) (node (node (node (lf 1597579) (lf 112157702848584) (lf 1597579) (lf 1597579)) (node (lf 1450121) (lf 909828288926007304) (lf 1450121) (lf 1450121)) (lf 16040845519) (lf 9060401163)) (node (node (lf 647175) (lf 1053965465221382240) (lf 647175) (lf 647175)) (node (lf 12550840499) (lf 8191327228716233981974) (lf 12550840499) (lf 12550840499)) (lf 1126021967331803290) (lf 835595)) (node (node (lf 1237015) (lf 1130511268944838682) (lf 1237015) (lf 1237015)) (node (lf 1564735) (lf 891817192172601406) (lf 1564735) (lf 1564735)) (lf 62129856929839) (lf 123155772080156)) (node (node (lf 12819095707) (lf 1130525565012131902) (lf 12819095707) (lf 12819095707)) (lf 98531217785703672605851654) (lf 3178765) (lf 105565330604086))) (node (node (node (lf 11074117765) (lf 128649974808648) (lf 11074117765) (lf 11074117765)) (node (lf 24741830492172) (lf 7231799293808627335180) (lf 24741830492172) (lf 24741830492172)) (lf 14698569875) (lf 810742499986800684)) (node (node (lf 1695919) (lf 137997836353544) (lf 1695919) (lf 1695919)) (node (lf 34638307680295) (lf 999903577189629984) (lf 34638307680295) (lf 34638307680295)) (lf 1843297) (lf 819738702581776408)) (node (node (lf 48380659310614) (lf 138003608223776) (lf 48380659310614) (lf 48380659310614)) (node (lf 864796144299262110) (lf 1071975470918910040) (lf 864796144299262110) (lf 864796144299262110)) (lf 64877763379250) (lf 11543314476)) (node (node (lf 2617548835) (lf 7231754255613330292744) (lf 2617548835) (lf 2617548835)) (lf 99740291179273090748661770) (lf 3195163) (lf 119858981978166))) (node (node (node (lf 40133852209157) (lf 116555078352980) (lf 40133852209157) (lf 40133852209157)) (node (lf 4228243499) (lf 792716001010778134) (lf 4228243499) (lf 4228243499)) (lf 4353854988144777773126) (lf 864793387331960839)) (node (node (lf 1812127763) (lf 1130493675819008012) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925142) (lf 8191327236412815376420) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 6778798148) (lf 918817893578801176)) (node (node (lf 85232590957989897477251082) (lf 1130511269750145062) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 1597507) (lf 2105591) (lf 11543543852)) (node (node (lf 12148121765) (lf 747672307484590088) (lf 12148121765) (lf 12148121765)) (lf 8634058124478159274122) (lf 3178801) (lf 102261292859450)))) (node (node (node (node (lf 77978150488493595035746308) (lf 954868680830386240) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1450151) (lf 7969741112153366380552) (lf 1450151) (lf 1450151)) (lf 6375989319) (lf 3244363)) (node (node (lf 81000833945388945089052676) (lf 128649974825046) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12953460911) (lf 972878684648833046) (lf 12953460911) (lf 12953460911)) (lf 1794139) (lf 1008926169741606923)) (node (node (lf 14295441541) (lf 1130512368188047382) (lf 14295441541) (lf 14295441541)) (node (lf 1515673) (lf 1071961172301299754) (lf 1515673) (lf 1515673)) (lf 9224444023324234498250) (lf 10201464856)) (node (node (lf 1302559) (lf 1130525564072607792) (lf 1302559) (lf 1302559)) (lf 97926090784102505085681668) (lf 3195139) (lf 98963563397172))) (node (node (node (lf 7158066364012550996100) (lf 1053958868151468104) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 58827831877675) (lf 7231979435594699227144) (lf 58827831877675) (lf 58827831877675)) (lf 123159128408208) (lf 954846692946640920)) (node (node (lf 1187975) (lf 15033303136) (lf 1187975) (lf 1187975)) (node (lf 12282388643) (lf 999900282681540634) (lf 12282388643) (lf 12282388643)) (lf 52232909938767) (lf 7822122132363240767512)) (node (node (lf 84023517546408279848181766) (lf 1130525562596212762) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 96111964126363120197550110) (lf 891820490707484740) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 13503516619794991923246) (lf 819749695013699628)) (node (node (lf 14966841503) (lf 1130514570432561222) (lf 14966841503) (lf 14966841503)) (lf 13356253318) (lf 3326221) (lf 12214403126))) (node (node (node (lf 13221798021) (lf 835656) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 828753600296828940) (lf 130303739076749) (lf 130303739076749)) (lf 5906276434) (lf 1053936877918584843)) (node (node (lf 2214731789) (lf 1130500272620437512) (lf 2214731789) (lf 2214731789)) (node (lf 65425170161703) (lf 999906875724562464) (lf 65425170161703) (lf 65425170161703)) (lf 6510280736) (lf 7822284261949826400280)) (node (node (lf 101715094462601) (lf 1130500274499485732) (lf 101715094462601) (lf 101715094462601)) (node (lf 35738356162593) (lf 8191237178713918963774) (lf 35738356162593) (lf 35738356162593)) (lf 2023603) (lf 954857684774584364)) (node (node (lf 12013838499) (lf 8190984947447971807240) (lf 12013838499) (lf 12013838499)) (lf 120410416455883) (lf 3211553) (lf 100063075139638))) (node (node (node (lf 9740205138888510980100) (lf 119860995244116) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 891795194289324054) (lf 7449600047) (lf 7449600047)) (lf 53332287348821) (lf 12482723851)) (node (node (lf 1269907) (lf 138001058463756) (lf 1269907) (lf 1269907)) (node (lf 106115288719541) (lf 882806693175001126) (lf 106115288719541) (lf 106115288719541)) (lf 61029808365639) (lf 954846690597830680)) (node (node (lf 102814874558611) (lf 1130525563401519142) (lf 102814874558611) (lf 102814874558611)) (lf 13356277955) (lf 2105561) (lf 11543642156)) (node (node (lf 1368103) (lf 882780298318970888) (lf 1368103) (lf 1368103)) (lf 42336164282380) (lf 3309873) (lf 954865381355978810)))) (node (node (node (node (lf 1335429) (lf 981890279399964736) (lf 1335429) (lf 1335429)) (node (lf 12416589989) (lf 828759097586614280) (lf 12416589989) (lf 12416589989)) (lf 1695943) (lf 3277151)) (node (node (lf 95118293049477) (lf 123159932829786) (lf 95118293049477) (lf 95118293049477)) (node (lf 12953460881) (lf 7969849206241004863510) (lf 12953460881) (lf 12953460881)) (lf 51683154083914) (lf 1053962168901124186)) (node (node (lf 14295670941) (lf 1130534358420930582) (lf 14295670941) (lf 14295670941)) (node (lf 32439015923739) (lf 891813893100847152) (lf 32439015923739) (lf 32439015923739)) (lf 1126030764498763978) (lf 8043618171436002656284)) (node (node (lf 6375612447) (lf 138002266783818) (lf 6375612447) (lf 6375612447)) (lf 112163408068740) (lf 3285391) (lf 12080414772))) (node (node (node (lf 4630585349) (lf 123151745466440) (lf 4630585349) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 7453367386077380771848) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 15034056848) (lf 10201653272)) (node (node (lf 1302667) (lf 15704342628) (lf 1302667) (lf 1302667)) (node (lf 1482805) (lf 972874282441244704) (lf 1482805) (lf 1482805)) (lf 123710025195727) (lf 6715389545532692463640)) (node (node (lf 819738705199775878) (lf 16844668960) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 106115691405495) (lf 1071964475802632260) (lf 106115691405495) (lf 106115691405495)) (lf 16040706222) (lf 7084387488397454164012)) (node (node (lf 53328528777241) (lf 1130534361910591562) (lf 53328528777241) (lf 53328528777241)) (lf 48933166964745) (lf 3260687) (lf 954863183272247350))) (node (node (node (lf 319495) (lf 116561923440716) (lf 319495) (lf 319495)) (node (lf 129753983254668) (lf 891813890684928012) (lf 129753983254668) (lf 129753983254668)) (lf 14564368581) (lf 11543863340)) (node (node (lf 3288604689) (lf 1130512367248523272) (lf 3288604689) (lf 3288604689)) (node (lf 105015642841255) (lf 999917870841004064) (lf 105015642841255) (lf 105015642841255)) (lf 140752589668568) (lf 83568655663128)) (node (node (lf 14564139161) (lf 1130512369127571492) (lf 14564139161) (lf 14564139161)) (node (lf 4362469408) (lf 8781623061066245931070) (lf 4362469408) (lf 4362469408)) (lf 1859795) (lf 954857686519414828)) (node (node (lf 1017911383462019235) (lf 828744803935240200) (lf 1017911383462019235) (lf 1017911383462019235)) (lf 129207314784459) (lf 3162407) (lf 12214648886))) (node (node (node (lf 684626317392527492) (lf 14227898452) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12819226791) (lf 7969732112650693017622) (lf 12819226791) (lf 12819226791)) (lf 53332287348761) (lf 1053947873035026439)) (node (node (lf 12013723795) (lf 1130514566540247052) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 999900283486847014) (lf 12953526455) (lf 12953526455)) (lf 65428391780391) (lf 1008889885857857560)) (node (node (lf 120409073868947) (lf 138001460477994) (lf 120409073868947) (lf 120409073868947)) (lf 13624729795) (lf 2056427) (lf 100067638165556)) (node (node (lf 10847144912193109417990) (lf 6125057697579801018376) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 13758980237) (lf 3309887) (lf 8634058113476532584506))))) (node (node (node (node (node (lf 286725) (lf 102262098411578) (lf 286725) (lf 286725)) (node (lf 819750800901554310) (lf 7453223270889304653832) (lf 819750800901554310) (lf 819750800901554310)) (lf 13758931085) (lf 3211591)) (node (node (lf 614411) (lf 14227996756) (lf 614411) (lf 614411)) (node (lf 62126769446957) (lf 101165136429078) (lf 62126769446957) (lf 62126769446957)) (lf 53332287234073) (lf 1105992)) (node (node (lf 14295441555) (lf 1130493676490096662) (lf 14295441555) (lf 14295441555)) (node (lf 106115288703129) (lf 8191246172719034187814) (lf 106115288703129) (lf 106115288703129)) (lf 61030076801099) (lf 123155503644696)) (node (node (lf 8043618172539877081226) (lf 138003608223786) (lf 8043618172539877081226) (lf 8043618172539877081226)) (lf 8338874188302428700867) (lf 2105581) (lf 12080185396))) (node (node (node (lf 1597575) (lf 12885737536) (lf 1597575) (lf 1597575)) (node (lf 1351817) (lf 855785093397463048) (lf 1351817) (lf 1351817)) (lf 16040714443) (lf 3187075)) (node (node (lf 7527046286980976582794) (lf 128657491050586) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 3557187603) (lf 7453376400973216923670) (lf 3557187603) (lf 3557187603)) (lf 120410684874907) (lf 819207)) (node (node (lf 954862087250788484) (lf 1130500273828397082) (lf 954862087250788484) (lf 954862087250788484)) (node (lf 137451705688218) (lf 8191246178216592326704) (lf 137451705688218) (lf 137451705688218)) (lf 1957999) (lf 116558702215196)) (node (node (lf 6375596055) (lf 1130512370872401982) (lf 6375596055) (lf 6375596055)) (lf 56630151028807) (lf 3227913) (lf 8633913996089433210934))) (node (node (node (lf 1122437) (lf 14630469704) (lf 1122437) (lf 1122437)) (node (lf 26941055082509) (lf 7969903241739952013320) (lf 26941055082509) (lf 26941055082509)) (lf 14295916739) (lf 954848888546885643)) (node (node (lf 1695879) (lf 1130480481410842632) (lf 1695879) (lf 1695879)) (node (lf 12416622757) (lf 122058139484192) (lf 12416622757) (lf 12416622757)) (lf 1008928926708908190) (lf 94568200896536)) (node (node (lf 48930482233367) (lf 138001997414432) (lf 48930482233367) (lf 48930482233367)) (node (lf 7084410014100092207262) (lf 972888582535184458) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 811091) (lf 94563771940908)) (node (node (lf 87046200935750735069642768) (lf 6124949611188743929864) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 58829979623499) (lf 3227927) (lf 100062269718582))) (node (node (node (lf 1630343) (lf 1053954470105104460) (lf 1630343) (lf 1630343)) (node (lf 4228259887) (lf 8191237151226128269324) (lf 4228259887) (lf 4228259887)) (lf 52232641470535) (lf 12080021515)) (node (node (lf 1187977) (lf 1130485979237498892) (lf 1187977) (lf 1187977)) (node (lf 135801968320663) (lf 8781505953182282924068) (lf 135801968320663) (lf 135801968320663)) (lf 15772442819) (lf 83570400493592)) (node (node (lf 50031738740763) (lf 1130500274633703462) (lf 50031738740763) (lf 50031738740763)) (node (lf 140750441922744) (lf 7969903274725300846660) (lf 140750441922744) (lf 140750441922744)) (lf 7986798647) (lf 8634058105779951190060)) (node (node (lf 10773348923200854310916) (lf 8191029983444245594120) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8634004080183119200394) (lf 3162411) (lf 8633941019886220738618)))) (node (node (node (node (lf 286739) (lf 12885491776) (lf 286739) (lf 286739)) (node (lf 1368229) (lf 828753600028393480) (lf 1368229) (lf 1368229)) (lf 5302214727) (lf 3342663)) (node (node (lf 1155085) (lf 15033172054) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795126800) (lf 855785094336987158) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14564368537) (lf 6711590923)) (node (node (lf 12147990681) (lf 138001058545686) (lf 12147990681) (lf 12147990681)) (node (lf 12953526425) (lf 108863999754282) (lf 12953526425) (lf 12953526425)) (lf 60480320978986) (lf 1053925882802782232)) (node (node (lf 1946370060) (lf 1130511270421233712) (lf 1946370060) (lf 1946370060)) (lf 55530505183301) (lf 17248821441) (lf 8634031088580233429044))) (node (node (node (lf 1335443) (lf 13690830920) (lf 1335443) (lf 1335443)) (node (lf 1515657) (lf 972878683709308936) (lf 1515657) (lf 1515657)) (lf 15101190349) (lf 1105931)) (node (node (lf 647199) (lf 123152819339360) (lf 647199) (lf 647199)) (node (lf 12148170915) (lf 828753601236353050) (lf 12148170915) (lf 12148170915)) (lf 1126020317460381850) (lf 128650377510919)) (node (node (lf 47832447000599) (lf 1130512368456482842) (lf 47832447000599) (lf 47832447000599)) (node (lf 35738356244535) (lf 972881985465417790) (lf 35738356244535) (lf 35738356244535)) (lf 62129856897103) (lf 10469802012)) (node (node (lf 14966579355) (lf 1130534361105285182) (lf 14966579355) (lf 14966579355)) (lf 98531217821735768159698950) (lf 3195149) (lf 981884780365283382))) (node (node (node (lf 13221601413) (lf 7517012040) (lf 13221601413) (lf 13221601413)) (node (lf 26391299260428) (lf 7969669056758351577100) (lf 26391299260428) (lf 26391299260428)) (lf 981901281160872082) (lf 819749699241558060)) (node (node (lf 7600842271574581133446) (lf 1130493675550572552) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307680279) (lf 891820483057057824) (lf 34638307680279) (lf 34638307680279)) (lf 53332690018337) (lf 100065759117336)) (node (node (lf 10268893321) (lf 138004682096672) (lf 10268893321) (lf 10268893321)) (node (lf 864796144030826654) (lf 1071978769453793374) (lf 864796144030826654) (lf 864796144030826654)) (lf 2056439) (lf 918828887755554860)) (node (node (lf 2885984291) (lf 7305541231908302716936) (lf 2885984291) (lf 2885984291)) (lf 99740291233317385855918090) (lf 3244315) (lf 123157516910646))) (node (node (node (lf 40133852274697) (lf 1053958868151484500) (lf 40133852274697) (lf 40133852274697)) (node (lf 7449468971) (lf 101165136347158) (lf 7449468971) (lf 7449468971)) (lf 4353854988144777773078) (lf 981886979388424203)) (node (node (lf 3422740499) (lf 1130494775330652172) (lf 3422740499) (lf 3422740499)) (node (lf 9076626847213796245654) (lf 101166210170918) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 6778798116) (lf 112160387203096)) (node (node (lf 85232590957989897410068490) (lf 1130512369261789222) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 4765294659) (lf 17249001689) (lf 94565517017132)) (node (node (lf 11611185285) (lf 792708304429383688) (lf 11611185285) (lf 11611185285)) (lf 1679437) (lf 3211569) (lf 12482838586)))) (node (node (node (node (lf 1106053) (lf 116561118134336) (lf 1106053) (lf 1106053)) (node (lf 12416508041) (lf 8191102041038283653128) (lf 12416508041) (lf 12416508041)) (lf 7449731143) (lf 3178841)) (node (node (lf 81000834017446539126980612) (lf 835670) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12953460909) (lf 999900282413105174) (lf 12953460909) (lf 12953460909)) (lf 52232909905947) (lf 119856096395354)) (node (node (lf 14295670937) (lf 1130514567211335702) (lf 14295670937) (lf 14295670937)) (node (lf 1531963) (lf 891820483057057834) (lf 1531963) (lf 1531963)) (lf 1126030764565946594) (lf 774704905331245084)) (node (node (lf 2214846491) (lf 1130534360165761072) (lf 2214846491) (lf 2214846491)) (lf 117111747289283) (lf 3219847) (lf 12080300084))) (node (node (node (lf 1089541) (lf 116555749425224) (lf 1089541) (lf 1089541)) (node (lf 58827831894059) (lf 7305766411889671651336) (lf 58827831894059) (lf 58827831894059)) (lf 13826097296) (lf 83571944112152)) (node (node (lf 1302673) (lf 128649974825060) (lf 1302673) (lf 1302673)) (node (lf 12282388627) (lf 101166210138144) (lf 12282388627) (lf 12282388627)) (lf 105784551419033653416149022) (lf 8043483061248158040088)) (node (node (lf 84023517546408279781031942) (lf 1130534358689366042) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11732417495893935505438) (lf 909834889216999492) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 16040935630) (lf 8043600165833586163756)) (node (node (lf 999903581552459926) (lf 1130525565549002822) (lf 999903581552459926) (lf 999903581552459926)) (lf 13826056326) (lf 3162383) (lf 7822338321638029361206))) (node (node (node (lf 1105927) (lf 15704342600) (lf 1105927) (lf 1105927)) (node (lf 96768634421388) (lf 909804095509184524) (lf 96768634421388) (lf 96768634421388)) (lf 5704925252) (lf 1053936880133685292)) (node (node (lf 3288473613) (lf 138001058430984) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091751) (lf 972886377069330464) (lf 105015777091751) (lf 105015777091751)) (lf 15101321433) (lf 105563317338136)) (node (node (lf 119307280507017) (lf 138001058660388) (lf 119307280507017) (lf 119307280507017)) (node (lf 35738289045536) (lf 7969885257028256448574) (lf 35738289045536) (lf 35738289045536)) (lf 2056419) (lf 8265096202707324796972)) (node (node (lf 15235063971) (lf 6051207670890045292552) (lf 15235063971) (lf 15235063971)) (lf 129206509478091) (lf 3244321) (lf 12214632502))) (node (node (node (lf 9740205143287027277830) (lf 123159530176596) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11879702695) (lf 972859988789952534) (lf 11879702695) (lf 11879702695)) (lf 48934106603593) (lf 12483387450)) (node (node (lf 1466515) (lf 1130507969470382092) (lf 1466515) (lf 1466515)) (node (lf 12416639157) (lf 891813892429758502) (lf 12416639157) (lf 12416639157)) (lf 61029808365607) (lf 954846690732048408)) (node (node (lf 120407060603027) (lf 1130534359494672422) (lf 120407060603027) (lf 120407060603027)) (lf 13624713411) (lf 2105529) (lf 819754093060210740)) (node (node (lf 56628540137507) (lf 891787497707929608) (lf 56628540137507) (lf 56628540137507)) (lf 5167939596) (lf 3211583) (lf 954865382295502906)))) (node (node (node (node (lf 1597573) (lf 119859653066816) (lf 1597573) (lf 1597573)) (node (lf 11879620745) (lf 7231916385199915925512) (lf 11879620745) (lf 11879620745)) (lf 1827023) (lf 3318163)) (node (node (lf 112711552966797) (lf 14630551642) (lf 112711552966797) (lf 112711552966797)) (node (lf 864788446912544912) (lf 8191210135125922136086) (lf 864788446912544912) (lf 864788446912544912)) (lf 51683154083866) (lf 14630469643)) (node (node (lf 14295670917) (lf 137999044313114) (lf 14295670917) (lf 14295670917)) (node (lf 34088820293674) (lf 972878686393663536) (lf 34088820293674) (lf 34088820293674)) (lf 15906726093) (lf 102265050841116)) (node (node (lf 2080595991) (lf 138003206307928) (lf 2080595991) (lf 2080595991)) (lf 116561454579844) (lf 3293443) (lf 98963563528244))) (node (node (node (lf 2483134469) (lf 6711590984) (lf 2483134469) (lf 2483134469)) (node (lf 1417261) (lf 7969876220142187741192) (lf 1417261) (lf 1417261)) (lf 5839167571) (lf 10201686040)) (node (node (lf 1433739) (lf 917604) (lf 1433739) (lf 1433739)) (node (lf 3557179428) (lf 104465953177632) (lf 3557179428) (lf 3557179428)) (lf 123710025195679) (lf 774702703623634968)) (node (node (lf 819742003801809030) (lf 138000520839200) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 106115691405471) (lf 909835988728627270) (lf 106115691405471) (lf 106115691405471)) (lf 131407344681134) (lf 8043618180232095678508)) (node (node (lf 53330676293661) (lf 1130534363252768862) (lf 53330676293661) (lf 53330676293661)) (lf 48933166948361) (lf 3293455) (lf 954863183406465078))) (node (node (node (lf 581639) (lf 112157702930508) (lf 581639) (lf 581639)) (node (lf 1062946280693858444) (lf 972878683977744396) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 118761551708356) (lf 918833285130780683)) (node (node (lf 9731940489) (lf 1130514566271811592) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 828753601907441700) (lf 105015642841239) (lf 105015642841239)) (lf 6913040483) (lf 1008889885857742872)) (node (node (lf 972878684850667656) (lf 1130514568150859812) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115691389105) (lf 8781650082664010203198) (lf 106115691389105) (lf 106115691389105)) (lf 1859763) (lf 116559775957036)) (node (node (lf 1351717) (lf 7010438362724686807048) (lf 1351717) (lf 1351717)) (lf 120410416439491) (lf 3211559) (lf 128655075131446))) (node (node (node (lf 1138699) (lf 1053958868151615572) (lf 1138699) (lf 1138699)) (node (lf 16040452263) (lf 828753600967917590) (lf 16040452263) (lf 16040452263)) (lf 48934106505241) (lf 12885426183)) (node (node (lf 14161207443) (lf 1130525561656688652) (lf 14161207443) (lf 14161207443)) (node (lf 12416639129) (lf 1071957877524906022) (lf 12416639129) (lf 12416639129)) (lf 61029808136231) (lf 83569595301912)) (node (node (lf 6862900449933387776138) (lf 138001863180330) (lf 6862900449933387776138) (lf 6862900449933387776138)) (lf 14161600707) (lf 2056411) (lf 7084387492795500675124)) (node (node (lf 88859811120685952352403462) (lf 738665108498317320) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 130305886871749) (lf 3350935) (lf 119859250413626))))) (node (node (node (node (node (lf 548869) (lf 12483084346) (lf 548869) (lf 548869)) (node (lf 11879637157) (lf 7969732104954111623176) (lf 11879637157) (lf 11879637157)) (lf 15906480269) (lf 3227975)) (node (node (lf 1155211) (lf 14630469718) (lf 1155211) (lf 1155211)) (node (lf 62125695672337) (lf 7231916392896497319958) (lf 62125695672337) (lf 62125695672337)) (lf 103971162662587912732344344) (lf 1053954470104891403)) (node (node (lf 12147990675) (lf 1130494776001740822) (lf 12147990675) (lf 12147990675)) (node (lf 12953526453) (lf 8191327237512327004198) (lf 12953526453) (lf 12953526453)) (lf 61030076801067) (lf 83569729634328)) (node (node (lf 1286173) (lf 138004682096682) (lf 1286173) (lf 1286173)) (lf 1613893) (lf 17181917420) (lf 918833285802065972))) (node (node (node (lf 1204363) (lf 128655746220096) (lf 1204363) (lf 1204363)) (node (lf 12416589961) (lf 882806691161735176) (lf 12416589961) (lf 12416589961)) (lf 14966972615) (lf 3219847)) (node (node (lf 7527046286980775231620) (lf 14630649946) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 7969885235038023893014) (lf 3959873587) (lf 3959873587)) (lf 1126021967331868874) (lf 819211)) (node (node (lf 954862087519223940) (lf 138001058578458) (lf 954862087519223940) (lf 954862087519223940)) (node (lf 137451504287898) (lf 8191327243009885143088) (lf 137451504287898) (lf 137451504287898)) (lf 62129856929895) (lf 981870487519576092)) (node (node (lf 6375858207) (lf 1130514569895690302) (lf 6375858207) (lf 6375858207)) (lf 56630687899719) (lf 3260681) (lf 837769593765707830))) (node (node (node (lf 13221568645) (lf 15033172040) (lf 13221568645) (lf 13221568645)) (node (lf 26391299309604) (lf 8191264170624869285896) (lf 26391299309604) (lf 26391299309604)) (lf 14295916691) (lf 981870490002604060)) (node (node (lf 1433759) (lf 1130485978969063432) (lf 1433759) (lf 1433759)) (node (lf 101167217918116) (lf 130854232637472) (lf 101167217918116) (lf 101167217918116)) (lf 123160269275294) (lf 98966247473176)) (node (node (lf 48929945346057) (lf 138002265882656) (lf 48929945346057) (lf 48929945346057)) (node (lf 864796144299327662) (lf 999910180299456586) (lf 864796144299327662) (lf 864796144299327662)) (lf 811059) (lf 94564711465004)) (node (node (lf 87046201075363972919820304) (lf 630578717441228808) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 58829979639883) (lf 3277079) (lf 100063075024950))) (node (node (node (lf 1122313) (lf 13691043916) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 8191327223218675843084) (lf 7449485359) (lf 7449485359)) (lf 65427317907527) (lf 12214255627)) (node (node (lf 1450129) (lf 1130488178260787212) (lf 1450129) (lf 1450129)) (node (lf 7010591510958326464662) (lf 8191237164420267802660) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 15772442787) (lf 10201137176)) (node (node (lf 85231410240267290920763402) (lf 138001058676774) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 140750441922736) (lf 8191327254005001420868) (lf 140750441922736) (lf 140750441922736)) (lf 7986667575) (lf 119858310889516)) (node (node (lf 11611185315) (lf 828747002958528520) (lf 11611185315) (lf 11611185315)) (lf 8634058124478226456714) (lf 3195179) (lf 105565599039546)))) (node (node (node (node (lf 548883) (lf 7822338327135587500096) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 7231871349203642138632) (lf 12416589991) (lf 12416589991)) (lf 6375989323) (lf 3162443)) (node (node (lf 42334217805837) (lf 7517012054) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124835161333678096) (lf 882806692101259286) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 15101272217) (lf 9060614230)) (node (node (lf 14295474329) (lf 1130507970141470742) (lf 14295474329) (lf 14295474329)) (node (lf 1581241) (lf 118759604551722) (lf 1581241) (lf 1581241)) (lf 58830449360938) (lf 10201382936)) (node (node (lf 10537361549) (lf 1130512369932877872) (lf 10537361549) (lf 10537361549)) (lf 55531042054213) (lf 3162371) (lf 116560312827956))) (node (node (node (lf 1597587) (lf 116554004594760) (lf 1597587) (lf 1597587)) (node (lf 828759099600830600) (lf 999900281473581064) (lf 828759099600830600) (lf 828759099600830600)) (lf 15101173905) (lf 702645106632753163)) (node (node (lf 81605370723245044590002182) (lf 15033221216) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12148170899) (lf 882806692369694746) (lf 12148170899) (lf 12148170899)) (lf 1826911) (lf 15704342539)) (node (node (lf 84022336846697872777953286) (lf 1130514567479771162) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 35738356244527) (lf 999903583229689918) (lf 35738356244527) (lf 35738356244527)) (lf 61030076833871) (lf 1053928081826037788)) (node (node (lf 12819095703) (lf 1130525565414785092) (lf 12819095703) (lf 12819095703)) (lf 113263053914246) (lf 3244301) (lf 100062269603894))) (node (node (node (lf 1351813) (lf 819272) (lf 1351813) (lf 1351813)) (node (lf 97318390243469) (lf 101164465258508) (lf 97318390243469) (lf 97318390243469)) (lf 1744981) (lf 918828887084204043)) (node (node (lf 1187857) (lf 1130494775062216712) (lf 1187857) (lf 1187857)) (node (lf 30239992635415) (lf 909834881834975264) (lf 30239992635415) (lf 30239992635415)) (lf 6510329944) (lf 7822257240352062128152)) (node (node (lf 12416393367) (lf 1130494776941264932) (lf 12416393367) (lf 12416393367)) (node (lf 860289795624386718) (lf 7305793463174249873470) (lf 860289795624386718) (lf 860289795624386718)) (lf 2023651) (lf 918828888829296684)) (node (node (lf 2886000675) (lf 7453115184498247565320) (lf 2886000675) (lf 2886000675)) (lf 99740291233317385788735498) (lf 3293467) (lf 100062404050998))) (node (node (node (lf 9739988966106397196292) (lf 116555749441620) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243495) (lf 855766396733489174) (lf 4228243495) (lf 4228243495)) (lf 4353827965996922093590) (lf 102263641915450)) (node (node (lf 5570224147) (lf 137998104870924) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651826838) (lf 828759099599880230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 55531914428452) (lf 954846689658306584)) (node (node (lf 102815008792731) (lf 1130514568285077542) (lf 102815008792731) (lf 102815008792731)) (lf 5033730115) (lf 2023641) (lf 11543560236)) (node (node (lf 12148056197) (lf 101164196823048) (lf 12148056197) (lf 12148056197)) (lf 42336231399437) (lf 3244337) (lf 7822338323837052616762)))) (node (node (node (node (lf 1138821) (lf 12885606464) (lf 1138821) (lf 1138821)) (node (lf 1515687) (lf 101164196904968) (lf 1515687) (lf 1515687)) (lf 7449862223) (lf 3277145)) (node (node (lf 112710479126669) (lf 15704342614) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 1071957876451164182) (lf 11879686289) (lf 11879686289)) (lf 52232909840411) (lf 1053962166686400519)) (node (node (lf 12147990661) (lf 1130522263792844822) (lf 12147990661) (lf 12147990661)) (node (lf 34638576115739) (lf 972885277557686314) (lf 34638576115739) (lf 34638576115739)) (lf 1126030764565946570) (lf 810733702350274588)) (node (node (lf 2214846487) (lf 138001461477438) (lf 2214846487) (lf 2214846487)) (lf 116561924366530) (lf 3227907) (lf 119858847760436))) (node (node (node (lf 872488965) (lf 14227767368) (lf 872488965) (lf 872488965)) (node (lf 90067113590792198824411146) (lf 7969849198544423469064) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 123159128408208) (lf 981868287690473483)) (node (node (lf 1433745) (lf 7517028452) (lf 1433745) (lf 1433745)) (node (lf 12550824099) (lf 882796790993436704) (lf 12550824099) (lf 12550824099)) (lf 12913153249393756454942) (lf 702645111464624152)) (node (node (lf 6715326495144419672198) (lf 137999715434528) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11732417495893667069982) (lf 972885284000301124) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 16040935598) (lf 819749697698054188)) (node (node (lf 35736342749213) (lf 1130534361642156102) (lf 35736342749213) (lf 35736342749213)) (lf 48933166964805) (lf 3211535) (lf 918834387058524214))) (node (node (node (lf 73735) (lf 917576) (lf 73735) (lf 73735)) (node (lf 129754184655012) (lf 855785093665898508) (lf 129754184655012) (lf 129754184655012)) (lf 5906276420) (lf 11543085063)) (node (node (lf 2214731785) (lf 1130507969201946632) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 999907975236206624) (lf 105015777091735) (lf 105015777091735)) (lf 17248821471) (lf 918817891968155672)) (node (node (lf 12416393353) (lf 1130507971080994852) (lf 12416393353) (lf 12416393353)) (node (lf 4362584112) (lf 8191246185913173721150) (lf 4362584112) (lf 4362584112)) (lf 2056403) (lf 954857685714108460)) (node (node (lf 12013854883) (lf 6124994647185017716744) (lf 12013854883) (lf 12013854883)) (lf 120410282221763) (lf 3277089) (lf 1053942375477198902))) (node (node (node (lf 10268778629) (lf 1053958868151599188) (lf 10268778629) (lf 10268778629)) (node (lf 12819243183) (lf 7231862349700968775702) (lf 12819243183) (lf 12819243183)) (lf 48934106603545) (lf 105562176667712)) (node (node (lf 1728659) (lf 1130511268005314572) (lf 1728659) (lf 1728659)) (node (lf 12416639157) (lf 909828290939273254) (lf 12416639157) (lf 12416639157)) (lf 56631493189671) (lf 8634031073187070640152)) (node (node (lf 120409073885339) (lf 138000520839210) (lf 120409073885339) (lf 120409073885339)) (lf 14161584323) (lf 1777849) (lf 8633895980591412068404)) (node (node (lf 10846928735012479320070) (lf 972852292208558088) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 13758980293) (lf 3244351) (lf 116560715481146)))) (node (node (node (node (lf 1138823) (lf 123158187999296) (lf 1138823) (lf 1138823)) (node (lf 1450149) (lf 7305703361494888349704) (lf 1450149) (lf 1450149)) (lf 1958095) (lf 3244399)) (node (node (lf 6346382602072256233604) (lf 1053962166686498906) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1466419) (lf 7305793441184017317910) (lf 1466419) (lf 1466419)) (lf 50033282596890) (lf 14630871130)) (node (node (lf 810733705035399300) (lf 1130493676758532122) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 34088820293658) (lf 7305793455477668479024) (lf 34088820293658) (lf 34088820293658)) (lf 15906726061) (lf 8043645193033766928412)) (node (node (lf 4228112411) (lf 138003608961118) (lf 4228112411) (lf 4228112411)) (lf 116561924366468) (lf 3318163) (lf 12080431156))) (node (node (node (lf 4630618117) (lf 128649974693960) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131685) (lf 8191237149027105013768) (lf 26941055131685) (lf 26941055131685)) (lf 6107603027) (lf 774704900767711243)) (node (node (lf 1695883) (lf 15704342630) (lf 1695883) (lf 1695883)) (node (lf 434226) (lf 107764488110112) (lf 434226) (lf 434226)) (lf 123160269373646) (lf 7822194189957278826520)) (node (node (lf 819742003734659206) (lf 16845832224) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 106115691372703) (lf 972886383511928902) (lf 106115691372703) (lf 106115691372703)) (lf 925806) (lf 102266124582956)) (node (node (lf 35736342700049) (lf 5534653800828964536328) (lf 35736342700049) (lf 35736342700049)) (lf 48383411142724) (lf 3326223) (lf 8634031089679745056822))) (node (node (node (lf 1122439) (lf 13690912844) (lf 1122439) (lf 1122439)) (node (lf 1433647) (lf 999900281742016524) (lf 1433647) (lf 1433647)) (lf 52232775721031) (lf 981883680853491723)) (node (node (lf 11879456909) (lf 1130522262853320712) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 882806693040783396) (lf 100617327796375) (lf 100617327796375)) (lf 7181475939) (lf 83569595187224)) (node (node (lf 1269787) (lf 1130525563267301412) (lf 1269787) (lf 1269787)) (node (lf 141300197744817) (lf 7453376426261984362564) (lf 141300197744817) (lf 141300197744817)) (lf 1728691) (lf 981879282807259180)) (node (node (lf 29140078338053) (lf 7231799291609604079624) (lf 29140078338053) (lf 29140078338053)) (lf 129207314800843) (lf 3227943) (lf 12214730806))) (node (node (node (lf 106507) (lf 116555749572692) (lf 106507) (lf 106507)) (node (lf 16040583343) (lf 7231871356900223533078) (lf 16040583343) (lf 16040583343)) (lf 53332287332425) (lf 12886007872)) (node (node (lf 12013756563) (lf 1130534357749841932) (lf 12013756563) (lf 12013756563)) (node (lf 1515703) (lf 7305793449980110340134) (lf 1515703) (lf 1515703)) (lf 65427854647335) (lf 1053925882802651160)) (node (node (lf 8043492070650799079562) (lf 138001997414442) (lf 8043492070650799079562) (lf 8043492070650799079562)) (lf 15235342531) (lf 2056379) (lf 105565196386356)) (node (node (lf 11745419427) (lf 828752500516749320) (lf 11745419427) (lf 11745419427)) (lf 112713566560397) (lf 3195205) (lf 123157785346106))))))
set_option maxRecDepth 524288 in
private def p23350 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x25e25dec26d010615f42bd84110a121d9411c85e70b2a16dc05780db123a125c4a549598b0215fc05a8bbc8533256446683b912b508d61368083132225744a389b9047e036c20b8bce82c3160c11a816104ae0a644d08bd78afe0d7416a834685332f640b0896112ea072c02d8bd7010e0a642bf8beb132a09dc4c3808304d230045f3834f06960b241ae81f70bbe188c5e085b9019a102c0574be7930e09a4041805b0afe06cc4de8bc3015e16e42cc85df17aa0b245f34c01846a2fac4ca894d0afe035c4718c01035e300c5f3cbe7068d300e2ac854d044e0bb2600c2770afe0a541a54beb82c208d42c1828304ad2ede131805b0afe02bc5e785b906a216641a385df059207da0b0cbd7046a08f42bf824f130e2654041826102c2064c0d981af137a246c4a68bc300b2036c05785b90b32177c5db8975179e2f7e5ea835105920d1a5dbc16103262f5c11a89870106093c4ca8261036626f45e181af123601644a680db015e16d42c885eb047a0a2c2bf8351176e0d1a0b0cbd7046a093c2c0857f02c209ec5e9c34f06960b541b44161929a2f5c11a824f132a300c47180d9130e25d40e7805b17be061c5f7893500960a6404380a104c2020c11e857f17a60d1c1a8828b0bd6164420283fb0b1e17944d889bb046e00ec1b7816100250d261a485da97bf25345ef8c0311c52f7e5eb8235130e300413d8975039e030c127899504c2020c2bf8bd3068e0d445f54bd397ae08d41278995130e073c13082c917be2f4a601c221134130065eb8235049e2f862c0857f069e2f841a54bd791fe08d45fe894d01a601fc2c1898704b630040d981af035626f448d893503122f5c0a18c0297af01645e18bd717e202bc134820712e9300611a8bfd04ee15fc6004c03843a238a600cbe706952ffe31385ca97fb160c12c4299846a160c2bf80b5016e0d2c14c80e104b12fee21184c897f318943014235846a26825fbc5d103892fc6075805917e12fd60578bcb0ba12fbe2bf857d030302240c04bc7978e062404388fe97cb0d3c13b8368978315642a6806100c60bb45e04235930e15fc11a801f0042017c05980c101862eec471834b126a0d744a68bc717de265211ac9870afe253411a899506ba0d1c16482d705aa246c4ba8059039e09a410d822703ee258447185db0072035c0a1865b8b2216840374235930e08d411f8961048223fc025808704c22f942bf857d129a2f5c11088e317de061c04f80b5177e060416482d705aa24d448d897501d6073c32d4bef80ae036c5eb826101062fbc0d981af035626f448d89351786050c5f9c0eb015e2fc62da85b70b7216442ca85990ba2172c2e281c502d212c40984bef84c2020c2bf834f06960b5c16a8351123625d40a181cf17d12fb60d58bba97cb08d44c380830afe02dc05e80c704be09ec13b8975132a073c11f824112c223fc025809f030e2f941a38351129a2fac11088e297d72fa40a08143123603c409b4be981b62f5c02d81c30ba217542c885990b6a176c2d280af03f201d403783a5007626dc26189b097cb261c11a8277132a08fc4b0827b12ea073c12f82c905ae246c11088e3129a2f7e02d81f70bb616442d080d917ae196c0a1800300dd196e02d8143025e07dc2e386578c4217822cdc12f00de17041a4c6250b4108d62be876717b2261c041857f0af6195c32d873f0ee208d45ef834906a22f9405b80cb04ee26542cd894c869315fc1a383490afe2f7c1a5827b068e15642a682ff05d92f7e2be857b036606bc0d589bd123624d424b89bb08422f7c4db4be597ca2f9e1ae89a097cb0d444c3857f0e7e15ec3b882350cae2f64041899517ca06cc4de894d1786036c5e74be58afe2f8e2c0834f17c30be41b44bdf88d21d8a5eec3fb07cd2f6e2f180af0b3e16f25e8c57f0afa2f425ecc94d17af064c2bf857d032a065c49a891b01122f425eac1cf03ed2f4e1a4891a97a303e40c24bcf85162f3605785eb179718942da459b8afe15f406d828b0bd617c42c8859b0b6a175c0578bc3137a131426581c7030e2f1c0c089349793087c1b44bc7830e062447f8bc58092027a5e1c57d0af6104c20789b7084226ea5e0c57f0182030c1a74bbf8afe02d405b834e977b0da41a54bbb8afe15f45dcc08903092ede16a89a086930b5c4d043478692031c1a34bb58afe15ec13f853d176703241a541d983ae07642b04bb185360da25d7c28306ad2eb621e845288d7158c1d3846a975711ec5d34ba98ad2162c17d8578974f07042684ba5971a00ca192c57f06492e8e2b08ba1805a00bc274446d812e064221dc56708f604b42364431886202e421d4b9f88ea2e7621e845097370064017839883a7074c1934b8386f62e0a210c08b08420dec1f54b9986060b1a5cbc0f1023d0c9e2bf8326898302d405c84c0972b01941d74b938c42171a5c8c2ab058d2e3e05f80c500652e360e981d50ac12e2e0328421075d2e260788120970f107421c4b858af615fc4044b83811610841f14b8189ae161a5bfc8dd092e23825bec58d0b0d2dd6045837516e9130e20d806507630dcc1d844bf8986032425f4b7b883610e25bcc41d09892dde02f80e500f52dd61fb841907c52dce290858696e304040bf4b6f888a111c019452b8a5214ac0574b6d850a150a18ec2a7065a0c725b5c4b10882126a123c285048d) (q (ReplayFast.packedGroup 6 0x16542cc85cb0c22177c0fd81f9059200340088bbf069e05a41e480bd030e0fb404780a511dd0a1e0d7872713062f8c0b080ab04ce002414385330a121ab4490869712e51ab6041805b039e2f7411c85dd0c4e179a34bc161001202ac39381af050e14cc28484110106099c2c1857d0af6068424b86970eca095c11182250d5a02bc2dc859912ce177c5ee46ad81b22352299c083035e260c2bd857d08422f8c497896f137206840e784170e5e2eda143c083130615ec2be842117c6099c11e823f04821ab414282870a6624bc4b789b90342016c5ee841717b5219660585de8a6715f42bd84110a122194299805b18421a5a299c4110a1221942c0857d0af614cc2cc85df17ba24844a7849704460da440c45338c3e14ca432c08311fa257c4b980870096016c07080a317ba0fb420285dd135e16541b78c028d5b260c5f1826710ca104428485310c3e16642ef86ad12e6016c5ee46ad8afa15ec35688a317ba308624b892090cb020c2bd857d0842099c4b7805b17ba177c2cc85b910c9260e2138bbc90cb15ec2be842117c624bc133841b177a26e420b81a1015e1cbe06d89468e4f1c9c39788518af630dc11988be8e5f260c3938083001230840d78be302c202ac133872f1242073c5ee85dd0b2a179c11c850912b224ba397c5830e4e1dbc12b81dd1306020c0048c2102c202ac133895918121cbc4b781cf17ba17742ca85e7046e15f4450822502ca237406c8bb68e5f15fc2be857b0a122144401889f116a058c278872f071a027443249838e4e002461081af17c60584055826717fa260c618808311da239c4748bdd01b606545ed4983882a30c447c4727801230840d78be302c202ac133857d1872258c4bf88d1082a03644c188ef006e30cc1dc897d16ea2604477892317a615f42bd81911276062461d872f078a1c9a61dc195031202bc0498c2d8b6a18942d54983930630e4468897f010e30b41dc897d01c2101402680a2930730e4468897f0b062ff412b8c2d00960eec1dc898312fa101422d839e9873039461a4c378afe201a61ac061008a053403d4c33806e167c03981f90b4200442c88603075530c6120876e92b310644ac4c2f81b603644654c09882210544d9459f8bb6178c2c8859f0b42182c6044c2d8012021c61081610156099c4b1897f11a2105406c80e1185a032c4ac898106e20eac301860b0b22167c2d085e300e600140fc4c2d835e2f8c4918bd300c215fc1a780cd059210740fd89850bbe0684615c599185316e40574c09981201ca612c6230c0d308e2f1861d0c15308602d805d12d92f760e781f892b3021c2be857b17b902ae055895911a62f4606b893c92b308b44c448058466201211ac5810afe15642a682ed06d20d1a055c16117ce00244b282710156064c0d781ab124a020411a40ab815600244b28161184625dc4ac80cb184a2f446104c25839e09c402d857d0af62f8c4928c2503f213f44c78421132214245de8993184f125c4524c2597c624945f3827100b6177c2cc85b9015e06845de899292b300244b28161015625dc0e7808718462f9c138805b0afe15f42bd85590a9a0d2c1a782f905922f044ac82ed03ee03345f185df124a16642dc80af0342264c2138423131e264427e85091006059444f4c23810625da610cbe704e208d64c48223045a08d25e8c08717a102ae0b08be700122594138805b0afe23c403f8977015630846128c23015e0d3c05e8bd1927a06540cb892517a2242a612c1cf00fe09c402d857d0af616dc2dc85950b32179c2ef81f909fa263c21089910a1208e4121895304462622610cc2111e102ae004896512ee073c478816117ce09c402d82c903ee177c2cc85b90156308e03f8193184502ae4b28977039e09c402d82c903ee177c2cc85b911e201fc5f380ab184702bc610c0d312792f9e2be857b082210544c88421131d02ae0558be3124a065449e4be381122f425dec57d099102ae4858197127900262bf827b0012064c5f1834a801305845ec8bbd04f616042bf800906d20d1c1a582c905c206cc0d589890106243410c8be6801309b4041827b0afe082416a8215068e0d3c1a881b3035e02ac11a800911d223944758c01118908d649e895311a6300448540098106090406a8008815715f42bd80ab0822105c20a8235183f10844da4c1d8b8a04ba60dc0e901d62fb44914c1980de000c0974c17851617b62d686270bd930560458c1388320332608cc0d015d303e31185c4981b1714605c6230b712f9e46a805904ce036449f892717ce050c07585bb172604ba5dec20d177917ce2cf85f29813001c1d5400984ce15f42bd828b179e17ac004805900ba164448489130bca108411c850912292f4e040808312452ef613d85810afe2ef45e94c07924606744844c0592aa08fc4bc4c038c220f2a5f9c6250b812ef62c1825702c202d40c981b3035e06ac5ec808304da2ef44a98905123e24dc4af80db082e300c5f9814312aa08544664c03810e061c5e24bbd82c22f641368083035e06cc0c98bbd127a242c4c984171802300c4694bf380b22fca601c2151311300602c803901ae050c5e5c06f015e2f2c2d04bbd82c22f640e681ab035e06cc0c980c90b06095c11f821717792fae234813497cf24344cf8059082e02ba5dec0870afa15ec4868059177a2f744cd4bd9842e) (ReplayFast.packedGroup 6 0x1ddc34b896d05d51dde2ac854d0afe24a446c8777069606bc1768bb5040e00224b6c1a917c523ae044857d0afe23aa47bc0890afa15fc01b88f511d703cc0c781828eef15ec49382f906061dda46cc27f119b09dc05548a38af6224e13f841f0a7921464918509125d1cbe5bf88c885130a2439748238af614f23ebc41f01991d96130826312c51cbe14180ab0b020da45da46a980b226144bf8c1b034a2faa11ac413081e08d216bc57f035e0b5c1a7469781e62fb230fc0b501762f12144c61f04fe15ec14480c90a790a262bf82888c3f0a0c05545ed8e5e24040ca89028a6314c42f688ee8bcb050c03745db8afa15ec4c0842112fd16662be857b07ce13ec1f68595806e024a2c8c6230bbd14c6122824112a113e62ea84f58c461692167c57d0af6237421088da851b020c4b142878afa15ec2088415046b25bc210896c82cb01640578c0d026902ae0b2800909f225bc0b080ab050e08d44b180830af615f4210896d082a241c13384f5127105961438009046a088c0b2428986960be41a7416580b60a2427c828702c202ac133857d0af608b40b28421122a257446e81cb01b200e41678531051a149c2c8453180b617bc2cc85a50a610b3e11f898082cb08b427c81610156099c0b2895d12b6165420a84fd119a256c02d857d12b22dd44758299186505960b080ab050e13e4167805b04ce00240e5816511ba0c6c06c80390b2307e42ed85910b4214c60378143128d05960e5816101560a1c27c82cf00120a242be857b011614c427e841909f60fac03f8245005e05945f684988a6302ac2ca81cb00b6058413381f90bb616442d0853111b600e403781431289165606c80d512b22312298c161082a176c2c885ab011602ac2be857b0b2a256420c8b75118a0f9c46c807f048a00fc29845958bb616442d580390b3e0ee4045857d0af6256420c8b7511ee0f9c03f82450a630fb404a42cf80b6099c2be8915120a231c48981cb01b2105427e81f90b3e0ee45ba8910851300242a680ab09f215fc2ca83470ab20a1c17682cf1212260402c857f068e0b240b082670afa15ec04584210bca032c1f5896312fe00bc20a84fd17da208c35481fb180e177c2cc85b90c3e02bc14485308bcb15ec2be84210afe0d2c0d985e512c5165614385951212165427c80ab001205844c0869712c51c36064834e8d2f25e42bd857d0842022c02c826713660be434b80cb07d625fc49d802f06d6105427e80db032e2fb43eb870d025a0eb43038bd318551a5e2bd857d084215fc1a781b30bcb25fc4c284fd08d2224a2cac4f9059e266c00482cf02c202ac4b3857b0afa1084133899909fa214435644fb8afa15ec045842107ce0fec47c42cf810613e414381610156099c004857d0af60b3c4b789071272108427a841512d90b3e055822d185e088c04184f9050e0584133857d0af6165411f890512ba1794210819712b6105416744f981561a5c3b281611146142427c869709f6104404280ab04ce0b3c0cb8595047e17925dbc57b104d179611189368b2b073c02d857f047217942f385910b2a17ac2ee8bdf051526ce2bf830d05fa0d1a167c1cf00b6099c2bf857b176e02bc11f85b90b32177c5ea82c9059e0d1c18182bd0f41228e27c869702c2104404280ab04ce24ec451822d11a1228e0cb8c01044625423b2c0db01b208b4465472f832e067448e44f98d2e058414380ab1212160c2bd85090446241412b84f88d2f002414382348bdb08fc47544fb8012259c0b080090156258c28485830af6088c12b894f09f308fc3b844f5832e08b411188cf1802253a18dc96f09fa26ca143c287035e2f8c0b080ab04ce00242be857b17a61a5c18d84f512de022c27d84f90a4e256420c8b7511da0f9c4b58241007e0fb414685ed012914ce31385ac8a5f2f3414644f9801213e405544fb81aa256447644f98af625645fe88ed04821dc227ac161001206bc5f182870636126434b8bd3015615f42bd84f5084214cc11f895d0446266a27ac16109fa073c02d80ab04ce15fc4d984f902ca08e42f285e70b2216542f585dd17aa0b241a383510516035427a416582c213f4055857f0afa14bc4ac8bfd11f21d9c39f80d502ca2eda27cc16109fa02ac12084f592b223e2279c2c917a912662be857b124224bc27e842112590c6e0d78be3050e00240b0831b124213f4496806109e90c6e0b08697035e0a1c00484990a121cbc4b9898312da13e42798509063513d620d83b48933058434b8509050e13ec27a831b8eca12642a5831b17091d962be857b11491cbe2be857b184d1a5e0d78be317a60a1c0b080ab04ce00242bf857d0af6258c491805b09fa25fc21089830e5e26044c284110342125c05785b50b6e16e42c885950b3217ac2e586110bbe1a5c3b281f705920d1c1a8828f0a4e22923b2c23d0af615f427e897f08422604208800d0022072c0b483c912a2061c047869f11de0384393c04b013d1a5e02d841104ce02bc2db85950c2216d42c885eb176e0a340088527079d0a1e0d78be302c202ac13380090afa15ec393842113060a1c4b189851246260420b80850e5e016c0d78983130a15fc0d08697015e2f3c2dc83510b320d1c2ef82c903f51cbe06d893a8d2f06bc4c18985092e0684042805b0d2e02bc06780d9186a234234bc23d010a016c2bf85b70b72))) (q (ReplayFast.packedGroup 6 0x2692107c1d118c206b40d5819300ae26ac4a5898501ae020c1358603015e16d42dc86250c4617442e28c5906a6267c10789928c0706b406480c70afa15ec4ad89b9084226d420a860283a331840f981ad0356064c06480c7018202ec2be857b059207444b989ab129626144cf808304d608244af8c0112b631ac4dc495b8192031c2bd84110c0714f44de41d183e607442f2c96303e6179411a8c611272050c0d589691886064c02b808304d62f2a2f2c03711d623b211ac57d0af608d20e8c1d10533105c4728bc283a331840d5805703a2180c31285a1053200e44ad85e51281256e14c803903a2180c31285a118c2015c4ad893b0bcb035c2f24c6d84e6261a4adc1d10c0e188c2dc819300ae019c041826b12b602bc06b8c2f12c3083c49e495d8a12254629c894c8533074430386230b7206ac0c9805712ba08244a88957126e020c135829892bb074430386230b7206ac0c98979041a020c4ab895b80ae09ac49f829981ae02ba0e8cc6103a2258410680c90176015c033857d0af6257421083eb12b60dac1ba846905320ea24a8c979041225424b0c1ab05920744636896117b131b606480c7018202ec2be857b18d6269a4b0c08318c2064c1358c01042e24fa0e8cc6102be0a240d58193010a0744284897b127609cc4bc8209180225420e8c2c918da032406380c10af6081429e81d112c131b60428c610356064c06480c70af614f44d6894d130e09ac6004c6183e6057c144896d120e242463082c918da245428488e5123531b606480c7018202ec2be857b18d70fac018820498d30ee41d54c6192da06b448c8c5f0356243c0f98907121209ac48180d70326015c04180af0b7618842fc833706a62434107890a91cb0324063882283e706b40d5896d0326015c47281f31206243c48c80d704de317c63080af0b72188c2ef8bd5121131965ea893a9833015c60c861d0bc607dc00680050b3507ce47281ad0326015c634826f18ca07cc4a58143183218742f18bd51309306602b85a90b923062632c0d701a2199e47588e883e731a413788e50326032406380570af607cc31085bb0bc207dc00580af0a7a14ae20b8bc283e731a413788e512da06ac2ac854d03e60bc40af82890326032406380570af631ac63286670a721f7c4a685270a56219643281fa98d723944b681ab0ab215340f982f118cd31a6472896d035615642a681f305e206b402b857d11ee25044d580d7028601bc2d3862118ca1f2a633c57d0f9531962eb85c7032602ec02b857d0afe050c097813301d212c40c181870389316e2dd86210bf131660c980bb00ae15f42bf8143025e070c0748c5a91cb31644b681ad1232317c0d5890f04de240c06b815f0512064c06480c70176015c2be857b0afe318405785b50c4a16ac47588e5006e03cc0c1818701260fb41f3891512121424631c5391235196e32d85b498c3020c4844c5f8afa15ec2078413122a10844894c598356015c16888f71282035c0a1806f0b42168c31286270b6a16b462c8c5d84d225ea62dc187030531660d5894101ae06b44d58193019202ec02b857d0afe23ac07988f5030601fc0c380af081e104c2cc89a698af15fc3bbc2770eed315660785cc98a72e143f24c5181e23132625cc4b1269313e0658438989b01840d8813898970c644c3460d8bfa1832624c57b08160a1c4ba8c4784f214e2616cc2d015d31162db80ae9887035c49c4c4192ee0c644c548f3830e062406f88f2929313e40e149179292245a61fc0d701a224f449b80df11d130f627a85ae987303ac0974c37888212c424e4c358afe06ac619c2770695308602b80d7032e070c0978beb981e1752393c0f31775037e04380df049e1c9a2f4c5e9002618742ce4bcd8c4216ea4a4c949120605244634949828e05144654917922e25240a188de976b15fc1ae83468d2f16f4057465592da249a151c2a3057d0a2634b8bb505122fac4b68bcd1316243c02c8941032e195406380c9035a26ac4bd857b184230c629c89ac9843105c61046558caa15f42bf8c2781e60612610c2610106036c05785b7132e189c2f382170472073c4b44c1b883e208a605c217132d2fb64cb8bdf845a235a5e6c96d0b022f345ef836718052f7e2ac854d0b060bc4175820904ae2f7a5e6c5590a9a160c5ef8b8505e22fb41754b8586a22f345c24c038af615fc6014c0785460c825f5c289176a16041b38bea98072f343f246558b0615ec04382590ca92fae5f5891c97fb016c5ea892297d72ed44928289125215ec1a9882685132ed45f5828912492fb6104825697d723640d58be0976b1a5c5da4bc586ba249a5dacbb511b215642a6857b0afe1dc414a8347069606bc114821305d92ed65c285590a9a2f144948bdf052a2f341148bb497c708a41744bdf8af61dc25e6c57b179a0cb44134bcd8af61f725e2c22912da15ec5e282950ee12f162bd88270ab215341758b850af6265c19687dc8d2f1a5c5c24bbf840e0ba25bfc9970412083c4ab823f131513ee27d89a68eef06ac1a746978d2e0cac5bf8321054e248c4b68776976b084c1744b7f96fe2ed41118926976b247c11f89250452249a5bfc32b0af62dfc1968827176a16041148366976b16041b24b7f92da0cac3bbc5590a9a15ec3ee82eb042e0bc234bc5590a9a15ec18f82a705461f743d082f5058e) (q (ReplayFast.packedGroup 6 0x72c1d7836b00250a3e0c9857d0af610844a28469026a24ec2e382690cae2f52146c20f000204ac097832b123a06d411ac2d104de04ac0c9805700ce08d448b8c390b8e18842f08c64846b15f42ca420f800224e20f9c57d0afe319c19687fc80eb15f440e400183e601d4000820f046a0b245da8966846b07cc03a8001036625cc11a828d025e24840a180d70326032406380570af630e42e386210b7602bc4b1826d0a7225d2107c075114602aa000c1b30286035c02b82cd041e17542eb86230c4216942e285df0b7617c403781430326015c0018131028603240608001132611a41da898e800300dc0028001006a035c0c980c9018e015c2bd826306660a3c05781f9030e14b429c8be8841f0b340a180d70326015c0e18187041e17042e386250c4216842f585bb0bc201bc01a8001000a00dc01d832f0667064c06480b5018e02ec2bd826305160a3c05781f9047a14b404f853911fd0cbe05a80bb11e2166c4c6420f8326035c0a181c3030e07241d185810afe083c1648347059a0da40d9812f016a02ec02b83b101d6062419981310bde0cbc31188fd12be169402580a100de00ec20289ae8763247c49984cd065e24c409880e9009e0b140ad811e874716042bf820f05920d1c16683690286035c097819300ae037c2d085a50c4a188c2e085d50bde07240e18333124a098c145823f12450cce0c381b3032603ac0c48131065e264c47e8263051608f430f432f8afa12c44d98702859b083c16481b30286035c09781930192030402b8bb5124e267c04080eb059a255401c81cb01be1684312858f0b82004c098836b08d20ebc4cc42cd825e249c040814301ae064c06480bb00ae23cc4bc81c317e209a42eb80af0c42103c20985b10b32266a06fc0570b5901d60f9814301ae04bc0c9805700ea0b3414c832f1252262c0758c39184217040c381890c4a0ec447a85a100e2037c01c8956865f064c03a82cd0286035c1378c18859b01d409781f30286064c02b892112d230e42e286230bee258c135821b86320cca03ac12b025e06d40f980d700ae01d44908969059a0e8c476821b030e187c197812f124225a44b1831912ce16042c1857f06ce095c16282bf0ef9086e09789210286035c0c9821a874704bc490814301ae064c0c4821b84360c644b1432f8102064c06480c70af6037c4b1894f04d60c640e6861f047a08dc29c85e712ea189c1438c44843703ac04085cd02cd01d6097814301ae064c06480c100ae16041688929132e196c04080eb065e061c03a81c306ce17542eb86230c4225ec2cb85a50b8a16ec1348131015e086c038801307460dac1d789a4843700e410d8956865f0b442f241f38afe0d440f982c9068e0cbc16880750bcb196c1d8812f125203ac040812b036a050c06b80c90176015c2be857b11ee01c42d086250b1e004c1b583eb097e269c26585e491ef02d405d8035006e00ec47a859b1345179609789290102035c0c9805700e216842d286250c46163c2ea8013038a0dbc2f289a28cb7073c4bd43b1825604bc0da857d0762268c1de89a90b2b135425f43b1825e24a40758081025606d40a180d70326032405a8057076204c42e086250b5617442f281c5099610cc1f684050b2a23d22f2c0b50176062447a80490b37101405043b1819203042be84bf09aa26a423183b1134901d6097857f05920d1c168892901d604ac0da814301ae064c06480c100ae15f40c3859b038a175431185a50b8a01d409884bf09aa26a423183bd134a0ec44d1459b825e15fc1648347025606d42be859a80eb050c06b805700e917362be85cb0c4e174c0e2859b899612fa197c3510afe07cc16483470286035c097819300ae24844b4808101d60cb44b386d1065e061c0b3810f02b617342e587f712e2188c31385c50ba604c423981c4865f04bc49080b5017615fc38e818911da01240ad80a112e210144b583bd0fd907ce0a180d7025e064c02b81f3041e24840408c390b82171c31286210b4216ec19780af0b36253c2d6c03900dd166e06b805700de00dc47680df0eca2592197c23512e606cc4b483531892259214cc14301ae098c60c41f383e6083e0a180d703260324063857b183209a4138859a83e704bc0c881870286035c095819300ae248404080eb1872171c2e286210c4616ec2e6816702d207cc4ac896e83e702040c985590a9a125c4b981b305e225a45c2832f078e02ba097c1ad03e604bc2f28972825f083c2d68299025d16b6041807f010a08c647781d192b22602097c1d118c206ac0c98057025e25ec49d80d7028616b405785b90462188c0018c1c8b5b0324063857b04e6166e29c89868463318449d814301ae196a097cc610356064c05d80570afa15fc2d6812f028624fc4a0866704d600dc07980af030616d40c386250b5602441208960825f16b40e88c610356064c02b8231000623dc097826b182108c62d681d118c2064c05d80570afa15fc118818301d2166a2d6c0d10b59257602b8bca92b709ac130898a846306ac0c980c9018e015c2bd82310b5a196c057826b04da30c232dc0570cb516b60af82890192031c2bd80d711d225644ae89468463061c0af82890326015c06885ad04622f2a2d6c0d1041e074463081ab032603240608057012216bc2d686230c4e17142db8133015e11a41358603876a) (ReplayFast.packedGroup 6 0xb242f485c912dd0c6e2dd86210bf226ec13681a106320cd418d89910bdf0d4c4a3431b8836084c4dd857f063517ae46c89a686370c6c40345c985c217241d88946847709b4000857f12de08ec4d3834f059217a211dc96f039e09b40d08081063208ec19c8507051d17a602b8bd48bcb0d744cf45e18bc2306a2edc0d901a223c22d2c4970342020402b80a90bb625f40688037082616922f0c0cb0af614d22d2c3b90b49173e4c88981065616042c1857f01c2251c1b388fb04b208d612082348b3701c40a0813883270094066412f84fe14e2000c57b018e0324097819301a2000447389590a72166a1e1c3190ff90d562be8909130a081e234888683a3256447e412b935623d424b835481532614477849703a100060c980d901ae000449e80a917ae24fa054c19301ae03444748959128e24ec472894d0a1215f42bd857f128202a418c836f0ff6250c1e184050fe102a60c980d701a223a44ac8947000224ec472894d0a12036449e80a9025e2f4c4a0812b0632252c0d8890301d6173c10389368b9f015c01c81cd0bd208ea2dfc5bf015d173618c857b0afe142440445c99232125c48a45ad8b2a16b22e3c57d0af626944d58421092e269a2e0c5db092e26122d6c97b04da26b22d2c0af0b6a18942d080728b3b0fb41f341938002084c0c9459b825e1666144885112690f3e28483ce8b2f15f424b87288b2b09ac636458f8b6a18942d080570a5b00ec1dc80728a532f5c4cf41938326000410b8988832723940c9420986321f9a0c9c12f0002064c00489411276247418c81930002160c2bf893f041224dc12b823f0e7d13ee21089b88327000406480c70af614e4004819306a6302a0c9c001019215ec0638539001216041b384fb0a5a06d40978bd30326015c2be85830afe163c2948935130e312c11a87e30fca09645e783c712b226ea294c12f17a6064c02b85288b1f04bc5e9819300ae26b4294cbcf0af614a4413452d850a2edc142857f0fce00041198bd889f7160400080c90af6031c29c800906ce13ec29688288a5f050c610452d86a62dfc4bd44fb800203242bd80c70a7200240da858106ce04bc2c1882906a613ec494808d0312064412c871489f703241a989ad0a5a104420a84fa8a5b04bc5e9819300ae14ba1d8c14318710ebe60489b7081a26ea1d1c5b5015d0d564ac89a6846b0d4c18c873a836b256c132897a800303242bd80c70a7a0002034c57d0af6103c20989a708422692000c001035e01a40b3c16704e209cc4b4416792ea09bc4d64069846a00040d78069036a25d44a689ad137a261c09789350102064c02b8bc3015e16dc31385e70b96032405a80bb0afa15ec18c81cf046e08f45e3816702d6000c24b89bb07ce0fb461d833392b223fa0dac235000206bc034812f0afa15ec0da8973135624cc4c283190666104420a8c1f13710cce4c281cf025e24cc0408193019202ec02b857d0af602bc2db85b90c4e188c2f38607047614244dc842107d626d41b5837509fa31a44d742d386a620720dac417046a04bc0c980c90176015c2be857b036a0a245e9892310a202bc284842107d616e424c892d06d60dd4311892b0c0e31a20dac417046a064c02b8081015e16e43118607036a0b4c2dd86210c360ccc24b89808667064c06480b5096e132c21c42d3819202ec02b857d0af60f041f5836b06ea25f44b182cb0bb506d620b82350326015c04080af0b7618842fc85b90c46177c30385b50c4a16ac00081af019202ec2be857b036a10841f383eb07da0dac1ba895905a60d5419988f9031216621aac08112d623b401d818901250cce02b832f89fa2f72169c057127225144a182cb89fa31a20dac1930afa15ec16581b5134d0b2e2be857b0afe0c643fe83391012125c24a850712de0a3e16982cb0a9504ae2be857b0afe04ac4a04235800206bc034812f0afa15ec2bf80d701a224744a0894b129a23a44ac893b0257251c18c8509092e1fea000c00102562422107cbdb03f104ae00080c9018e15ec6318001120e09a4034891918be04bc480857d0af604ac48a81b5892e04d628488a4825704bc48080810326032405d80570afa15ec21083eb12260dac1ba84fd12220ee41d586070c4616e405780d7120501a600081b10366243c4818069121a0d4c114890a80d300040d88907025604bc48080810366243c137890301ae064c06480c700ae15f42bd806903f214f448d84fd1226108448a8411015e16dc31385e712120c64284823a8257073c4844069836200040978901120e06cc487826f0326177c31185f712120c6419a40018002083c09a8069065604ac09781b505a208d414742cd98b602ba147c26f025e064c5fe85df0c4617dc19b406980d200044a0428d8a1225ea034c001051e252c097891d00d20324063857b127e0d744a88525015504d6000812f051a0a3c09a891c851f06cc4a0413580020a344a58351041e01a462e865b00ae0a3c0fc85e30c3a182c16689a7081e04d2166c0c9017615f42bd842107d626941b5846908260eb2147c0c9018e03042bd853d135a13f430141358102064c02b85bd015e03641aa4069841e00042bf8347059201a4134893a80d3015c075828f128e125c207808103260324060806718ca178c30e85bd0b3a17242e780af187204d40b48c2f00d211a40c38945187e)))) (q (q (ReplayFast.packedGroup 6 0x19c62db86270c22107c20e81fc878704d413a812b0102000402b841f0b5a02bc2db86270c220f0c337c97b092a064c30f89a68787020402b8317815e04ac2be857f078616ec310861b026a09d409580010afa15ec2bf89870972064c3fe88a508ce11944c082cb862e0b2a2e0c19f0b81196e2db86270c2200042be84c903fb04ac04089bd130a07f430f89b88caf1a7c06643b192260ec44a2461f86e20f3a004c0091309141e2be857f0ff90ebe09583358afa15fc1e14135800204d419a840b0a5a09dc0b0852b0822064c1d7898313710cd609a857f04ee00041a5835d178204ac2be857b066a141c07381930a5a03344b781610d3614244b14507826a04ac19a852d02c215fc13b800106960d745e0857d0af6141c4cc842101ce266c066869b0a1225e2283c335026a15fc13b800106960d745e0812b0afa14b40b084fd0d2a039c06643358a0e107419a4507826a15fc13b800106960d74283841b1331180e00082770afe0d2c1ae893e8a0f107c09a81610afe09dc000834b06ba259c000813504ee15fc1a782c90102015c13884fd09f72194057433583420cd209ac4fb025615f42bd85070a5a125430189a5084204d44d3428d8afa15ec146869a8c0712544b485e58afa176a283c4fb12d204ac2be841b083e17944d244fb825600042be8507081613242be857b0c0614ac4de8415082213ec2f44603881614b2283c507033e020402b86030a5a059c05785bb0c42186c095857d0afe0f0c4c2819f025612dc265860b81ce10e22cbc1890b2d180e20f81670c06106c2f54603833e020402b80af0b76188430d812b0afa180c4b984b911420e9c4224603825615f42ed812b0afa15fc1e189868bef18142f7c6270c210f9e04583e6800b015c05785b50c4a16840398005041d04d609a897a8bd704ac2f4c57d0afe1ff418c897e8bcb12542edc4fd1141173e24a85c984fe00045f045c7815e303409845c182be15fc0ca85ed12820b841a745a58afa15ec2cec08b07d51656168858f8a121e9229ec3530fc914b62bd8c468a5315ec13e853c825704ac283c0010afa141620e84c887ff0b4460c42d784ca09bc4b241d188561322095c57d0af6178409582d7084226d428281d103fa26ac19a8009937a002413684150102015c0e784fd041d07f60e88081033e0c640fe41d181a207420fec9bd04da15ec2be8421136a10540458057015e16d431285ab03fa264c4ac8419066623f20fec57b0afa10841ff89bd136a10541368057015e16d431285a10b72188c30385df042626f413689b5082a000402b857f12e6073c27e81fd0cde0eac16482d1000e2464038814102791416095898487ff15ec2be8421136a0ee45ba89ae87d313f440142d7825626e416b83e9135500264b9852900110fa62f0812b015600042bf82770bca0d2a19ac19512950b5e2f0812b137a17344c242cb8a0a152a11dc5670a9504ae2f0800104760b5c165833507d20344095827b032600221f4c2d70bc208ec1658335092a09b4045852b0342020402b857d0af602bc2da86250b560ffc004898b07d204aa199c24106650ffe11d82cb000209d40c943358342020418c833504ea25642bf858304b21cfc10682170a62262219ac0630116000419a80cf18250cd6135857b0afa108429580570b0615fc05785bb0c4217e4109833512b22dd412c880b0e7e0a144c687ed0772263a1f4c24108320cce2ce828e85970b5c11d85e106660fa416580d1025609dc2c742cb8bc208ec16b833307d2022c2be857b01960fac1ba836b04be14ac0d0808100ae02bc2dc86230c0e23342f0849500ae171c4b482cb13450fa61958319050215ec2bf83e90a0d0cce11d80010666064c2c7433385ae1784199857b0afa08ec21083ff0a5a14ac04081a1092a09b402b80af0b72188c2ef832f015625a2296c0ab13490ffe11d80010327022c2be857b03250cce2f0857b04760b5c0d080810afe0c6419983e9900e2024293880a86670fa4068833287d325d40e7826b0af615f4210808b0a56015c05785b50b6e189431385a10bce08dc28389950a5a09041ba88ff07fe0fa20c9c41901ce064c1f545078452268216bc0010afe141c16b85c112f609ec1a7834b05920b841a88909127603ac234852f02c61fe224ac16113590b5e283857b0afa08ec21085e10a5606840408057130e258c4bd82710b2a125461582d68b2b17844c3896304e208ec045857d0af6032c1f583750b490b5e2e280010afe0d3c16486a912120b5c4bc458f92b2176a296c057136e14b44d845078476178429581a10102015c2be84950b8216540578b750b1e25f224ac0d101510c6e20c83ea851f00dc04a423b892e08ec2f58497130208ec12f85e10a560684040805706320a3c13a899101b202bc2dd86210bf20c6a147c5e1092e26ec4c0823b04be14ac0d0808100ae17dc24b896f0af615fc18c88090a0e12540d085bb0c4217e41478338863717bc19a423b8bc2125c4dd84950a560684040800100ae15fc4c0826d0636173c4d3834f059217a405785b70b7216ec31386230c42179c2e285df0bf2172411d45cf930215fc18c86750ce2033407385ce8637178424b89bb130209b429581a10102015c18d85f7815e17a606b89468637178424b89bb130209b40d0800100ae15fc2dc86230b8a177c18d89a7069e) (q (ReplayFast.packedGroup 6 0x39c20e80cc826b30b404a40a5800215ec2bf88cf118e1654471406980d204ac052859881d30a4c06640a5845600042be857b0afe233c46b88dd11c60c6428487fb0e5e260c1f488da80d30004468822712f1002611588d6800b08dc00681cf02da25bc24b8972800315fc0008005001201a413d834f05c21c9c2f64069826a01a4052800501560014000857d0afe09fc1a5834f06a20b240e8857d0afe0224000818501d22fbc0c3896d0012059c29781a51295059e481819b123101a6002857b112608e2004c317000200140048069026b029400282cb015501a618b800500d20004004c57f04f60d3c16a8009124d01a600285590a9a04d40b3896d00d209f661a8c5706ba0bb20b3c0d70012247209ac005000215f42ac854d0afe059c12f834b069e0d44164827d011225b45f7818505da061c074835d026a0a3213ec57f000a000412f834b001224841318bc51249059e18b80a5000a0cac004892f1242059c20885ce82cf00244978085000a000402b857f015e16e411c89230c4609fc2ef84f3069d02960028009000215642a6857f04ee0d2c1a7835d0caa0bb2002c009000a0c5c494400b885614a2002c167001200042be827d000a018c0c982d9014a15ec2be842101160024000857f0636002c496431b8af615f404580010afe0c6c00580090002015c2be892512022f4c49a80d9082a02bc2dc86230c0e10642d2836b06ea24ac1dc83a908d21324499431b8012000402b896d124a2f4c49a80d9082a02bc2da86250b4210642d2802f06ea24ac01d83b90b350b662128528800b15f413e800900020014052cbfb014900162bd857d04fa10840458009000215fc0028c27125900160b3827d0af615f404580010afe0014005c185005e0c6a002c2d705960f040048057126a24944908499082a036420c85a506ea24ac1dc80050b3e002c0fc42cb8af6109429a427d8bc20b2a0b0c161123506d64c889770a1226520c9c95b036a25da0b3c009051200042be857b0afe04ac0b38929092a02240c2802f0326142418d89a6832725ec0b3c12b0002059c13a87270325059e13e8009000215f42bd857f02ce0b64045842107d624b40178184862f15f42bf80890002309a0b3c27d000215f4264812b02ce09f4004800100ae15f42bd80a505b20f0404583eb005e0dac1ba8bbb125624d424c83b9082a0eac35586070c4616e405780d112b2239a16cc12b059700043938238851b2424297893a832700241448001126a064c428427d819600040c9812b017e00042be857f184e08e6004859882c31424484412f97f21682095c41f0a5902960d181a7123225b449940098012035c06c893d014a002406b8602814b002406c812b025e0584109812f000204ac00480d901a2029406b80cf0afa15ec11c88f5092a021c4ac89a70a121a6413e841b019a0a4c1ac881884fb25a424a857d0af6269427e889e847304ac19a812f801203645e8897b042600244b180a5130e000409580cf0afa15642a6812f0bca17a4032869f019a0a4c5f18074825f04ac2be841b0bb617aa052c41f0a5a0024034c0d917a10026004806901560294034857b081604ba0f9c3530fc501a6052840b000215f40f98069099226aa0f9c3af076101d60f98074840f0d4c03a41fd97ce2652052c009014a02ac05280090b91029610380090256020402b857d0af60c5c0da80af0b6e189c2e585e70c2209f40fe82cb066a12544d28421134e0a3428483cf079a003c00883ed02d208e40c3823d048223d407080a4859707f413e83170102015c1038009036a02bc2db86270c2216d431285ab025615f42bd82cb092a187c4d3808b12b2106419988f485970ebc0fec32f025625e40fe83c312fe018c1da41fd83fa0cbc4bd8009025600042c082cb03e60d9c03a42cb8afa0b64264835483fb25ec13e8987062e020402b8207001206d405785bb0c42186c2db86270c2204ac2be857b0afe107420c81fd130212e423384650ffa0b2c452427d865e09f460d432f862e04ac04080570afa15ec2f08167015e16dc3138611065e0ec41d789a5092a10844d383cf06de130c4d143b192f6081c004812b0afa16041b382d312750cbe18b808100ae17840b380af0b72188c2ef83b10a0e0c644b4832f0929141e09585068763258c09585e10afa176c4c34317833e06544a042078012081c05588a3040f0024095857d0afe31043fe4161866a262a09ac76504d22592004c12b000215f409a806304ea002420585ac801304d413a80010b8204d413a80630256057c000857d0af615fc004865706960d3c1a882c905c2081c4118161062e039c0c980cd010e1a6c0c885090c8e251c0c488fa862f000449d890901ce050c07580cd1842021c0c488ee840f020402b8207062e09b405785b90c46171420d83b08caf002409a827500c604ac00083c30afa16b607386568787081c19a841b13490c5e20f841b136d081e20d897e801304ac000857d062e16b429681610786081c26480088b5b0c5c095841f02c20f0c103841d00110f0e18b8135000209d42bf834f05c204ac04080571212064c1368915015e187c2f785b6840f15f41034317826a09d409580810002015c1e188230b5a02bc2db86270c2219bc32d808100ae04d413a83c3104616b418b43c38102015c1e1841f0b5a02bc338841d1355) (ReplayFast.packedGroup 6 0x1c602b807083ef016c0fb409580fe02520b4c08102d105b6040816c874701741d5409180fe02421aec08507950d6602e83a886ab01741d6416b810205aa0fdc05b03f504c602c8130826701640994335810a0f22049c07f01250cce31283a2865f189430743298bfa1802191c6210c2d0c6e31085d68027189c00943178c4e17fa178c6270bb1004e2c980128327035c02b819285b303945bd42d781160f8a053c087014d028e04380a285ab022c1f242d38af61452102c06304090b3e2be84a8859b15ec28c42cb8afa12aa146c57d09590a262be84a6826f018409b413f80c204fa050c0870141027e043809e8273018409c42878af6145a13ec57b0a3509d62bd8512847315fc19442378afe0c8a11ac08916e105fe044817e82fb02240be41838112060a113c0650765088603283b480170f04005421b80020b3a10ac37b1715084600088e08417000446f420980022372103c00111a507f600088d083f3000446741f38002232a0e8c0011189073e00088c88387000446b414f829e04f20dac1490389064e4a4806e82c31394019413d81e204ee030813a8257018409e40af8a42095a054c4b3059a0ce203dc51f04b101d630e85fa801700142ac854d001625b413e400b8456055c113800b000a15fc13b835d069606cc141832b000215f42bd872f06ae2062005c2270002002a002c12b133604ac4cb8005015204ac0ab808502be15642a6896d05d60a242c0836300ea0f1c057820b032601ec0c98989127e068c02c80db06a630145e7407b810a25b4481890b036a0d4c03d40af800a04ac0548157044a02ba0a9c07f01aa091401e809082570014054822d02c102be2c0836712da04ac2ac854d05e202140af828905ae01d41e383c5036a068c0a9893d12720b4463285e30c3a16f405780d50ccd054e0d182d712da04ac475815303860d4c2988bce838723c44a98977048600f409a41b592da240c48589050332036c1a98bcf047e24220b0c0010b02235c1b381b480f715ec02e867b122601ec0b041b58002234c465835300022344469858311d6231412c82410e81055e00088d48153001411580a88257016402d89068153057c144800111ba002e09588e30a122342002c001000a002c4648215124d002e0058c0b0009002e2c080a906ce15fc0058991128e26041a9820882a7036c06988f080170014054858106ce086400088d303e6002c11040a9800a00040ab80050002054c05480050422000447185cd11a102a600282750af602a421585388153001400080a902af084446b415384222372054c005042208e203dc4290a5100160028927000208b44644009808e2dda002c005001101a60008bde801300045f64005800a002416b85590a9a16041b380a900d225bc4c8894700b60d4c06d807b137206c417881b5122901a60548009000a01a40d885590a9a0bc42c0836705ae15ec2bf815302ae24e449d894d12060b440e7415780ea067c040835301b6300c1e3816100b202bc2dd86210bf2055c2848963036b0b443d54157833e25d44c382d10435054e2bd857f036a310462940698b0200241b38005000201a44698965127a07f44c9805b02a502a60048157015101ee00088dd00be251c0cf80810afa15fc29580af103a1f9c2da81630c4a1c842e880450322070c06e814100f5055e00480050afa07e428280698b0200241b380050afa01a40ab81d106a6081c4ba828712e6125c33c815283a307444a5420781ba010c2c08367040e067c04080db00b60b5c20880af0b6a18942e8858106ce054c1a9805f046a01ec0a081c909962dea11ac9b509fa2092103c9bd092e081a0abc0010afa232c39782d280d316041b38191046e01a41a9867d046901a60c882370b020d9c2ac854d1296125c034807505e201140ab80f105ea047a11ac353051a10440a9823511f90a362be89bd11fe125c0c4871e846f0004465823711c107e62c08367000215f44698965127a07f402d81530a0a264a0dfc05b03f1054e16b819f010215f42ac854d092e01a403a881d05e2054c38181c1037e12dc0578bcd0c3508d60c48720844300042bd857f11c623444658509063214f2002c8e50012001405441c780be01ea054c981063226442c08367128e0d4c2bf87e6800b107c00482d7033e0204000857d0b0215ec2bf8367000a233c4b189651272017c072831906a6036c33587e50fc60f1c24b80af12e616d42628625099617440e381c903120504476804900f5001620f857d09920012052c5bb015d001602d858100120d9c16b819f010215ec2bf81f3046a02a418c828d014a125c4a5835301b61f941e380af0b6e189c2e585e7000a08fc4af8221133d0a360e88992815302342c0836712ee24ec0548206846b160c2bf825903220a3418c82cb05aa125c4a5823511f90b562be857f0fc61cf41a9824111d10b2e2be857f127a23c44c98189092e1c6a146c57d12ee23bc49d898503120d4c24b871e83e700042be857f11a2234c465872f063207ca0e8c497014b08b4034c5590a9a1604174836300e90026034800911ca1662004c009014a000446e8227133502962ac854d051a0bc40e880a4851b01a40d8822b04730004397833511a108de2cb88c483a32394034400980020022052c22b0149073e18c858e814b000446883190149061621e854a82cf))) (q (ReplayFast.packedGroup 6 0x163406180c100ca01841a985e7069a0b2414c834902922a9a2f3c4d716ad002e010806500c2017c00584f79452276c51689ef02ba13da005c00b042302cc062843480171a6401082110bce018402f800b044618a44f189f7140e28f40cb80410452288406d85f917010e9613181cb048a04d404a83a50b5e16440df45f980c6017c509826300ca29041f680550c66101c52289d1081a17e2314c69900420844005822309ae179c032806100be18a44f089f5028a08a450f85870a42101c4e6871b0c620c24325462980c2017c1db89df13e6065c1148a1d01b62e0402f8063141e098c50083ed00aa18cc2038a3b1396103438d803d026917e638d81348bcf03140608bbc8017100c20283f707da1a640108211041e088c32685e71702017c00582068bcf0d44141825d0d56017c2fc806500c2015431485e70e821e9450189d5140e27a450281970efa10345fa47a5807a305c04a477d828a065c0e4474180c6017c13182611411179e02f85f900ca018c0308055139a27044e789bf0bce065c2068bce8d57017c38d89c3047e271a326c40307ee1a6401082110d562e02325c64b05fa185c326471b848209144fe46ab818603042bf834b0009084606280b300ca017c5248a2f14861aac1db8a3f044608442c2858d045219dc21a868f14461014142825d0ca1084602f8065148629241db8a3f042218e606280b30b0e0826201843480431a6402f802109aa136451789f900be08241148a228413018402f89e5032e036c06280b3086a017c1088209147e161c1f6805f00c628541318065148601543198407148e274c2068a19007e0b1612081348413116c38d400b818a018c02f80250b4a002c10440218d32008424582c48c67031405983f908690b161dc806500c213545a08aa915ae056c0a18633071e18e2010c69909aa1d0426c848b000203140598021002a1c6c59c815b024a161c1628435080e14845738a650c6208a4122824316111d0601280150e82116c1ce476589b2161a3a0c06109aa2a8c0a18ad289ff100c2c344f7828a118c31a420f89961a62077c245026903b61318055188a083c00984ff09ee03b4077854a875f02041d7473f951e050c55f473d9526050c561473b86e20cd2397c43f08a11c9e0f084f08e3f0e3c22b471b804a00541ce471582862b52356c0b308711aae032806100be29244f2846314851aa6516814513b51a7e02f89ee8d37050c56246998166031421c4695968213f45a6468380ca018402f8a91145219f60a18ac0841f098c107467b8ab6157c0ed40dd86da0edc1ac4043808603740e3467984ce0354614438387061582338c4a3170519be2bf85868cd715a417f85788cd30e3c333c4df09d5196e0c880490145195e1ed84088cab137427546478a42027412c4627941a2bcc1dc8af48c4712c431145658aca138c2a54625811602241654623825a2a52268c47b09a1180e2c58603017a02ec1a783648c37022c043802b002e147430d4621872213aa30fc3c516d5187629d827c8c370e74204461785420afa301c6010c05181e04580890c0d184621e847708a5183e21f848108a5181e221828c8c07009c00b830d0606047a153c669065a1a0a0b1c2a702c50c7e26f84ec82c7058c18f4601810e02240c845ff804e02ec09f45fd887e114a2fdc085081e0cca2fcc0d501b62702214c429044117b620d84348bd710fc24e44ef89be13ba1abc28506ad17a624b83348bcf09841318a508bcb013c09245e38a3a0b4a2f0c0ff1771171e02c85c680a7014c01943f5835203e409f42f78ad20bdc2bc408f811e0fd22efc32b046d176e19d82b1046d176613b834e8baf059c1b445d1887a11cc22945cf89ba13b22e6c48f09b5172e14a83688b9307ac16345c58b16161a094c0f302f9048e094801902451706221845c886f038421b45bd8afa161a1cfc07f0106092e0f0824a872f0e5c00e839e8b77038405145b985560c9a2dbc3db0511166604080850b310c862a483208b6b0e1c27545ad88860a22124c28504910fc6042807f07e1167e04280830a1d166e14a83628317020403f81bd0315143e26f850e8b3310fc24f4597809a028219cc319067101ce09780728b2b03541f7803f0269164e2c78b23077a2c7a2c7c3b907762c8229ec521081108d62508234895b024425681c48a7306bc09c416189ce0582297c41d098d14b624984c8879f09dc14e437f86fe0df42b0425184a20f3a1a4c1cb01be0d240fb452b85520b1a294c0710a3730f404945198a3a0b3228bc4dd09dd14560688513806e01ba283c0cb086514161a5834d09f70ac4193416784ee06cc0b344f3824204a407a82c689730db41ac44b781e204fa259c139005e2e52256c5330ba512ae1bb839c8953109c11044a789f2071224cc4271729125620d843288cf02dc05a834a88cb00c41cd4421899a11840e28beb02610fae1998bf687d300b40f843e584fe14ea1f1cb8d03e10f3e20380a2879b147c12b43cb835e04aa1e4c51d0b0d0f0e070840501450dce1b9839c876b038404f437786f20ddc2b043b384fe0d321d1c2a105790bbe078813885cf0b9c2a982ee83f707ec61183a2826b01fc09a420f80b6083a1d8c05b09f50ebe0698c3a875b065c6004299832e0a62147c07f051d0eae13486ac87530004397407380ae01ca037c05700dd) (q (ReplayFast.packedGroup 6 0x164e2b985868b1f03241a6454b81e605fa2a4c0f3023d002e00586848a6f2ee40c8453583560d2a298c02f003a0492289c1a901f205fa27bc57713dd1206188836487fb12041fe44ef805e007409344d7896e0572257c527110112b61d38500894f0e3c5cf4421871e13ba1ffc0f3024d0ff623f84730db50ece14b825c875b114c1d2c549057d0e7e0de84d286ab034c25643498336108219cc07f0cf10c761c68654836b035c0da42fd84d60ce2036c03d00d90b4607385ec80cb06b4032425181c20942147c0d1051d0b162be857f030600bc2bd8181019216740d5800485330aac11b4235835a08d2050c049014109a60bb82cf0423157c193420f8102020c603420983f20fc4353839f041e147c2908208841f193c28e859f0ca508262cf868683f30fc40fc4207891615e20fcc65d0a3a198c2cf866083eb157c17641b7855608e20b6c39109dd0596429852710a90406429838d10cd03be02280f1029a0482076c443059d03160d68128818704042528bb88183147427283d904e902ce29a80cb0a6d01be62a816c808f011c0e3406b8542152a012c5890b0d0056012801507fa0e6a032c4a302fd018e5a68b470a122c42030c1a508d204c202fc28506b501561c7847516c100860db828a801b065c06b806e8017031435680210aee002c006869e8017018c00680c10042002c032805f033603b40ab8a29144e104c1b6806100aa01ac4e4405580be015403f80d30b7e09a450b406180be0194514806113b611a420980c5018618341aa84fd0a7628c2035c4d90b0e031405984070869018e00680c10042002c032806300c2017c5088a0d13ae283c20981a509b227ac02f806303f2031405980550b0e10d4111822907da101c4fd8a0b138a010406d874101dd0036010806500c60034035857715e901ae000802100d61d9434c415b85a20a62037c143094e01ba035c0ed00d600ec006800b00ca018402a8a910c66069459e86831582021420780d7161a09a45e5406d848a0252035c00d018200840328acd00ca2ccc0ad8061153e050c31d400d818201841dc81650e7e008434c84d904220594036806b07720004060800b03ea161c1dc80c102ca050c0318ab7001611a40d284130c662b3c04283710452003455c41f587da018c030805514fe29c40cd8587080e292c111822914ee0e9454341658772002c0608021018a02cc0b2843908d2123c31a416580c215dc54740ed8aee0082006c26301b201541078c2900d630940768355001a07d40b241a384660c72060c025002a0e7422d80218346002c06280b300c2015410480210d3203041dc83bb05fa081c5458aa101b2088c53d843514ea00e41f6840503360e945264207801603040d1820900421a641dc83bb05fa11a41dd83b9018a02cc21a868f040e163c162814315a10bf606280b300c601845418b0108d20bf2060c00b034608240108699018a02cc032806300c203045818a81077a118417e8afe8183002c0d1820900420314059806500c201540608aa715120ef406c8263153e088c21a8a7914e60fdc01c814903362a9403785fb0b41030600581a30412008434c80c50166019406085931646118417ec435040e1a3a060c20900ca03040a387148183098c10480d9001606940108699095e30641ff82c9018211841898634818301945aa84db018603042c6834c858b104c02a81a508d218ac107c0d904c60ccc2e385a1000601ba010c20900ca0084005420980ca018402f84f70d32002c257857509b5081e02f82090446101412e8651041e161c2988206841f16345b686768347002c032806100be08a427b80650043018402f8021167e2a44230814702ba18d2010c06100be0eec549846902ba1cf431a400b8d320084005820f058a0ee41dd81a3000218e41148b36858b002c107869900420b12160c1e105810b160d183bb0772000406280b300c6018402a858704122a84580858f0c6603641318ad1086a2d940cb83ed080e103453182c5162d083e005802100c2019417e8aa715aa050c06b8b3f041e0d245b0803b00de01840328aa715aa065c0a180d700c62c0c06180c10b4e0c6c0e4835104522c8c14c835305920d345aa434985fa0e1c1df42fd8042018402f82fd02ba1a0c31d4209818a02cc10442fd80160ef434c80210346083c03282fd159a0d241148592869301940308a9f032e050c06b806315fe02cc062843500020a6416482d1169e0d241a881c90b0e175420384f50a2629821a4c06500c62bfc13180b3018a10d41f68001018201541d98b630b0e18cc2038b5f14c2104458a82c5806e0b1217ec0b3018a10d434c80210016068c00084fe834701940d1834905fa135c1148b2486930eec26b8b4904522c9a0d1c0c50166018c030805501b2068c1dc83bb0692135c5a48b671556088c21a8aeb15b60fb42028039032e0e94533434989ae2c1a0d1c06500c60bf40d184d716090bf626b8b4083470d24131862901b201940d1822315d1068e0a382fd03460ffa17ec58d0186030403285e7069a0bf431d434984c618a406c858d0186030403285f9075a2b540a3834905920b441a685e6875b098c31683ac8c53019403084d7155117e613180d90b1a02b431485f90cfd18a62c680c3018201943148ad5028e0ffc1a485e705920d32314c06500c229ca2fcc26301b2) (ReplayFast.packedGroup 6 0x1276241847710850cae08c81770655126e0bb828c88df161424e84da887f100c22e442180be0f1e2c4866a830b017c2c4857f004a0614291824709b605dc0b7849c874702dc05a834c8657157c3038547051906160c2848b00bd091e2bf824685730ae41634247847606420c2c185048d08ee2038586830b11bc0c282b105560d5c11d829f057d08ee15882ab0f2210f424d418580be0ac4155829f09f610fc0c2823b06560f1a0c2c4df0f2e0e8c3af81850e690e8e0f0842103c20e8c3d6443f8afe00942af840182ee100414643c7887e137c397838f0e8a0f1c399423b887e137c3fd878104761dd2256c527095913ee15582a10eb9126e228838f0e91091e123846f80be15fc2918024887705bc33143f3860e0d92123c05f0876124c12385db093605bc26883f31106225c3ee88550e2210fc2b3812d08de0e9c45f43f387e6091a268c5890b9a127621684c88937017c2bf802508f7101c0c843f387e6126c334874b078a214a1f9c05f07e611ec3c742478876091c44187fb10a9126e3348856848f10ec2fe8885064e057c3ae881510e2110424f824703ba07843c7830b058d11ee2c4830717920b1a239c0b9099110ee3be843b08a610f4443443b8efa21ca1e2c52704990d6e217842d01990d5e3c687bf0c1a1d62195c29f0c510c460968a6c857307a40f7803285430e0c3c74269865e16aa126c31f0a8208fc28641b787220e3c415405f836e017c45441b780be22c402f81b70bb60a8402f810d02362234382861110e906de02f81b704d20a84158881f11361da4446824d088218cc24f42a18ed21f343068798849b1e6445981e1048d06de02f876900be207c14c832b06ae22ca035c71b1165017e02f85db00d606dc1348891113a22ec3cd87d508820a842b288b880d701ac02f85db04d2093408782b9114a225c3ee873d0e210ae626f82b9062211041e383830e710c463b1860d0f910ae63b3860d0f9509362ed824d114a225c44184b108e509362c584df06b60ae41e2831106d20a0c21d85eb02be11cc126876288e711cc267443b90e21f9c3e143c5878a10fc30787010d9a0f1e150823a878b21c43e1868f0df10d6e26f82b909620e0c3b142b9910e1f2c43981858542159c0c2406b80be176c035879504d21e5c22087fd087501ae2dc8177023601ac44385d110e506de02f85db021a0c1c2dc81b702ee12fc44e88910faa188c38541b787ea04ec0b6c2b9064d01ae08685b902be046c61b88710c1e1c0202fc26900d6017c44e88631176187c448405f80d6017c0b681b706b5077e1c7885a836f077c0db88c3078a2dac1c1879483bf1e2c42f83c70ea105b603581df06b6043423d816d0e22187c380416d838205b425884d082db225c3b183c502da046c438447b90be1bb42588baa86b7017c13488a68663083417641df83be09a40358811104e0f142fc41df84d2206c02fc06b04d2017c1ad81df066211ec24d87a1112e078461b83a302be13ec3ee449b850a0f145b5816d10e2043c36d870088f71e2c42f83c783c230dc1d1815f09f61ee20efc26900be077c3b3405f80d609a41ad810d00d609a41e3805f06631d440dbc7710c3e1d8a02fc05f02be0cc40db43c7910e1c0c0e0847b09a50d6e4088817103a187c413433186560d5a123c2470a12194a0efc35b0f2d01ae0ef826900d6057c4488c371139077e0ef806b02be09a4198810d078e1e5c61b8794878f0d6c61b8383112d0d6e1c188a483bf01ac0af82690662017c0ef43318ec630dc3b3405f8662017c0e08703186e1c02198c8a7186e22620efc81d186e205a035c7df0f6209a408683ed10421e6c45e88bb0ed61a94448889d0962110424e849b078e01ac27d87d480d70a142b3806b07460d5c1ad850b03be0cc41d782488fbf1ec40868269100613ec3f886170fbe1ce4142824d83c2093404681908fe31eac40e88170fe2209a401c7950ffb043c2e8878e8f630c9c155829f04d20afc363879508f61a143bf8ba70d8d1e0e2af877c8a8f0f5c33f44018802064215ec2bd0a8e13b2286c4df0a191a7e00d869e889b00c422647498f621d2430687828ff70e3c39747f189be1f9e150844104751f961bf8b948fc70124092443b8f2a1b1c3bd868508751bbe377882f08f61b6237dc5bb03211b7637d883b08ee1b723d2c2ab0efb05dc193442388460a32219c0c908651d0607e813a8df711d424186fa8ddf11e424286ee8e7b1104258843a8e37149c45747158b0a0da236dc1c106b509a613481770cc614ba356c0b1017e10e2355c67f046d1a7e01681248d3304e4173468f888210ea343c4e30a4e1432211c423098d1a163cb84b10f291a0e04483248cff0adc15c80328cf3102407084388cef149c29f466383660c92330c6170f91197611f85408ca70a142a0465183c2173a04fc049013d179e15885e701e60c9a327c44308ba19361ba864b80a20e6a31dc2b1068208da31cc57f056215a42b04635869a08da319c15f064d18c61c884548bcf0ac419385e702fd0f9e20c83e68c5b0cac5d7462b88fe11cc421462983c20af228bc1e10a2d0fce3ae887b0707078418f416d8722143c1f9824302d90e061c083828c1b07841d145fb83ba095a16ac41905a90e961d284548bf320745b588168bcf0ac41a182368b8f162c33745bf883210e22cfc1090065))))) (q (q (q (ReplayFast.packedGroup 6 0x239e0278ba48fcf034c3f347ad833a1eb241dc02f027502461208090866f106441d427384e60cda1afc35f0b0d0d260a2834883f709c40fd41f58aa207d22aac54f0aba155446448d98b162362434c5dd00bd20c65c387fb883a02d426345d78b1a175c43246a58d4a0da22eec5210cdd0bc63fd8a24854b2b1c54b81431461078e20f8438800f072c02d8245007a01fc2ee800705e2004c15281e283f7105427e81fa8dbb044425a465787b60314225812100a2012432b43fd87fa1b7441886f108fa21a2472c45b1199052e096814a91c70d1c59648e1956a29f40a18a0c91bf08bc46ec27b0409236e0d5834c91b30c1c46bc2c70aa615e22dac5b508b9235626e862091a7147433748598e9611fc23c8752865300fc1c98329012506de0db8835071a2162468c1970389233e44f84e91742006c08f43f38b160fca0c1c17d030606b414448cd80a214c41ce44ab80a212aa2fdc58d0cdd121e20984cd08be0d642fd848691970cb440642d788320b5a27cc3bd036a13e441545e9881e17a2343c049032108ce119868691930dfc1134547897a151a463c1590ff1231628f825a914707ac3ee425d8a420972179c2a90e720bcc5df8362913f00bc00e811e912712c444c461f8562187a175c5510abe0baa436c233074e2c32432c58d06c9204629084348d531aa4408485f8afe23641a548518366131a166c51f059920fe1ed8518876b16141da84089067036c419427984f20a72212c0b30a761094166483b87ee10d2419c267185120be28f825c8faf039c13c87d69057035c0a48070905306bc09f40fd81f603f2411c19904ca0cca029c37700a50136127804c90370b1c0278120900f2094403832d0fb520663ea8821065a2002241c6cd09061b52408cac313de051c536473f8e7e289a405c143026520260248126801f003c1ac4803864e06ac11b40ff81fe05f23fcc0e50d81183e3e187f7065a2052303c7f90f920cb440b4087803600c41ce401f8c0e007c043802b004e005c01481210c1e04922f5c0bf0176022c04485ea8a1b08cc28647fd8b0a096a301c5b90c051fee55e814315191fc604580890aa20a3230ec0bf017a022c30e47e7831207122dcc0890b711f7e01784490ee30a343b8828887a70f4c25d828884af07ac12b42a5854a0afa147cc3d051d17ee5fc8614825f04bc39a459b87f6038420c8434837f098c0df4597880a165a285c205045d13860d984da88df11bc3824465861e166a1c4c0f300c9079614185fa81bf0ba417681af0a1604e2062c28d018a0a2206cc01b08c9029606c80de80db015c06c82610149008e01880290046006c355404b809616ea008c05108b9001e1228011000e177429982f100da0794270838909d50cae079832a8fbb0bd429547bf8836088201cc03900e117c618d85f08d531aa40a4814315251ee63dc814902862a2a3dcc9d9028a28823d8c02d023d024601b80908f5b03ac09847a58802047a3c8c03700191e36249817e839f0b140e7478388c6121a3c0c03700e11dd605a80c9086916ce00c85b28ee306b40be4767836204aa2d9c02f07350ca619485b28ec7147c01245ab81f216aa3afc045172d1d6602281248d7304ac09d80b50032071a0ddc6b9103e1b540dd87208d731ae439581b90e091ae60e081bd0d7118661ed828c896b040c0194169896a05a45ff86188ea315ec28e85c48e930f84144473985e614aa2fdc4df0bf613b221bc3fb086d037620980dc8e6b10341b883588a530ef41f78528836b13340cd81b48e3703e4032471185620bb234dca950d3628ba186c30d02b91bbe0ee85ce8ddb15742a782ec8a7b283427e8a288903162c24042fd833e0bf206ac09d0a7901b606a806c8caf147432b45cd8b121732180c5690b120c0434746db80a22e6c09046c1808a071a352c2830a851a3e2478578873301441cc4683810e022c2044663881e125c39d4505811202ec05e85050d05194e2ae854f05d518ce26484da8c5306cc1a544478886111c5dc462380a2049230fc2b51771183e0c88107011200ca2b3c08b0acd17e621e883882eb05d419545eb898e0b2a219c0b5086516ae0d48138826f06a407c81368acf0dd401945658b4a001229cc2ed0a720ba2239c0b508e5151e0b882ce8a170bb407ec0fd0ac108fe58e8ae3047e2c3a284c1070065134615682af00650f0e15984d0809b01341e144fb83620572268c2b50065126e5968b1d06a62b0a241c32d0da10ff61fe86ee88df1c0c21fc4b10e0110ee0b8828c884315a41c1440181ea03dc2b04383856a0ba21abc0f303210cae22582ce830b0cac0c2848308ea1c02195c8710df211f441b4185908611dc3734015830a11c421080148543142427d424787f2161a00ac18508e2017c2bf8025002a091c1508551087d0a8602f84710b1215e43b1874b08fa0c4c3624247802a061402f8589048e1d7428585cd08761342123c05f0afe0e0c0124015830a11c4150805f0afe009400a8589048e05bc237401588861df4195849b002a1172150c05f0b1215fc0128547030a0a841ab85090b9a10ec26883838f0610021abc2a107061e1423a879485430a841ab45098a121bfc23a86e28a8f0614238805f085a16243d2824709b605bc264450b8a161b0423a86bc8a17120c23b87448a13120c23b883e89f721b437b847d1065) (q (ReplayFast.packedGroup 6 0x8763708303043a093414d821f0e722e4446c849108ca0fcc386843486c7162c1b146ff886a107c48680bf122109f6214827c8def087c3704425884a0b4a37ac3c516911b96169828701160582370c30705e51b3e028839c8d7b034406b8a4e8d4b2c6c58c83b914350a8615086ff175a1bda126c2bb049a0d444844603805e007409045458eca0d6c29144818836182a1e2c84511da211a1b4c3c50dc9072606b81c886c7237c1b142f38b160da215cc41d09b506fe49482b8800f2c740e58007037d095e183858b04ae11c4461857884af120412b416582ca215a12bc54501660454179825710ae05944218307027a2a5c1f988510e1a2d34110846916851516183848b133a180a240c6a50901095e12b857f05560c9c493854b0b8a1c54291450d912622ca240c89907e6045412b858b060e0bcc47a8115027a1c3411084810e2512b62ae8384890312b40968a8515220e9c24044ad8f4e1f644368736890320143b6424d843a0614126430592022cda126c481060a0c1c40d813d0166059454b8165060e151448983c5049a04b441e87e90a1a1d12126c733049a1eba1e2c6e10d7a0f1436f4481860a12045d68669112112061838913103604f424086f50d9e04b425646f5816612bc54b448192261202367c7f3060e151443582330ea512b625687bc89031b3c18385450dea08cc35f4305860a1b94420861110690c1644283050cd2223a182c8850c2219a4384421d89020c1447e858d0602123c46b821d0fe912062c5830509022f2439c48939126229a240c4810b160c1447a870d0b160c14305836891eb2f245c8470d81961c32428c1b311ea2142484c8270f41240e163804f1711240651683b9167d230e2a68602904f209c35288c285e715a415487390b160c1c179833f041a247a38ac3f9106216b22a2c29503d61c54279445188a215142754603860e162c2bc855111b22ea422e85870c06095c0f483d3072a148a352c3070b161a9240dc3070e720cc61548569103603c419844f789ee27da383c709095a1c1a22ac4eb0a8a11523e8c3271006152a3e7c4a3035a2fea3e2c7d30f9e1f4425687c49197089c1be845c8a53034429448138556204a048c0d1012111962bd890085bb162c23240fb85ba03ea40dc2a9103514a601f852882d306840b4482381b6208a256c56309590ece10f88fc8133148404c83b28c6b200c31a471580920114135822e84af0a54181871504ad1ba61c7838d0dd11fbe1c7838d0fdd165605e859490ef232c5c843098612134443b48db888a0ae20b8c0b502e11fde44187f7102a068c3ae4877896a00b415c4829836617623ddc15d0f7620a2409c30912111fd6184890309ae06bc18647bb81e205720bcc17905191d5e3fa87bb10ee1d5c0d1881282db05ec0b644e391b607a427148db858e045c268429985560a6446d832692530ab41e94927867a0a62492c38b10c5248e14a88fc924323f41b2816709b510065d08400919f006405147a5919e1e920b8c1710cb5031622180c4923f0bbc176491d8afa110c2b0434386820d0c06643d3823a0f4a48dc91b08ba0e54082491b888a041248cc4c7035a0a3248bc0110736117242fc3c305d10f7e42f856487a7042c019433b86760d9216ac4bb05120f4c1ee83df05a9245607882ec92270aac5cc88cb83de1f8619387a981e604822ebc6010bae23aa14bc2970f520a5c46587e0852f1fb419687b282872a6c51b814315910a461488297019924460b0827c921f0f0c176447b8c9e16b222cc1ab08f61dd2074c29b01d1052e0dc814a8017002c22c48f3801623ca0f3c00b03cd041600581048dbb002c36e45d78016175a486c00b1829014e00580528faf002c3eb40e9801603a2355c00b0d5512d600584b48acf002c2b3459f8016167a268c00b09a10d6e005835a8787002c1e1467f801619fa0b3c00b02cd033600580cc8067002c019490b80162dba36bc3910dad00562ee88d30029150629085c484b7148404e825a83cb07942a0444d805a113241cc49710711d2600588f30e9200ca0b0c00b02c1242608182b980160ae2483c51f0b0d14261ca845c89c7002c08b850880f7002c28f807b059a0a1c2ae88030fad03f607e8138895b138c256490586da0e4a481c30510c9240628e8b7c91ff2cfc57c84fd169523f62c6836891f727b453581471575067e0cf8a9c91f3027412e48f7833e2a6a47ac0cb069d239e1e08b6a88b3100422c88e68d0b1a143cc45f5958a297c0c48ab28b2b02ec2dc834a85fb065c2ca419f833e11a42308b54833f2d5c2318b5882d7067c17e83190bea2ffc0b548f38896112401948f18a3e23be27382d28e3b02d4064843884df09bc38e48ed8962210a42cc4e507c209f23f3c045044a13ca3aac8590ea917de39d85f70e691c8622f8461153111ae23c8441096211aa38cc027023d17c638c85d483db0bac13d81f483cf079c0f680328517036c14585f103911c6660787ac84df1c84196871882fb03fc5d1817c84d7084c12a411384de09ac57640fb81f620a2082c105022600ca139c1950fcd069e0d3827290d3234c43444f9807613e2405c19710151f7e1eb87de80db020c036473b881a1cea475c58d09b509e607382788ebf05343af47638af61d8a3c0c0d10f0110de20c843681bb117c06e459781c2165a474c2b703b5) (ReplayFast.packedGroup 6 0x46c08e8117068e2cc40b2816303a21c7a08ec117003e0a5c40c811b023a183a181c1eb04b505fe3078607090611dc0bf42a18aa2153c1c242338abe12b20e8c10d07f9073e30084e28117022c1bd84e28347068c218801f0166073c028811b073a0de428c41cf8a3a1a0c27184e50db5068e218801f0116138c1ec80b282ff183c5ce860682f31ffc40f832d0f99040605b80b90a7502be05981610a2202f437040a78abe15741c2861d09c5007e05785b9003e204c01780a7027e04045c8822502b9058e44284af11050406080848f003d040608080af0b72007c4098117014e00bc155817f08920a2426380cb0531040e1e888ae814f02bc08b80a68203040405785b9003e204c01782ab022e0f5c14c80c702fd040600f80af08622e44112848f0eea135a05dc3e1070902be00f80bb03d60404081816303d605e411580ae82f31c7426b411d871e04720b1c0bb0b92040c2ac857316e5047640c8655100d040e00f80bb03d610c4080c48f023902ee00f80bb0202040c08a8117091e04740ee816302f2212442587eb0e8e08cc42641798f8a208445d880103461daa0b1c31f09e213b442a838f09ba21f2081c11502220c0c30d830909ca1462080c01f017604440808589091e04742bc81e902c616242de87f10206148a0b1c11710321f54396880102c62272081c2a10611040608180bb023a07740804103803e123c05dc1cf109e02ec0bc81cf117a045c40c810301660d1c454875708fe07445ad41cf82f2045c059834706d20a5c0b283b303ba073a1d9c74b15ca215c32e8b1286d302ec08b817906d20e3c22a410382f2040c1bfc8bd0a7e074623288ba820705e400f80bb022e10c40598347020607740f481ef03a212fc1bf8297078a05945ae437f8b9e220433488be820705e408b801f017610c423882c70206044415685eb06d21c7c22985fd0bf10da63fb87c2839f0c7c42a4179803e10c40e782c7022215740bc410189e2173c08042a787c211241c242a1805e0f84479877083a317ac3ef80270969073e0f781e90606146427286ad096905e618185188177045400f40a7818e0a62047c0c7016a142a00fc7f902f2007c1558b910b9207a40f780a70fc216242bc8551055604dc5c881dd0b720f4c22e8509070e1aa427886b70d86023c37540a7803e0aac5c881ef02f2122c3f0401f82f2029c00b8027017602fc00f81210916162431941bf8b1215e2053c0a70c06045c0df86cf044e073c0c288e2839f0a5c0c28304837f029c0e785c90ab211c408b834702f2162409e8b73037e12020e7c1790b1207440f9813d022e0d1c0e7829705e20da20e7c1790b1207440f9813d08e2029c08b8347054e0bc415081cf0e0e1bf2153c11708e2206438f860e83e715ec1e441d1827a045c240813d022e11c40538347037f06fc178870b039f1c7c37c41bf9032201c26e84eb063a0e3c3f787b5065a203a053c179014e07ac153811d8b12235a053c179054e042c1bf845d023a06fc0f98117014e073c01285890a46136c23981d086ff157c46d41bf872a06fa153c48b02f109be3df83e6840b0ee456041d18eea10d406586fe82f3045c0bc80b10b72165436085ff0c7a0bc4153867482f305e42e481eb0aa607442798049040a1ff42bc4205892207460bc85c9055a0f4c0e8855f0add07ce32780c483a305e42e482ad07a6116c2e481eb0abe157421883b3015d05e60bc81d1055621da0e8c17903a21f9c08b8347027a1aa424183fd03762b220e8c1790921073e1a381c3039e07cc0e8818904dd05e60bc8117040a15fc1558b91053207a40f7810b07a6031c065890b02fe0dfc28484c708f50dfe1bf838107ae148c2b685bc86ff131c2d64205840a089410281e907a60dfc0f481ef121615ba1bfc20503d207bc1e9890b02f2116c1bf854d0a9e15b42c383f30a450dfe22d82050586045c0f4865709020f4c0ee83470dee070c178837f0702031438e852f08de28e45a983b916ad1bde40c85cf100d195e41d83d2840b0b1c2af82ad07a608142b7c45d072a10c2102c7f9058e0ab410283d289030d1c2b74205858e0ab4240822f040a186605b8c4e8903157c22d855d076710c424083b30c15038e360804301c609520bcc65703de10c42688179024203dc0798619120612441938117068e0ff43fc87148adf0a5c17886e682f3195c0f481ef07a6242c2b782ab005e242c37b83e102f214bc3a446f7805e1c740bf456f822e08941a3802f027613942bd82c30dee158425f856f090611bc0dd8aca8adf15bc35447158d52120c38a4709818e02d414e417f82fe0c9a09bc137079608e232bc70909e6011408b8b91068e04f424883fd0d52120c38a865708611c5625f846f16b1142e14e850a8e130b1c08e84d108610f9e1f383848def0f8406244d18aba1b6c26845eb8fbe17ac01946f5834a2aca371c57b0166087c05546e189ca1b945c7853a8db70f6428c44658a4e22e2211c423059d0f4645084b111290ece1e88384869f14742124307816a0d3a12bc45b0db50876017839c822f087412b810d060e046c248811707660c1c43288fd0e722e441638559004a1ddc128819084af1bdc46c421d84ae08743a886f711b2122c218427d842a09f21f9c7bf07f20e121b4c3690dc5095e10e835104ae209a181c08b07b20c22126c4bf0de9))) (q (ReplayFast.packedGroup 6 0xff43df88cd060a08fc3a5402b840200ac4858119015e10c422185e70ab6080c1a7871d017607b2015c02b086218e41008103022a0bc2081c6390402227c27482f70bcd018e20f853a805710c410182010ad2084c10c80af00c604640818175006604742b4817d0ac20a7c16d8181072a1efc352802b057e12fc3bf868506a62cba0bec71d05de0d2c3294175856a2e8a081c20105ea15cc0f94063840215a4057889f020613a42b0829f078600442b9858701661c7429783f902fa0afc3d0868500c5040e10181f30a3a0a542b9853b02ea11741438467066d03f657a841315f502ee17280fc815f0be405d80af02e2048a07fc171060502ee17c85690b1609ac19f82ad01fe161c5d886c1017603f42e58102830312fc0598165078a2d32081c2f90ad20bb40598ba90922162c5d886c1030e0aac2ed835103ce12fc2f081a111ca06042378103078a14341528527046e22c20c0ca2f16722b1434d81a281770cfc5d4849105f215a43a8851f03e202ec11740ff85f2162c2e582f9055a15a4135833f05aa03f417682b5053e176c5d4849101fe060425f8351051e0a6c115809f023e00d40c982bf0d09064e0d08a2f158a17d434d819285ab1d4421842ad84260a3a0bec44302f90a3e17c82f284d70be413541ed83da0ab20b8c569040d02be0578170834700ec0c94175840615a42bc8585055610940ba8653051e004407881a283e315a4155811903e109ae2c58364840f1624103401f803e10c211bc8a508d6225a0f3c5bd023a148a0b0c2b1046e0c9c1a0826b09ca05cc0b081e7013623120b8cba9061205c2057c58d0b9615ec3a880ae852b0f5420f828681fb03f45d0813882fb05f416a40ff860e03fa05dc2ab052a084c2d582ed0c3e046405d4295852a0a6c32d41eb88421a620b8c58d0bb623f45d88171052a03a421681ea861315f42c688fd02e20a541498544860f156c37685ab0845073e2d582ce815f163447e8bb102e20cec149821303d6037c05741758af6156c0e780de82e30cfc1b240bb82ea05c425484c7085602ec42c839a86071c0437384a70df1037e2b4855b0abe037a08ec1190212047401942fd811e195205dc1190212058405d42f7888620c42db42f585160bc608c859e85d70064008855f0a71077e13281de85ab110c211404f809e07c2163c78f05871c7c3c242b38af6241a157c22b044a23e2156c34b05d50aae01682b3040214e213fc60f165505d60ba827e85532f941b241a183421bd453441a1833a068454a41eb8cb607ac5dc42a7809e0fa408f4299846e18b41e642978dd61bcc1c586de811f1ba4047429181ca10d2147c01108ba16cc08f428b888a14220bec2c502f90a0600a83e284ff18943a4427d8cce195445f40af8c020b54057426f816e0c1c1b3426b8a3e1092132c391071a20da119c0cb17650816008854881ff110c07f891c83d7233c0f541ef8706313417341eb86ae14da0f4c295015505fe2c684db06c206cc26440ff81fe108a0a2c28f0a2904de13283530515046e3038297074e201a088c87f10de0e9c41a410b8e9a0e9c3a14107963a2cfc5618b37168a2be452e8a9304c6017420682fc802b0c2c00a811b021604dc0f5856902220aa4451830b020e045c29582ed05d207a40a885950dc61b7425582f707020ed209bc11b026e042e2b482a90616042a09bc569061607ac09b411d91e60f5c144843b0a5d0456272805e821b09fc0bf4107822a047400ac015055204343ee81070ad205120f5c20d0fb904de00a82a912060bb208ac115023a005409b8301086104de19887dc822b047400a85690552042e08581150a72083409b41cf8406109205dc03311e602ea0d1c1610db600ca0bfc5350c520b3a0a3c0e5045d05161068538826f1f7408d411d85ea046e185801481c7249442740c1818205240a289dc818327c40a38a6e815f151c06640a78aaa09f2047c6d90dae1b7a00ec4e70039022e27d84d6803f16fc204401d815e1b9200ac01d0556007c0868137022e03042e4811b0afe022c19382990efa05bc05b80cb0d82162401284c90a46136c00a84710e1602cc15281630bfa2272045c01d0556007c0868137022e0304265808b0b12234c3fc81a30746074421a408b803a0aac2ef402b93de081455f401d803e073c060808f003e043408d84490116151c00e85c903d60c0c1cb80e30055022e04584a9051100ae015823307ba0a44117859b04d5007608b801d0182162404785bd003e11242a383470a4600ac05980a7058e087c106828106b5029e2ae80a6811f007c086808e814f100c1f9408f803e03040538117068e007408d808f005e04ec2e487f90386009429184cb030e101c08e40a78182156401280a7080615742af83f2814f007c2ae855f023600741cb826e803b045c1a3801f021a041c08d813b011e007427180b10c7a1b04178401d803e046c060857b004a14741cb84e504fa0a9c00f801d01820b1c2bd80250b9207bc083851d0eea0c22047c60f10320a5c1c7817e803b007c08682c3003e157430e84e3003a0abc15680c1022e046c268827d072e029c1f08b770ec60074047830997721bea0d1c1870472063c08eca25157a2a343c88a568183047400f82ab0b92017c2dc84e30346030421841d18196163a08ec01f039e10c40d180c106fe068c21880c1003e) (q (ReplayFast.packedGroup 6 0x3ec1f78af7121a05f450684f915f6128c5dc863b096d05f60a685aa81f700fc032817d0652283422780ce81f32ad40568a7d007e061c03984cb00ca259c10183ed012616c418d81c50336066457d8af1084e0fd407d82e30fc902b6056846315ea01cc01f81870996019407c809303ae16c207cc3ef01f102b603984710bae00fc0c381eb0c1216c4056809315ea0fb4101c41b001610d20f5c18700e6132c03281d78636234455a40ad86da0edc01f84cb00ca0d64056841515fa2ad41aa823d04f2014e0298aee82fb1e04068851a82a703c400a8808819f03c4022814d019d04e60508a5280e72ad400581d703e207ac0398153027101ce0398af300160fb4050817d14a504e6421807315e6080c1b681388407075c032800b03e228340398af30076035c03885a3062e11c45d6839283e3056436041eb83ae002c4638a0d01ae07ac55681f1040616841978b87086210e421b8afb08362bdc57a83ed0cc5080e0398af303ae231c506803b00ca054c03841f1832207ae0398af303ae231c506803b030e01940c78a5302fa024c2d784f502a61e020bec00b07da0fbc219817d121a2bda0a9c0730016054a0ebc00b170e2bec57c8ab500e62bcc032800b099a07ac57a821515ee0dbc20782d9141a00ec1de80d700e20f142d08493065e0cd41f6849480e7075c57a807315f207c457d845f156a133444641f180162e1a039c0730806259c2c9407380e60e5a023c159008d05960b280b315f9075e03981af80a20dca0b5c45f08c62bec6288a7c82732bd41b780f9842a2bda039c43101f201cc57a828b044d01ce07c828b15f201cc57985c1027101ce55a80f915f2113c03283f715ee0dc4039815d141a0eec24381f115f505760a68008825f0eec097407387ee2bdc206840514a62ad402e80f915f20fb4227800b14fa05ac09a83bb00e504d655a8a7d032e034c0ae822504562b74577803d048a04d41308aec82d7118c1b88065090e1cd42fb8afb0c12124c20e84c5172606b43d68aac825f04bc3c040f987da113c22d8af3118e28340058ab501f2054e5bd86268273089c57a83b71086118c22f8a7d15f606c45bc411388c6210a07cc0d70076019403885a3062e24141c98af506d6089a032c065156903b6091811f01ee1172039c047141901960a08065141a011400581c680cb050403388e101e2019409c80c904410196033814915f203e457d88e101e2035c0a08af500ca2ab408980730152113c22d80ed15e6189c01d836d002a047c44f804914a606240f2832915ee0fb416b40a9802a048a039c01501e2019c0eb8af30c4e04ec1648aad01fa2bec0c381af15e2066c06b805701522bd401d80d700e5044e033821a80e701cc25c406580ce019447040a995da044c05440cf802a0492054c319010202a40b540b181d629f204ac1890926152c5564065828216aa010c0651559002e005810115f9002e0728a0d01c2294c01b80cf0016025457d80b10c4e008403880f982823144470402181622bd420a809515f6039c577826701ca283402b80e114a601fc55a80cf0b4200841998195155902c604a8afb00162bcc0738aef04ce0394506805701c2294c01b8ab50162085457b841107de0ebc55680210a29025600580e715de099c0728a0d00ae0384529803700fe2ad406780b5082e066c19c84f5012a189c4ae80b181ca02e405a81410966238204aca0d04361e02010c5a30a6616840058af301ce2bbc13380e5141a015c0708a53006e01fc55a80cf00420ccc0cb8a7d012a0fbc57b871b030e02445764095812a014e1208aec804302d405b80b1082a104457a8af70ce2128c1ad84c08017039c577826701ca283402b80e114a600dc03f8ab5019e259c2618af5082a080c57c83bb105616842d185a910460ccc29985f315e2066c0ca819715f62ab453e800b15ba054c1228020801703e405a80b1096e03ec171805306ee07545c6800b09421132101c4c315ea10540738aef04ce039450680e114a600dc03f80cf016a080c4ae821b82820bbc4704203956a066c57d84d50ff507ee37881bd0d6507a616e80b303d107c60d8852e83df066419941ed87ee19320c9c19311ed07ae22f83b701ba079e3048323091107961b783ef0bd209a404941d788b6188a0e7c1ff03ae18d20e1c01b0f6106fe24984be8233046448541a38b121a3a0d0c2ff02e1067e5158a2f092e279a030c52703c900161a380048097012c1298b80801f2fcc5fc84690826003c03041438efa1322060c0c10285064e390819e830315fc1a380050782070c08d821a8033006410e417d816e141a0bac569037d058644f8226823b015c02e8a288207105c20a8b4081771b9c38783a70e0100ae05d802b015e15a406f82ab023a048c0818115808604361ab87588207040c2b482ab023a0ff459f88cd166e0db457c81230592045418281fb169602cc0b0824d021a0b9c0f781ce823b15a4175811d05ea10c208ec89f023e0f0c48a40bb805615a424880af023a05d40228109038e14e405b80b5056202ea0bac11d0ad200ac3af8045113e243a08ec0af005604542b98b73086104562b482ab009e08bc38481eb05de1c4461941038aaa088431c80cb019202ee1a581ea805700ac21885690402084c10688f902460974024890b023e0f340ba402b8432084c106802b0922) (ReplayFast.packedGroup 6 0xe9c23e80718f7e04f4553406d802a1e8c034c61700d101ae201843080d32ea40348387004e19543ea40698b1615e42a88ba90c2e1f243ea87b3094e11743e140278b1615e42a8802700d2225445c88af10a611e438f845d110101a6035838700d222e4393876e80d7162c2e5402780da009c028c06b0b1615e42a8845d0bae0c3415c829103da100c11585fb018a05fa013c58b0af2154403680690576175c22e8051023e009c490406d912a220445c843d0c221c3c03684df117e01c4318886680e323ac2c58ba9011615e42a7883f085a08ac0bf406d89d60e3c429406b975212dc0d888ea80d300543cf4065821203d43e8405d83f61b4a029c06b115501362b482ff005616042bc404b85f6055a023c6c50a42012c02680470b8901362c485dd068e0bfc07f404b8d8a012c16e85890bba1efc07f848301762caa025c6c50b12177416e82ff16e6120c0344049913e192a023c57b03d100fe30b86c6807b184422b838b108500ee00a87788043064434380e1004100e629e8a30806f05041fe4021880e20442dd4013923212fa007c4930b39002e2498b748007002c57a841b172a002c57a80390026000c1be845d006d002e01c8af300262be40018073099601941db803d089e117407b800b14fa118c3c1861517f22fcc00787350f5a2bec0108af6801701cc01e80390026117407b85c1089e2bcc1b68af9076e000c26580650016144c55a8aad090e2bec626814d141a00ec06b80710b46169c18b831b120a09cc1f68138807b000c01e8a53007e054c53e403f80262be401c8af3076e044a01ec01315f200e457983b7007e00f401c808d00262be457983b7008e102428e8164807b004c57c803915e60edc001806500160284529804915ee0fbc01e8a7d01de28342948781025e168422f832f15f61cec55a81b1012900f60248af7081a00f2024c00b0006028452983a100262be403984cb00ca011c53e8463007a03f455a804907122ab2024c5f104e5011e0098af900722bcc1db800300ca03bc50687810b422fe406e8afb0e3603ea01ec01315f200e457983b700e6132c032846303ce12e201cc01315f2000c03984cb00ca002c2618af500ba165c529807f00722bdc206803d008e28343c080d1025e16842d3845f08c605ac18d8afb14fa10740d88ab5011609cc5568089025203341a1825f03de2bc2023c03d09862bd40098af902ba00fe0898a7c807b130c57a803915ee1034001859714a60174028801315f201cc2658065077628340ae8009044a08ac53e8015156a2b745778197007a091409b835515e2062455683ff0356152c09a85ad09760fb4148403980260dd41fb8b750c9e0e6201bc01509dd004e009803715e6014422d8372806f00fc005807303e2283401c8a53006e0344265806509aa2ad457d819b008e2bdc207836f07de0124556804d0392014c025861280a70d4457b8003066a124c2a581ab15e20d4c3848aee809b01942ea804b89ea1452024c18903c9011e10a8012807f08f40058073000607c4506803914a600dc00984cb00ca135426c841b156a2bec408819b06aa19bc0c48aad042a089c079837d030500e600580730006259c04f80a10a421d92009c07300262bcc24780030b2e294c22d805100e6135457d8ab500ca095c3d4812107ee2ab41958af70312125c35a401380e62ad426a8afb001607c450680d715ea01941dc803b00e216840078a7d02a21b9a001c03915e6000c5298ab5031e2ab40ca8073030e132c032800b12ce004c506803b01ae07142ea84f500e20ef43138af9083610d420387648027000c529818f155a01240c380730016231c57c80130836071c0a68a7d086a03ac265896707f6101c57b8b8115f6125c230840f02d1004e4638af900722bcc0018a53031e2ab4039896715ea0edc00983fb080e2bdc5c08afb0596117c41c401380722bcc1b688c715f20edc02e800314a62ad40c78aad032a0204024818700e601940058967014600fc128824f17022b745768afb0082073406e84870c0a113c00980cf016100fe265806500162bbc06d81c50baa309406e8afb083a10d201cc00314a62ad40c78aad032a01240c38073001610142618039141a011c115815d15f22bbc21a8a7d01b61074075834915f500e657a84cb00ca259c06b81c50baa0c6c27a803f15ba00e405283bb15de2be41288764807f10144b3804d00962bbc57680fd00d9000e0298aad156a000c506803f15e601cc4b3809115f2116c3b28403072d024604480d1030e132c03284c315ea0eec3c085a30b4e14cc18d81c5036a066457d8af102ce2bb40488aee80a702340af8190800700fc5798009021e000c0d78af4800700fc579815d14fa061c03280730996014c55a88d10ba614cc2ea8c0f032e0024087800b008e2be423181310006024c1f68396807f00fc029c0d3156900fe03980ad15f203c453e88c7007e0e1c0c384cb00ca283455a819711a20d542ea85d309ea14cc3c080930c4e0fb4168805281e302b457c803f070e01cc0c384cb00ca002c0788151189a2bec0f88a0d156a066c0e285d50ba613d429987810126189c1f685ec815b0e1c4b38471015a29f407c80fb141a033c0a6813d01be117207dcaad00e6132c03283bd0f02169c18d8273156903e60568a7d01e2061c00581a9156a03e457a83b706da)))) (q (q (ReplayFast.packedGroup 6 0x27fa032c0a50ca9012e02580150f3500d60b580348097005402586c702d61e6408f8015002e1e3a025c017004e050401a8490803f160c0ab80430012039400f40178316009c00b822b0aee0bca00bc027022e0344246801700ca012c04a4065804e162c2bb83650b16009c2bb85cb01a2045c24681c3054e0d8c149829b0106063419e8065170e05fe486816680cb009c2bb80d1022e12340e1858b0b960a9c1b1818d067a227c0bf8293053604f4113808308e206fc4868065032a1cfc0c181970f1a067a0cbc1650cf906560af84cf0e090636386818c82ff171c2e2870d105205fc07e85a50751063e33c8430831b020c2c584390c1609ba08ac869086103462c580270aee2ec404180d1086210e4434870d06c902c608a80b081a3009c2bb80d1091a180404a40d1804e12342c58bb101a1062e22d802683131aec0f086c88307276c0358a8f02ca1efc548417f8b1606ac154415f887e1c1203fc07f02be28d40ae8b5482bf054c0b28a3680ff2d44519815f169d017640a807f00b904560cf8165022905f60398153093505ee09b8b3e82ef16243ba80f8802703c4097801302e704bc0b3414581f603c45c6412189c203e208fc62b01ff029422840e981d204c407f803280c304e4030411596822ac424b8b3c821310c41f6860b01ce032c14e823d028901c608f807081f700b415b81d310061e3207cc4db057214b2074c109024204c206ec0c5175903463608156811f2cec0b28b4280f7023c14b403581060c3c00a858d099605dc0c3860101a2045447e88651762055c1af809501ba116409e85d901f6148c1cb80e902e6140c053840b01f2047401a8abf144e2a3c39f8b3b16161f8c0cb86bd00f500d600a81250bca1f8c00d803511ba000c0068a17007227fc4e48243075500360b28ac1001a2a420bbc083015105b60528b9c82d7123c01341698746074421c416781e203b2030c3bf00c105961dc806082bf0eec030415d877a01820a9c3b700c1053623e806082730e9c030413788f2018209ac493177101c6167807082630a34038412f87b601c2094c4a500e104861f08070823f12f4038411982f601c2089c17700e10426224807081ff112c03840fd8afa01c2032c16d00c903e606480f881f7034432d40f9817e1f5a07bc201039d015603086070236183c02a881881eb0c7403040a1958215dc56a409f80c211e4269409d8142027a04cc521013a026400f40f1888601c2077c57f0562158206fc55701bd03b6144807081bb180443288fd08b209dc1ad40d78716018203dc26d00f503461878922819f10043ac40c588ea0182058cb39166a125c5574047808e1b0a024c01706b60122057c1df00c102b62428060814b0e3c03040a383660d32050c8bb0a4e22f204fc8b508ca22da04ac015015d0186429884f0142215404a809f00c2215a050c0950142203405180a505620a64377884e814b00543c282a30fd9028e3d980150c2e1e12050c58b0af6027c2c34095909e025400a8784813f00543c2884f013e0b043a5409f8a4210c429080a1105a068404f40a18c2e1eca04fc83704ca0e9204ac6510e9501ee03d83ea812701ec419409180f630a2046c07b0d2d022603d83b0810b1ee447d40838916009a040c4fd0a7d01c6422889d010601c4044881c80e301c43e58301113602140408873021e0e7c394408980e2009c2468887094e21ca038c07110e6020444e4071811201c445088a70cee0b544524071891601c2044c81d011a122c44d881d01121c0a046c70300e2226c044c1c1011101c61e3888711420e9c38180850f9604b403840899136134c042c0850e0611f44434085810a020c3e540858602226c23c88868107005430b87968103020400a8796810321141c783a480ff070443a407d8a3a0f5420f827480f701f403f808d0d02062c35082bb00f6029404f407f80f6192203ec0150cc901ee046809100f61a0432c807f01060924358407b80f60214040407b812a024c03d83f70112191a03dc07d00f60282042c093012a0284042807f01060f6c52a40a1810a020c353850f0d5d020634e8081010a020c24f83210ce5025604e809387e21a22048c08500fe020c1188015013d02360468027091e122c08b80a1011a024c0528091004e045c24784710b1a02b42a080a3012902b6040807f031a18fa052c2c517a5028e10485bd007a166431b4095810201fc0c6864281270234013848b010201fc04a4091804e122c040807f0122024c04ac18d0c89024e01381170916123c0504091804e045c245848f012202540fc864116fa04540494095804e123c08b809109160254050862e812b01fc041824b0129028608a8093013f082401240958c221a32049c08303f90246040807f03190236048808d002a024c0428b6b0d21024e32f80930b1615fc10485868127083c3364091811a1a4c34584410102021424f408d802a08242be85c4802f005c38c4071891601c2002c57f0009022607384310a42007a039cb1b16560d4c560406d88ba19ec08c4045808a03b2034c2350409009e187802680a31b1c15186d0804f00540348ba90ef601a403986c7004e01a42c587950f0a0e9c03685790a9e1e6c028879908f20c7433b878b0f4220fc34284bf0f7e2da2028c0690f361e5402884a70f1d01ce034802717521e543c28141025a) (q (ReplayFast.packedGroup 6 0x1ba010c009031a06c40b485890af215440b98435024200b422e805f002e09ec05e854f0bba06d43df857f00420a8409883f5023200942038031044a23a401980770f7e2db40c28106806300240c681b102d210d40b985890bba00843dd86a916da011a016c57f09fd00263df802d02fa00c401d800900a900ee01880e500762e1c0d1854d083a10d43df802d02fa01542018b8080ab2ca458c8353157d00ee01887bf005a01cc24d802100be036410c88950102000a018c0310116015402f871c806300b409e87bf00e61aa405d402d8506150c010c021117a221403288c08043008405688c10026226409b802982722cfa010c0210fb2005430b879c804316242bc854d0f7e00540108029005a04e4088888f0f26183446a876116e62172016c7bf00422cfc44c80c5110900a63e387c10272031459f40218b1215e42a887bf08ba136c01087d300761f1c16081390e6e2cfc0a686cb021e022c2cb822504560952010c015004204e430b8792804316242bc855108ba1efc5608b3f004205040a480091451008600a86170d8e043c0688716803b085425480ec801f0394007401b818a04dc43a400f8042063400780e70062006c014801d0cfe15fc016856905fe080429c822f021e051202fc58909b5003e073801d0afe02e401680870042063407b856905fe19ac0ba822f0b0a10c400780fb171a074c094818e804300c400d80290d56007600e801b006200a41e1856905fe08040ca82e8803b00c400e802101ba05dc2184021816a015400a842f03860074016805f03da008202fc0b50172131c04b8167026a064202ac31309ad008604b801d016a02dc0b080b900622e5403f845d088e03c4010840902f2239c0d7401d805a015400e800f0861015600a802d0036049a011c4b10025007602f8569004605cc0438031044e015403f807d005a0074148407d8b120ae2011c05f0ad2154c2c48023018608e40b7807c8187162400b84da8047017c2b485530b12031c011810509b5017e2c4802d003600542bc83130249007600785890cd600c411380870aa6153c00e80c709b6005c0d6832500aa01fc112821903b500762a9800f0b1210bc0188227003a00a4066805f064e01f607c811280bf07fc2a785530b1219ac043817300aa01fc11281da801f00c4113801d010e1c7421c80b701ca003c335886902c2015403f400f88720384018871d0356182c2c285750ad6063c12c846d0202003c0a381d901ee030a007c0310036075414082d3001e04a200ec41b083a032405c80cb0036021c00e84310b12173433581c702be01fc0118054803b021c20e84190836032406580310052006c21680d5003a017c0bf807d0ad20bfc100885e80fb032409f80c90196021c06a801b003a017c0bf80b902d6015403f8193038e062c189817d1651007628e801d00f9051e21c860b028d06760ce80a50351028e222845c802f005c051405d802e01720b4c01702d1042600b810880ab005c02a411b802e046a0ddc0170465001600b800481ef005c07b4181802e06020dcc01704f106d600b83ce8363005c0e84179802e05e20d7c0170c0d06ae00b83de8353005c40c41a1802e201a0cfc0170905067600b860e8333005c0dd4197802e14120cac01708cd063600b83a28317005c40b4183802e20520bfc017069505ce00b834682d7005c14e4161802e0d120afc0170699057600b86d48297005c3d54143802e208208fc0171049045e00b881e8097012c39140eb80961aca037c19d0f5a03ac0374105802e0d1c0e8814281bb03c448b40d9826e004a05fc09d014a058a050c2ef016a1b0204dc0c90172032c20e817e808b11c42bb80a109ee059455f4013802a1e6445482bd002601141c388a911661e64393876903ba02fc04d8543050620bc06e40bf808a0e1c4548799002602fc393876901b216cc1cd856706f20b3406ec667116102fe1c384f103ba078412d8768808b005c459881f008a2db43b440459152004c45786ef013210c2009c7990e56004c02583ad018a2232009c72b0f32011400940ad8986232a022c8af1166223409c85630d461234454865509ba19441c385010ed2117433b8525088a041447888b08027005c0dd8013115e134c0228701026e1c12022c14d0089004e00b81bb02c2037400980bb02720116056888c8027005c06881bb02c203740228387002602cc56c86550139004e05f847108621c7429786ad022e004a05fc471017e10c420e8173022f2b5c0af804d029a1982022c471008a2b340ae89f481bb028409c84d31119034606e86c701ea06e43ca879f029a04e406840f5802e1dfa06ec79b002e1e7c3bf80dd037a1e6407a84dd091a15442da40dd89ba03743cc848d09d60e1c22e855101eb0c4c10340dd813e1e52068c1610141012e00b8871012a012c43a4095812a21c400a878f0f860344189887b110204e4306875d01ba03d442d40dd802e16242ee87bf068e09fa068c017102a1be40a6814a812b005404a83010245025643a8871002e012e09b839f1029005e1878016806b223408f8890804f22bc08f88b8802f009c00b80a5006a174444840178b16172c00b875d10f6005c44086510095009e00b809510e2025400b802708e201844404095804e11c422b4035806a005c43a802708e2037422b80a51111020e5708adf02ca) (ReplayFast.packedGroup 6 0x7415c802d0869002e00a8007001e000405b80b50172017c29680f108ba012407081130321001638e878c8003000c00780210002132c00b806b003a002c0028586802f0004265801d01fa005a010c01b0002132c0b9845d0aae157c078801f037e00840d78137096229245b3816511922da2010c8c900fd000601281790916017c0118001003e06bc003800d0012067c0d0811b029a02140108ad5154e056c5814025804e22340b9800f003600a422e85570abe23240124029801e009c0b984c3000e04f44188192804f005424581730002007c060800700a1009600f807e8047122c26180a30931008609c814d148100060a78000803f08b4000401d8aea000200dc571000100661118000801f15dc000400d84520002004c2170001001e189800080070bfc000c009000205c4003848f002a003400c8003072e14c4113800f00360294599801d02161d3a00ec00708e20054160878700c21e2200dc00f0006218a007c007001a11c406b8456800700240008007091e006c10c800300420b9c3768639001e007400f4021800e123c050401f801200040b88007091e08641158569002a0b9c05580ce803b00042c481f2803700040068589003602940f983870166027451887bf011d006e00c80150036230445e87730a2e1e8a00dc019003606e4214801f003a1dbc32a876a803b0b0444888b9003a050a00fc01501ea1e7c3988795003b0a1409c8b1a80370004003848f002a006c01088e51675006e006800708e21cbc28e812f050d00660008589003e0064157801a803300043b180b3001a007400c802184fa027200fc009000205c4003848f0151007605280e28037055c5b94019801205c42c489a116762dcc1cb400d801200040b880150f1e003400480010b1205c4438887b110204e43b180b302c626845a18b73098602bc59d4013812a1c92006c009000205c443d875d0ca22202001c0df001100060098007001a000c2b9800102821efc21886190e3a14bc0318019011e007411d801a803b040c02b8067000e042428a85a109ea2fcc022801d15222d0458d81a50125007600482c902ca2ce454784691015006e52c816514b5006600385730002005e03585868027001c0a8800c800720c4001810103c5003e0dd83e48007003c112800f041a087c50d80090006098c5188a2f082e0b244f780db033602243df8038801f002400382c9001e08ac0ab89ff145e28c42b98213082e000c02d81cb04e207dc2c889ef0336024406989c9047610c2007c007001a003c0ac8a30801f00242b482c9001e055c517822f1436105c133801305be0b844f788c9144a036c0cd811d06a6023403a81a68027001c006848d0282276c0098a27017e140c0538009144e069402c8417059228a4218836d08d20fb409985c3181e17bc19c835d1392166c5154013834a016420b80090592130c1cb8a2908d204cc6078339080a2722007c00d00f2001c0aa80090ad2086437681f505ce03bc0dd8438801b002400f80150d5a00aa004c00700120544004813b005e0f2c09580c90aca001c3a085730ece0fd40068b950e3a1dd4123848b00e20064058400d8012001c0aa86b880130024006800f00260704003847109a5003e003800f112211c4380848d01fe21c2007c0170012003c00384710272006c246870b0d9a183436284310b9e01840ee87bf070e02640cc8ac08037001c238801b0faa05b43e1401b8012003c00680170026006c43d860d0eba027c0de8725000e11c42e7806103ba10c41c38098803700240078139000e11c45ce838708621efc30c816900c62cac019857311a6067200bc00d0012001c23880150f361dec00b86c7091a0b1a00bc013002a07041888794801f003c003847111721c3c246888102da2252007c00d00121f6c44a801303820c42006c18b000e11c4006814302ba12340b68182801b052c004812d023e045c39e8611030603c409c801d1521002600a8007091e122c09180070012005424788e480131efc003800909aa06040c3848b091e162426580150d3e003c00b869b00360acc02780830082003451489db08d2224405288708037001c24580b3017e0a9200bc007091e122c00a869f0b121b1c03d8b73009e020c01f8188801f001c247873f01762cca004c007091e010c24580150219001e00381750012036400788988013005c004800f0f7e006c59f4017801e1efc22780170c562cfc460801b8272226200bc00f0f7e001c0ba88ad111604e400d8b3e801f001c0ba800f004e003c3df800702ea004c31580290069003e00381750cd610c42c286ad002a013438e852f0f7e002400b891b001e080421c8003083e026c34a802311de19dc44b4017800e05d443a8017026e21c200bc0090f7e2cfc09c88708013220444a800702ea19ac21885850d5a0054026871d0a5e246c0078439083e026c01188ef16922d3409b8052800f001c08f8007031604e4004800703161efc0bd80128013001c2c485790aa200240a184dd09d60e1c052845d0305002608f8007801205a402f81b3000e12dc0184007801205a402f81b3096e00240c681b1044a05a402f80210f9e166c2c485790aa205cc21a8121005a11742ee83e50a9e178c00b827b036a1efc18a87f90282000c019802511fe2b8c0038a5c80672d0c05f8b32804b054c5478aaf08c6))) (q (ReplayFast.packedGroup 3 0x60c005887516da134c0e0805d0d7e23e4218400b8002002c30687c2800b0024002849d00ca001c3854011800e1c4a002c00110f61944000887b00320034003800b006e1d5400288f905f9002e00080130eba23e405786548013000400386c70f361e3c24e82c2800b03ac000c005032e0002002c0090016005c218801101e60012008c001042200740078001002a001c005801b0afe00440f987a4802f0054003800b113e070c007801b000215fc07880dd00221e942a4812f01d1002e0048001003a0452004c00f00320024005806d00160054007845d01e2157c0038001003a017c09080690471002e007800b0002) (q (ReplayFast.packedGroup 2 0x24007801d003e0014105800b001a1f4c3e084dd014a188428b87b716e61cda006c00b000a00640068009002222f430680ff0002012c47c875a80230004008800b000a004c43c803d10c1004e000800b036e001422b888480230044005c00500320034004800b000200241d6887a80170004001800700ca) (ReplayFast.packedGroup 1 0xa800500060002002c007000622e4002870e800300044404005893a03fa001c0010006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23350 : (runProg 6 (evenMask 217) (s23350,get4 s23350 0) p23350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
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
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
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
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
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
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h63 h64 h74 h80 h84 h85 h94 h104 h107 h110 h116 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u124 (R u116 (R u84 Z2701 84) 116) 124)
  have u114 := (R u124 (R u116 (R u84 Z2707 84) 116) 124)
  have u120 := (R u124 (R u116 (R u84 Z2710 84) 116) 124)
  have u100 := (R u124 (R u116 (R u84 Z2712 84) 116) 124)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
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
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s23350 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z5576 u63 63) u114 114) u127 127),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z945 84),Z6798,(R u84 Z945 84),(R u84 Z945 84)⟩,Z1960,Z3641⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5782 u63 63) u115 115) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1177 u85 85),Z7220,(R Z1177 u85 85),(R Z1177 u85 85)⟩,Z2255,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨(R u65 Z431 65),Z6172,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u124 Z1430 124),Z7608,(R u124 Z1430 124),(R u124 Z1430 124)⟩,(R (R Z2634 u52 52) u179 179),(R (R (R Z4875 u63 63) u107 107) u127 127)⟩,⟨⟨Z649,(R Z6472 u85 85),Z649,Z649⟩,(R u65 Z1703 65),(R u126 Z3195 126),(R (R Z5354 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z5642 u63 63) u114 114) u127 127),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1010 84),Z6835,(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u71 Z2016 71),Z3823⟩,⟨⟨Z295,(R (R (R Z5831 u63 63) u115 115) u127 127),Z295,Z295⟩,⟨(R u57 Z1239 57),Z7268,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2334,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨(R u74 Z488 74),Z6244,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z7708,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u126 Z2818 126),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨(R u7 Z720 7),(R Z6568 u28 28),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1765,Z3351,(R (R Z5414 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5677 u100 100) u107 107) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,Z6865,Z1079,Z1079⟩,(R u57 Z2095 57),Z4059⟩,⟨⟨(R u71 Z327 71),(R (R (R (R Z5867 u63 63) u115 115) u120 120) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z7446 u28 28) u80 80),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,(R Z2449 u107 107),(R Z4775 u107 107)⟩,⟨⟨Z546,(R Z6316 u80 80),Z546,Z546⟩,⟨Z1590,(R Z7751 u28 28),Z1590,Z1590⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184),(R (R Z5246 u63 63) u127 127)⟩,⟨⟨Z777,(R Z6716 u80 80),Z777,Z777⟩,Z1871,Z3422,(R Z5470 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5740 u114 114) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1132 7),Z7009,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2196,(R Z4291 u114 114)⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z6020,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1384,(R Z7524 u28 28),Z1384,Z1384⟩,(R u57 Z2515 57),(R (R Z4844 u100 100) u115 115)⟩,⟨⟨Z605,Z6400,Z605,Z605⟩,⟨(R (R Z1653 u80 80) u94 94),Z7799,(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,(R (R u121 Z2964 121) u122 122),(R (R Z5282 u107 107) u120 120)⟩,⟨⟨Z882,Z6757,Z882,Z882⟩,Z1914,Z3503,(R Z5509 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5583 u63 63) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z998 84),(R Z6806 u85 85),(R u84 Z998 84),(R u84 Z998 84)⟩,(R Z1975 u110 110),Z3647⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5796 u107 107) u114 114),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1202,Z7241,Z1202,Z1202⟩,(R Z2267 u60 60),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨(R u74 Z473 74),(R Z6188 u85 85),(R u74 Z473 74),(R u74 Z473 74)⟩,⟨(R u84 Z1434 84),(R Z7640 u85 85),(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2735,(R (R Z4891 u114 114) u120 120)⟩,⟨⟨Z654,(R Z6496 u28 28),Z654,Z654⟩,Z1718,(R u126 (R u124 Z3302 124) 126),(R Z5368 u115 115)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5651 u63 63) u120 120) u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z6841 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,(R u71 Z2022 71),Z3907⟩,⟨⟨(R u7 Z305 7),(R (R (R Z5842 u63 63) u114 114) u127 127),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u121 Z1265 121),Z7275,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R Z2344 u110 110),(R Z4695 u115 115)⟩,⟨⟨(R u74 Z492 74),Z6260,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R Z1499 u85 85),(R Z7733 u28 28),(R Z1499 u85 85),(R Z1499 u85 85)⟩,Z2828,(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R u71 Z742 71),Z6588,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1787,Z3357,(R Z5431 u100 100)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R (R (R Z5693 u100 100) u114 114) u115 115),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6878,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u121 Z2126 121),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R u71 Z331 71),Z5968,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1341,(R Z7457 u80 80),Z1341,Z1341⟩,(R (R Z2453 u107 107) u127 127),(R Z4807 u114 114)⟩,⟨⟨Z564,(R Z6336 u80 80),Z564,Z564⟩,⟨(R Z1602 u127 127),(R Z7763 u28 28),(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u57 Z2947 57),(R Z5254 u100 100)⟩,⟨⟨Z783,(R Z6721 u28 28),Z783,Z783⟩,Z1893,Z3428,(R (R (R Z5480 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨Z152,(R Z5754 u107 107),Z152,Z152⟩,⟨(R u7 Z1141 7),(R Z7178 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2207,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨Z387,(R Z6044 u80 80),Z387,Z387⟩,⟨Z1389,Z7548,Z1389,Z1389⟩,(R (R Z2556 u114 114) u115 115),Z4849⟩,⟨⟨Z621,Z6416,Z621,Z621⟩,⟨(R (R Z1658 u80 80) u94 94),Z7827,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,(R u124 (R u121 Z3048 121) 124),(R (R Z5297 u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),(R Z6779 u80 80),(R u84 Z892 84),(R u84 Z892 84)⟩,Z1922,Z3524,(R (R Z5523 u100 100) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5607 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1002 84),Z6811,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u7 Z1993 7),Z3663⟩,⟨⟨Z268,(R (R (R (R Z5806 u63 63) u107 107) u114 114) u127 127),Z268,Z268⟩,⟨(R u84 Z1209 84),(R Z7250 u28 28),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R Z2290 u100 100) u107 107),(R (R (R Z4619 u63 63) u107 107) u127 127)⟩,⟨⟨(R u74 Z480 74),Z6204,(R u74 Z480 74),(R u74 Z480 74)⟩,⟨(R u124 Z1439 124),(R (R Z7649 u28 28) u85 85),(R u124 Z1439 124),(R u124 Z1439 124)⟩,Z2746,(R (R Z4900 u63 63) u127 127)⟩,⟨⟨(R (R (R Z702 u80 80) u94 94) u110 110),Z6512,(R (R (R Z702 u80 80) u94 94) u110 110),(R (R (R Z702 u80 80) u94 94) u110 110)⟩,Z1729,Z3318,(R Z5386 u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5665 u100 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1027,(R Z6847 u28 28),Z1027,Z1027⟩,(R (R u104 (R Z2077 u100 100) 104) u120 120),Z3982⟩,⟨⟨(R u71 Z318 71),(R (R Z5849 u63 63) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u121 Z1274 121),(R Z7355 u28 28),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2402,(R (R (R Z4727 u63 63) u120 120) u127 127)⟩,⟨⟨Z515,Z6280,Z515,Z515⟩,⟨Z1558,(R Z7740 u28 28),Z1558,Z1558⟩,Z2848,(R (R Z5207 u63 63) u127 127)⟩,⟨⟨(R u71 Z749 71),Z6628,(R u71 Z749 71),(R u71 Z749 71)⟩,(R (R Z1814 u100 100) u115 115),Z3376,(R Z5450 u100 100)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z5698 u100 100) u115 115),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1118,(R Z6959 u85 85),Z1118,Z1118⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),(R Z4218 u107 107)⟩,⟨⟨(R u7 Z335 7),(R Z5984 u85 85),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1358,(R Z7464 u80 80),Z1358,Z1358⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R u74 Z576 74),(R Z6356 u85 85),(R u74 Z576 74),(R u74 Z576 74)⟩,⟨Z1606,Z7772,Z1606,Z1606⟩,(R u121 Z2956 121),(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u65 Z840 65),Z6727,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1898,Z3469,(R Z5495 u114 114)⟩⟩,⟨⟨⟨Z163,(R (R (R Z5760 u63 63) u107 107) u127 127),Z163,Z163⟩,⟨(R u7 Z1148 7),(R Z7194 u80 80),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2242,(R (R Z4418 u63 63) u127 127)⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z6060,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨Z1393,(R Z7588 u28 28),Z1393,Z1393⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),Z4861⟩,⟨⟨Z629,Z6436,Z629,Z629⟩,(R u1 Z1672 1),(R u124 (R u116 Z3106 116) 124),(R (R Z5309 u63 63) u127 127)⟩,⟨⟨(R Z915 u114 114),(R Z6784 u80 80),(R Z915 u114 114),(R Z915 u114 114)⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z3548,Z5538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5628,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R Z6826 u85 85),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u104 (R u71 Z2007 71) 104),Z3752⟩,⟨⟨Z289,(R (R (R (R Z5815 u63 63) u107 107) u120 120) u127 127),Z289,Z289⟩,⟨Z1222,Z7258,Z1222,Z1222⟩,Z2313,Z4634⟩,⟨⟨(R u74 Z484 74),Z6224,(R u74 Z484 74),(R u74 Z484 74)⟩,⟨Z1461,(R Z7689 u28 28),Z1461,Z1461⟩,(R Z2770 u85 85),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨(R u7 Z713 7),(R Z6544 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R Z1760 u100 100),Z3322,(R (R Z5402 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5672 u100 100) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1046,Z6853,Z1046,Z1046⟩,(R (R u104 (R Z2081 u100 100) 104) u120 120),(R Z4026 u114 114)⟩,⟨⟨(R u71 Z322 71),(R (R (R (R Z5856 u63 63) u114 114) u115 115) u127 127),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1280 121),(R Z7436 u80 80),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R Z2427 u63 63),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨(R Z541 u107 107),(R Z6300 u80 80),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R Z1579 u63 63),(R Z7745 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,(R (R Z2875 u120 120) u127 127),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z770,Z6664,Z770,Z770⟩,Z1822,Z3385,(R (R Z5463 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5714 u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1126 u85 85) u94 94),(R Z6993 u28 28),(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,(R u74 Z2171 74),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R u7 Z340 7),Z6000,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1375,(R Z7473 u80 80),Z1375,Z1375⟩,(R u104 Z2497 104),(R Z4839 u100 100)⟩,⟨⟨(R u74 Z587 74),Z6372,(R u74 Z587 74),(R u74 Z587 74)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z7791,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u121 Z2960 121),Z5273⟩,⟨⟨(R u65 Z853 65),Z6753,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1903,Z3489,(R (R Z5500 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5776 u114 114) u120 120),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u71 Z1165 71),Z7208,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2247,Z4437⟩,⟨⟨(R u65 Z424 65),Z6076,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1425 84),(R Z7593 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2630,(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z641,(R (R Z6456 u28 28) u85 85),Z641,Z641⟩,(R u65 Z1695 65),(R u124 (R Z3120 u122 122) 124),(R Z5324 u120 120)⟩,⟨⟨(R Z940 u20 20),(R Z6790 u80 80),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u104 Z1953 104),Z3610,(R (R (R Z5558 u63 63) u107 107) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5577 u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z948 84),Z6799,(R u84 Z948 84),(R u84 Z948 84)⟩,(R u104 Z1962 104),Z3642⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5785 u63 63) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1182,Z7223,Z1182,Z1182⟩,Z2257,(R (R Z4468 u63 63) u127 127)⟩,⟨⟨(R u74 Z469 74),(R Z6176 u80 80),(R u74 Z469 74),(R u74 Z469 74)⟩,⟨(R u84 Z1431 84),Z7614,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2719,(R (R Z4882 u63 63) u127 127)⟩,⟨⟨Z650,(R Z6480 u85 85),Z650,Z650⟩,(R u65 Z1704 65),(R u126 Z3197 126),(R Z5359 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5643 u115 115),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z6836,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,(R u71 Z2018 71),Z3854⟩,⟨⟨Z296,(R Z5832 u120 120),Z296,Z296⟩,⟨(R u57 Z1242 57),Z7269,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2336,(R (R Z4672 u63 63) u127 127)⟩,⟨⟨(R u74 Z489 74),(R Z6248 u85 85),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R (R Z1495 u85 85) u94 94),Z7714,(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,(R (R Z2821 u114 114) u120 120),(R Z5018 u120 120)⟩,⟨⟨(R u7 Z722 7),Z6572,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1770,Z3352,(R (R (R Z5416 u63 63) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5679 u63 63) u100 100) u107 107) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1082,Z6866,Z1082,Z1082⟩,(R u121 Z2115 121),Z4079⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5870 u63 63) u120 120) u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u74 Z1322 74),(R (R Z7449 u28 28) u80 80),(R u74 Z1322 74),(R u74 Z1322 74)⟩,(R (R Z2450 u107 107) u127 127),(R Z4778 u114 114)⟩,⟨⟨Z551,(R Z6320 u80 80),Z551,Z551⟩,⟨Z1591,(R Z7753 u28 28),Z1591,Z1591⟩,(R (R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64) u184 184),(R Z5247 u100 100)⟩,⟨⟨Z779,Z6717,Z779,Z779⟩,Z1876,Z3424,(R (R Z5472 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5742 u63 63) u114 114) u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1135 7),Z7012,(R u7 Z1135 7),(R u7 Z1135 7)⟩,Z2198,Z4299⟩,⟨⟨(R u71 Z366 71),Z6028,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1386,(R Z7527 u28 28),Z1386,Z1386⟩,(R u57 Z2518 57),(R Z4845 u100 100)⟩,⟨⟨Z609,(R Z6404 u85 85),Z609,Z609⟩,⟨(R Z1654 u94 94),Z7802,(R Z1654 u94 94),(R Z1654 u94 94)⟩,(R u57 Z3032 57),(R (R (R Z5284 u63 63) u107 107) u127 127)⟩,⟨⟨(R Z885 u20 20),Z6760,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1919,Z3505,Z5513⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R (R Z5585 u63 63) u120 120) u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z999 84),Z6807,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1977,Z3649⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5799 u107 107) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1203 u20 20),Z7244,(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R u124 Z2280 124),(R Z4595 u107 107)⟩,⟨⟨(R u74 Z476 74),Z6192,(R u74 Z476 74),(R u74 Z476 74)⟩,⟨(R u124 (R u84 Z1435 84) 124),(R (R Z7644 u28 28) u85 85),(R u124 (R u84 Z1435 84) 124),(R u124 (R u84 Z1435 84) 124)⟩,Z2738,(R (R (R Z4893 u63 63) u114 114) u127 127)⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6500,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,Z1723,(R u126 (R u124 Z3303 124) 126),(R (R Z5372 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5660 u100 100) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),(R Z6842 u28 28),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R u71 Z2023 71),(R Z3939 u107 107)⟩,⟨⟨(R u7 Z313 7),(R Z5843 u115 115),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨(R u121 Z1268 121),Z7287,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R Z2345 u110 110),(R (R (R Z4707 u63 63) u115 115) u127 127)⟩,⟨⟨Z493,Z6264,Z493,Z493⟩,⟨Z1553,(R Z7734 u28 28),Z1553,Z1553⟩,Z2829,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨(R u71 Z745 71),Z6592,(R u71 Z745 71),(R u71 Z745 71)⟩,Z1788,Z3372,(R (R Z5442 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5694 u100 100) u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6909,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u121 Z2128 121),Z4190⟩,⟨⟨(R u71 Z332 71),(R Z5972 u80 80),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1352,(R Z7458 u80 80),Z1352,Z1352⟩,Z2454,(R Z4810 u120 120)⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u140 140),(R Z6340 u80 80),(R (R (R Z569 u10 10) u28 28) u140 140),(R (R (R Z569 u10 10) u28 28) u140 140)⟩,⟨(R Z1603 u127 127),(R Z7765 u28 28),(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R Z5257 u63 63) u100 100) u127 127)⟩,⟨⟨(R u1 Z814 1),Z6723,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1894,Z3443,(R (R Z5487 u63 63) u127 127)⟩⟩,⟨⟨⟨Z156,(R (R Z5756 u107 107) u115 115),Z156,Z156⟩,⟨(R u7 Z1143 7),(R Z7191 u80 80),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R Z2210 u171 171),Z4369⟩,⟨⟨(R u1 Z398 1),Z6048,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1390,Z7561,Z1390,Z1390⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R Z4853 u114 114)⟩,⟨⟨Z623,Z6420,Z623,Z623⟩,Z1659,(R u124 (R u116 Z3102 116) 124),(R (R (R Z5302 u63 63) u114 114) u127 127)⟩,⟨⟨(R u84 Z901 84),(R Z6780 u80 80),(R u84 Z901 84),(R u84 Z901 84)⟩,Z1923,Z3545,(R (R Z5526 u100 100) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5611 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6814,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u7 Z1995 7),Z3665⟩,⟨⟨Z269,(R (R Z5807 u107 107) u115 115),Z269,Z269⟩,⟨(R u84 Z1213 84),(R Z7253 u28 28),(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2295,Z4623⟩,⟨⟨(R u74 Z481 74),Z6208,(R u74 Z481 74),(R u74 Z481 74)⟩,⟨(R u124 (R u84 Z1440 84) 124),(R Z7659 u85 85),(R u124 (R u84 Z1440 84) 124),(R u124 (R u84 Z1440 84) 124)⟩,Z2766,(R (R (R Z4902 u63 63) u120 120) u127 127)⟩,⟨⟨Z705,Z6524,Z705,Z705⟩,Z1734,Z3319,(R (R Z5387 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5668 u100 100),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1032,Z6848,Z1032,Z1032⟩,(R u104 (R Z2078 u100 100) 104),Z4010⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5851 u63 63) u120 120) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u121 Z1276 121),(R Z7359 u28 28),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2412,Z4741⟩,⟨⟨Z518,Z6284,Z518,Z518⟩,⟨Z1574,(R Z7741 u28 28),Z1574,Z1574⟩,(R Z2851 u63 63),(R Z5210 u100 100)⟩,⟨⟨(R u71 Z751 71),Z6632,(R u71 Z751 71),(R u71 Z751 71)⟩,(R (R (R Z1815 u100 100) u107 107) u115 115),Z3380,(R (R (R Z5453 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R (R Z5701 u63 63) u100 100) u115 115) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1121,(R Z6961 u28 28),Z1121,Z1121⟩,(R (R (R (R Z2159 u10 10) u46 46) u58 58) u170 170),Z4239⟩,⟨⟨(R u7 Z336 7),Z5988,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1359,(R Z7465 u80 80),Z1359,Z1359⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z4828⟩,⟨⟨Z580,Z6360,Z580,Z580⟩,⟨Z1614,Z7773,Z1614,Z1614⟩,(R u121 Z2957 121),(R Z5268 u107 107)⟩,⟨⟨(R u65 Z845 65),Z6728,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1899,Z3470,(R (R Z5496 u114 114) u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5767 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1149 7),(R Z7195 u80 80),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2243,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨(R u74 (R u65 Z418 65) 74),(R Z6064 u28 28),(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1421,(R Z7589 u28 28),Z1421,Z1421⟩,Z2625,(R Z4862 u114 114)⟩,⟨⟨Z631,Z6440,Z631,Z631⟩,(R u65 Z1689 65),(R u124 (R u116 Z3114 116) 124),(R (R (R Z5311 u63 63) u120 120) u127 127)⟩,⟨⟨Z917,(R Z6785 u80 80),Z917,Z917⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3550,(R Z5542 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5629 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1007 84),(R Z6829 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u104 (R u71 Z2010 71) 104),Z3754⟩,⟨⟨Z290,(R (R Z5822 u63 63) u127 127),Z290,Z290⟩,⟨(R u84 Z1225 84),Z7261,(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4636⟩,⟨⟨(R u74 Z485 74),Z6232,(R u74 Z485 74),(R u74 Z485 74)⟩,⟨Z1464,(R Z7690 u28 28),Z1464,Z1464⟩,(R Z2771 u85 85),Z4971⟩,⟨⟨(R u7 Z714 7),(R Z6548 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R Z1761 u100 100) u114 114),Z3324,(R (R (R Z5407 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5673 u100 100) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1049,Z6857,Z1049,Z1049⟩,(R (R u104 (R Z2082 u100 100) 104) u120 120),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5859 u63 63) u114 114) u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1288,(R Z7440 u80 80),Z1288,Z1288⟩,Z2429,Z4769⟩,⟨⟨(R Z543 u107 107),(R (R Z6304 u80 80) u85 85),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1580,(R Z7747 u28 28),Z1580,Z1580⟩,(R (R (R Z2876 u115 115) u120 120) u127 127),Z5222⟩,⟨⟨Z771,Z6672,Z771,Z771⟩,Z1827,Z3386,(R Z5467 u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5716 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1127 u85 85) u94 94),(R Z6994 u28 28),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,(R u74 Z2177 74),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u7 Z342 7),Z6004,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1378,(R Z7483 u80 80),Z1378,Z1378⟩,(R (R Z2503 u80 80) u110 110),(R (R Z4840 u100 100) u107 107)⟩,⟨⟨(R u74 Z588 74),Z6376,(R u74 Z588 74),(R u74 Z588 74)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z7793,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2961 121),(R Z5274 u120 120)⟩,⟨⟨(R Z859 u85 85),(R Z6754 u28 28),(R Z859 u85 85),(R Z859 u85 85)⟩,Z1905,Z3498,(R (R (R Z5502 u63 63) u115 115) u127 127)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z5778 u63 63) u114 114) u127 127),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R u71 Z1172 71),Z7211,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2249,Z4453⟩,⟨⟨(R u65 Z427 65),Z6080,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u124 Z1427 124),(R Z7594 u28 28),(R u124 Z1427 124),(R u124 Z1427 124)⟩,Z2631,(R Z4869 u107 107)⟩,⟨⟨Z644,(R Z6460 u85 85),Z644,Z644⟩,(R u65 Z1698 65),(R u126 (R u121 Z3155 121) 126),(R (R Z5326 u63 63) u127 127)⟩,⟨⟨(R Z942 u20 20),Z6793,(R Z942 u20 20),(R Z942 u20 20)⟩,(R u104 Z1954 104),Z3611,Z5562⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5578 u115 115) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z969 u115 115),Z6800,(R Z969 u115 115),(R Z969 u115 115)⟩,(R u104 Z1963 104),Z3644⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z5787 u63 63) u120 120) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1197,(R (R Z7228 u28 28) u85 85),Z1197,Z1197⟩,Z2260,(R (R (R Z4510 u63 63) u100 100) u127 127)⟩,⟨⟨(R u74 Z470 74),Z6180,(R u74 Z470 74),(R u74 Z470 74)⟩,⟨Z1432,Z7615,Z1432,Z1432⟩,Z2731,(R (R Z4888 u63 63) u127 127)⟩,⟨⟨Z651,(R Z6484 u85 85),Z651,Z651⟩,Z1706,(R u126 Z3201 126),(R (R (R Z5362 u63 63) u100 100) u127 127)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5646 u63 63) u115 115) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z6839 u28 28),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,(R u71 Z2019 71),Z3866⟩,⟨⟨Z297,(R (R Z5834 u63 63) u127 127),Z297,Z297⟩,⟨(R u57 Z1245 57),Z7272,(R u57 Z1245 57),(R u57 Z1245 57)⟩,Z2339,(R (R (R Z4689 u63 63) u114 114) u127 127)⟩,⟨⟨(R u74 Z490 74),Z6252,(R u74 Z490 74),(R u74 Z490 74)⟩,⟨(R (R Z1497 u85 85) u94 94),Z7715,(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,Z2825,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R u7 Z723 7),Z6576,(R u7 Z723 7),(R u7 Z723 7)⟩,Z1771,Z3353,Z5427⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R (R Z5686 u63 63) u100 100) u127 127),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1088,Z6870,Z1088,Z1088⟩,(R u121 Z2117 121),Z4083⟩,⟨⟨(R u71 Z329 71),Z5956,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u74 Z1328 74),(R (R Z7450 u28 28) u80 80),(R u74 Z1328 74),(R u74 Z1328 74)⟩,(R Z2451 u127 127),(R (R Z4783 u63 63) u127 127)⟩,⟨⟨Z553,(R Z6324 u80 80),Z553,Z553⟩,⟨Z1600,(R Z7755 u28 28),Z1600,Z1600⟩,(R u57 Z2945 57),(R (R Z5249 u100 100) u107 107)⟩,⟨⟨Z780,Z6718,Z780,Z780⟩,Z1879,Z3425,(R (R Z5475 u107 107) u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z5743 u115 115),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1137 7),Z7013,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2200,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z6036,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1387,Z7538,Z1387,Z1387⟩,(R u121 Z2550 121),(R (R Z4846 u100 100) u120 120)⟩,⟨⟨Z615,Z6408,Z615,Z615⟩,⟨(R (R Z1655 u80 80) u94 94),Z7804,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,(R u57 Z3033 57),Z5288⟩,⟨⟨(R Z887 u20 20),Z6761,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1920,Z3517,Z5517⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z5597 u63 63) u100 100) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z6808 u28 28),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u7 Z1990 7),Z3651⟩,⟨⟨Z247,(R (R (R Z5801 u63 63) u107 107) u127 127),Z247,Z247⟩,⟨(R Z1205 u20 20),(R Z7248 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u124 Z2284 124),(R (R Z4599 u107 107) u114 114)⟩,⟨⟨(R u74 Z478 74),(R Z6196 u28 28),(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u84 Z1437 84),(R (R Z7645 u28 28) u85 85),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4894 u115 115)⟩,⟨⟨(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),Z6504,(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142),(R (R (R (R Z677 u10 10) u30 30) u46 46) u142 142)⟩,Z1724,(R u126 Z3306 126),Z5378⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5662 u63 63) u100 100) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z6844 u28 28),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R u104 Z2058 104),(R (R Z3971 u63 63) u127 127)⟩,⟨⟨(R u7 Z315 7),(R (R Z5844 u115 115) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u121 Z1270 121),(R Z7322 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R Z2346 u110 110),(R Z4709 u120 120)⟩,⟨⟨Z503,Z6268,Z503,Z503⟩,⟨Z1554,(R Z7737 u28 28),Z1554,Z1554⟩,Z2831,(R (R (R Z5046 u63 63) u114 114) u127 127)⟩,⟨⟨(R u71 Z746 71),Z6600,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1791,Z3373,(R Z5446 u100 100)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5695 u100 100) u114 114) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6913,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R Z2131 u107 107),Z4194⟩,⟨⟨(R u71 Z333 71),Z5976,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1353,(R Z7461 u80 80),Z1353,Z1353⟩,Z2461,(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u74 Z574 74),(R Z6348 u80 80),(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R Z1604 u127 127),(R Z7767 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2954 121),(R Z5259 u107 107)⟩,⟨⟨(R u1 Z817 1),Z6724,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1895,Z3445,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨Z159,(R Z5757 u107 107),Z159,Z159⟩,⟨(R u7 Z1145 7),(R (R Z7192 u28 28) u80 80),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R Z2212 u171 171),Z4391⟩,⟨⟨(R u1 Z401 1),Z6052,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1391,(R (R Z7568 u28 28) u85 85),Z1391,Z1391⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z4858 u63 63) u127 127)⟩,⟨⟨Z625,Z6424,Z625,Z625⟩,(R u1 Z1663 1),(R u124 Z3103 124),(R (R Z5304 u115 115) u120 120)⟩,⟨⟨(R u84 Z902 84),(R Z6782 u80 80),(R u84 Z902 84),(R u84 Z902 84)⟩,Z1924,Z3546,(R (R (R Z5531 u63 63) u100 100) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5616 u63 63) u127 127),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1004 84),Z6815,(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u7 Z1996 7),Z3725⟩,⟨⟨Z270,(R (R (R (R Z5810 u63 63) u107 107) u115 115) u127 127),Z270,Z270⟩,⟨(R u84 Z1219 84),(R Z7254 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2308,(R Z4632 u115 115)⟩,⟨⟨(R u74 Z482 74),Z6212,(R u74 Z482 74),(R u74 Z482 74)⟩,⟨Z1447,(R Z7660 u85 85),Z1447,Z1447⟩,(R Z2767 u85 85),(R Z4934 u120 120)⟩,⟨⟨(R u7 Z707 7),Z6532,(R u7 Z707 7),(R u7 Z707 7)⟩,Z1743,Z3320,(R (R (R Z5389 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z5669 u100 100) u120 120),Z35,Z35⟩,⟨Z1038,Z6849,Z1038,Z1038⟩,(R (R u104 (R Z2079 u100 100) 104) u120 120),(R Z4014 u107 107)⟩,⟨⟨(R u71 Z320 71),(R (R Z5853 u114 114) u115 115),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1277 121),(R (R Z7413 u28 28) u80 80),(R u121 Z1277 121),(R u121 Z1277 121)⟩,Z2423,Z4743⟩,⟨⟨Z519,Z6292,Z519,Z519⟩,⟨(R Z1577 u63 63),(R Z7742 u28 28),(R Z1577 u63 63),(R Z1577 u63 63)⟩,(R (R (R Z2872 u115 115) u120 120) u127 127),Z5214⟩,⟨⟨(R Z754 u80 80),Z6644,(R Z754 u80 80),(R Z754 u80 80)⟩,(R (R (R Z1816 u100 100) u107 107) u115 115),Z3382,Z5454⟩⟩,⟨⟨⟨Z88,(R (R (R Z5704 u63 63) u100 100) u127 127),Z88,Z88⟩,⟨(R (R Z1123 u85 85) u94 94),(R Z6976 u85 85),(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,(R (R (R (R Z2161 u10 10) u46 46) u58 58) u170 170),Z4240⟩,⟨⟨(R u7 Z337 7),(R Z5992 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1372,(R Z7470 u80 80),Z1372,Z1372⟩,(R u104 Z2485 104),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨Z581,(R Z6364 u28 28),Z581,Z581⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z7778,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,(R u121 Z2958 121),Z5270⟩,⟨⟨(R u65 Z847 65),Z6750,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1900,Z3471,(R (R (R Z5498 u63 63) u114 114) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5773 u63 63) u127 127),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u71 Z1161 71),(R Z7198 u80 80),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2244,(R (R Z4420 u63 63) u127 127)⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z6068,(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨(R u84 Z1422 84),(R Z7590 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,Z2626,(R Z4863 u115 115)⟩,⟨⟨Z632,Z6448,Z632,Z632⟩,(R u65 Z1692 65),(R u124 (R u116 Z3115 116) 124),(R Z5315 u100 100)⟩,⟨⟨Z932,(R Z6786 u80 80),Z932,Z932⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z3608,(R Z5545 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5631 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1008 84),Z6831,(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R u104 (R u71 Z2012 71) 104),Z3756⟩,⟨⟨Z293,(R (R (R Z5827 u63 63) u114 114) u127 127),Z293,Z293⟩,⟨(R Z1232 u120 120),Z7262,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨(R u74 Z486 74),(R Z6236 u80 80),(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7693 u28 28),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u126 Z2806 126),(R (R Z4978 u63 63) u127 127)⟩,⟨⟨(R u7 Z716 7),(R Z6556 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1762 u100 100) u114 114),Z3325,(R (R Z5409 u115 115) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5674 u100 100) u107 107) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1076,Z6859,Z1076,Z1076⟩,(R u57 Z2086 57),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨(R u71 Z325 71),(R (R (R (R Z5861 u63 63) u114 114) u120 120) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z7444 u28 28) u80 80),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2431,(R Z4772 u100 100)⟩,⟨⟨(R Z544 u107 107),(R Z6308 u80 80),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨Z1582,(R Z7748 u28 28),Z1582,Z1582⟩,(R (R Z2877 u115 115) u127 127),Z5227⟩,⟨⟨Z774,Z6708,Z774,Z774⟩,Z1833,Z3388,(R Z5468 u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5722 u107 107) u120 120),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1128 u94 94),(R Z6997 u28 28),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R Z2183 u110 110) u122 122),Z4271⟩,⟨⟨(R u71 Z361 71),Z6008,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,(R Z7491 u28 28),Z1379,Z1379⟩,(R u57 Z2509 57),(R Z4842 u100 100)⟩,⟨⟨(R Z597 u80 80),Z6380,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1637,Z7795,Z1637,Z1637⟩,(R u121 Z2962 121),(R (R Z5276 u63 63) u127 127)⟩,⟨⟨Z864,Z6755,Z864,Z864⟩,Z1908,Z3500,(R (R Z5505 u63 63) u127 127)⟩⟩,⟨⟨⟨Z194,(R Z5779 u115 115),Z194,Z194⟩,⟨(R u71 Z1174 71),(R Z7217 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2251,(R (R Z4465 u63 63) u127 127)⟩,⟨⟨(R u65 Z428 65),Z6092,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1428 84),(R Z7596 u28 28),(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2632,(R (R Z4870 u107 107) u114 114)⟩,⟨⟨Z646,(R Z6464 u85 85),Z646,Z646⟩,(R u65 Z1700 65),(R u126 (R u121 Z3156 121) 126),Z5327⟩,⟨⟨Z943,(R Z6794 u85 85),Z943,Z943⟩,Z1956,Z3613,(R (R Z5565 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5580 u63 63) u115 115) u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z997 84),Z6802,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u104 Z1966 104),Z3645⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1198,Z7240,Z1198,Z1198⟩,Z2264,Z4539⟩,⟨⟨(R u74 Z472 74),Z6184,(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u124 Z1433 124),Z7627,(R u124 Z1433 124),(R u124 Z1433 124)⟩,Z2732,(R (R Z4889 u114 114) u115 115)⟩,⟨⟨Z652,(R Z6492 u85 85),Z652,Z652⟩,Z1712,(R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126),(R Z5364 u107 107)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z5649 u63 63) u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z1013 84),(R Z6840 u28 28),(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u71 Z2021 71),Z3868⟩,⟨⟨Z298,(R (R (R Z5836 u63 63) u120 120) u127 127),Z298,Z298⟩,⟨(R u57 Z1248 57),Z7274,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R Z2342 u110 110),(R (R (R Z4691 u63 63) u114 114) u127 127)⟩,⟨⟨(R u74 Z491 74),(R Z6256 u28 28),(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R (R Z1498 u85 85) u94 94),Z7727,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,Z2826,(R Z5031 u115 115)⟩,⟨⟨(R u7 Z725 7),Z6580,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1773,Z3355,(R Z5428 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z5692 u63 63) u100 100) u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6871,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u121 Z2119 121),Z4092⟩,⟨⟨(R u71 Z330 71),Z5964,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1336 u94 94) u122 122),(R (R Z7452 u28 28) u80 80),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R (R Z2452 u107 107) u127 127),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨Z555,(R Z6328 u80 80),Z555,Z555⟩,⟨(R Z1601 u127 127),(R Z7756 u28 28),(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u57 Z2946 57),(R (R Z5252 u100 100) u114 114)⟩,⟨⟨Z782,(R Z6719 u85 85),Z782,Z782⟩,Z1885,Z3427,(R (R Z5478 u107 107) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5746 u63 63) u115 115) u127 127),Z141,Z141⟩,⟨(R u7 Z1139 7),Z7031,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2206,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z6040,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1388,Z7543,Z1388,Z1388⟩,(R u121 Z2551 121),(R (R (R Z4848 u63 63) u100 100) u127 127)⟩,⟨⟨Z620,(R Z6412 u28 28),Z620,Z620⟩,⟨(R (R Z1656 u80 80) u94 94),Z7812,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,(R u57 Z3034 57),(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u84 Z891 84),(R Z6769 u28 28),(R u84 Z891 84),(R u84 Z891 84)⟩,Z1921,Z3519,(R (R Z5520 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5598,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),Z6810,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u7 Z1992 7),Z3661⟩,⟨⟨Z267,(R (R (R Z5804 u107 107) u114 114) u120 120),Z267,Z267⟩,⟨(R Z1207 u20 20),(R Z7249 u28 28),(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R u124 Z2287 124),(R (R Z4610 u107 107) u120 120)⟩,⟨⟨(R u74 Z479 74),Z6200,(R u74 Z479 74),(R u74 Z479 74)⟩,⟨(R u124 (R u84 Z1438 84) 124),(R (R Z7648 u28 28) u85 85),(R u124 (R u84 Z1438 84) 124),(R u124 (R u84 Z1438 84) 124)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z4897 u63 63) u115 115) u127 127)⟩,⟨⟨(R u74 Z683 74),Z6508,(R u74 Z683 74),(R u74 Z683 74)⟩,Z1726,Z3317,(R (R Z5381 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z5663 u100 100) u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1017 84),(R Z6845 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u104 Z2071 104),Z3975⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5846 u63 63) u115 115) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u121 Z1271 121),(R Z7354 u28 28),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2401,(R (R Z4719 u63 63) u127 127)⟩,⟨⟨Z514,Z6272,Z514,Z514⟩,⟨Z1555,(R Z7738 u28 28),Z1555,Z1555⟩,Z2837,(R Z5047 u115 115)⟩,⟨⟨(R u71 Z748 71),Z6620,(R u71 Z748 71),(R u71 Z748 71)⟩,(R (R Z1813 u100 100) u107 107),Z3375,(R (R Z5448 u100 100) u114 114)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R (R (R Z5697 u63 63) u100 100) u114 114) u127 127),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1114,(R (R Z6936 u28 28) u80 80),Z1114,Z1114⟩,Z2136,Z4211⟩,⟨⟨Z334,Z5980,Z334,Z334⟩,⟨Z1355,(R Z7462 u80 80),Z1355,Z1355⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4816⟩,⟨⟨(R u74 Z575 74),Z6352,(R u74 Z575 74),(R u74 Z575 74)⟩,⟨(R Z1605 u127 127),Z7769,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z2955 121),(R Z5263 u115 115)⟩,⟨⟨(R u1 Z823 1),Z6725,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1897,Z3447,(R (R Z5494 u114 114) u115 115)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5758 u107 107) u120 120),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1146 7),(R Z7193 u80 80),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R Z2213 u171 171),(R Z4402 u115 115)⟩,⟨⟨(R u1 Z402 1),(R Z6056 u85 85),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1392,(R Z7578 u28 28),Z1392,Z1392⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z4859 u107 107)⟩,⟨⟨Z628,Z6428,Z628,Z628⟩,(R u1 Z1666 1),(R u124 (R u116 Z3105 116) 124),(R (R (R Z5306 u63 63) u115 115) u127 127)⟩,⟨⟨(R u84 Z904 84),(R (R Z6783 u28 28) u80 80),(R u84 Z904 84),(R u84 Z904 84)⟩,Z1931,Z3547,Z5532⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z5624 u63 63) u107 107) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z6819 u28 28) u85 85),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u7 Z1997 7),Z3729⟩,⟨⟨Z288,(R (R (R Z5813 u63 63) u107 107) u127 127),Z288,Z288⟩,⟨(R u84 Z1220 84),(R Z7256 u28 28),(R u84 Z1220 84),(R u84 Z1220 84)⟩,Z2310,Z4633⟩,⟨⟨(R u74 Z483 74),Z6220,(R u74 Z483 74),(R u74 Z483 74)⟩,⟨Z1459,(R Z7663 u85 85),Z1459,Z1459⟩,(R Z2769 u85 85),(R Z4949 u120 120)⟩,⟨⟨(R u7 Z710 7),(R Z6536 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1759 u100 100) u114 114),Z3321,(R (R Z5396 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5671 u63 63) u100 100) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1044,Z6852,Z1044,Z1044⟩,(R (R u104 Z2080 104) u120 120),Z4019⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5854 u114 114) u115 115) u120 120),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1279 121),(R Z7415 u80 80),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R Z2425 u63 63),(R Z4745 u114 114)⟩,⟨⟨Z540,(R Z6296 u80 80),Z540,Z540⟩,⟨(R Z1578 u63 63),(R Z7744 u28 28),(R Z1578 u63 63),(R Z1578 u63 63)⟩,(R (R (R Z2873 u115 115) u120 120) u127 127),(R Z5219 u120 120)⟩,⟨⟨Z761,Z6652,Z761,Z761⟩,Z1820,Z3384,(R Z5461 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R (R Z5706 u63 63) u100 100) u120 120) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z1124 u85 85) u94 94),(R Z6992 u28 28),(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,(R (R (R (R Z2162 u10 10) u46 46) u58 58) u170 170),(R (R Z4249 u63 63) u127 127)⟩,⟨⟨(R u7 Z339 7),Z5996,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,(R Z7471 u80 80),Z1373,Z1373⟩,(R u104 Z2488 104),(R Z4838 u100 100)⟩,⟨⟨(R u74 Z586 74),Z6368,(R u74 Z586 74),(R u74 Z586 74)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7779,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u121 Z2959 121),(R Z5271 u114 114)⟩,⟨⟨(R u65 Z851 65),Z6751,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1902,Z3472,(R Z5499 u115 115)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z5775 u114 114),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u71 Z1163 71),Z7207,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2246,(R Z4434 u107 107)⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z6072,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u124 Z1424 124),(R Z7591 u28 28),(R u124 Z1424 124),(R u124 Z1424 124)⟩,Z2629,Z4864⟩,⟨⟨Z635,(R Z6452 u85 85),Z635,Z635⟩,(R u65 Z1694 65),(R u124 (R u116 Z3117 116) 124),Z5323⟩,⟨⟨(R Z938 u20 20),(R Z6789 u80 80),(R Z938 u20 20),(R Z938 u20 20)⟩,(R u104 Z1951 104),Z3609,(R (R Z5550 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5637 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6832,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u104 (R u71 Z2013 71) 104),Z3821⟩,⟨⟨Z294,(R Z5828 u115 115),Z294,Z294⟩,⟨Z1235,Z7265,Z1235,Z1235⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z4648 u63 63) u127 127)⟩,⟨⟨(R u74 Z487 74),Z6240,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7705,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u126 Z2807 126),Z4983⟩,⟨⟨(R u7 Z719 7),(R Z6560 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z1764 u100 100) u114 114),Z3326,(R (R (R Z5411 u63 63) u115 115) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5676 u100 100) u107 107),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1077,Z6860,Z1077,Z1077⟩,(R u57 Z2089 57),Z4055⟩,⟨⟨(R u71 Z326 71),(R (R (R Z5865 u63 63) u115 115) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R Z7445 u28 28) u80 80),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2448 u107 107) u127 127),Z4774⟩,⟨⟨(R Z545 u107 107),(R (R Z6312 u28 28) u80 80),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1585,(R Z7750 u28 28),Z1585,Z1585⟩,(R (R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64) u184 184),(R (R Z5234 u63 63) u127 127)⟩,⟨⟨Z775,Z6714,Z775,Z775⟩,(R (R (R Z1839 u40 40) u52 52) u164 164),Z3390,Z5469⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1129,(R Z6998 u28 28),Z1129,Z1129⟩,Z2194,Z4283⟩,⟨⟨(R u71 Z363 71),Z6016,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1381,(R Z7523 u28 28),Z1381,Z1381⟩,(R u57 Z2512 57),(R (R Z4843 u100 100) u114 114)⟩,⟨⟨Z599,Z6392,Z599,Z599⟩,⟨Z1641,Z7797,Z1641,Z1641⟩,(R u121 Z2963 121),(R Z5277 u107 107)⟩,⟨⟨Z881,Z6756,Z881,Z881⟩,Z1911,Z3501,(R (R (R Z5507 u63 63) u120 120) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5780 u115 115) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1175 71),Z7219,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2253,(R (R Z4466 u63 63) u127 127)⟩,⟨⟨(R u65 Z430 65),Z6100,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u124 (R u84 Z1429 84) 124),Z7605,(R u124 (R u84 Z1429 84) 124),(R u124 (R u84 Z1429 84) 124)⟩,Z2633,(R Z4872 u107 107)⟩,⟨⟨Z647,(R Z6468 u85 85),Z647,Z647⟩,(R u65 Z1701 65),(R u126 (R u121 Z3157 121) 126),(R (R Z5351 u63 63) u127 127)⟩,⟨⟨(R u84 Z944 84),(R Z6796 u28 28),(R u84 Z944 84),(R u84 Z944 84)⟩,Z1957,Z3633,(R (R Z5571 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23350 ok23350)
