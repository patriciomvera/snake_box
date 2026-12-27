import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s36451 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162407) (lf 57349) (lf 57349)) (node (lf 105563922088080) (lf 11543429164) (lf 105563922088080) (lf 105563922088080)) (node (lf 4362584112) (lf 1103486374122078256) (lf 4362584112) (lf 4362584112)) (node (lf 1777864) (lf 7969849220534656024624) (lf 1777864) (lf 1777864))) (node (node (lf 1155211) (lf 810733703893778460) (lf 1155211) (lf 1155211)) (node (lf 11879620745) (lf 131953610063926) (lf 11879620745) (lf 11879620745)) (node (lf 8412670172896167501956) (lf 882806691161735176) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 9003074083391570215076)) (node (node (lf 11879456905) (lf 12482723851) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 8855419056655101018196) (lf 12819226795) (lf 12819226795)) (node (lf 129207314784459) (lf 909811792090447892) (lf 129207314784459) (lf 129207314784459)) (lf 13503521126143666995246)) (node (node (lf 120407194820755) (lf 15436177510) (lf 120407194820755) (lf 120407194820755)) (node (lf 65425170161703) (lf 1103490769752735756) (lf 65425170161703) (lf 65425170161703)) (node (lf 101553901350691461298487312) (lf 8781505945485701529622) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 2105589))) (node (node (node (lf 1204359) (lf 3244351) (lf 1204359) (lf 1204359)) (node (lf 55528894275619) (lf 7527172400960118521908) (lf 55528894275619) (lf 55528894275619)) (node (lf 1153027619828400288) (lf 1103512763341062206) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 120410617757850) (lf 999913478834339920) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 112711552868493) (lf 810742494416699403) (lf 112711552868493) (lf 112711552868493)) (node (lf 102816082665643) (lf 12483035194) (lf 102816082665643) (lf 102816082665643)) (node (lf 1035941177349128326) (lf 720652908340871180) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 135805726941351)) (node (node (lf 945853788618670227) (lf 109960223260744) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11879702701) (lf 786518) (lf 11879702701) (lf 11879702701)) (node (lf 42336164282380) (lf 972881979022753812) (lf 42336164282380) (lf 42336164282380)) (lf 16040943791)) (node (node (lf 88521223397517) (lf 8486313007608072929308) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115288719541) (lf 134706147213332) (lf 106115288719541) (lf 106115288719541)) (node (lf 5839167571) (lf 8191327228716233981974) (lf 5839167571) (lf 5839167571)) (lf 140753998954686))) (node (node (node (lf 4630618117) (lf 3244363) (lf 4630618117) (lf 4630618117)) (node (lf 12148056197) (lf 12080300084) (lf 12148056197) (lf 12148056197)) (node (lf 8338874188302428700867) (lf 101164196724744) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 53332689952801)) (node (node (lf 81605370723245044590002182) (lf 954862086377865268) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 24741897609229) (lf 8855464081656258527296) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399367) (lf 6493929530858903093260) (lf 14027399367) (lf 14027399367)) (lf 60480320782378)) (node (node (lf 5838921751) (lf 1053958870097805396) (lf 5838921751) (lf 5838921751)) (node (lf 8855301943827497320592) (lf 15704342624) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1695823) (lf 7969714098252183502870) (lf 1695823) (lf 1695823)) (lf 132507057660081)) (node (node (lf 6375858207) (lf 112160655638556) (lf 6375858207) (lf 6375858207)) (node (lf 104466155454618) (lf 134702523744288) (lf 104466155454618) (lf 104466155454618)) (node (lf 48384216547396) (lf 7969930276531855818784) (lf 48384216547396) (lf 48384216547396)) (lf 3227913))) (node (node (node (lf 1122439) (lf 3260783) (lf 1122439) (lf 1122439)) (node (lf 15503515811) (lf 105565330604086) (lf 15503515811) (lf 15503515811)) (node (lf 125908377182403) (lf 7674539163777948139528) (lf 125908377182403) (lf 125908377182403)) (lf 15369789603)) (node (node (lf 1187857) (lf 900819990092513334) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 13690912844) (lf 1433647) (lf 1433647)) (node (lf 58829174317131) (lf 7969786150348663422988) (lf 58829174317131) (lf 58829174317131)) (lf 15906726117)) (node (node (lf 5972860937) (lf 125353386082400) (lf 5972860937) (lf 5972860937)) (node (lf 12550824099) (lf 1103486371437723656) (lf 12550824099) (lf 12550824099)) (node (lf 14966972619) (lf 7305676347593705472022) (lf 14966972619) (lf 14966972619)) (lf 2023635)) (node (node (lf 4362346525) (lf 131951865233436) (lf 4362346525) (lf 4362346525)) (node (lf 106115691405487) (lf 1103512761596231716) (lf 106115691405487) (lf 106115691405487)) (node (lf 4353827965996922093590) (lf 891813892429758502) (lf 4353827965996922093590) (lf 4353827965996922093590)) (lf 3211543)))) (node (node (node (node (lf 548871) (lf 3309863) (lf 548871) (lf 548871)) (node (lf 2885984291) (lf 125355869110316) (lf 2885984291) (lf 2885984291)) (node (lf 106115691389105) (lf 1103500667773452336) (lf 106115691389105) (lf 106115691389105)) (node (lf 50033349713947) (lf 8781623053369664536624) (lf 50033349713947) (lf 50033349713947))) (node (node (lf 1155085) (lf 837755296490422283) (lf 1155085) (lf 1155085)) (node (lf 1351817) (lf 112162668904506) (lf 1351817) (lf 1351817)) (node (lf 56630687948871) (lf 972878683709308936) (lf 56630687948871) (lf 56630687948871)) (lf 65427854647335)) (node (node (lf 14027202705) (lf 918839882200645643) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 1053958868151566420) (lf 16040583343) (lf 16040583343)) (node (lf 8043708269824413548682) (lf 936836688792256532) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 13503516619794991923246)) (node (node (lf 8043492070650799079562) (lf 15704342539) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 105015777091751) (lf 134700912082964) (lf 105015777091751) (lf 105015777091751)) (node (lf 132505178595529) (lf 7969876227838769135638) (lf 132505178595529) (lf 132505178595529)) (lf 17249001711))) (node (node (node (lf 1335435) (lf 3178821) (lf 1335435) (lf 1335435)) (node (lf 10773132750418740527108) (lf 918833286473154612) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5033746499) (lf 1103496271203270726) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034719) (lf 7969885257028256448574) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 112711552966797) (lf 1053936877918584843) (lf 112711552966797) (lf 112711552966797)) (node (lf 129205167038635) (lf 126456320278586) (lf 129205167038635) (lf 129205167038635)) (node (lf 40136939708425) (lf 792710503452540940) (lf 40136939708425) (lf 40136939708425)) (lf 1892581)) (node (node (lf 46732801122323) (lf 13422362635) (lf 46732801122323) (lf 46732801122323)) (node (lf 16174686383) (lf 16107044950) (lf 16174686383) (lf 16174686383)) (node (lf 114912724082829) (lf 936859778536783892) (lf 114912724082829) (lf 114912724082829)) (lf 1974385)) (node (node (lf 10537353356) (lf 7084369465202851627036) (lf 10537353356) (lf 10537353356)) (node (lf 105565532897460) (lf 134702523662358) (lf 105565532897460) (lf 105565532897460)) (node (lf 6107619411) (lf 6493992588950267789338) (lf 6107619411) (lf 6107619411)) (lf 2105537))) (node (node (node (lf 9463472261) (lf 3211601) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 8634058110177997701172) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 972852292208459784) (lf 46734412161093) (lf 46734412161093)) (lf 53332622835744)) (node (node (lf 1433745) (lf 1026919677798285323) (lf 1433745) (lf 1433745)) (node (lf 24741830492172) (lf 131954281152576) (lf 24741830492172) (lf 24741830492172)) (node (lf 119311039013061) (lf 7453160222693544607756) (lf 119311039013061) (lf 119311039013061)) (lf 131407546245291)) (node (node (lf 86871553228934) (lf 14228185172) (lf 86871553228934) (lf 86871553228934)) (node (lf 3557187619) (lf 131956697071716) (lf 3557187619) (lf 3557187619)) (node (lf 7449747535) (lf 828752501456273430) (lf 7449747535) (lf 7449747535)) (lf 141303419117745)) (node (node (lf 14966595743) (lf 10469687324) (lf 14966595743) (lf 14966595743)) (node (lf 1564735) (lf 1103500666699710496) (lf 1564735) (lf 1564735)) (node (lf 119311307530437) (lf 828759099465662500) (lf 119311307530437) (lf 119311307530437)) (lf 3195149))) (node (node (node (lf 1122313) (lf 3252619) (lf 1122313) (lf 1122313)) (node (lf 8486322024707295297670) (lf 954863183003811894) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125908377215173) (lf 7674566185375712411656) (lf 125908377215173) (lf 125908377215173)) (lf 15772442819)) (node (node (lf 5435957261) (lf 981884783653765174) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 125358016593996) (lf 7449485359) (lf 7449485359)) (node (lf 58829174300739) (lf 972878683977744396) (lf 58829174300739) (lf 58829174300739)) (lf 16175177933)) (node (node (lf 1269787) (lf 786439) (lf 1269787) (lf 1269787)) (node (lf 3557179428) (lf 1103496267042521096) (lf 3557179428) (lf 3557179428)) (node (lf 16040845519) (lf 7674638250666331865110) (lf 16040845519) (lf 16040845519)) (lf 1728691)) (node (node (lf 53330676293661) (lf 7084369473998944649260) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575607) (lf 1103486373450989606) (lf 12953575607) (lf 12953575607)) (node (lf 5973401685) (lf 999900283486847014) (lf 5973401685) (lf 5973401685)) (lf 3162395)))) (node (node (node (node (lf 286739) (lf 3244331) (lf 286739) (lf 286739)) (node (lf 12013838499) (lf 8633895980591412068404) (lf 12013838499) (lf 12013838499)) (node (lf 106115288670369) (lf 134703329247300) (lf 106115288670369) (lf 106115288670369)) (node (lf 50033282596890) (lf 909834889216999492) (lf 50033282596890) (lf 50033282596890))) (node (node (lf 80999653353768227677749252) (lf 1026906486007955484) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1515657) (lf 8486457139288823463994) (lf 1515657) (lf 1515657)) (node (lf 98531217821735768159698950) (lf 7674728314962298044424) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16577847527)) (node (node (lf 1812111379) (lf 1053947874981527616) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 8634103163766457532500) (lf 35737416605713) (lf 35737416605713)) (node (lf 8634058124478159274122) (lf 765702099425329172) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16175194343)) (node (node (lf 18143888236565) (lf 16107266160) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642742935) (lf 134701985955860) (lf 105015642742935) (lf 105015642742935)) (node (lf 132505178546321) (lf 7969885235038023893014) (lf 132505178546321) (lf 132505178546321)) (lf 17248936127))) (node (node (node (lf 1597603) (lf 3162439) (lf 1597603) (lf 1597603)) (node (lf 11611185315) (lf 8043735278220454035508) (lf 11611185315) (lf 11611185315)) (node (lf 13624713411) (lf 1103503968992739416) (lf 13624713411) (lf 13624713411)) (node (lf 12913153249393756454942) (lf 7969930296323065118788) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 7527046286980976582794) (lf 11543863340) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 6862972516324592599178) (lf 112163071557696) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933703852101) (lf 891789696731086860) (lf 48933703852101) (lf 48933703852101)) (lf 1974501)) (node (node (lf 5704425477) (lf 1080976068271767563) (lf 5704425477) (lf 5704425477)) (node (lf 16174686381) (lf 125358956118106) (lf 16174686381) (lf 16174686381)) (node (lf 114912724033677) (lf 7305604289999667413014) (lf 114912724033677) (lf 114912724033677)) (lf 62129789599792)) (node (node (lf 2214846487) (lf 8412553052910864777244) (lf 2214846487) (lf 2214846487)) (node (lf 34088820293674) (lf 1103512760656707606) (lf 34088820293674) (lf 34088820293674)) (node (lf 14295916739) (lf 936849887898239002) (lf 14295916739) (lf 14295916739)) (lf 3195139))) (node (node (node (lf 13221601413) (lf 3162463) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 1053941275965521972) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 6493929528659879837704) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7181475939)) (node (node (lf 1695883) (lf 1080962875676033076) (lf 1695883) (lf 1695883)) (node (lf 95119232770189) (lf 119860189937736) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490495625) (lf 6272586616372495335436) (lf 13490495625) (lf 13490495625)) (lf 131407411765419)) (node (node (lf 2214780949) (lf 704519) (lf 2214780949) (lf 2214780949)) (node (lf 3691405331) (lf 1103458883646619656) (lf 3691405331) (lf 3691405331)) (node (lf 6375989319) (lf 8781388851895389683734) (lf 6375989319) (lf 6375989319)) (lf 811059)) (node (node (lf 12819095703) (lf 1080949679992864796) (lf 12819095703) (lf 12819095703)) (node (lf 35738356211759) (lf 134702523777060) (lf 35738356211759) (lf 35738356211759)) (node (lf 134154915848388) (lf 7969876235535350530084) (lf 134154915848388) (lf 134154915848388)) (lf 3326221))) (node (node (node (lf 13490004101) (lf 98965106622475) (lf 13490004101) (lf 13490004101)) (node (lf 1368229) (lf 119858981978166) (lf 1368229) (lf 1368229)) (node (lf 117111747289221) (lf 7969732104954111623176) (lf 117111747289221) (lf 117111747289221)) (lf 55531981545509)) (node (node (lf 3288604689) (lf 12214919222) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 116554675699796) (lf 4228243495) (lf 4228243495)) (node (lf 99740291179273090748661770) (lf 101165136265236) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 15906480301)) (node (node (lf 85232590831888008332066826) (lf 1053967664244621323) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 101716973740197) (lf 134699569807372) (lf 101716973740197) (lf 101716973740197)) (node (lf 62128917192783) (lf 882806692101259286) (lf 62128917192783) (lf 62128917192783)) (lf 2007221)) (node (node (lf 53330676293649) (lf 102266124582956) (lf 53330676293649) (lf 53330676293649)) (node (lf 12819325111) (lf 1103503965637296166) (lf 12819325111) (lf 12819325111)) (node (lf 53332287332425) (lf 828759099868315690) (lf 53332287332425) (lf 53332287332425)) (lf 3293467)))) (node (node (node (node (lf 1138821) (lf 3211569) (lf 1138821) (lf 1138821)) (node (lf 15235113123) (lf 8412553066105004310580) (lf 15235113123) (lf 15235113123)) (node (lf 869299194036617376) (lf 134704671424600) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 120410684874907) (lf 972886383511928902) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 86321394720901) (lf 10469212167) (lf 86321394720901) (lf 86321394720901)) (node (lf 90067113590792198824411146) (lf 12482953274) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 927851487757353094) (lf 7674755336560062316552) (lf 927851487757353094) (lf 927851487757353094)) (lf 15503777959)) (node (node (lf 12013723795) (lf 918844284206678088) (lf 12013723795) (lf 12013723795)) (node (lf 11216124826914795126800) (lf 128657088397396) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 42336231399437) (lf 972874282441244692) (lf 42336231399437) (lf 42336231399437)) (lf 16040943847)) (node (node (lf 17594132414484) (lf 8633850931400998748188) (lf 17594132414484) (lf 17594132414484)) (node (lf 9076653869361651925142) (lf 134703730999316) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1080978823360118928) (lf 8781559988681230073878) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 16577716415))) (node (node (node (lf 2483101701) (lf 3293511) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436579) (lf 8855392017465150701620) (lf 125906229436579) (lf 125906229436579)) (node (lf 14161600707) (lf 828739306377019400) (lf 14161600707) (lf 14161600707)) (lf 14967070879)) (node (node (lf 385035) (lf 918833285130780683) (lf 385035) (lf 385035)) (node (lf 8633913991695749628042) (lf 116561118134336) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119310502125765) (lf 999876089398591500) (lf 119310502125765) (lf 119310502125765)) (lf 1925227)) (node (node (lf 46732801122309) (lf 116557293027412) (lf 46732801122309) (lf 46732801122309)) (node (lf 12953460881) (lf 1053967664244621408) (lf 12953460881) (lf 12953460881)) (node (lf 8707800064226900869260) (lf 6493974572352735019030) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17248952559)) (node (node (lf 4228112411) (lf 864776896133988380) (lf 4228112411) (lf 4228112411)) (node (lf 105015911276699) (lf 134702523695130) (lf 105015911276699) (lf 105015911276699)) (node (lf 981901281160872082) (lf 972878685319921696) (lf 981901281160872082) (lf 981901281160872082)) (lf 3318163))) (node (node (node (lf 73735) (lf 3318163) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 126455917625396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117111478853827) (lf 7674521149379438624776) (lf 117111478853827) (lf 117111478853827)) (lf 7181459491)) (node (node (lf 1433759) (lf 12080021515) (lf 1433759) (lf 1433759)) (node (lf 1062946280693907620) (lf 128656283091016) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14564270217) (lf 828753600296828940) (lf 14564270217) (lf 14564270217)) (lf 1071986469458493610)) (node (node (lf 5972959255) (lf 14630469639) (lf 5972959255) (lf 5972959255)) (node (lf 12148170899) (lf 1103473177297993736) (lf 12148170899) (lf 12148170899)) (node (lf 14027448519) (lf 7674593214670058078230) (lf 14027448519) (lf 14027448519)) (lf 2007267)) (node (node (lf 2214846493) (lf 8855464061865049227292) (lf 2214846493) (lf 2214846493)) (node (lf 96111964126363120197550110) (lf 1103492970386636836) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 52232641470535) (lf 7231889380094826070054) (lf 52232641470535) (lf 52232641470535)) (lf 3260687))) (node (node (node (lf 106507) (lf 125353386082315) (lf 106507) (lf 106507)) (node (lf 12416508041) (lf 8855464076158700388406) (lf 12416508041) (lf 12416508041)) (node (lf 7822338331541218279556) (lf 828755799051681800) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 6778552356)) (node (node (lf 10805715085) (lf 918836583665713163) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 14227783764) (lf 11879702695) (lf 11879702695)) (node (lf 120410416455883) (lf 738675003700232212) (lf 120410416455883) (lf 120410416455883)) (lf 62129856929871)) (node (node (lf 120407194837147) (lf 15301640203) (lf 120407194837147) (lf 120407194837147)) (node (lf 134152768102564) (lf 1103475376589717516) (lf 134152768102564) (lf 134152768102564)) (node (lf 62128917192777) (lf 1071957876451164182) (lf 62128917192777) (lf 62128917192777)) (lf 7986667575)) (node (node (lf 864779649745649808) (lf 112161729380396) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12819292319) (lf 1103486373719425066) (lf 12819292319) (lf 12819292319)) (node (lf 14564360392) (lf 7969849217236121141290) (lf 14564360392) (lf 14564360392)) (lf 3178789))))) (node (node (node (node (node (lf 90117) (lf 3211559) (lf 90117) (lf 90117)) (node (lf 105563922071696) (lf 119858310889516) (lf 105563922071696) (lf 105563922071696)) (node (lf 4362584096) (lf 1103489672657010736) (lf 4362584096) (lf 4362584096)) (node (lf 14564360392) (lf 7969876242132420296752) (lf 14564360392) (lf 14564360392))) (node (node (lf 1269899) (lf 810733698323546123) (lf 1269899) (lf 1269899)) (node (lf 1450149) (lf 105565599039546) (lf 1450149) (lf 1450149)) (node (lf 1630279) (lf 891813890416492552) (lf 1630279) (lf 1630279)) (lf 1892455)) (node (node (lf 14026940553) (lf 12483387450) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 119860995244116) (lf 16040452267) (lf 16040452267)) (node (lf 129206509461699) (lf 792721498568917012) (lf 129206509461699) (lf 129206509461699)) (lf 110620845065368920025317422)) (node (node (lf 120409073901723) (lf 1080992560946429963) (lf 120409073901723) (lf 120409073901723)) (node (lf 531458844581576742) (lf 1103496267310956556) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 101553901350691461298454544) (lf 7305793441184017317910) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 2105581))) (node (node (node (lf 1335431) (lf 3277119) (lf 1335431) (lf 1335431)) (node (lf 29140078338053) (lf 900818887963639860) (lf 29140078338053) (lf 29140078338053)) (node (lf 1597507) (lf 1103490773510832196) (lf 1597507) (lf 1597507)) (node (lf 999919527894007962) (lf 1071971072872398928) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 95118293049477) (lf 918828887084204043) (lf 95118293049477) (lf 95118293049477)) (node (lf 129204361732267) (lf 8486529196882861523002) (lf 129204361732267) (lf 129204361732267)) (node (lf 1646665) (lf 738667307118788620) (lf 1646665) (lf 1646665)) (lf 9076870067985174806694)) (node (node (lf 3556941843) (lf 1053952273028038728) (lf 3556941843) (lf 3556941843)) (node (lf 106114751783085) (lf 15301640278) (lf 106114751783085) (lf 106114751783085)) (node (lf 43985633050636) (lf 972885277557686292) (lf 43985633050636) (lf 43985633050636)) (lf 16040911055)) (node (node (lf 87971467575436) (lf 8633886960198017777692) (lf 87971467575436) (lf 87971467575436)) (node (lf 12416639157) (lf 1103469879702585366) (lf 12416639157) (lf 12416639157)) (node (lf 6107603027) (lf 8781623039076013375510) (lf 6107603027) (lf 6107603027)) (lf 140753462083774))) (node (node (node (lf 2483200005) (lf 3260747) (lf 2483200005) (lf 2483200005)) (node (lf 15369412773) (lf 981883681256456244) (lf 15369412773) (lf 15369412773)) (node (lf 1613893) (lf 855758700151996424) (lf 1613893) (lf 1613893)) (lf 53332287299617)) (node (node (lf 1187979) (lf 98965106982964) (lf 1187979) (lf 1187979)) (node (lf 26941055082509) (lf 125357211287616) (lf 26941055082509) (lf 26941055082509)) (node (lf 14564270279) (lf 828744804203675660) (lf 14564270279) (lf 14564270279)) (lf 58830449360938)) (node (node (lf 47832447049751) (lf 1053958868151468043) (lf 47832447049751) (lf 47832447049751)) (node (lf 1466419) (lf 16107044960) (lf 1466419) (lf 1466419)) (node (lf 5436465227) (lf 8191075027137100775446) (lf 5436465227) (lf 5436465227)) (lf 17248952529)) (node (node (lf 10805829787) (lf 8412670146501176623132) (lf 10805829787) (lf 10805829787)) (node (lf 104466155389082) (lf 1103490771094913056) (lf 104466155389082) (lf 104466155389082)) (node (lf 48384216547348) (lf 828753601907441700) (lf 48384216547348) (lf 48384216547348)) (lf 3293449))) (node (node (node (lf 1237127) (lf 3285391) (lf 1237127) (lf 1237127)) (node (lf 12282355879) (lf 109963377180726) (lf 12282355879) (lf 12282355879)) (node (lf 117111747322053) (lf 6493974564656153624584) (lf 117111747322053) (lf 117111747322053)) (lf 15772475619)) (node (node (lf 1140957193) (lf 954863185889493046) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 119860458373196) (lf 3288719403) (lf 3288719403)) (node (lf 50032947060803) (lf 882806691430170636) (lf 50032947060803) (lf 50032947060803)) (lf 15906726093)) (node (node (lf 5972959241) (lf 125351037239307) (lf 5972959241) (lf 5972959241)) (node (lf 12550824083) (lf 1103489669972656136) (lf 12550824083) (lf 12550824083)) (node (lf 16040714443) (lf 7969759134248457289750) (lf 16040714443) (lf 16040714443)) (lf 2023603)) (node (node (lf 6509830173) (lf 7379508371979579588652) (lf 6509830173) (lf 6509830173)) (node (lf 106115691405471) (lf 1103475378334548006) (lf 106115691405471) (lf 106115691405471)) (node (lf 1777753) (lf 909828290939273254) (lf 1777753) (lf 1777753)) (lf 3227927)))) (node (node (node (node (lf 155659) (lf 3326247) (lf 155659) (lf 155659)) (node (lf 6644080675) (lf 126455380754476) (lf 6644080675) (lf 6644080675)) (node (lf 106115691389089) (lf 1103503966308384816) (lf 106115691389089) (lf 106115691389089)) (node (lf 51683154083914) (lf 936853188446388286) (lf 51683154083914) (lf 51683154083914))) (node (node (lf 42333143965709) (lf 954848891969896476) (lf 42333143965709) (lf 42333143965709)) (node (lf 12416589961) (lf 954865381355978810) (lf 12416589961) (lf 12416589961)) (node (lf 98530627489893313900199942) (lf 1071957875511640072) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 531485236082262086)) (node (node (lf 7674638256168252833928) (lf 981890280943468608) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8781505959783715651750) (lf 1080980466318442580) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8634004080183119200394) (lf 972865486348091412) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 16175194347)) (node (node (lf 8043618172539944263818) (lf 15704612970) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105015777091735) (lf 134701180551188) (lf 105015777091735) (lf 105015777091735)) (node (lf 132505178579145) (lf 8781532967083465801750) (lf 132505178579145) (lf 132505178579145)) (lf 17249001695))) (node (node (node (lf 1597579) (lf 3195205) (lf 1597579) (lf 1597579)) (node (lf 10773348927599370608674) (lf 8412634130898297126964) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 5570650179) (lf 1103500669249847366) (lf 5570650179) (lf 5570650179)) (node (lf 53332690001999) (lf 7969930293024530235454) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 6346382602072256233604) (lf 1080958476085461003) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 102816082649251) (lf 128655343566906) (lf 102816082649251) (lf 102816082649251)) (node (lf 48933703852103) (lf 101164465160204) (lf 48933703852103) (lf 48933703852103)) (lf 1974503)) (node (node (lf 3557007381) (lf 13422911560) (lf 3557007381) (lf 3557007381)) (node (lf 132504104607919) (lf 14630518874) (lf 132504104607919) (lf 132504104607919)) (node (lf 130305886871749) (lf 972891874627551252) (lf 130305886871749) (lf 130305886871749)) (lf 62129856716849)) (node (node (lf 10738704524) (lf 8633895967397272535068) (lf 10738704524) (lf 10738704524)) (node (lf 1531963) (lf 1103496267982045206) (lf 1531963) (lf 1531963)) (node (lf 5839151171) (lf 828753601236353050) (lf 5839151171) (lf 5839151171)) (lf 17248952513))) (node (node (node (lf 11074084997) (lf 3244369) (lf 11074084997) (lf 11074084997)) (node (lf 125905692565637) (lf 8855419039062914973748) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505183301) (lf 999873890375335944) (lf 55530505183301) (lf 55530505183301)) (lf 53332220182560)) (node (node (lf 1695889) (lf 1035926879402246196) (lf 1695889) (lf 1695889)) (node (lf 26391299260428) (lf 112163608428616) (lf 26391299260428) (lf 26391299260428)) (node (lf 14027399365) (lf 7674521151578461880332) (lf 14027399365) (lf 14027399365)) (lf 130307900137643)) (node (node (lf 100065692762246) (lf 14227767307) (lf 100065692762246) (lf 100065692762246)) (node (lf 3557187603) (lf 128658296356966) (lf 3557187603) (lf 3557187603)) (node (lf 5302214727) (lf 7305649325995941199894) (lf 5302214727) (lf 5302214727)) (lf 9445818464107209818288)) (node (node (lf 10671579287) (lf 8634058096983858167836) (lf 10671579287) (lf 10671579287)) (node (lf 35738356244535) (lf 1103473179177041956) (lf 35738356244535) (lf 35738356244535)) (node (lf 1098997070630109380) (lf 7969786163542802956324) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3244301))) (node (node (node (lf 4899020805) (lf 3187075) (lf 4899020805) (lf 4899020805)) (node (lf 11879637157) (lf 8634031089679745056822) (lf 11879637157) (lf 11879637157)) (node (lf 117111478853765) (lf 7969714090555602108424) (lf 117111478853765) (lf 117111478853765)) (lf 15772442787)) (node (node (lf 2214731785) (lf 100064618610742) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 126457528238156) (lf 3154468903) (lf 3154468903)) (node (lf 58829979639883) (lf 7969876222341210996748) (lf 58829979639883) (lf 58829979639883)) (lf 16175177901)) (node (node (lf 50031738724379) (lf 1106016) (lf 50031738724379) (lf 50031738724379)) (node (lf 3557179412) (lf 1103500665089097736) (lf 3557179412) (lf 3557179412)) (node (lf 8781650092566125297862) (lf 7969786155846221561878) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1108019663920054450)) (node (node (lf 4362346513) (lf 7379517379178834346028) (lf 4362346513) (lf 4362346513)) (node (lf 12953575599) (lf 1103492970520854566) (lf 12953575599) (lf 12953575599)) (node (lf 53332287348809) (lf 1071957877524906022) (lf 53332287348809) (lf 53332287348809)) (lf 3195163)))) (node (node (node (node (lf 548899) (lf 3260715) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 100067638165556) (lf 15235063971) (lf 15235063971)) (node (lf 141300197695665) (lf 134703463465030) (lf 141300197695665) (lf 141300197695665)) (node (lf 122610245066955) (lf 936856486981271620) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 81000833945388945089052676) (lf 1026906483658555403) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 828759099600830600) (lf 8634031091878768312378) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 113812943986883) (lf 7969876220142187741192) (lf 113812943986883) (lf 113812943986883)) (lf 16040911047)) (node (node (lf 5570207763) (lf 12886007872) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446957) (lf 8855464092651374805076) (lf 62126769446957) (lf 62126769446957)) (node (lf 1679437) (lf 792723697592205332) (lf 1679437) (lf 1679437)) (lf 132507192058031)) (node (node (lf 18143888236557) (lf 6641602571436743295004) (lf 18143888236557) (lf 18143888236557)) (node (lf 135802505322647) (lf 16443179028) (lf 135802505322647) (lf 135802505322647)) (node (lf 1080978823360118984) (lf 8191246163922941165590) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17248805055))) (node (node (node (lf 7158066364012550996100) (lf 3211591) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12148056227) (lf 8412670159695316156468) (lf 12148056227) (lf 12148056227)) (node (lf 14161584323) (lf 1103512765085892696) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393488019486) (lf 7969930297422576746566) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 7527046286980775231620) (lf 819754097288069172) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 8633859947400709554314) (lf 954868680561950784) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535120437257) (lf 909804095509004300) (lf 44535120437257) (lf 44535120437257)) (lf 1876169)) (node (node (lf 5704687637) (lf 13691314252) (lf 5704687637) (lf 5704687637)) (node (lf 106114751766673) (lf 126458467762266) (lf 106114751766673) (lf 106114751766673)) (node (lf 130305886822541) (lf 8781343815899115896854) (lf 130305886822541) (lf 130305886822541)) (lf 7583957040)) (node (node (lf 4228128799) (lf 8633913981795782049820) (lf 4228128799) (lf 4228128799)) (node (lf 34088820293658) (lf 1103472078994309146) (lf 34088820293658) (lf 34088820293658)) (node (lf 14295916691) (lf 7674701303260138422298) (lf 14295916691) (lf 14295916691)) (lf 3227907))) (node (node (node (lf 13221798021) (lf 3211615) (lf 13221798021) (lf 13221798021)) (node (lf 56628540137507) (lf 1080962874132398132) (lf 56628540137507) (lf 56628540137507)) (node (lf 97926681079912863791333380) (lf 828744803935240200) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6778806339)) (node (node (lf 1302663) (lf 1080962874132037643) (lf 1302663) (lf 1302663)) (node (lf 130304007577741) (lf 13422559304) (lf 130304007577741) (lf 130304007577741)) (node (lf 14564335817) (lf 828747003226963980) (lf 14564335817) (lf 14564335817)) (lf 129207851638955)) (node (node (lf 1543675913) (lf 1106006) (lf 1543675913) (lf 1543675913)) (node (lf 12282405043) (lf 134699301371912) (lf 12282405043) (lf 12282405043)) (node (lf 7449731143) (lf 828753600967917590) (lf 7449731143) (lf 7449731143)) (lf 679987)) (node (node (lf 14966579351) (lf 10469769244) (lf 14966579351) (lf 14966579351)) (node (lf 35738356211743) (lf 1103486373316771876) (lf 35738356211743) (lf 35738356211743)) (node (lf 52232775721031) (lf 7969885242734605287460) (lf 52232775721031) (lf 52232775721031)) (lf 3162383))) (node (node (node (lf 13490069641) (lf 109960223064075) (lf 13490069641) (lf 13490069641)) (node (lf 12416589991) (lf 1053942375477149750) (lf 12416589991) (lf 12416589991)) (node (lf 125907840311429) (lf 828753600028393480) (lf 125907840311429) (lf 125907840311429)) (lf 6778798148)) (node (node (lf 5436088337) (lf 12214255627) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 1035944469373567060) (lf 7449468967) (lf 7449468967)) (node (lf 99740291233317385855918090) (lf 855766396733407252) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 8855504637150434525356)) (node (node (lf 85232590957989897410068490) (lf 1080989262411497483) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1098979476296319140) (lf 1103469879031496716) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53331750395977) (lf 891813891356016662) (lf 53331750395977) (lf 53331750395977)) (lf 2023543)) (node (node (lf 87046201075363972919820304) (lf 105564659515436) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12819325103) (lf 1103512761730449446) (lf 12819325103) (lf 12819325103)) (node (lf 6510288981) (lf 7969786166841337839658) (lf 6510288981) (lf 6510288981)) (lf 3326235)))) (node (node (node (node (lf 1204357) (lf 3244337) (lf 1204357) (lf 1204357)) (node (lf 8338730055520019054755) (lf 8633913994989921583156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1153027620231119024) (lf 134705074077790) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 122060489244874) (lf 936859785516154954) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 112709673787525) (lf 10470088732) (lf 112709673787525) (lf 112709673787525)) (node (lf 90068884478223274941366282) (lf 8634058113476532584506) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8486430125394151096454) (lf 7969930263337716285448) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 131407143526599)) (node (node (lf 14161207443) (lf 954873081225707592) (lf 14161207443) (lf 14161207443)) (node (lf 91882494649641645491191824) (lf 131955623329876) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 44535388872717) (lf 104465953177620) (lf 44535388872717) (lf 44535388872717)) (lf 131407411994831)) (node (node (lf 17594132414476) (lf 94568469331996) (lf 17594132414476) (lf 17594132414476)) (node (lf 9076626847213796245654) (lf 134704133701652) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1080978823360086160) (lf 7969930271034297679894) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 16040845503))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 12148121765) (lf 116560312827956) (lf 12148121765) (lf 12148121765)) (node (lf 15235342531) (lf 7674476113383164837896) (lf 15235342531) (lf 15235342531)) (lf 122610177917086)) (node (node (lf 385031) (lf 918833289358835764) (lf 385031) (lf 385031)) (node (lf 1417261) (lf 12885606464) (lf 1417261) (lf 1417261)) (node (lf 13490512069) (lf 1071933684510261260) (lf 13490512069) (lf 13490512069)) (lf 61030076604459)) (node (node (lf 83418980840616371454885892) (lf 1026937272333533268) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16174817457) (lf 15301640288) (lf 16174817457) (lf 16174817457)) (node (lf 1062963875027697804) (lf 828750302432985110) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 16175194321)) (node (node (lf 6375596059) (lf 8855301932278463594524) (lf 6375596059) (lf 6375596059)) (node (lf 105015911211163) (lf 1103472079396962336) (lf 105015911211163) (lf 105015911211163)) (node (lf 1744981) (lf 7969876233336327274528) (lf 1744981) (lf 1744981)) (lf 3350935))) (node (node (node (lf 188423) (lf 3342687) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 128654940913716) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 125907571876035) (lf 7969669054559328321544) (lf 125907571876035) (lf 125907571876035)) (lf 15504023779)) (node (node (lf 1695903) (lf 12080734260) (lf 1695903) (lf 1695903)) (node (lf 1062946280693907596) (lf 131954818023496) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7969930299079227113608) (lf 828755799320117260) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1062978719843958954)) (node (node (lf 5972877321) (lf 14630838362) (lf 5972877321) (lf 5972877321)) (node (lf 12550856883) (lf 1103475376321282056) (lf 12550856883) (lf 12550856883)) (node (lf 14966989007) (lf 7969741119849947774998) (lf 14966989007) (lf 14966989007)) (lf 2007251)) (node (node (lf 35736342749213) (lf 125354795368476) (lf 35736342749213) (lf 35736342749213)) (node (lf 11732417495893935505438) (lf 1103496268921569316) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 52232641372183) (lf 828759099599880230) (lf 52232641372183) (lf 52232641372183)) (lf 3293455))) (node (node (node (lf 221195) (lf 128651921014795) (lf 221195) (lf 221195)) (node (lf 1515687) (lf 125356540198966) (lf 1515687) (lf 1515687)) (node (lf 8412634141899923931268) (lf 828759097586614280) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 125909316706469)) (node (node (lf 11879456909) (lf 954865381221548043) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 981901273442500692) (lf 12819243183) (lf 12819243183)) (node (lf 129206509478091) (lf 765696601867108372) (lf 129206509478091) (lf 129206509478091)) (lf 62129856929839)) (node (node (lf 102814874558611) (lf 15301959780) (lf 102814874558611) (lf 102814874558611)) (node (lf 1499191) (lf 1103478675124649996) (lf 1499191) (lf 1499191)) (node (lf 62128917192721) (lf 7305766419586253045782) (lf 62128917192721) (lf 62128917192721)) (lf 2023655)) (node (node (lf 88521290514576) (lf 954857685445673004) (lf 88521290514576) (lf 88521290514576)) (node (lf 7084410014100092207262) (lf 1103500667370799146) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14564360392) (lf 7305793452179133595690) (lf 14564360392) (lf 14564360392)) (lf 3195173))))) (node (node (node (node (node (lf 286725) (lf 3227943) (lf 286725) (lf 286725)) (node (lf 1335331) (lf 1053936877919010860) (lf 1335331) (lf 1335331)) (node (lf 35738289045536) (lf 1103490772168654896) (lf 35738289045536) (lf 35738289045536)) (node (lf 1794139) (lf 7969885249331675054128) (lf 1794139) (lf 1794139))) (node (node (lf 1400971) (lf 810733704162213916) (lf 1400971) (lf 1400971)) (node (lf 12416491657) (lf 7822320309438543102010) (lf 12416491657) (lf 12416491657)) (node (lf 56630687899719) (lf 909828288926007304) (lf 56630687899719) (lf 56630687899719)) (lf 56631493189671)) (node (node (lf 11879587985) (lf 900825487650652224) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 1026937269984690260) (lf 12819226791) (lf 12819226791)) (node (lf 129207314800843) (lf 101165807435796) (lf 129207314800843) (lf 129207314800843)) (lf 13503521126143666798638)) (node (node (lf 120409073868947) (lf 15704342535) (lf 120409073868947) (lf 120409073868947)) (node (lf 531458844581576726) (lf 1103500665357533196) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 114912858317001) (lf 7453367393773962166294) (lf 114912858317001) (lf 114912858317001)) (lf 2007277))) (node (node (node (lf 1597575) (lf 3309887) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 8855337974269622157364) (lf 55528894341157) (lf 55528894341157)) (node (lf 4765294659) (lf 1103496271069052996) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 999917876880851032) (lf 1826911) (lf 1826911))) (node (node (lf 112710479093893) (lf 94564442800139) (lf 112710479093893) (lf 112710479093893)) (node (lf 102815948431523) (lf 8855464078357723643962) (lf 102815948431523) (lf 102815948431523)) (node (lf 44535120453701) (lf 747674506507747340) (lf 44535120453701) (lf 44535120453701)) (lf 16175128805)) (node (node (lf 5704425491) (lf 13422362631) (lf 5704425491) (lf 5704425491)) (node (lf 132503030849709) (lf 15435874390) (lf 132503030849709) (lf 132503030849709)) (node (lf 114912724082885) (lf 936857579513495572) (lf 114912724082885) (lf 114912724082885)) (lf 16040911023)) (node (node (lf 10738704538) (lf 8855247889082935050268) (lf 10738704538) (lf 10738704538)) (node (lf 12953526455) (lf 1103475377260806166) (lf 12953526455) (lf 12953526455)) (node (lf 5704933443) (lf 828750302701420570) (lf 5704933443) (lf 5704933443)) (lf 135255903944894))) (node (node (node (lf 4630683653) (lf 3342667) (lf 4630683653) (lf 4630683653)) (node (lf 15369281669) (lf 8412697181293080428596) (lf 15369281669) (lf 15369281669)) (node (lf 46734412128323) (lf 891787497707831304) (lf 46734412128323) (lf 46734412128323)) (lf 53332622901328)) (node (node (lf 1187975) (lf 98962489376779) (lf 1187975) (lf 1187975)) (node (lf 26391299309604) (lf 126456722931776) (lf 26391299309604) (lf 26391299309604)) (node (lf 119310502125705) (lf 7231799293808627335180) (lf 119310502125705) (lf 119310502125705)) (lf 495454789460115498)) (node (node (lf 84023517546408279781031942) (lf 1080980467862077524) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691421747) (lf 126459138850916) (lf 3691421747) (lf 3691421747)) (node (lf 5436465223) (lf 6272631657866327261206) (lf 5436465223) (lf 5436465223)) (lf 17248952497)) (node (node (lf 10805829783) (lf 8634031075386093895708) (lf 10805829783) (lf 10805829783)) (node (lf 102816283967642) (lf 1103492970118201376) (lf 102816283967642) (lf 102816283967642)) (node (lf 46734747664404) (lf 828755800930730020) (lf 46734747664404) (lf 46734747664404)) (lf 3326217))) (node (node (node (lf 1368199) (lf 3309935) (lf 1368199) (lf 1368199)) (node (lf 15503581351) (lf 8412634131997808754742) (lf 15503581351) (lf 15503581351)) (node (lf 125907840344261) (lf 828750301493461000) (lf 125907840344261) (lf 125907840344261)) (lf 15504007363)) (node (node (lf 2214731789) (lf 100064886964278) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 1026932871938179148) (lf 3288719399) (lf 3288719399)) (node (lf 58829040083011) (lf 909828289194442764) (lf 58829040083011) (lf 58829040083011)) (lf 15906726061)) (node (node (lf 48380659286036) (lf 128651921014880) (lf 48380659286036) (lf 48380659286036)) (node (lf 6863008549520194945170) (lf 1103490769484300296) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14966972615) (lf 828759098526138390) (lf 14966972615) (lf 14966972615)) (lf 1859795)) (node (node (lf 35736342732817) (lf 7822230229749414133804) (lf 35736342732817) (lf 35736342732817)) (node (lf 12953575611) (lf 1103478676869480486) (lf 12953575611) (lf 12953575611)) (node (lf 53332287348821) (lf 936849888703545382) (lf 53332287348821) (lf 53332287348821)) (lf 3277079)))) (node (node (node (node (lf 286731) (lf 3162411) (lf 286731) (lf 286731)) (node (lf 2886000675) (lf 128654404042796) (lf 2886000675) (lf 2886000675)) (node (lf 106115691323553) (lf 1103512762401538096) (lf 106115691323553) (lf 106115691323553)) (node (lf 51683154083866) (lf 972881985465417790) (lf 51683154083866) (lf 51683154083866))) (node (node (lf 42333143932933) (lf 954848892238331932) (lf 42333143932933) (lf 42333143932933)) (node (lf 1515697) (lf 954865382027067450) (lf 1515697) (lf 1515697)) (node (lf 98531217785703672605851654) (lf 7969849198544423469064) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16040911075)) (node (node (lf 1204243) (lf 1026926277217255488) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 14227865684) (lf 1450033) (lf 1450033)) (node (lf 8634058124478226456714) (lf 999887084514967572) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 132507192090831)) (node (node (lf 8043618172539877081226) (lf 16107233392) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 101717107859607) (lf 134701314785300) (lf 101717107859607) (lf 101717107859607)) (node (lf 114912724066449) (lf 7453376400973216923670) (lf 114912724066449) (lf 114912724066449)) (lf 17249001663))) (node (node (node (lf 1335443) (lf 3227973) (lf 1335443) (lf 1335443)) (node (lf 10773348923200854310916) (lf 8855355988668131672116) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 6644392003) (lf 1103500669518282826) (lf 6644392003) (lf 6644392003)) (node (lf 53332690001951) (lf 7674737355146901635140) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 7526974222789667537028) (lf 11543830572) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 129205167055019) (lf 131953878499386) (lf 129205167055019) (lf 129205167055019)) (node (lf 44535120453641) (lf 855760899175251980) (lf 44535120453641) (lf 44535120453641)) (lf 1892553)) (node (node (lf 5704491029) (lf 1026932871938015243) (lf 5704491029) (lf 5704491029)) (node (lf 12953460909) (lf 8486529214475047567450) (lf 12953460909) (lf 12953460909)) (node (lf 112713566560397) (lf 999917870841004052) (lf 112713566560397) (lf 112713566560397)) (lf 7584202832)) (node (node (lf 1302559) (lf 100066027552796) (lf 1302559) (lf 1302559)) (node (lf 34638576050203) (lf 1103500666028621846) (lf 34638576050203) (lf 34638576050203)) (node (lf 5839151123) (lf 6494019610548032061466) (lf 5839151123) (lf 5839151123)) (lf 3162371))) (node (node (node (lf 13221568645) (lf 3293521) (lf 13221568645) (lf 13221568645)) (node (lf 125906229436549) (lf 119858847760436) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042054213) (lf 5903633718300100444168) (lf 55531042054213) (lf 55531042054213)) (lf 1859683)) (node (node (lf 1302667) (lf 1053941277911760948) (lf 1302667) (lf 1302667)) (node (lf 97318390292645) (lf 116561655005256) (lf 97318390292645) (lf 97318390292645)) (node (lf 14564270277) (lf 7969669056758351577100) (lf 14564270277) (lf 14564270277)) (lf 131407411962059)) (node (node (lf 100066162565254) (lf 14228217940) (lf 100066162565254) (lf 100066162565254)) (node (lf 3959873587) (lf 131956831289446) (lf 3959873587) (lf 3959873587)) (node (lf 6375989323) (lf 7674584207470803320854) (lf 6375989323) (lf 6375989323)) (lf 974947)) (node (node (lf 12819095707) (lf 119857237147676) (lf 12819095707) (lf 12819095707)) (node (lf 35738356244527) (lf 1103475378200330276) (lf 35738356244527) (lf 35738356244527)) (node (lf 134154915848402) (lf 972878685588357156) (lf 134154915848402) (lf 134154915848402)) (lf 3260685))) (node (node (node (lf 4899086345) (lf 3219847) (lf 4899086345) (lf 4899086345)) (node (lf 12416508069) (lf 116560447045686) (lf 12416508069) (lf 12416508069)) (node (lf 125907571875973) (lf 8191075019440519381000) (lf 125907571875973) (lf 125907571875973)) (lf 8634112179769926238370)) (node (node (lf 3288473609) (lf 100064887046198) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 128656551526476) (lf 4228243499) (lf 4228243499)) (node (lf 58829979607107) (lf 720658405899026452) (lf 58829979607107) (lf 58829979607107)) (lf 15906676941)) (node (node (lf 50031738740763) (lf 786443) (lf 50031738740763) (lf 50031738740763)) (node (lf 29140413874196) (lf 1103503963624030216) (lf 29140413874196) (lf 29140413874196)) (node (lf 1712209) (lf 8781442895090918227990) (lf 1712209) (lf 1712209)) (lf 2007269)) (node (node (lf 6509830161) (lf 8412535047308448284716) (lf 6509830161) (lf 6509830161)) (node (lf 12953575583) (lf 1103496269055787046) (lf 12953575583) (lf 12953575583)) (node (lf 6510288983) (lf 7969885243834116915238) (lf 6510288983) (lf 6510288983)) (lf 3244315)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309867) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 7822257255745224917044) (lf 11476983971) (lf 11476983971)) (node (lf 141300197695649) (lf 134703731900490) (lf 141300197695649) (lf 141300197695649)) (node (lf 122610245066907) (lf 972885284000301124) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 81000834017446539126980612) (lf 1053928083772227612) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1400875) (lf 8855392020763685584954) (lf 1400875) (lf 1400875)) (node (lf 127007486189767) (lf 7674737322161552801800) (lf 127007486189767) (lf 127007486189767)) (lf 16040911015)) (node (node (lf 1812127763) (lf 12885426187) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 125358553464916) (lf 62126769446929) (lf 62126769446929)) (node (lf 44535388921925) (lf 101166210138132) (lf 44535388921925) (lf 44535388921925)) (lf 16175194319)) (node (node (lf 15944730714125) (lf 7379472334386467536924) (lf 15944730714125) (lf 15944730714125)) (node (lf 7010591510958326464662) (lf 134702925594644) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 941365585509941392) (lf 8781541974282720559126) (lf 941365585509941392) (lf 941365585509941392)) (lf 16577847519))) (node (node (node (lf 872488965) (lf 3227975) (lf 872488965) (lf 872488965)) (node (lf 15369281699) (lf 8486457135990288580660) (lf 15369281699) (lf 15369281699)) (node (lf 15235326147) (lf 1103512765488545886) (lf 15235326147) (lf 15235326147)) (node (lf 12913148743045081579550) (lf 8191327255104513048646) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 253969) (lf 864790093561856052) (lf 253969) (lf 253969)) (node (lf 8633913991695816810634) (lf 8412670166292385923136) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933166948361) (lf 936825693675880460) (lf 48933166948361) (lf 48933166948361)) (lf 1974473)) (node (node (lf 29139004465157) (lf 13690830859) (lf 29139004465157) (lf 29139004465157)) (node (lf 132504104607917) (lf 128657491050586) (lf 132504104607917) (lf 132504104607917)) (node (lf 1062963875027697860) (lf 6051252714582900473878) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 16175194349)) (node (node (lf 6375612447) (lf 102265050841116) (lf 6375612447) (lf 6375612447)) (node (lf 32438948806682) (lf 1103473178505953306) (lf 32438948806682) (lf 32438948806682)) (node (lf 14698569923) (lf 828753601639006240) (lf 14698569923) (lf 14698569923)) (lf 3260675))) (node (node (node (lf 882795696314450053) (lf 3244383) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 56628540203047) (lf 12080382004) (lf 56628540203047) (lf 56628540203047)) (node (lf 97926681115941660810297348) (lf 7010438362724686807048) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7181492323)) (node (node (lf 1433735) (lf 12080021511) (lf 1433735) (lf 1433735)) (node (lf 130303739076749) (lf 125357748158536) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311039013001) (lf 828752500785184780) (lf 119311039013001) (lf 119311039013001)) (lf 1071986469458690250)) (node (node (lf 5972877333) (lf 704523) (lf 5972877333) (lf 5972877333)) (node (lf 12550840499) (lf 1103469878763061256) (lf 12550840499) (lf 12550840499)) (node (lf 7449862223) (lf 7010510428015306260502) (lf 7449862223) (lf 7449862223)) (lf 64877763379250)) (node (node (lf 14966841503) (lf 8486529180390187106332) (lf 14966841503) (lf 14966841503)) (node (lf 34638576148527) (lf 1103489671851704356) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232775720983) (lf 7969930278730879074340) (lf 52232775720983) (lf 52232775720983)) (lf 3211535))) (node (node (node (lf 900799099506311300) (lf 112159246352395) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879637129) (lf 12214599734) (lf 11879637129) (lf 11879637129)) (node (lf 125908377182341) (lf 7969741112153366380552) (lf 125908377182341) (lf 125908377182341)) (lf 6778798116)) (node (node (lf 5436219409) (lf 12214951990) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 1053958868151484500) (lf 7449600047) (lf 7449600047)) (node (lf 99740291233316286277107722) (lf 936831191234035732) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (lf 1957999)) (node (node (lf 87421711769747) (lf 15301640199) (lf 87421711769747) (lf 87421711769747)) (node (lf 134152768102578) (lf 1103472078054785036) (lf 134152768102578) (lf 134152768102578)) (node (lf 62127843418185) (lf 936849887629803542) (lf 62127843418185) (lf 62127843418185)) (lf 7986798679)) (node (node (lf 106113677910173) (lf 900814489246040108) (lf 106113677910173) (lf 106113677910173)) (node (lf 12819325087) (lf 1103478677137915946) (lf 12819325087) (lf 12819325087)) (node (lf 5973385289) (lf 936849888971980842) (lf 5973385289) (lf 5973385289)) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3260721) (lf 1335429) (lf 1335429)) (node (lf 1351717) (lf 102266661453876) (lf 1351717) (lf 1351717)) (node (lf 1153027620231119008) (lf 134706147819630) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 122060489244826) (lf 972888582535184458) (lf 122060489244826) (lf 122060489244826))) (node (node (lf 95118293082253) (lf 10469212171) (lf 95118293082253) (lf 95118293082253)) (node (lf 90068884532267569981440010) (lf 119859250413626) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1035937878814244998) (lf 675616911396077580) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 131407143526567)) (node (node (lf 12013756563) (lf 109960223178824) (lf 12013756563) (lf 12013756563)) (node (lf 11216124835161333678096) (lf 14630469718) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 43985633099844) (lf 107764488110100) (lf 43985633099844) (lf 43985633099844)) (lf 131407411994799)) (node (node (lf 15944663597068) (lf 7822230220953321111580) (lf 15944663597068) (lf 15944663597068)) (node (lf 9076653869361651826838) (lf 134704670638100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1080978823225868432) (lf 8191291199919214952470) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 140753999085790))) (node (node (node (lf 1409392645) (lf 3162443) (lf 1409392645) (lf 1409392645)) (node (lf 11611185285) (lf 1026919677798563892) (lf 11611185285) (lf 11611185285)) (node (lf 14161633475) (lf 720650709317615624) (lf 14161633475) (lf 14161633475)) (lf 53332690018385)) (node (node (lf 647199) (lf 954862086109429812) (lf 647199) (lf 647199)) (node (lf 26941055131685) (lf 119859653066816) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 6051207673089068548108) (lf 110514274869385) (lf 110514274869385)) (lf 60480320979018)) (node (node (lf 3691241495) (lf 1026937269984591883) (lf 3691241495) (lf 3691241495)) (node (lf 16174686353) (lf 1053968763756265568) (lf 16174686353) (lf 16174686353)) (node (lf 1062962225558880396) (lf 7305631311597431685142) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 141303419363505)) (node (node (lf 4228112407) (lf 105563585773596) (lf 4228112407) (lf 4228112407)) (node (lf 102816351084699) (lf 1103473178908606496) (lf 102816351084699) (lf 102816351084699)) (node (lf 46734814781461) (lf 7674737335355692335136) (lf 46734814781461) (lf 46734814781461)) (lf 3178761))) (node (node (node (lf 319495) (lf 3162479) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 131953475846196) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 117111747289283) (lf 8191029983444245594120) (lf 117111747289283) (lf 117111747289283)) (lf 15772459235)) (node (node (lf 1695919) (lf 837769595309211702) (lf 1695919) (lf 1695919)) (node (lf 1062944631225090188) (lf 954875277631717452) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 7969759128750899150860) (lf 1663051) (lf 1663051)) (lf 1071985919098699946)) (node (node (lf 2214764553) (lf 14630469643) (lf 2214764553) (lf 2214764553)) (node (lf 12282388643) (lf 1103478674856214536) (lf 12282388643) (lf 12282388643)) (node (lf 16040730831) (lf 8781397859094644441110) (lf 16040730831) (lf 16040730831)) (lf 2007219)) (node (node (lf 4362346527) (lf 126454307012636) (lf 4362346527) (lf 4362346527)) (node (lf 11732412989545260630046) (lf 1103500666968145956) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 4353854988144777773126) (lf 855785095410728998) (lf 4353854988144777773126) (lf 4353854988144777773126)) (lf 3326223))) (node (node (node (lf 352267) (lf 1138695) (lf 352267) (lf 352267)) (node (lf 1368201) (lf 126456051843126) (lf 1368201) (lf 1368201)) (node (lf 8412670170696942895236) (lf 7969786148149640167432) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 15906676933)) (node (node (lf 14026940557) (lf 1026922976333217803) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 8486484175180238897236) (lf 16040468655) (lf 16040468655)) (node (lf 120410282221763) (lf 792718200033984532) (lf 120410282221763) (lf 120410282221763)) (lf 62129856897103)) (node (node (lf 120407060603027) (lf 15436144742) (lf 120407060603027) (lf 120407060603027)) (node (lf 34638307680295) (lf 134702523580428) (lf 34638307680295) (lf 34638307680295)) (node (lf 101553310987325458780586000) (lf 7674701301061115166742) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023607)) (node (node (lf 105563922088092) (lf 8634031084182186917932) (lf 105563922088092) (lf 105563922088092)) (node (lf 1581121) (lf 1103503965905731626) (lf 1581121) (lf 1581121)) (node (lf 1777876) (lf 8781532978078582079530) (lf 1777876) (lf 1777876)) (lf 3227941))))) (node (node (node (node (node (lf 548869) (lf 3260711) (lf 548869) (lf 548869)) (node (lf 2617548835) (lf 11543511084) (lf 2617548835) (lf 2617548835)) (node (lf 4362469408) (lf 1103496269726875696) (lf 4362469408) (lf 4362469408)) (node (lf 52232909840411) (lf 7969930285327948841008) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1663115) (lf 819740903416971292) (lf 1663115) (lf 1663115)) (node (lf 1515685) (lf 109963645616186) (lf 1515685) (lf 1515685)) (node (lf 56630687883331) (lf 936849886690279432) (lf 56630687883331) (lf 56630687883331)) (lf 61029808136231)) (node (node (lf 14027071633) (lf 900825483422728203) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 1035944469373648980) (lf 16040452263) (lf 16040452263)) (node (lf 129207314768067) (lf 891800691847462932) (lf 129207314768067) (lf 129207314768067)) (lf 13503521126143398363182)) (node (node (lf 6862900449933387776138) (lf 15704580202) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 531454995955236886) (lf 1103503963892465676) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 132505178595533) (lf 7674728322658879438870) (lf 132505178595533) (lf 132505178595533)) (lf 17181868268))) (node (node (node (lf 1204363) (lf 3350935) (lf 1204363) (lf 1204363)) (node (lf 55528894275589) (lf 109963242962996) (lf 55528894275589) (lf 55528894275589)) (node (lf 5033730115) (lf 1103500669115629636) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 1071975470918910040) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 112711552835717) (lf 1026915279751708683) (lf 112711552835717) (lf 112711552835717)) (node (lf 129204227498147) (lf 125356808634426) (lf 129204227498147) (lf 129204227498147)) (node (lf 48933166964805) (lf 765688905285664780) (lf 48933166964805) (lf 48933166964805)) (lf 15504023753)) (node (node (lf 29139004465171) (lf 13422878792) (lf 29139004465171) (lf 29139004465171)) (node (lf 12953460911) (lf 15704342614) (lf 12953460911) (lf 12953460911)) (node (lf 130306155323595) (lf 972886377069330452) (lf 130306155323595) (lf 130306155323595)) (lf 8855513644349823500462)) (node (node (lf 87971467575436) (lf 98966515908636) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953526453) (lf 1103478675795738646) (lf 12953526453) (lf 12953526453)) (node (lf 5704933395) (lf 6272631660065350516762) (lf 5704933395) (lf 5704933395)) (lf 2105585))) (node (node (node (lf 4630814725) (lf 3178833) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 8486484157588052852788) (lf 99517413499013) (lf 99517413499013)) (node (lf 55530505150531) (lf 936823494652624904) (lf 55530505150531) (lf 55530505150531)) (lf 53332622901280)) (node (node (lf 1302673) (lf 1026919680147488820) (lf 1302673) (lf 1302673)) (node (lf 26391299309580) (lf 128655746220096) (lf 26391299309580) (lf 26391299309580)) (node (lf 13490512009) (lf 7305586270103599759372) (lf 13490512009) (lf 13490512009)) (lf 131407546245323)) (node (node (lf 819742003734659206) (lf 14227767303) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3959857203) (lf 128658162139236) (lf 3959857203) (lf 3959857203)) (node (lf 6376005711) (lf 6493992586751244533782) (lf 6376005711) (lf 6376005711)) (lf 16174948529)) (node (node (lf 12819112095) (lf 116558702215196) (lf 12819112095) (lf 12819112095)) (node (lf 855786745484361882) (lf 1103496268653133856) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 48384216432660) (lf 7969759141945038684196) (lf 48384216432660) (lf 48384216432660)) (lf 3178765))) (node (node (node (lf 1630343) (lf 3342703) (lf 1630343) (lf 1630343)) (node (lf 15503646887) (lf 112162400469046) (lf 15503646887) (lf 15503646887)) (node (lf 112713432342661) (lf 7305631303900850290696) (lf 112713432342661) (lf 112713432342661)) (lf 15504007331)) (node (node (lf 3288473613) (lf 981884783385329718) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 13690994764) (lf 4228259887) (lf 4228259887)) (node (lf 58829979623499) (lf 936849886958714892) (lf 58829979623499) (lf 58829979623499)) (lf 16175177957)) (node (node (lf 48380659286024) (lf 128649974775819) (lf 48380659286024) (lf 48380659286024)) (node (lf 1482805) (lf 1103492968507588616) (lf 1482805) (lf 1482805)) (node (lf 16040714439) (lf 7305703369191469744150) (lf 16040714439) (lf 16040714439)) (lf 1859763)) (node (node (lf 53328528777233) (lf 98967589650476) (lf 53328528777233) (lf 53328528777233)) (node (lf 106115691372719) (lf 134702523793446) (lf 106115691372719) (lf 106115691372719)) (node (lf 48934106603593) (lf 972878685722574886) (lf 48934106603593) (lf 48934106603593)) (lf 3293463)))) (node (node (node (node (lf 548875) (lf 3195179) (lf 548875) (lf 548875)) (node (lf 11476967587) (lf 131952938975276) (lf 11476967587) (lf 11476967587)) (node (lf 141300197744801) (lf 134702926594110) (lf 141300197744801) (lf 141300197744801)) (node (lf 51683154018330) (lf 891820490707484740) (lf 51683154018330) (lf 51683154018330))) (node (node (lf 42334217805837) (lf 85770967449628) (lf 42334217805837) (lf 42334217805837)) (node (lf 1450121) (lf 8412670162993851039802) (lf 1450121) (lf 1450121)) (node (lf 98531217821735768226848774) (lf 7305793433487435923464) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 15504007367)) (node (node (lf 1543675923) (lf 1026926274868150283) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 8486529211176512684116) (lf 62126769446959) (lf 62126769446959)) (node (lf 8634058123378647646346) (lf 1071944679626637332) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 132507192090799)) (node (node (lf 1286173) (lf 16107044875) (lf 1286173) (lf 1286173)) (node (lf 105015642841239) (lf 134701583253524) (lf 105015642841239) (lf 105015642841239)) (node (lf 132505178579089) (lf 7674737329858134196246) (lf 132505178579089) (lf 132505178579089)) (lf 17248936159))) (node (node (node (lf 1597587) (lf 3342661) (lf 1597587) (lf 1597587)) (node (lf 10773348927599370608644) (lf 112162266251316) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 13356277955) (lf 1103500669920936016) (lf 13356277955) (lf 13356277955)) (node (lf 105784551419033653416149022) (lf 7969885260326791331908) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 7527046280383705464964) (lf 11543085067) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129205167022243) (lf 109964048269376) (lf 129205167022243) (lf 129205167022243)) (node (lf 48933166964745) (lf 882782497342128140) (lf 48933166964745) (lf 48933166964745)) (lf 16175112393)) (node (node (lf 3556941829) (lf 1053954470104891403) (lf 3556941829) (lf 3556941829)) (node (lf 11879686289) (lf 8855464095949909688410) (lf 11879686289) (lf 11879686289)) (node (lf 130306155323589) (lf 828747003898052630) (lf 130306155323589) (lf 130306155323589)) (lf 7584202800)) (node (node (lf 2214846491) (lf 837755299040804892) (lf 2214846491) (lf 2214846491)) (node (lf 32439015923739) (lf 1103503964563554326) (lf 32439015923739) (lf 32439015923739)) (node (lf 14698586323) (lf 7674638252865355120666) (lf 14698586323) (lf 14698586323)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 3342673) (lf 11074117765) (lf 11074117765)) (node (lf 8412526040113556504708) (lf 1026919677798645812) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 55531042086981) (lf 6124994647185017716744) (lf 55531042086981) (lf 55531042086981)) (lf 6913040483)) (node (node (lf 1433739) (lf 1053941275965161483) (lf 1433739) (lf 1433739)) (node (lf 97318390292621) (lf 13422477384) (lf 97318390292621) (lf 97318390292621)) (node (lf 119310502109321) (lf 6051225687487578062860) (lf 119310502109321) (lf 119310502109321)) (lf 131407411962027)) (node (node (lf 819742003734659206) (lf 9060483158) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3691405347) (lf 131957099724906) (lf 3691405347) (lf 3691405347)) (node (lf 7449731147) (lf 7969732112650693017622) (lf 7449731147) (lf 7449731147)) (lf 811091)) (node (node (lf 14966579355) (lf 1026906483659112476) (lf 14966579355) (lf 14966579355)) (node (lf 35738356244511) (lf 1103478676735262756) (lf 35738356244511) (lf 35738356244511)) (node (lf 134154714497220) (lf 7969849213937586257956) (lf 134154714497220) (lf 134154714497220)) (lf 3293453))) (node (node (node (lf 9740205138888510980100) (lf 85770966892555) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11208532105) (lf 12214517814) (lf 11208532105) (lf 11208532105)) (node (lf 125908377247941) (lf 828752500516749320) (lf 125908377247941) (lf 125908377247941)) (lf 1876069)) (node (node (lf 5435957257) (lf 1080963975187660854) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 131955086458956) (lf 7449468971) (lf 7449468971)) (node (lf 99739700883462732043010058) (lf 792716001010696212) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 15906676909)) (node (node (lf 85231410240267290920763402) (lf 1138784) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3557064724) (lf 1103512759717183496) (lf 3557064724) (lf 3557064724)) (node (lf 62127843434569) (lf 855785094336987158) (lf 62127843434569) (lf 62127843434569)) (lf 2007253)) (node (node (lf 6510092321) (lf 100067101294636) (lf 6510092321) (lf 6510092321)) (node (lf 105015911309471) (lf 1103500667102363686) (lf 105015911309471) (lf 105015911309471)) (node (lf 5973401673) (lf 7969930279830390702118) (lf 5973401673) (lf 5973401673)) (lf 3277083)))) (node (node (node (node (lf 1106053) (lf 3178801) (lf 1106053) (lf 1106053)) (node (lf 12013887651) (lf 837768493180338228) (lf 12013887651) (lf 12013887651)) (node (lf 141300197630113) (lf 134704134553680) (lf 141300197630113) (lf 141300197630113)) (node (lf 122610245001371) (lf 936857586492899398) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 81000834017453136398098442) (lf 1053928081825431563) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 58827831877675) (lf 116560715481146) (lf 58827831877675) (lf 58827831877675)) (node (lf 127007486173379) (lf 7969885227341442498568) (lf 127007486173379) (lf 127007486173379)) (lf 16577781959)) (node (node (lf 10403111059) (lf 12886040640) (lf 10403111059) (lf 10403111059)) (node (lf 11215908654132681342992) (lf 126458065109076) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 44535388921869) (lf 792726996127137812) (lf 44535388921869) (lf 44535388921869)) (lf 16175194287)) (node (node (lf 18143888187405) (lf 7822194192156302082076) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076653869361651925158) (lf 134703462531092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8855378520966094717072) (lf 7674755344256643710998) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16577847487))) (node (node (node (lf 1409359877) (lf 3260743) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565667) (lf 8634031088580233429044) (lf 125905692565667) (lf 125905692565667)) (node (lf 13624729795) (lf 630578715964833800) (lf 13624729795) (lf 13624729795)) (node (lf 14967070927) (lf 8781623065464292442182) (lf 14967070927) (lf 14967070927))) (node (node (lf 647185) (lf 864790088797028363) (lf 647185) (lf 647185)) (node (lf 8633913990596238000266) (lf 8634031095177303195712) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 48933703852041) (lf 972854491231715340) (lf 48933703852041) (lf 48933703852041)) (lf 131956832239816)) (node (node (lf 46732801187861) (lf 13691347020) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030833297) (lf 131956025983066) (lf 132503030833297) (lf 132503030833297)) (node (lf 936861435992506508) (lf 6125039690877872898070) (lf 936861435992506508) (lf 936861435992506508)) (lf 132507192107185)) (node (node (lf 2080595991) (lf 7379562406379015110684) (lf 2080595991) (lf 2080595991)) (node (lf 105015911276715) (lf 1103478676064174106) (lf 105015911276715) (lf 105015911276715)) (node (lf 14698569875) (lf 891813892027105312) (lf 14698569875) (lf 14698569875)) (lf 3293443))) (node (node (node (lf 1105927) (lf 3277151) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 125356405981236) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713432342723) (lf 7305586267904576503816) (lf 112713432342723) (lf 112713432342723)) (lf 7181459523)) (node (node (lf 1695879) (lf 12080701492) (lf 1695879) (lf 1695879)) (node (lf 792728653582860428) (lf 126457259802696) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027399305) (lf 7969732107153134878732) (lf 14027399305) (lf 14027399305)) (lf 1071986469458690218)) (node (node (lf 2214780937) (lf 1138774) (lf 2214780937) (lf 2214780937)) (node (lf 12148170915) (lf 1103472077786349576) (lf 12148170915) (lf 12148170915)) (node (lf 14027448523) (lf 7305658333195195957270) (lf 14027448523) (lf 14027448523)) (lf 2023669)) (node (node (lf 1318945) (lf 8634103132980131954716) (lf 1318945) (lf 1318945)) (node (lf 34638576148511) (lf 1103490771363348516) (lf 34638576148511) (lf 34638576148511)) (node (lf 48934106488855) (lf 828755801064947750) (lf 48934106488855) (lf 48934106488855)) (lf 3244303))) (node (node (node (lf 1138699) (lf 116557292929035) (lf 1138699) (lf 1138699)) (node (lf 1450151) (lf 8486529194683838267446) (lf 1450151) (lf 1450151)) (node (lf 8412670172896167502018) (lf 6494019600652427411464) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 55531914428452)) (node (node (lf 9731940489) (lf 864793392096739386) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 1080980466318360660) (lf 11879702699) (lf 11879702699)) (node (lf 99740291233317385788735498) (lf 972859988789870612) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 62129856929895)) (node (node (lf 102815008792731) (lf 15301927012) (lf 102815008792731) (lf 102815008792731)) (node (lf 134152566751396) (lf 1103473177566429196) (lf 134152566751396) (lf 134152566751396)) (node (lf 62128917192781) (lf 972878684648833046) (lf 62128917192781) (lf 62128917192781)) (lf 7986798647)) (node (node (lf 106113677893777) (lf 109962706092076) (lf 106113677893777) (lf 106113677893777)) (node (lf 12819292335) (lf 134702523826218) (lf 12819292335) (lf 12819292335)) (node (lf 6510288969) (lf 972878685991010346) (lf 6510288969) (lf 6510288969)) (lf 3277089)))) (node (node (node (node (lf 1597573) (lf 3309873) (lf 1597573) (lf 1597573)) (node (lf 29140078338083) (lf 105565196386356) (lf 29140078338083) (lf 29140078338083)) (node (lf 1153027620231053472) (lf 1103496270666399806) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 122060489179290) (lf 972891881070067792) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 112710479126669) (lf 10470121500) (lf 112710479126669) (lf 112710479126669)) (node (lf 96218878664867) (lf 1053944574500405306) (lf 96218878664867) (lf 96218878664867)) (node (lf 1035941177416278150) (lf 693631310173995020) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 135805726941383)) (node (node (lf 14161240211) (lf 981894678989979720) (lf 14161240211) (lf 14161240211)) (node (lf 11216124835161333661712) (lf 128649974775894) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 43985633099788) (lf 118759604551700) (lf 43985633099788) (lf 43985633099788)) (lf 16040943823)) (node (node (lf 17594132365324) (lf 8412526031313100505116) (lf 17594132365324) (lf 17594132365324)) (node (lf 9076653868811560468630) (lf 134705073340436) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1728595) (lf 8781587010278994346006) (lf 1728595) (lf 1728595)) (lf 140753999085758))) (node (node (node (lf 2483134469) (lf 3195211) (lf 2483134469) (lf 2483134469)) (node (lf 15369347237) (lf 1053941275965440052) (lf 15369347237) (lf 15369347237)) (node (lf 15235375299) (lf 792708304429285384) (lf 15235375299) (lf 15235375299)) (lf 53332690018337)) (node (node (lf 647215) (lf 954862082686615563) (lf 647215) (lf 647215)) (node (lf 26941055131661) (lf 12885688384) (lf 26941055131661) (lf 26941055131661)) (node (lf 119311039013063) (lf 6272568601973985820684) (lf 119311039013063) (lf 119311039013063)) (lf 60480320978986)) (node (node (lf 5838725143) (lf 1035944471588290644) (lf 5838725143) (lf 5838725143)) (node (lf 132504104607889) (lf 15435874400) (lf 132504104607889) (lf 132504104607889)) (node (lf 1062963875027648652) (lf 7674566193072293806102) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 16175177937)) (node (node (lf 6375596055) (lf 109961632350236) (lf 6375596055) (lf 6375596055)) (node (lf 104466155454634) (lf 1103478676466827296) (lf 104466155454634) (lf 104466155454634)) (node (lf 48933972254741) (lf 7969885240535582031904) (lf 48933972254741) (lf 48933972254741)) (lf 3211529))) (node (node (node (lf 581639) (lf 3244399) (lf 581639) (lf 581639)) (node (lf 12282290339) (lf 102266795671606) (lf 12282290339) (lf 12282290339)) (node (lf 125907840311491) (lf 8781325793804024987656) (lf 125907840311491) (lf 125907840311491)) (lf 15369789635)) (node (node (lf 7600842271574581133446) (lf 864791193073483830) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1062946280693858444) (lf 116561923440716) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 50033081294923) (lf 828759097855049740) (lf 50033081294923) (lf 50033081294923)) (lf 16175177963)) (node (node (lf 5972959253) (lf 14630871130) (lf 5972959253) (lf 5972959253)) (node (lf 12282388627) (lf 134702523547656) (lf 12282388627) (lf 12282388627)) (node (lf 13893198023) (lf 6494019608349008805910) (lf 13893198023) (lf 13893198023)) (lf 2023651)) (node (node (lf 53330676293663) (lf 128653330300956) (lf 53330676293663) (lf 53330676293663)) (node (lf 106115691405495) (lf 1103503965503078436) (lf 106115691405495) (lf 106115691405495)) (node (lf 4353854988144777773078) (lf 882806693175001126) (lf 4353854988144777773078) (lf 4353854988144777773078)) (lf 3195157))) (node (node (node (lf 614411) (lf 1105931) (lf 614411) (lf 614411)) (node (lf 12416589989) (lf 128655075131446) (lf 12416589989) (lf 12416589989)) (node (lf 8412670172895966150788) (lf 855785093397463048) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15369543845)) (node (node (lf 10805715081) (lf 12483354682) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 8634058127770183745620) (lf 11745452199) (lf 11745452199)) (node (lf 129206375243971) (lf 101165404733460) (lf 129206375243971) (lf 129206375243971)) (lf 62129856897071)) (node (node (lf 120409073885339) (lf 15435874315) (lf 120409073885339) (lf 120409073885339)) (node (lf 34638307581975) (lf 1103489670241091596) (lf 34638307581975) (lf 34638307581975)) (node (lf 101553901283135817486237712) (lf 7969849206241004863510) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 16577781943)) (node (node (lf 864779649745649808) (lf 116559775957036) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 35738356162593) (lf 134702523875376) (lf 35738356162593) (lf 35738356162593)) (node (lf 14564360392) (lf 972878686393663536) (lf 14564360392) (lf 14564360392)) (lf 3309861))))))
set_option maxRecDepth 524288 in
private def p36451 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9a215cc08505710ac604282b08567021415942b5810a0ad2728c0851ca10ade04282b68b9b1dbc2e6449b80ce126a0a7c063029d01d60308074815b020405640ab810202aa058c0810161052603181488d031db434045d18ede17422e5c76f0b95173e3b785ce86eb1dc41ba43798ee20de21b9c77106e539260418e488313020c0c441878106061a24ec0670939127e033849e9ce71dc47394e6f886e39ba732c04d1cc939060328e409f230c247874f8f8eee1d527c6c6ed0f0d3e2e33480328297018c0a5414d80c605320a3c063038a051a7c4c6f105b13e1e17380f107fe0c5a771c063038a0532407cee3101d1fbe03d87ee9f0b1cec2cd44a180ce12823f1c7e310411fbe0b987ef05393e0e25186009f031b9416d4f2b8e163c963d387a28fdf3c943f7482590b22092404cf2b1011211641388448fd321ac3f44f7f80f2039c161803f01213df604181cf1edd3dee1a387549ef3071406f4f099e120a72304c6090ea93dde2b286a284b3017412c4eed87fe3b0a3ecc0611dd903063ec80c09eeb01741bf8eda9ee704242ac80de9ee316a47294f6f82123db62ad80de9e7f005479f87ca9ed73bec04a4f69864e037a194c32901bd3d9e2568f658e5615fa7b1c07d1db93d8641887bc8f73016403f87b91e853d7e3f588329e8f01647a34f5d8caa1afa79dc4291e753b6e76d80c09d8b0bac7624f5b82123d4a7acc833107f21b441f4f53810a0bdc06f450d810e14323e9c05901821f4c43587bd00de00147634337866e037a41ac10503f51f5e06087d30fae21ac43487bd106a3d4c2454511810e14427abc06505f2037a7aac4b30af93d460dc807b1ea13d4e003806e936f0ffc4db4f51822a3d3e1bf8edc9e9b1de43aa4f4b806a02527a4c7c110213d1e18e8e7f1d893d0e2a1805908523d0a7a2c0591e8712b42464f41908e15fa766cecd01811f763ee80c09e7f21a43d94f3d81821f4c43587bd00dd3cee35d84f69cbf190472f4f398fa6030279bc33b083d17662ec87549d8f3b1c12c4f1f9e3e202279ac7c110353cce1ff831c9e6319042c14edb9db6096a411c86310453b4600a80c11da21ec240ac85910293cbe03181d3029120b6434882c9e5b083c16d483b904e20ea795c8590fe13bee77d80c08fab1f540604ed3875a0304769816e9cbf03042c18e5f0fa53ca63e087ca9e4f16a4313860c853301f414c4f2590c6204a791c84f104e1f42790c8151e3f21643e74f1d8536138c40a801510b21eda3edc7db01813c6e1a3836a9e330d1c1da4f17874a106a78ac26b072d3c4e146841e9e230d1c1d94f0f8aba037a400c0f710013c3603181d10716051a785c34706d13c260608ed1101d2036435880c9e0f075406f4f05841a1a1c12e480590d220123e0c8690f813b7602d80c11dba0512781c10704013c06218853e8f9321b43e44ec19d820c6277fc86d101d3b6e76d88049ddf01747774efd835e064c06080931df71f4c43587c69db3039c16183189003020402480aa8f7701240d447b9907603043dd87dc8f5f200440487af0f721ef441c8ed89df31f5c0604ed99db201ba77bc86910693bd60e88ef380c60e2c0a64ef19012216441c4eef841a0962776c4d700e93bae21485db09213ba606f802702913b9e04883171dcb1f24771c86d10313b860438edf8aae037a3f1c8690fc53b763f18edb90d21f5a40fc7b9103d3b66003848c9daf218c3f74ecf9d9e200276ac86b10011fae43687ea906321ac4184ed38fd63b4643687d49d9b3b343ed418b8106062a3f2c7e510c6201a767c86b0f791f7e43687de9cdb021c7364ecd84ae3b2e3dc88089d93194435e4ec7901203043dc87da831b020c0c64ec5841a095a0c6c11703193b0e18b8ec18182205c43587d29d7f15b429a4ebd8106063275dc7a70e221e7a75cc5790c893ade0f186469d6b027c29f4eb382d60662755c7711d553ac618684009d5f16842e14ead8bc6191a2eec775090a1772755c35306e93aa60f786469d4f07bc2014ea58b521832751c1e9080538de2f584851c6d3a860a083849d3f163c3a54e9d820e108274dc3c107860d84159432b867e0cac06f4e99805a00bc3364e9784320c0c1594e958ef217b40a085de9d270c041584e91862a07ac2034e8f85fe0aca746c6ed08de14d2414c451002a20a443587ac8b3b1b8c28085348b27164c065859c9d17179c744c5a10b81380e00d802f08f133ae67582c31c053a1e1e083c5010a083c18082b29d0b0f941e04e5b886e396a741c0870abe10dc2884e818ee20e9c1b94e7f900221ac40b4e7d818e39ee065863a9cf31ea43c34e778196036c0fd449980ce126273ac06101fe01d241bc83710c61f92347c68f0d2e1daa739c35506e539c606880d70065084610882130ed539be033855f093139b62b085109cd715a406f4e698ab6399e0e4863a9ccb03fc03084cf00e9214643588508407031406981fe83fb080c06381fc9cc7156c2cd4e61820a0d0272fc86b108d39763bd86b69cb7021c2af85089cb307240fd4e57810e10c429285570a1139563ad87869ca7139c3054e51842a0ac2727c4e70d81393637887869c97139c3084e49823e0622723c5b10b6600ca722c3130e65390e1a683cb0761390610a82ff04d138fe31385a90c1538f655d8abf0bd62aba71dc313058938e62ba857915cd) (ReplayFast.packedGroup 6 0x144057510d852e0ec2885c781042f085c10c876aa2131e041b091078ed608641e2510580fa0b8c3ed4f598a9610a42488f5909ed440e08485988f5b017410387aca203153c2148687092143fe03f854d10b943f617881c11df143ee10382288c6718f431950f9839a0eec0c350f7820a43d60e380dea1e70414878c1c901bd43be70a84b31c3d43b62b3849ea1d7083c15850e9809601d2873c5a30c1943963288676a1c7433c06f80830789438628b8515195d437e1898400a1bb32dc0ad8c9ca1b7041c07c8cb4a1b30af414c50d7806a145c04950d58c0e13ba869c6bb09e143462d18e52a19f021418080dea19b047475e50cb8f621efa864c0530065431e10482c1053143163bf876aa187028416d480f85c60c5c4078298a1830b8c10482bd053542fe395831ca17b072c08b814ea143157c85050bb839a0eec18083faa1730eec74950b7811e148a169c2d301f602ba85ac3df06b60efa859c0a9035542c62d085e50b8542be3278754a15b193c33a50ab84760dca854c4630ba1429e2d785caa14b1b7c3c350a381fa1662850c4370935427e03c807d09030894164447788ee007c240509d8626426e2bc8732a1330144296843108f1425e3b38680a12b16bc2e6509386aa0f12848c5af0b9d423e1248376a11b0d541bb508b815242260bf81a8a10f090c1bc508588de1a02841c2a90789420632e86d4a0ff140430d507d8886172a83dc17f0c3941e603d807f207541de3d5833b084141d63fd8848a0e71eac3c3507183de192a837c4430ce541b6330865f006541ae0eb856d0c9541a62d7861a866f1d8430d4325864a0cda833c79d20cb1d5c3c350638e2e037a363c6c70f39418618982c6a0bf04dc0ce505d8dc21e1a82dc6f50d8141663638786a0af0aa436b50558ede1e1a829c2a9077d414619a874aa09f083c159504d80fe01e4822504b80fe01f481e5049874e0de2823c32d083541162bb851ea0871e641e0504180f601e481fc1e9033540f632886c2a077168c308503980ba20e477b8ecb1df2003412c5037810203e406f5035885e12e424c503380a202b2818c3ad07b940be2468f619ec201ba816c1c9020e3db241bc05b0bb621ac41b8144a057065c04850298cc61b52813c2e707fe1f6c41283d8a04b01240564147822e051a811c1cb022e061a810c6f10a79407e30a8e489fa31b847e8501d830e062c08f861a9d9b01ec02e82f103723b3280dc1d10291406601c806e9f1719ac7c5469f8c0a18ea34dc69b0d3e1daa80bc77d0f3910ee21d84390ed53b4e03e82ed1da53c2603e82ed075a3c2200ac7ff002940567678258882f105c3c350138ab2126a209c4130f0d404638a879ca01f168c305500d9d9e095a805c35306e540262a3885ca00f018c0e880dea00b074c0a750038dc61b6a800c71f0f393ffe20483fa9ffb1ca43814ffb8dbe3fe638586d89f6f0bac106807d00ba3be43ed8805102a3eda7fbc32d10013de60318f788e831d243a087869feb1ea43cf4ff38dd21e1a7f8c1d507f53fbe3748fed8f4e1e1a7f5c3ad037205ba7f4c35b07893f9e37582dc9fcb0f8c06f4fe385f607547b74e6b83aa39aa408c209053620441164fe18cc61b6a7efc6430af93f76212848a9fb71c3406f4fd9904e202a7c8c1d100c63e427ebc43508f93f562b284a09cd70c247354fd38aca127a7e8c65d0db53f3e36f86da9f9b15647e1467b8cf61daa7e5c51b01253f262ac84989f8f1d0c39f87869f8b0d1c1d84fc3885e12627e0c03108f53efe1a683b29f7b176c0a24f4190ba3d02382c8570e093eee21784a09f73063c0fe4fb784ae0a741bd8fb587560fea7d9c1d102993ec60378ecf1d893ebe3e0806e9f5b1dc41d44fab884a12327d4c40b04013e9e37282d89f4b10bc25d847c9f471b8c3c34fa187560ff41fd4f9f885e11f27a4cf4900dd10d621a84330ed50b5602782d50a6602ba7cec1bb10b93e6e1a2836890231ff44084f9985ca3e5e073803f05863b9a7b9c1070b293dae2ba851c9ecf168c7aac4490b813d46261849e873b0ff41004395872a1d8c1ce4f4b9de21232773c0791dcd3d1e03c8f6a9d8f01747634edb80ba3b6a77ec0e51df93d1607a8f668f73152c3dc4f3b85ca3d1a3d7c05f0f5d3ce60778f549e63151c7984f3385ce3cca782c07f1e753bae1788f5090db017c782486b8a9a3baa434c0671ee5219e2a28f4490cb01e47a5406f80b201ba0b7c07b02dd095e02e8256812b01e404a429b80fa0a6a0b8c07b02e105ce03d8172891b017c246409180f20242278c07f09e1122e02f848a8923017c248448f80be123a12ec05d04b9096e02e825a828b016c0a244ef80fe13ba279c07f09e513d603f84f4812701e4049409780f2025a431c5770a390a7603e829c89ef01fc27b47b390d21eca3fec8690ff921764358f388f5b21ac3d6485b90d6217241ec86b1079209e413886690b3209c42d484f904e213a417c827105d215e42c88648fff21643ff482b90c6215a3fbc8630fed1ec643687b08ff721b441547b790da1fea00ac7b700291ed63da80148f671ecc00a47b18f6200523d6c7ad00293e561d681b905da0f62762c05d1d893a5e0428e969d1f02147474e93810a3a4a7c9c1071cc5142604385088167020405940af810202ba1bbc77106ed142e043850a8a1f021c287426980ca)) (q (ReplayFast.packedGroup 6 0x3b1a8e4c22506dd471e8df8c269ddf0bac77751c581ae031429791a70b2d470e3758786a383201412c51bf804a005c3b7876d08f946f60bf917891ff3c6c47f51898efa46228ddc76d1f19311e62484ab188d46e644d81e912253bf603d8efca36f20fc40151b5a0e608028d9c0d3018a0802683c06700c634f40a98d06a363140436a51af8de202a429f517d840e45f28d6c0d7004a468a8d5c42909dd46a62d185c0915b22b446b822512ed469e01280170dd219f423d51a581a603141009194a3471ba436f850a90eb018403c807f10ea30e42968c8491df23bc475502f8026001481751a1868a44b26c1c4b31b05467e0308c80a32b018c030919491df15e4477519d804a005c33e847ca3371bbc73c51998dde1e1a79acf350631253e8cc894f0bee24728ccc5ed0bde24828cacd05232a31040318061232f0544629519580c634140308c649a0b34140ab815d19e1341668281531a75464e12e87e50289464662c8151188d1cfe39f878698db054c6ba473f81ae031439f4c5d818a035c7e3859a9897018c0308c5d18da0544625518f802e008c37686f1049d46360bf81a4920b24840f7890499eb055c0ae8cf4a3170f9420f518980ca018c1f8835b073d36de033806300c235cc64181571b6d461e3778249212f425c1b951858b4217728c1c0d7018a3e128c0c06500c60fa41ca517f826642c28bec2e51d8d1ebe3d78258a2f70ae48bcc35b078145de0e58148a2eb1094253848aa2e7081c8b8c2f304b13ebe2be8faf109545be02480f700e945b600f8025005600c472385caa2d7150c28a84ef08a220b442051698ace126a8b3c6630db940463d39010a2cb036c0658200a2c714b48b0c4310a11457e3be879ea2bb185475e515b8c0e05ca8acc1c105ea0f728abc1b7022a05128aac05b037e1f6a8a9c0f9034202aa8a8c43f0ed5453e175825c917b158c366843f0a15222e0a4839e910322f44408133111522f6096812b11793ba60318ee88e231c448a6c77b0f39452e22691498ca219ca893c77d07d2449a8a3c44b0ce545160e390cea2871d3c2de8676a283140429e513f8c9e19ca89ec35906ed44ee37b91378caa1af2236c6f101520b6a22dc45b08da00ca899c05101653f8604380851fc14056186872e9d77087433a4dd99bb214e26fac081010a1bbc12482dc9bb30204042832d04760b5a6d6c23b06f114e629c89029b0f40540374cd38c4a1922443c12d19f114e603b8887069a14e46d6888d12be22c404080831b0e24dc0408083011e05ac6694dad81a2030c04380811bb2262c371853d1b5a14ea6ecc8b1052e22344af808101060ed40b58d878352227a67fc225058914e64588887069a01dc4a68cff1bea376475d898b052e44341e487a9225a26043bd879f0dea1afc328897b0dda26444b780d1018614e4353859a8a73021c04080850a72361c2328579125544b63bb86550ea93aee04380850dc61b6c32686630eaa1ddc4c04dd999fe021c04086e90a761ba42c58dd89bfb1dec75d4dfb8ee60f243cf4df5810e020c2cf85a30c42257a6ecc8b1019e021c04280290e761b644c58297226624ac4a680d10056006404286ab0d62260424d897b08fa11346fe8dfb0d0e376267fc07701a2030c67f8df50d6a166266dc2c319b537d603b88b119fe25bc6fa86b5132137d649b894d010e00ac00c80850aee361c4c58fd112f611fc2278e129b0f0a5c6fa4cff926e25344b780d1018600ac00c9137125533162ba872c91db021c041861e91d323a46658515198923a628b85191b0d23962bc872c91c715dc322473f8e7e166a443c077010e020c476912d11d2223447188e5110e189430f48878102020c2f285a10c8e075c2e181a3110e064467f512d91da0204041912d110e069c47281d72273189c2f68646a26f165423c85730892384a896c16b225a23b27fcc6df1ff144d62278672a2671aac13451318dce1e1a897c4e71c7d44b679388e4a25718ec3d14ea182660daa6d6c76f08c61e1c3d5859a9b530d146804da7868a0daa680c12b06d5138e1128f0a89bf137c2718ed09183139c35e488d810e020c1ea4885910a04b409588c0910b2214099888c99fb1de47504cf98b4217a42e14077920601dc668889f02d6257c47a80870106187c31089570c4a167c2d78cf9129933ee09b836a99f31de40a085e90bbd334604080830351333e328829709ce1b0a1d9c5a30be604cc2e1427f8102020c0d340778102020c03b889f074e236c67c83b3116209fc0438081010a020c667822512f63f444c5829719a20b0c6d64ccf810202140418ccf1b4e0afc6d44cf9874e236c43ec21d1e150f562d7862087670204042808305ae09fe20881a680ef01dc13f8081010a020c1d388db0256327c67c82c119f509fe0408085010609fc1d388db0256327c67e82bf19f501de47a834d07660f541eb8076811716a47254077916202040429129116221f41fe8087010201dc042808304fe08ec16d88db0dca1bc4095898b126e327c6808cfd011613847615129865a0b5a893c7a90f414496312860ca2471a343b551218dd60b6a88fc0850102447a7fcc087010a3fe288fc32d05b5447632886749b4b08ec16e4cff8102020c6d28cd3032e33fa88dc7710f0d44662cd853aa22f0d341b55115861a1cc2889c5a30b854446385874aa21f) (q (ReplayFast.packedGroup 6 0x10f483d82b6a0eb007400f82b301ba142a825c7830f3a1e8c3b083bb0c39260e34387ae92e31d3c308496382fe187a498c17f125f18743b483c4917301ec03e8f18914f032406582b30062142a451c8a5114201e403e88a31306229c373848112e1228e45088a51172228a496c5690606037a45cc07f00fa1aac4bf88a98caa1b0a451c8a31152144c379807f00fa1b0c32a88b8921f159481a48a98dde1bac8258972914f260c37588a8914b228445388a3209a2292484c763077d23f63d1841f0dea445247cc32d083d229603c807d12ce1b9437088a50902258a469c17f1a49229e45188a72096234c826896291a71bbc82688a4914f01fc03e86c100fe01e403e82c70e56147a451c78300fe01e403e88a70dc21bbc37386ed125e24c445186c122761b0c37a897f0ea21dec3cf82c707920c4c484910d11a5229e47c878300f201f449686f10dd21b8c453897312e20b1c189890f00f601fc03e86c122761b0c37a897f0ea21dec3cf83b507ca23f247cd09f20ea1b9437888f8a0eb228c3719074a1fb0d6c1cb50fb826633e283ad04b115123e6825892e91a70f9447c48a1914241d245cc6a912fd228603f80790a3e43ec46988a1117215dc46248a1914243ec469872b00fe01f437186c1119d41d645c86ed0dc641d2450c8a111a643ee36f86e720eb233c82588c891432284467907512fe412c35488c8a0eb2284467807f2275228603c807d0dca0b1c450502f87ca1e7a812c3e922bd405e07687ae9f070d541e04f3f8ac60c0c36887268f5f40bc3d74f1f841a453a786c321049d3a3e22790e49b2734146444d8d9a0a314c682815918c9360e1e282cd1d0d358608f915c9a97081c17882569a6303dc8124d258b5e1872683c667006533363d5874a998f109c28a84ee990b1a4c8b447d982061f62640c2151d1d31ee10b876b0da60ae263cd01707f531de08b8f0c98df1b8c33484ff0da931b615482d898bb01440554c458962146c02080e90a8a1094622917510663bdc3fd884b08a217cc2be4c458962146c02080e90bd217b422890750af91ff62f485ed1619165602684d100e910561a2875485ab1a1c8b8406d81ae031403280630946311403682d5082a3e0c62e84af006e12a42568d5b1b12366c3fe828d199a35ac07185952306144c6d18687050e353c8ea8f1f22e5317603180611a4a316a61cc19723cd23be0d080ac882b128c300841490eb185c0c448198ede17e239fc7a70f390a6614c8815220919f61bd90ba882b31140a98c4502aa01845b582d500da311425180d3018a0544635867d1926129464d8201082a1cfa33ec061188a05446358b6b00ca31d416a84a301a6031433e8c9b040210542058c8d06fe1e1c251806500c646748d385cd11de1d843b4839e8cfb01845b591c501ae034c062881885ab3114030806d0946018c16a8c53175212b462e8c6c85ab31140a982d500c22d7c03684a3233e129462e8c8685ab46940328061188a054c63984a316be317464382d518de081c6408025002e21d423d867d1a0d21d662281530a2621d4087919500da034c062806100ae07ec0c78d070a6614ac61c8c8501d2024c2148f3e903346d42cd42d5a34a005c2518025188a054c33f847b0a26018416a8c3901d201b42a28c8100ca31cc08780d500460ff468386f10dc614ac1598c85050631e463b8429198e31ec15f8819062d341e0308c4502a62d7c839806500c231140a98c7316be46540318787081e341a16ac06500c231140a98c7316be465425180d3018a018c16a4c8180ca0184622815318e62d7c8ca84a301a60314031803d008a010c61c8c8118de0b563fe82d50f0e321c100840f0f56341e1ca8c7f06fe23ba663c07900ca018463980d500ae008c41f87c90f62477c278820718f21ae463782b305760b3404a80e718f51ff606b80c50a621652036d1d700da019c622806302a635ca036c4a31b0646fc62291d71a0e0a34033806318ba0a1c0a9806d1b1e359c6a591cd1af61ff466391db1ac206840888d308ffb018c033806502a6355c01b80c500ae01e41618d8d031e04ac72c90fb1b261ff42a390fc9b1b0b0c10382e51f2e479c1fe87cb0ffa201487d825706ce0dec1d44d6180c6019c0328d5705ca128c8df8c5d1b1e031402b801723b606846b08d310fe23b5c03d81b9103e03042b785430632363415d852d015d3586031806700ca355c17280d701aa015c011818f034234c403d81b91fd605c40b78d610c0a0eac8b182b11b1a0aec2a18ec307fa46ca8f3c2c30121473620591b29b07475c62291cd02a6360a8f2c28706ed478e18984069b07019c0318d831b1d473603391e309461dbc30191cc9a0f479468391d6a3cb31140ae91d6a3c7128c62e51e18bf230aa8eec19723b9477e03e820d0f6147760728092a3b7034c06281faa3b31d942e751d780c2019c251894f0c02325a63bc2e505d631da8eac2c30129474e1bd8eda988b3e0c62251c7840e095a707c2971c85311e6238c83096a383a623c4af094e3202622cc45188e128c06b80c500ce166c69291c718563f1a8e3c4a31a4a035c062859b0952471c7e34d258946253a623c4a3129e128c0308b6b18b931160338c45188e349c25b8d24988f12bc2568d2a988b019c0308c47188947462568e1ea39f12dc70b51cd985612d461151cb841a) (ReplayFast.packedGroup 6 0x278409b8b1a8cf7070c06f4181866a333200bc169052a13740c080170e8a223c33d89af1e321b0c3a48a8c911f137414a8a1714a21b0c3a883b48e8b13e427e8087127e1d14461888f127204dc8c48da711d51d1615281850e8a00cc4a2c4730a7d24fe14a84dd23b62d04468d03d0d862c144e787498ea233ea33dcf19153d005e0c084f9010e3bb400b8525082647ac87c87490cf5233609b836e8e931d242cd86a71e7e1e943af88cb847e1a02362c6550d8919ee209808709f247ac87c84dd042a408c0b482950cf6232c0b48295207a3c6455348cb82d247fa33dd1b514360ed41a1834d14221df41cf4413802e13e427e808709ba104c3a288cb0b161a9c33d893f128244ec4a248cb818a166c3a4c74913651d16152818523aa00cc084824b05bd19ee20983bb002e149427c808709ba162c2c686a723aa3cfc33d8745043a0dbc09b889a8e8b1a043af87a48cf7232c466913b11a1104e1528185002e13e427e8295010e13742098d2d0cf5104e1528185002e13e427e80870e8a2a3c2cd80c5082531ee2f88ad4951f005c2b684f9052a021c26e858d23aa1ea45474a938bca254a547d20523ee17cc8ca47458ada13e414a808709ba1eac2c5858f23aa479c902919523ed19ee8ea841398f600ca00bc61909fa021c26e853f002e47ac8f684130e8a119433d90230f521df40ff85f9075201d44d8cd8d1b251d160b4829514662a4c81e8f19151d104e00b808709f247ac87c90230a7e13f44d88465082607fc2fc823f05be0a3c14691c4882f1d1433f82de88271e04209910b082e26ca885c32d0831104e3c08413136708fc16f467b8f02442c15c80d505ee00cc16f811d0cf526c68f6844302d20a5426e847d0f52467c8ee89b3207a26c48fd91f493633c644d849b3a3be26ca8cfd1eb010e43e430c91f10f12467a8f8d1ed23e147fe78c8aaaa3e3021c3c086ad23e1005e29f84f909fa0a540438185054a005c900920323fd005e15281850a7e13f40438017240f11942398033118f01b449340178a7e13e427e8087002e0a940c2853f02d213f414a808709ba119c01987a923ee231c8fd9205912240f444a520388e600cc48dc06d1235480604384dd08ca119c0198d2d928240f449d48818bf2220469651ff810e005e23e801700a62e1c8ea51fd83d215e432551fb826e47e60f48198a3ef243481e89109ddb3bb427c906523d6021c87c87a0a3eb3c6454151f3826e07a45c451f1842e0ae433680d50ed604740194215842a0bfc15c51ef8f461e843bd8f3ea3db007400d82b901b2061a8f5c0c9018e0ae40168186a3d307a456451e78be2179456751df826e171a71bc6f71c6d47762f28f19153147162f98d92a3671ad479f41ff838607fa776c3bb234d31ee084823d05bd2e1e19782de96e72e0c5c3864116e5231e463903d1199060630c816909f213f414a808709ba022416882cf0a5a14a405380a121f206047768781238a475463d91db2366417c4d74eed810e05a414a84dd05761e1c3b691c523aa476c77691b39e322a32776c169238a0a548d98eed026e26be78c89ae9ddb43e48ee80d905c20c0c17f81ff17422e345cf8b9b172a2e445c4855500ba070407a8eeca3bb43e415c80df042a06b40e18b8d17122e7c5cd8b951722017417880f30a8e3bb28d9d0f92365476e527903d14a14756150818301bd4716461888f20be24e20c0c08721f20b440448619030247548ed876d18f71a043b3875f238a31ea8edc169052a13748ee87a923b640f44e1903f1569477604390f9234d476e4e2903f156d43e618090f9039a008406f4a939e322a4a519ca33207a28da8ebc3c9083d47560438185054a2524019418185a218640c0876d0d021d9c3af91d518f60c048e24d2d9a1634ac3208d2ca3ab1a0432d875f07761ac479f87a4a38b0c0c3d24181811247140c051cd8b861d4e3a9836a93673c644d951c582d20a5426e91c520be3c644d9903d136147160b48295010e1374150818301be471482f903d1121471682f8894a367107c0e181fa830318648d9802d004206140c090cf05720c0c8cfc7a50ef61df48cf51b58d861d4432883b5143146ce04390f9236646d28dfc6c30ca2295a8dac7a50ef61df446b8033054a467e50e8a5b1482284c8cf8a58a36743e48d386f5052a021c26e8789221600cc36088cca34f1e1c3ab87a0a33f0d348cec5a1225946560f4864a9f5f03bc7d74ed383723b4a784c1b91e113b9e0738ee6987303c461c516b884e45aa8c1c44b227d42fe07a90be8c67151c3194837837e20da818c2ed20613d162a48f448f7303bc3dc4f3b81da3cea636c6e518d945de01f91d4a2e301748ef515b8376456a7e5c0e91f9543de17d90f6a05700f48154f3181e63cc2799c0f11e653c162a58f0490db0bbc436486b80be21aa663c543198d21d60e78874a2bb00f48ee514f838a0522840c11722ed41d61d3908690cb038c43250258f52409280fc355077d3a5e37090809ac3073c6b047118f4e1c42728c1cf203d25ce3678e9691570bfc72848a58dd61b7c37488a3114a032c05880af1262007c28748a58dd61b7c37488a30a1a142c498801f0165228e4539075015d228645186df114a1b844b988a10dca22ac112807900fa0b2445551158d561ad424d51058a1a142c2d784310b9d427e286850b0062)))) (q (q (ReplayFast.packedGroup 6 0x2d1257bcb3715fa286c36086f71665291e26e8b35168238fc5934a318eae39e220bc76d0152105c5184a15805a3af23a6c99d002e416c1c1c29f142a291c741829509ba2bdc50b8b2f22761b0c326874d0ea2194453d8b450ef628643d2825107920e0a597d03d16912cb61a2836c962711948d74a458b1a037a50ac2a501522854012c02514892c1e0eb8402948f02a426e8b35148e2c62542c0a915092c063558b4495ff17945914afda07a2cc250aca15235e155c288843f11952bde05485631e7e14443bd843d087e06a41de83bb0ed61e048f74a9b88864522542ca8d14970eec0d44a47a07605a40d44a4581ae1442518c76d0152467a50bc3f114652856043845f08e6144401980cb01b605ec4ecc201034d272e8df8a5a938b1ea43ce499d802e285c4ce89a1138a272c4cf82151d060a5426e89d9142a286c4f086c10dee277250aca1512e21b04361816b0dee193450c8aa8942b285455649d9a07a27644b886c10d861bdc3268a19150a05ac4ea49d99626276457b8aa49397267c10a8e83052a13744e58a9d160627341a381370d8619343a78b38939740f459786c10d861bdc3268a191659271650b899d139628c44e24a338efa1e924e2cd93138928c614a8a151555286e3bd865b0d45272e00b8a171396267250ac16b1e31272e54d89cb15fe269609b8f1a9343267c3d38f2506020ae4018851101b6161c8288c78933f158c1818af4933b285c00b829509ba267c50a8a31133a28dc0b5897192e21b0a4cfc017142e267c35882151d060a5426e8a1b146629144d286c10d863bb437b864d14322682522caf7143928ce14a84dd14961b043618eed0dee19345238a198ef61a8a4cfc29509ba28cc50d903d236a2864522816b133d286e50d8a4913462bde0b5903a95eb0ae40188510942f416c00b8a95142d2bce3538ada952b2a5414a84dd15ea2bdc36086f70d522c1c57e8e3f15e52bde26e8b0b160238fc57b4af5952a0a5426e8af513c21b0437b86a913b92bd626e8295152a2bd409b86c30c9a1d3c3a88b3986da171458fc21d08861a02582c1070b352bd654a829509ba1b0c32a86a914b12a5626e8a9513be0a7c5a08b35158e07a459385e514e7189c3234a4f87e229ca14fc3e5053d285e82d801713870a94150829509ba270c3d48a17149e23446878af5207a276a57ad03d026e42c45914a4f949e2a565848aff1c7e2bd2527c9df168204dc5638a4f151f04dc539cda714fd293e1f8917b147f05a48fc4a1789ba46fc26e8a3e93870a5426e91ef07920f9450b8a4f14e62a54468903d1d46270a539ca4f142e47bc1f8829509ba2c12527ca4f142f47bc1f283c9151e47bc1f283f114b60fd41e48a170ac61e5c2889205087a10fc21880a123da2d0429f810713be47cc5634a17a29a1e743b98a17163e2ce459e8a7324171684904c64f082948162888025219d480e0b483c0a40307a40cf49b3865a26ca8ffc5a323f7193c8fbc3451f1d416e82d91f18ac6161c19891f0a3eb40443d39064a3e31e9c3a5505b8662416a8cfcfc70a7d416e00b8a9120b60b44877d0ef0a2210c4012853f0b1e45148cf51ed8ed60edc3d050ef85a2144401282a1010e43bc71b519f87821d747e34a4f89ba293a877c58f0512042a82dc0170a22009416f80870542028471bc0df156f0fd45464a4f852a293a55ac1e90c8d28fe5248a511c7e28fa54aca95156d2a8e8778c88952b40f455a4a4fa07a28f65228a4f1c7e28f2548c3bb151b1e9c8d34a8b8eba0f0200bc6c5002d2a1681e86c1154a1bdc55146c5815206a484584f909fa05f40bc80a90d8a2a1416f46c5810e1b12542ca39065e3d4a51cc02301aa0ae2362c20f047a467a14fc7a923dd005e00b829f0c3a1d6c3b087650b6e226c7f684f909fa0a5404384dd0d8a2c646878939233e083c340846509321aa42fc82951e7e1e941e48a8b1f8a2a4454a8a8d1c6e2a12362c21509f213f414a808709ba28dc51c8a331272467c107868108ca126477686a3146a1bdc3624eed852a137482d4d0fa07a2c52545cfc515151b163628a3493631214345429f802e0a7c7764417882e1e1a4d7c20f0d010a7e44d861d0b6e1d943b084f909fa0a5404384dd135e343c49c919f0046083c14f86810a5a119416f85f9051e47b437a87a521ee0cbc1469007136147b626e82950d81343e81e86c10dea1e941e48fc5154d26be26e84fd09f218743ad87610eca226c7f685b7052a021c8df8939233e008c107829f0d0214b423282df0bf20a3c68787a521ee0cbc1469007135d47ae2268e8aa3bb0cb416f51c5898212628cfc2b92217035401950f98bca2842776ca5b1b272c9c5a090b11b1b04dc4ef4d27826e12146934d2d8d02110c2e04d0f8d523cfa49fc6b508f9226e30e85b70ed21d943b0875b07821e1c49f82a5052a1e9c44d49cf88ce14fa44dc7a9079213f404384dd11362a3c81e8949139e2c52547cb09138a3a8c55b489b87e21e443d484fd010e13745478b05127200cc03280670d46080c4b5898d113646e44be81370dee343a582d03d14f6276c54fc1371b4d2a3e1e48b41142f2b1c75189de942304dc2e1493f8c3a0a942db876509fa0a5449f49cf927200ca4d7d1c514a924fe04384dd14b640f446b803314ae24e623988eb84961a02461c28d05bd223e3a8836a8e93) (ReplayFast.packedGroup 6 0x21dc26e850d0a1e037480880310ec6276437582b3078a05a44f6903b134527b681d8b3093b321dc8fa850c935f113c8d449a395c6258450149a18cc226ba4ccc44d0b8122a64cd896713b5229e4b389f2914b014c23e489782d20a541e24189889217c48d440178312005c236489186860efa43bc8770f061bac37388910ea628ec4ec8b14912321dc37486e70dd61374453889713be2bb45a388911419225e43b86eb0dd2229c44b88a50dd21b9c26e89db12c22702453c931213e158c82548a58e221bac26e899b141624c414a88a891371ba48d686eb0f06021c3d186c50ac61c5c45380de912f21dc3c187530dd21b9c45288a10dd613744d181371332225c8e4889a933304dc3a989a1207a0a5449786c502d20f940cc81e11331268e37486e71346295c4b08a2e93d30f9436249a38dd6279a44bc08f026e137482f81690a3e067c30e892f035e03cc21e82951902142c45482c7059215048be8ca490ef1ac43d389a3112e1d4c43b89ed16221bd438884dd1355275e0c183f50c3a1d843d049ab9d9244dc58749a3912e2c4437a871109ba28dc89b8a34912f1ac444b4999826e369c4f448978f4e25043a98877112e2a3c4d1899913ae25944d54a8f96221bd43d3894109ba1c4476489d5a26e275244bc877112e13745b987a70ea62a3a5b9cb110dea1e9c3a98ec915292c463d39066952b04dc6d38a7a912f225c38884dd143e2a544f34aff8d6a289a54aca5514ae29644e581e9215a0af42034a91880e2a441654a9387923ac2548c19706dd2a3619d841a950b13e40bf89310c3a1d943b48e8707821a04180852d0566069c53280232289186630c876a94ef02241654a6b94ea25945034a65813e06a2527c089033d27f619d8ccc867b075c2034329867a0ca24f6c9fd14d6259458849d994da25944ff49c3844a0da24d0cda713d9259e112911c92cb08947cd4961889e40f429082c11d1d250e21e9150928305fc49dc7870eb6187247dc35b07be0f02468c08f05912246227808f0a4121e602780ac90ef23ec43b88791122225c51d89c7157223445864911868a2322468c1e91236101c1a1830d11a20da247dc87710f222443d386c511f6296c6c68a4e921b0c3416c48fb90ee224443c88fb1276276c48689c091f7224443b87a7112e1d4c26e893b122204dc47d893d9b4e29d249dc33110e1246e0f483c5077e05a41e4903f080a022418682da9213113c09b85c491f7242456188fb156124260f48911026e47e40cf816901120f0c16d83c91211244652b8a2f11f7113c29088fb21c92436328913492130c3420248fb843a022416e48d1843a0b62467c4030dea0f2479248918d622242465c3c90801232610e8368918b155c2b1874a917f16dc0c2861c916f137481e489b9b4e299244bc3e5151922563b18e849127022416f4891852a21dc43c84dd0f4e1d4c4e58891207a2c6481e8a8f13bd224638889cb168e22444548b0e912322a44ea8a9f14ed1d4e1f8877d0f4117163a985c491132bfc59d48838b42220622785c090f71da41e0487982fe1874497875b0b6e10f415290730a16032c06d8e710146276243bc01712620622438c23f05b121be21888ca8d8b24243d04189956e0622360c345082716a43aa42038dea3b220c4c01703120f143ae8fec8313080c0c4802f23ea14421c1c3bf039a0622101c017010e13f427c892f030a060c1c184130d5e1b04101891a8d8301b449042038eda1b0404384fd09f224bc0c2818308261abc839820315262202209c325082608dc16c46c18a521d0416d4417811240fa209c3250066029c16d438389f2005c04384dd156e1e9c54683f30f0e0f943ab879d0dea0e0c10188d708263b2449d8961112247cc4864413840622544a0891123e625921c1c3252186037a00bc01700f60a5420986c510de105c1c186c110f222fa437c6c50826005c14a84dd10de0e0c360893d207a250a1c1c86f0d8a0e0c209486f8d8a268454284128d8b1b1420947458e761e72209c745002e104c3b682951cf201ec437887710e221e678c88fa90ef01ec78c888890e301ec03c905e90df220c4629041116d1d1600b886f00f601e414a84dd0e8a40f449e905f112521be03d8079119e225c82f89428e8b40f446444138e8a1db443785250a52467c209486f90e2104e3a2841315291d16209887710de1d142ab8529066243bc16f48778e8a21c620991f110e214440508f0090e3104c01282a1010e47c471b486f95221d164e18413854a005c03d8079010e13f444d81850e8a1db43c38413014e00cc438887720be21ba3a2c89b07761d1429491a70827104c44d47459136061427c84fd054a005c14a808709ba21e401991d5014e14fc02982df020a21ec3c3841388261d1243dc07916e6259c46891da90f321e481e887aa0a31a8c35b4eed8aae166a6c9c0cb0a2134b60f48a729a1f14442ab853e98f3078c3254b3d8d6a180259cc76f1fd92cbe56c8b410bd62c9a57ec76f1cf12bde23885ce933b178c83e474d88c6173a00bc017133a02a43a68a1b15ea3af40d44af5805a00bc15c80dd0a21286e06c80db15e9267e0b48f188d83267c10a8e83052a13745238af715fa286c59786c10dee2cfc71f8b24965f168c0548b43047e1acc16f8adb05ee17c415c82191a592bf659786c10d8640f437b864d1432)) (q (ReplayFast.packedGroup 6 0x16e62ad84f90a6915ae3768a8512c5043e04080870186034488c4025804a1194463810f19a246ec3d48919004a11cc22f92290b721df41d4410f804a46ec3d491a508be11cc6688e7b23761ea448c84650bce17e49119229005a16e43bd878b0f1a1e2424e8a4324620efc48f8177055615ac0d582011b26347c6bb8e1d1c1a389470c8e271bce043c9178687106d15ae04f90990a6215ac06f4e7b87e21df452190fc94a72c0c7938af88b7300b42dc91f0948701946408a29a4460efa491c02304360aac06f45e79246179a511c08300522c4248ec1071d69009635991bb0f523fb437689190bf2009448e802f0cbe2dcc0a5868107520a245118923129d288e5b9802f029624642fc894f0bcf2c3456985e71641253e6bb8c8902a6347a012c0c50049247e85e814f01b23a6a48ed1bb0dda343c48e8081014a1d8c3c6891f077d24763768d0f123a020405291f12451248e8f38af90bd62b32012c0d7004a166c29a49218cc208d4340491f934203541559228923b1d943b485b90d0205ec7434919a33e39ec23a846908c211bc4a7835519a20ddc11c922900da24644918921123e139c71f891c929f467c23784691cf63fb4221894f246e290c5148a5114a647b45114a218aee15e4510523b86aa090c1bb521982d2486291cca550bda290291bca5b149a38dc51752358caa1bdc35f52338c02172a916c6010ba1485e90d83c123eb071c0d2494fa33e253c73dc5af11a605fc31b91f50c41253e916894f233e11bc7f684690c022dcc73d9216a4630f041e18085244548663128894a42f18042c983671c7a0ea45648ab10aee387a90ac083010a0f0a73dc3e50f5217343b092050f3e39ec597c5691ccd253e8cf847508d211842378fed245a0ff49158601242a253c5979223243a17342cf92172406486290ec5ed1639485e1fe83c9242d48565b9836707fa0ea4300922b118e488c914802d029635dc5b983fd0b9a167c90a922f1c1a485e90b83f5243948be1e4837f077e32046f3522da33e11bc23484431fda47bc5a0522b81860334100827ea453488c019922782f62c425b9d0c702f6431c5b981770291443e31286469cf706ac0d2910f02ee39ea8f7d1ef165548962738862a4470d841b18032a4431d4435f521187860f0404287632421225644a9204a43f0f9420e521d82d2486e0d281a901f2080290bc401242e486459b8313140548667258f2715c1485e5a78313141948565388a6f14ce29fc3138e52a33f467c2e84d0f9a1e14f2909c0fd0b3548463d483e51d360f0c885c3030f3d44260bf91bb09fa1e2c3c9910922163a6a5b9c35b07e21df45b9839ea41f1e0c3cf520d81ba18ea4b9c3bf12e61daa902c7a907ca1e828ffd19f0b953fb63b686e71fd947d623791f38862142a8f8c76d06c219843b551ef96862b9c56991ed89ce3daa8edc5770e5947560fb841ea37f167c2e751b58dee1cb2445c3df06b6222a8d6c3c302d2392a8d3c169052a25c2448c89106d1467e3598600a2f70c4c54842c98592454604481a8a26f101c877c1d70349431e1ad83f10781430e14a909f86b60fc41df507d8626233a833c3c922f1416e2bb808f0a3d412e1898730a0830c4c3974f2186262ade2bb8732948f089485649ed8aee46524f4c2c306dd143e7cd8a7e853f05a43084135853e1ea44f44017802e04d452342ef8ef2482200bc0170a1e16bc30e818305dd143e00b88d3026a27b43b787a7238616bc30e816915da277c5638b41156e283209ac13513da143c5268a2f14aa38de8978a408a1f04d44f6850f0f4e1d4c21e80170ede13743c386eb0dce38dc3288a6b1d6238fc5008f01844a229a44bc89720793ac65388965140538de5988b3b1b1b38fc5914b7399020efa59cc4710a7d2c461e283c106020aca587c76f152b1ba483949ed802e272e3b78fee919f07a420348a98ece0efa453ca3d0ced226e095819c826b005c2d7861d030604d4177c76f20e60f9444d41358d62005c46989ed0b5e18744e58b0f119e22a445384dd0b5e18742898169075604d450382250b5e2a5209acec9207a0bbc81f91f9026a17342e785e30886465487280e9044a431c7908094919f005c46989ed0b5e18744e588a9002e16bc4f684dd119e2ac458889f2919f005c2d78b0f13da13744678a0715ce2c460478a3d0a41233e0f488cf1d912c3e00b88d313da16bc30e84dd14122c3c374871116222d1437a9136961f2b0c4ed816915d22adc59d49cb82d213744f389a714ae287c52a89cb03d2066c1608a94956f023c81f4a95947a4392547c77f04ce0e7a51ec4430b9d28de10e911c946b1bac59c49ed8dd62ce400b49d5921a10024d5c5e30b9921de2d780530b9d005e00b8877163126864d082b283031bac0c048778d62275400b88770e2227b426e8a350dea26aa4f6c7a70ea61434808877316062c545368af90ca21b021e3c35b078d0cf6186833c93b316a457c49d59476005e35888770e221e9c3a9801714b62d1c5a58a7f23fe2cd24d1c5a30407168458e40178d62080c43b89a3002e27b43d387530e22009426e8511006210c451a86f50e2e0acc4ec8ec9152a27524ecc6e90f4e1e1c362875d156e438c2c78eb4840721dc4ec84dd0406268c51ac6e9162127b637491f4802f1ba443b8025010e005c55b91f50649276626e8a3c9347) (q (ReplayFast.packedGroup 6 0x5fc5988f271645087e0128a0913f6295c5a38b3b06222cc410f90c724922c8a10fca09168e0c4459885a30cae2b0c4bc897514f60d147cd912d06d6088c10f8b45025237f45a4831321be101c1e883d303ae07c40d2816909d640ea32bcac307920fc453d90df068a2d248968b0086232b0c4bc897502fe431c5918a7b0bca1684858926d027204a432b8659034a1ecc0eb84030c8e101c1e883d30c560c4477c49fb804a2cec91f8b3116460d54793816924792586791857c912f3ac4526488ba23a1cbc15e92548f171bd43d2429985c60a62287c50f1ece05fc44b888b12c22d045908a550f16248e4918a74935f0a5437a86be912f225c287888b1ece05fc0b48961135e27ec2d08add94d219447938b3494d349b493e49af94823c9c5264897912e143a4b0c50f1ece05dc0bf83e506aa407c914820f1d01225e7b389af15f1143e44b850f161a2d045908a5512c22dcc53a49618b42248e328926c8a1f258444b892314d2143c2f28b271402089487285bf06dd143e5348b731d622b748d486510ce2143a56eceb10b462b747cd926d15e308945004add94de49fc3138ab382d243bc3234a69948229342f986270c8e439c0eb8a5382d20692491c89712c2248c0bf90c7249e17944fdca6f12ca2802491c17f218e284c52085f314b61de42d086510b821d542278343124628ba4b0c89712c1248e0bf925114463a1c1e283c1162232041fa821914ca248a4b0caf913fe28ec1128961135f05a40bf927892c3431c7cd8a6c912f48fc4d78771112e27ec3d38ff316822cac503896115cd27ee44b89af140e2afc5a191e316420d542fe8b7324d649d467c815d02a2316c6bb828506ed225e91f89af06aa1dc45848af115f616a44fd8b0b0f4e3fcc44b8adc93f726bc4fd8ab306262bc42fe8b7324d629a43fe81411aee0a346b549afa47e1dc452987a71fe64a0493d921d0be607bc53989af15c1487658e921d11062b8a940d23f15722be458181ef0ffa29ca93dcabd135e2ac293bc57720e1294e529923f24ee05a493d928103de3c9c59491e314014a065019211166d49fe537927d9e4e29c293dcabd1576189c873527786aa485a529d23f24ee3e0c0b48a52a4f33c9c5815277879227fc55c90df163549d62f48b20a4e7475406f527182fe3d9a44bc4e7112d489e0169226912f225c308526f814a06aa91dc779028216842f4923a85930894164526d868a3d32935d0bd029600b41b18b10a4d31794441496189ce2582933c57724bd49960f792638bda49862bb864a935f17cc4d7525f8bda191292ec1690c19441e2f98133239913b68838b1089d713ac2768ed0a4b7189c3225259844a495e1b487510ce9177e31385a90bbd495632886bea49f05fc927525389261102928c63709f2187a927d217034a075c3b4910f20f549362b0863aa497158c4a18510948b1614522524982d23c9a1eac17f07a9491e273851ca48b04cc6d352438de61e1a920c345088b16a47a64025804a111491fc17f06aa48f67438376a47718942ef523793fe484455c522fa3ca0dd2222d23b088948a61f2901f0566486606e83032255484618985a6a3e315a431d512b8f5244aa8f7c11b029547b6083820123cf036c2cc4ebf89ba3afa8d3c6271d51468684c919f80a206a289bc62711c544662d486271d2944262bb873095e70d0c464491999020e241df48a38dee4102012c919004a11143588af3145e28ec52a8a5d0aee17cc4514af3888a05fc5798f6787ca4842579c919004a1114358817f1ece431c8848af322322ac455d85770bca228a88cc025088a05fc48c86b11ece431c8848af3223215dc45185e514862802451c17f0c9619140eb8625034e24bc451861ea233290c4fc4af3969e2bbc5408b29068a17942d0912d0b822d342248af2a21327fc55c8a4316353d9e22286b102fe281c55f8a431685394e2b0850a94870c4c89b497188923a2a42ac5751c891ed62b686250c891a9637a879c888b1acc22246298c4a1e822d3c1ef080d169608887b4888b009422289190ad628bc5138a3b1ece293223cc60b24321842222c479004a24644b88a43088a2b445388b3512b225745018ae30be211242b985c10b8e3a2c32586450a3a16942d38139036a138431a910910a9111648c818f0d4a179c2d183ab0b8646a40948139089211145318929124a27dc56c8e531c9618a40b787ed22131ecc10f8f9a8d4b168c4fc8aed1596299c2f88345225a2bac352877b15de38e43228625240a39145584a4395ce2b4c3c58b2b1682290c2248e5323de189438850fd8c4a48124b8c919161a2b344ff8adf0ae617dc5818adf1632139c28f808914da192c0eb8f9b058225c47f6c16903451ed60b78ed70f69222e863817702f6222a23cc02512323fb4863909f02d243f423c862521ce2b8c56885730be2191223cc753142e1e0c1818478a1fb2b9c3c58b2b218b392c5a05099834a06a407c80ae9fdb2c0c58c8adf09ce268686391a7213d11e64d082b3003a00c423c488ba16a32043be888a9d371c5431d4e7b89ce25c2706c76d0cb643126c9c45f0d01251637680a512892a16376801f014a11cc6874a4394ea2cfc3c591a11681247e53a85f114c51e2e59585a3161915ae5138a550be228ea012d1bb004a05fc2b5879307820f0c3b48363010a188488480a50351) (ReplayFast.packedGroup 6 0x35c069806500c6015c4c6877b12fa368470b8d9d0c761e643028d551ace12246bd8da31aba095462f861709a61acc143828d1a66367c4bb8d511ada06e42bd82251d8535ee03280630d0e1bdc6ad898709a613342ce8d590aee24ca6b3c06700c636446ca84d3051a363c3958d6698bf018c03086871b46317c6cc84d3099a367c6c5803b22d53556033806500c636046aa86871af5385e3d483450ee618943d183c9070936863bd87a9131a0e9447881410bda1d5c3b080d701aa1c9c3ca8d9d0c4e256c82c861a9b3b018c6d084d31b3a15dc3a689329a9301b449386b512a61d5c031877d0f5223c470b87870282463c37886ed115a352270bc77d11e21dec4be898d12d6035c062806700ca018c49985990aee385c6f28d7506fe1a1c70587971c454b5e10e90aca5ab31cc3438c82a5a716bc968c4cd0b9d432e865806ea59f1e9c8af52cda4aa087414a82d8a597415c15488a8a0af1b9482b52c9929217944b54c39807a30e285fc2e9217d40c60dc9030a43f1ea490f52c78152408249cc6f1127142163769084a2ef039c8bb51418dc64502815c0e52055137e03f84dea04f06cc8134ef18d0e4404778825a9e971a1c7a582d493d327a420352c586660c8c06f52c387ca107c1998f66a58317fc60c52bf8ef61c943cf52bd8dea1cb295dc35906e94ae60838f0e880b0c4c20252b7868e3402831c71520c54ad627c861aa567168c958c12d0b854abe17e90f2a55b0fb41f580dea5571b5c45586a29f3337fc6e68ce91f32379a954c081010e14f2953c083010e1882952c39904da0e7a951ce250bb63862950c0f7015d4a7e73a81aa98a305740a88c50a53b097c10d46a18d421daa6bfd2231afd49ae23a926a9aff35fc019519783863af26fcc03302f648c2682c24d1bf131966828c65232e3102947c46f0a7d3fb615e84009be7075c7f64df188c216c42e74dc5810602141e24cdb9be2336c6e24a15942a0ac26e5cdf71bfe0afc6744dc7810e4a3a670c1d5078133760bd81a899af335c6f98ce10582372a66bccd7057a0b0c66e4cd799ae0afc6e3492f82fa24ba94dc2f705694a6617b82fd0dad4a5e17b82b0a52b373467482c31bfd3f2e0208fcaa5270d541ba5291852e3c62584cb1d16122c9a947c43100654a369448d0b1892055c67b528b866a0b7a944d28918b605746a0528982a2054c635528786020ae2942d27913cd4a0e21e850882eb0e6c80d8396824305d40d281c502414a0627e85349ce316dc0be8e7124ff394c3104e718c361874285817d1ce1080e1888203160538060bc861c9aff05ec90b4d219afe34826fcd27106e9373e7008dcf057a37e26b1cd4f1ac60af46b5527d873649ee08d876aa4f3287414b8a5aa4eb1b6c38782b0a4e30d5c1ac8032a4d7118491f524f86ba493a928c9f70be3281c2f889fea49f0d7c019521da43a486a924c6250c3548fe89e837706ae00ca91ec5730a4548e672385cca45f02a429d491f923e29b26bfcd7f02a63232914c35f072d489e0e7921d83920692784c20d1e11480e2ba8732a21715cc9014a2d813a069a497c5b70c3921be32e86e505521b5c437817f125e1e6c1e1486fa21621ba512ca2d0ae62892901c4490be238c2885c6e5055202a411f82dc9fcb1e5c3b54f4d8dca39e2437c2a90cba1b9436d86d70ac621bc2844f0187c23f922f4cb1b0bd22ca2758c9ff0bd22802754d1e31575341e14a8d069d0305fc3104dd18dea4952683c4dd0d8533ae505822514b1320629981a896e714547d74b0b885e1272584c4e715c12bee1d39076956705046bb4a518a1e0dca209c44f082528163288f4c93631bdc4d849fb9e4616024ecca0f044a297244bcceb1ba11b06593888315d911161fa81770781104e2268aca8623168c4ec42c98dee222a10fc3f322160efa012c2c9004a2cec1648025168e00941648311004a0b2459184130ed2087c01282c9088a17342f18b310caf189c5598f2688270b240128a09082611145988a57164616a479386572405111610f85af15f5104e4fd82c985920d0c1aa8413088a29444e18a04888b104c164835514aa1da410f8445140d104e3608413141a087c164876909d91b0620982c906aa296a222c6511e01104e32882c906b60d0c3609271082627bc50084451405104e164834306aa0d6c328821f0d821da49388f01142629043bc841314991b0644b865105920d6c58489ef14021de458586c114052c2e10f876915f7234c0bf86210c6e2bea584c897043e194416487691e012bee2e781a90a5a441244bc21f05920d6c1aa8897143e2934469862524723aa24bac6651a0d0b26164897516e629aa56ec17f0781288e22e85ce92eb0b2452a82c9043e0ddc4b59227144625d2546c3a514d31eac54644ed844a13b2352c6250d4913b61b48751114d0b265b984ed245e225c5348169059129a63028add15f6089450085a914d12b763a7865115ba2c9a57dc6051f3649fa164d22f09da225c1e282950592194488e822513de490450042c98592283244bca1322322902276cb73245e2bec276817f112d13b610f84ed1d612c060f781411a752bee10f8a4d02fe13b61e0876f0b5e234c3cc84ec92eb0904119850f1c8e173c2e6865988b21802287c233048200ca275c4dd0c150f46374853e843f143c0128b3b162a087c188cf6702d2))))) (q (q (q (ReplayFast.packedGroup 6 0xa5c66d4fe9810a020c7f450478102021490a8539065a411c3c182daa127021404183a5078601da7afc0850106424a435c86b1ebe456a809d0a1202614ea99fc031005e0d927a9c46f23b2421251cc2dd05be28e47a9533d805e16d4628c62118a2186a59cc0a10de20b7416f82a502122ce4019533ba6720a94514533980660614918533788ba13f481053358cba00bc154836320ae3f441e28563030a1422999c085010e3f42475c6ef08ea23aa056c2a918da0b7407d80ac8cc3198411b9084a6630ef43b5434b84760b62093c34b024e0daa997c6ad1cdd4c969928a3aa65b1dbc3b88a5d02662c6a995c0ff21d14ca63ae8785010a02046e282db0a714c9e2568c2aa64b113c517532381de03b460353218ea20da20c0c181004949ce96292728a5314a407e85570b2d4c7e07a8316a63b0aa485a4c25896a12dc6124c0d85e60b94606531b85ca096298cc28716bd4c5e08282dea62b145c7d753138ede1dc45668a27262304dc4df530fa61e308c60884af05222d8a987c4a7096a304c1488b64a61b274c09b8b0ca6171ad4928c76f0bcd31ee3b8876f0ad61db49288225162a31ec59d4f9f8eda1dbc7cf5309938e04cc4d348858ede1dc46688884a60f053c016826891ef011447b53058cc61b5a981c3a714d14c060e481c3112925ce1de8e5112e5367637b8d9d22754bfe33192fd8e321b5a486c3cb1c86100414a890ca5f70fc41cfc35b073d4be604e82de873f431c840839ea5ef0c346bd52f5852e38ea93ec3970736074493e8148a5e71ea41f49046a5e30f9420d52ef854a0f127e0c01d1f814bb638c9024a5d703fc0fd52e988de172a957c569255d4b9e280896299c3073c670434986920daa972c64103e54a8602c80ed05c603027cbc3ff05ce3e5a011c0310052008c00e8a288093012495046198c320f1243ac6e505520f0c1df8767023a21d436d46538586004c00388030f921edc8bb822d0ca6111c339500b8746402a95cc08506064ae24c1c55313054b8e071806ea5c31c9c2b487a0a5bf0c0c15c52dd8ab2127a96dc7a9255a1e821f3cc3f07ce457a96cc97b1162089446d52cd842e0ac2964c1cd077640728c7c56122c1462610b8e92a303155c8f95175803645d2628c1cf030d30fe0e9814c91c323846288c3e901f082415e880ea2eb00bc23d50a382a232aa821c683040e096280bc193007e024a7efc82f0fa13ef690d81c503493db607f82009ecb05340a580c7003601d27a5c55f086e128279ec00f00263b1a79ac4ab1fbd3c1e2188e52915b1b8445647098aaa1c2276fc78305b13ab637582d89c4714043104e179e02407c7a9841a9b6f03b479a806e9b47014c127443f8eca1874310843f1ca536862b085089b3b145439648c5852a3f12386c8c50e1a1b526ccc58f1e0d3656283861a9b230e848054d8b81ea151c7614d7b8ca24b3433a4d63866a1eac20f4d5b80a6371a6a7c5292145350617290169a770ab415080249a67070c04181071dbd33be07a8f6498b7016479e4c4b8d323eea4c6d2931d25261e2a891749267040c03081d51ed9242e2a584290915241608881af02e1086615a82b104321b5247fc1bf1f7923de21284a70b7e1142473c0fd0aae14a4056801f0a1123860ae815719dd22b632e86d68af715dc32440d78e161b5a06ac953118e25ac2bd85ed028222b42bd837b00da035c06a806700ca018c0308bad1b22316c6ad8d7707520ff43d482870d5a1ad41468d4f1ad600e410382e501da01bc3de87c31daa207c16a83171b46358c39386c90f0d237e3758e78916b0d341c24629879218a2459c0ed00dd22b62bd85fd11661ea40a0876f0c0225ac3c388b509a6018c35686b30d6a25f4456898d0de21b946998933130e15dc37b8d9e916b1ab4359897d215a25da459c14106f625ac06980c500c608041d48d3b03de244a2bdc0d30af618944b588b3018a080445a891311bb07bc75648b580c601842f69289116a462447f88d6916b0ea446f81ef1b7122ce47883a5230115ee2bd896b0042008c6258627116622d44e29205224e239c1b2806d11c217f43b785af1b16186c3b58463117922d662588b312d6189c036806300c2235c45a864103de241448588df231223dc78d8d8b02ba05442648c58916b244c62580c501a6080446b806700c222d42ed8c671b6e054c1d4918911fd22d6625896b11663a9c03180c501a6080469d857b00ca0f242fe83a90c020e7c3b492d0916725ac2f680d3018a23746bd88b3224e22d410081ef1a8123762bd8d95240a449c46e4d9592d617b406980c500c60184100928c9a83019c0318d409af725ac2f68d7b0af6034c062806300c236641008d949a8335042ed8dbe9b33018c03087a90f42102c6cad2891e35362e84885fc9a870f342004c4b91e2449c6254d0d8cc6415a625c96b01a6031403182011226312c0f78d0d02a6350a6c0c17f10f52c063b1876102fe410c83d457b92a615ec489896b01a60314031877d11e208041d48b009af7019c0318e190bb635da6b6c5fd2519359e2a982071e95357626e86d49aab13343004d518da2142a6a4c16b1e4d34ce06b80d50dca1bac393457b91ae15ec3be88f112a64b244a480630bfa05040998cf698bf121c2448ed08af701b449386b512a635241d288f1028225ac2f6806d124e21fc2dd83fd0ec2) (ReplayFast.packedGroup 6 0x32947c2c2f11f091c1e34187070c6632c40d684b9195e00ec62d807f275d3d9601d8c5a8c6703ac65a93bd193a071465080f30a8a072c64f807b035a4dcc652805d03a232b4178885d108e074c65c86410c6630dc256857d0a26030441580db0c6218143038cb318b6458401d8cae8c674dcc652805d01d632d49de8c9d038a328407985450396327c03d81ad03a232b41788ef9100a18cc9d9837b1ec94f062528fdc8c6703ac65a8545277a32740e58c9f00f606b49b98ca500ba071465080f303a232b417880c11056074c65c84d9196e174c31953b3a6e6329406390e927654ef69de93bf9942055c7a853bd81d632d42a29373194a4dac0e181c9038e30dc64f8cb9195a03bc2ed8eeaa7770dfc6a553b39a96328a075c0eb1ea13e169d98cac81d7036c06380eb0e0e32ec2698f84a767071c0e893b2a773055c64e53b7842e0ae29dac1d303924ece64e93b182ae32829d7cf4b19654eae0768f50a74f40d46584389871232b27a8d36b186d39960e28ca11956058c1488c3681d703ac383ccb721ba058c0e28ca081d74ebc02c80eb194207140e181c9038e327464f8cb9195a4dcc6558ca527560a349d3870681d732ac075827b194903ae06d93af02ae32749d88cb101d606b402c81d1195a0bd40e58c9f00f63be477b8f510c02128c2668e6509194ec62619035093217fc21c85ce9ea31a0c3438f5119611c1e17a807b035a036c3ee8eeb104e176c3838cb10d063d429d7c555275a32e40e990dca75b154c2a4854f196232d465984bf1cdd4eae06d80c70e520a34654872b196a4ea6269859aa74f03b46544e7f85d239fa9d2c27319554e8e65b9035195d4e860778c5aa73f159c250539d83a2053a7bcc1051ef1464e2a1842709e139fe13b8ca884bb32a41468caa80230eb40b9400b837a016c1bf800b1df23b74402801104b9002e005800d2325216e39580f505c20c141808ca5194e4dfc6518eef1cfe216a8abc25d0fca455a93dc11924f54e6e6598f4b19614e660ab8ecca72f176c7664e5f8a8e397a9caccb521b6040c25f8ca1186e4e4e0b18cb6a7231cac18c4fff9ffe32aa9c7ccab04da328a9c6c6b905714e2e030810101bd4e260d982e710b93b3e767825a9eb70b941758ca91eb6329a9b7d0db26c715142a18549196232cc65d93078d263d2a864c4c11f9120e621a90c88fb3045c0a44147840e0b942a2805f01ea032c2b48563197232cc03f8147194206d4320885d108e1f642528595195d1f662a2857d0b2a43820a3c07f0a8a017c9c287d910723bdc7658ef904ae06fc0dd837b193a051c64f448fa70a017c65480f5007201bc3de8ed5091e329417282072302095c65d837b0ad2158c65c8cb321fe06fc0dd936f1939123e9c28ca901ea00e403787c5109e1ef44188541091e1a0c9bb8cbb0ad2158c65c8cb300fe242c2ed8c9d260e42041c88c9f195a06e49b1448f8a8203d47a18cb30ac632ec395848f0b053ba607f90db186e4e1401c93869d9b053c64e49338aa224cc65c4e65884a32ba3ecc4290a96242c24687d919761a1c13e8ca48fb34e247328c9d038a1f62732c5d70bb632dc65c8e6509b2399c84885fa8fb303fc0a49081029a3ba400d8c9f06f60bf41848303060e1f646548cad194e329465a80f5041a3b329c4c0db0ad232e42e985db196e327426c8149003639d29c3c0ef00dd4e1625684ab094a30dc65b8e65195d4dee18185630da23cfc28587a70062470c159485b857a0c621c6c38d1955123e256855310ce3d0c247937b196618b442d8cb887130e2465553839cde32c26c1c05d0fba3b1c422801309ed1c061db80cb06020b346c183410d721c7c39487011975472e03e91caa70342ec64f537fa302361a9bec01305a9460607a82f3095a260a7ecc525230124ce2a58545196632d404389329d830b9402e8ec70fb63b04102820d10ae0aec653870321723a4c35c83b71621361e61b82851955217e001800d1b0d216e2a2937d10be216c77b8847091a33bc2118013084a144c7ec8caea6fb0ba439585450e0d3f66174872b0a8a463c72986170d72327c0dc81b7195a32749be8ca50d0e1c0c7ec8258a6fb0e449b8537b801e0ba439580f50a8a017c7a08429084a14829bcc26d19554dde65482e901ea12b44c19375994a4dce13d8caaa6e306b40a6536fa17a327a9b6c2d519614dae1488caaa6d31a1c21285530921448e3489122a6cf12ec6424d47813a06aa64dcc9b192612b47184c9b894a12a464d4ced869a4432660c15b02c2058c6764cbd997a0b0415e8cc0997b32f415f8d46a6cb03b40778d6893cb2d741ff8b60932f2ae44de8137143d264e4f289970266264a4f2c12b025a27929b1c2e718b54d862a286430956160a993d327185d4d269a482dc9f3f01447cf535f83063e0a9aec3c5039a0efa9adc76b076e1b6a9acc76706e20d5c1ac844100aa00ca9abc11d030d230632a88c0a24b16a48925355852e41829a9c087010a3f3a9a7c6ed269d4d460f081989b4b02040428da4a69f11bc95449b38dde26ca9a6c3e524293f9e04080851fcd4d2600c80292691424e2059092a69702040428f80a6930cc41274d1385820afc6894dd99ebe37628b3c087010a459a9a3c21d05ad448604080852241346e0a98d1aa68b1bb408784652551411e8499046a6870f941968538a683)) (q (ReplayFast.packedGroup 6 0x32ec77c8ef701960044656810d003600b4659835f05720eac8ad8cb90aca156c6588cb50d0e10a47a1848d06fb30dc251807486bf32cc65d854100f602e402e87dd108a3be477b87db10ae1ae474b81e70c0e32e42b2855b196232d434384290e0612342ba84f083cf1504017801b09ee13cc21484270a2632c4657847b097a12e47798c36816f1504086802d0ace15a42b18cb1197232cc303915b08520d7a008c38d194a017408b8c9f00f6046405c810d005a0f240dc80b709761c2476b80110a82159c2b485630fba32c465c8cb3108a181c8ad8429075a079c27b40118e123b5c05b84bb022e327c0dc83c9071a329403d811b023202e40168b7100221a0c34d8cb10702329c350837d0d721b4465c8cb30aa2181c6c14381837202e4086802f041a0eb48e58eef02e6152c401860519663bfc28886b905390df635086cf10850046013802101d6037c3848ed7016e12ec08b8c9f03720f241c68ca502360464086802f005a201c7b2837d19663a0c3508e6d194e1814008437d805e02dc7b284bb022e327c0dc838d194a046408d8027004203ac06f88070e12208c76b83c9021a00b45b88e7f0d42329c3ca83ad20621dac0b9838106fa19343044e7f80ba2dc435c87950ed61b3c73f4f65816e12ec08b8c9f00f602e40dc838d194a017401781190236009c01080eb01be201c3ee88450e123b5c1e4810d005a32e47b28cb30c0e456c1d68ca70d421ae47b7c4f70852204a7b2cc9f1d063c2630e85109d07017435c86d11cff3c246534807900e32e42a88813a73e32c2403cb71273e32c42a28cb5100e152c65948079cfe163c3858e528e1302dc25d8117193e06e41c68ca500ba01ec08d811901722dc406087090a8a150c6588cb30d363d2a384c02f0232046c05b8117193e06e403d80b9071a329402e84bb0182009c01080eb0a82037c4098cb9103a201c1e4802d16e232d486d8f6f194232a41ff831d0e521c24658854b196639fc3418eef194e1b443504e7f8e4e218636688438f2a1daa384cb710e11204e5b885470aa232c4384c69b272a45a225dc021004e03ac070870701be157465a40b7822e327c0dc83c9071a329408c80b9021a0084013802d01d632ec25d80e10e0e037c65a85590ab6155c6588cb919661a1c30380b710c2210c3848f0503cf1ae43508ca6816f1c1c65a855b1972155c6598607016e3b5c41581710c62063c0f38e77194112ee65d8e7f022e327c03d80b903720e34652805d1d061f7442287db10ae00bc7b28cb910261a1c6588f4b093a432465984bb196a181c6638cae902702e438486b910253d96741802f1faa32c461f838d194a1a1c08b8c9f00f602e40dc91d29d07154c2a7939a9cff1dec73f4813822e327c0dc83c9071a329402e8119017200b44094e7f8d0632ec08b8c9f03720f241c68ca500ba046c08c80b9005a2dc43b5866310271a84653820d075a204c14e86bb1966472c0178021004e03ac2a085490aa6142c65a8cb1148a3f22409c07b017204344098eff1dae1f540b985530a9e18146588e8319651a861e082b8871b0e34199469d84fa30dc1c4c27726ed0d7e27b83ab27190cce075814c81730b841998cbb005a02e41af869504d10d7e05c93a519520b9c1c443339cfe02e2175c4ad1ea102ee34e86a081730b84017801b0042009c01680eb194a0bcc17882e505d632ec6568ca9194e02e487b938b194230dc199922306be0acc192872701762dc4891435f994a0bc465682f319760d7c7adc79b19710d7e65282eb194e0bcc65d86d119661ae41788cad06660eec64f83ab05ca32a4075802705c202e49c58c37004243dc6508f5b196a02fc086860722b61fcc42284f709e610a48708cb1206a4e4a199cca505ca32a4075802705c202e49c58c3705e232b401090f71942037c1758ca705e632ec0168b7105723a4c19983fb06be3d9405dc11b277102e665282f31976158c6598567196210a42b48cb905d6329c1728ca905e232b405d80b905c20434016871f05660ae416683ab0776328c64f820722b61fb43d980391ea13d6e1798cbb01d615747ad4f658f2e1b3c3b54ef381d643747798caa9e1f06fc0dd8c9d193e045c732c0eb0291397e0da8e5e8c670bcc2ed868722ad13162a482f51df1126e17e8f0e83a33b2c78f40eb9ea207440758cb50c6632c406d84b709664e8a0e8c0eb196a07442a38cb909364ed461b449b81d632d40e88543196618cc658849b196e1314737449b81d632d40e885471972074c64e81c902b232820e8c0eb196a1c1c24d8f6519423e1461b8e65195a074464e93af01d632d4383863319624dcc65281ad018e05648518cb7098a43a41458ca322fa32a2732c0eb196a1c1c24d8f85186e18cc65880db018e3dd464e8e65098a126400f80749ccb399465b4f75a6e632940758cb50e0e4ebc0d682f11ee94ebe0758cb50e0e18cc6589373194a036c03f807b017232cc64f8437039607340e78c9d195a32e400585d50932131465b4f859eca32847c2807b193e072c9dc4f8581d632d4383849b26e632940d68f850fa53d960758cb50e0e126c9b98ca5035a4dac0e181c7186e327c656807b05e21f4a383c0ef1ea1126e34186331962126c61b84c70c6632c406d849e89371a0c3198cb1035a036c9d78707093642842178cb3195e01fc7b253afa6e6) (q (ReplayFast.packedGroup 6 0x32c405c810d1dba176c7ad40b782e64eac0098cbb26e632940088c9d036e01ec1be8cb100b602e401680eb07ce1f54775838d02de1fac41f85db194e0eac65c80b705721ae43688cb308521a7c27b43e786fa32c40088c9d0042009c07585410a8a037c132ccb50206079e86d826482e74eac0098cbb26e632940088c9d036e0df465880b9021a00bc06e8309060632b4653837f075a079c1c681730a96181465987210a21004e9b98ca5002232740db837d196202e4343855300260f9c65493ab0d360dfc3508cac87cf004c06e837d19624dcc6528011193a06dc08680eb05ee0bec6538cad041a0eb41bf863310da32e440187eb0d3e05ca009c37d19624dcc6528687002232740868021004e03ac1f3801301c21c1c9d583d901be32d4654837f0ab6155c6568cab197232cc2048fb510d5004e1be8cb10aa64dcc6528687002232740db807b00b602e43ed87dd1d9620ec34d82d500260504248469b86fa32c42a98011193a06dc05c807b26e632943438eda87cf0df4658855326e632943438011193a06dc03d80b906f63b6c1ecc37d1962004464e810d0042009c07580e10e0e037c65a855b0aae32e441b8cb282df004464e807b036e043405c805b0fb620943ea87eb204e0f640b78ca107fa3ee21c6c011193a01ec0db810d0172016c3ed88250faa1fac7f583ad1f2a063c81383fd03fa32821bec38d06fa1a64652437d87ce004464e813d005e009c0088c9d07ce0dfc65680b9071a1a0c34d936b186e1a841bd80eb19560df4654840907f621a465a870700b6472c65390bb193e01ec76387d30fb6081c251885719461c0424c437da6d630dc34d838d0d0602e401793ab06fa159c24c84a310be1f4a1bec0b927561a6c1c686832396329c0088c9d07ce0dfc656837b19760df476086cd00f60ff49c0437d997600bc395837c8d9b4eac760831d001a470440d46a185f60c046548ca72756472a34dc69b26c632d234dc02f0a824712344ccad219e329a342c011193a008401380eb1fc604246568f5706fe32921c6c011005e0e3424e43e78022327405c810d005e0f9c2a085650abe156465c8cb3196a06fc03f87071dba175465b868509861272342c3e70aca32e40088c9d0a8206fc2ac8cb50e0e02e42af8cb300fe016c3ed8ecb0d061a6412d8ca487cf00bc1f384988bb31764037460991661766002825687cf00441c6d36b186e130c86e43818fca3c7a199c0df27160414132d3b1186d079e3f68805041a06e61bf8256802300bc0f38cbb0702204c00881e719760c1c65281b90606329c762837b066506e600881e719760c1c652805d022e327c1848cad0606329c1d6820d05fa32a49d581b901ba01ec05c810d005e200c4028eff0fd63be414e81730a961ae413243818022079c65d8307194a0c0c653820d05fa32a49d58309195a037408b8c9f0236046405c8b710d061a6c6588381101209620f3c01103ce32a417b82f9194e32941c6880307ce1a0c77743e7871a200c00881e719520be465282f7194e08349b6801101ba00bc250438d822e327c00881e719520bec65682f7194e0eb417c8ca5041a06e406e80b9021a00bc77f87eb053a05cc35c86bb04cb18142888cb283cf0e3465881e7194a004406e802f04ca12821c6c1e7194a4dac61b8059022e327c0088305195a0bfc65383ad2756032408680eb0aa63b4c0c7838d07fa0ffc0fc8ca0871b4eac407938e83cf00bc0f385490aa632d48648cb083cf4eac7a881b9022e327c03d80b90022037401780eb03ce32c43438edb06f605320f3c4a109321a0c25187d28373004406e80c9022e327c08d8119017200bc010802701d602d40dd81af037232e46508cad1cd64dac87b8305197630dc6548ca503ce32c44c19181094632d42cd8f030e860f9a0f3cb710719004608d8119005e2dc40f3801119620e3634784a086fb432465a435f99661a0c7a5401186be32ec013802101d6079c06f80e1002232b41c68ca5022e327c05c86870aa6176465081af06f91766070936b21b60ebe9c28983186d0df603d8edb06f63eca1afc027004203ac0f380df01c20044656838d194a017408b8c9f00f6046c08c80b9021a00bc0168b710f2e1e6c3b58cb903760d7c659854d21fe181c06087db0fba205c76b8ecb108a456c1d5837d0572329c8e58ec50d060dec39383fb0e520ff4195831d19510df635c86631edd0d7e3668f0883cf0e3465286a10c12329c1068541002232b402e8117193e01ec08d80b9021a03ac1be8cb10aca157c2b38cb90c4632cc65d81bb0c0e1aec3ed87dd06be1fbc7db8ecb108a3b140f39075222e29221bec709196a0e3465286a10c12329c106854100ba045c64f807b017204341be8cbb0ad2158c65c8cb303760bac0608ef91d8e3b5c77b86850d12456c48583af0bb10df61068541022e327c05c801b05aa1a1c40591cb107606ec1be8cb90852158465947098d421824653854101960044656838d194a045c64f80b9004e15647c8855b196232ec65c86870376472a350d36b186e03b412e4609802232b43048cab07164dc2304c541071a329402e8117193e01ec05c801b01821f6c77c87dd1dae3b2c77b8845016e32ec304855f0aae32c465a868726fa0df62a080cb091a219c1be4609822e327c03d80b90a820e34652805d01823b5c3ee8845016e) (ReplayFast.packedGroup 6 0x32ec2b18569196632e403f842905d63c3c3ed885d1df23b2c3de8ef709164e5c1bd85d91b0d051e172830d0ac632cc2b48cb905d601fc383854101ba03ac0a38c370072123c62d81b519410746172800b01d61f04402860921ba0dec0a7417385ca4eac02c868310be21742a48693197502e632e8680802702e40818c37002632840b7c00b01d6055c0a2c149193902e6655801319420a4461b80b92725004e0858013196d042e08380b98e7615749d44013a6d630dc00580eb0bc6004a05bc42f26cd02d60058e64804f1b9416f40219d7a327a009c14921b90046084849a80172dc4017837d1962004c64f811d023e002c2a085530aa2152c65d8cb91966185c43085108017004464e8021004e03ac0f38cb9001602d465d856901be09940088c9d277e0df46589385016a32ec0f38cb926d630dc0088c9d0172016c0b7800b07020ccc0b987d6816b002c0f38cb90042004c64f80b519523df465a837d1962042c6528687070205bc0088c9d017202dc0d88ca126d60eba05ac37d1962042c652868703ce32e4005838102de004464e80b90042009c05b81b119424dac8168c37230232d2005c16f021632941be8cb10022327405c81ff016a09e465d8687001632b417d83011952329c42d8eef196a202c41d910126d232cc72b8cae816b03740b7810b194a079c65c837d1962004464e810d016a1c1c9d58cb519521a1417e82f7028a32ec65387e70d0e074213cc16f021632940088c9d017204341848303195a329c0de837f1ec507fe0b7810b194a079c65c8013193e004464e80b9021a185c659807f03fe09e465d8309195a06f47a7427983fe004c64f81e71972185c659860502de042c652837d1962004464e80b90d0e002c7ac8cad0d760c0465341ff81ba05bc0f38cb90022327408680b50e0e4eac65a8ca90d0a0bf417b81451976329c3f0883f04f105be0858ca503ce32e41be8cb101d605bc38393ab070232d465480dd0d0a0bf417b863b1976329c3438f1f236e09e20b7c37d1962004464e810b194a079c65c8013193e0084013816f036206f46508cad26d61e6c61b8cbb03fe40b465a9181195243cc206916483ff032406e8e6707d605f40ff416f802232740a082ff195a079c65c838902dd0bfe1be8cb1002232740858ca500b602e41bf82ff071232ec1998ef90f8220141ec84851a9617646c38ca287b302e40858edb19490e260858ca506fa32c405c86871db60df4658810b194a1a1c37a81e71972004c64f802f00fa01fc4bf8ca71966158430b85110da6286217fc10b194a079c65c8013193e0df4658802f01ba0bfc03e807f194e32cc18186170a2232ec3698687143225fa17fc10b194a004464e805b01723be440282ff19760c0c7628ca685ff0df465880b90d0e096a085c1e71972042c17f8ca7060e32ec03e80b905f232a49d58011193a016c1828cad037a1f74422827901ba03ac31d42798026327c1be8cb10c0a185c7828cb28217079c65c8013193e047c08e8011193a02e4086802d16e20e040858279197602ec199826906f63b740b9c1bd02e509e61ec827d186e0df41c48cb082170f641be8cb102161a7465d410b8022327409f83d90ada079c65c83810026327c08f811d06fa32c402d80b90042009c01680eb16e202ec199856904d2217406f87bd0f361df49528399194609cc13c8ee902150f660f38cb900223274010802701d632d4816855b1942037c0818157186d0e06010802701d6038438380df0ab632d20f3d37503ce124465041e783ce32a41be8cb1097632ec343838100223274075840909ee0f641bd837f1ffe32b21c0c37d1962004464e810d05ee0bec6538cad06fe0e0447f4409897632ec0f38ca90026327c1be8cb10022327408683ab02f6102417d8cad06fe45643f188fe8813079c654810506fa32c425d8cbb0d0e004464e80eb09ee0f641bf8cad195610240fc44f786fa32c425d8cbb0d0e004464e81bf0bb602e405b44bb83ce32a40088c9d037e0df465885db0026327c05c810d01d60bf425d83331dba12441bd837f194232b4206810507f605ec0fc43338026327c017802d00fa01fc6538333196512460f38ca9002232740ab90a3051630da0f3c1e71ea10f9e36892de871b1a1c05b41e7a756004464e81bf06fa32c42ed8013193e02e4017802d016e1a1c65d81e700fa01fc6538cb306060cce2b186d10572061428841e78022327405c81bf19560df465885db0026327c08e810d1dba055c1bd837f194232b420591e5075102de81c8f3d0921004e00980b682df1e6c65d4013802632ec0088c9d0042009c07582fd097605bc19941738f3632b20b7c0131976004464e81b700f60df4658805b017215042b185690aba1f746598cb9196a20ec0b940b7802632ec0088c9d036e01ec1be8cb100b602e465493ab02de1f7441d80b70ac615a42ae8cb3197232d40b9c4290bb60bac24540b799524eac0088c9d036e02e403d805b02de1f7442c9373194a02dc1bf8cad002632ec3cd8cb906fa32c40088c9d0bb6004c65d81b7005e2dc43c886350c0a181c65990590a2105be0088c9d26e6329405b837f195a004c65d837d196215447ad40b7995205cc1be8cb100223274010802701d602dc656816f0a82151449981e701bd05be65480b7195a4eac0098cbb002232740db807b06fa)))) (q (q (ReplayFast.packedGroup 6 0x18ce17893a08c1312a4304454d8a9a4352307c04f035118267b0890a8bb30a5c91a455f8896148a2a0c6eb20a91446836824904b90596095816489ef1b6c16e856322c513ce37191b0897f00c415882b7060631ba25dc5011ff5126e33581d089231b9415482dc891f1c2c3cf44098e1e3f6a1ecc1e108050ebe37882de873b0d4c6c883a11e2a106a123c24721190e363968ec90a2a45221c4ca0f140e15dc4fc4381810e1584878437d93c204ac52e436d8f06106a1afc7fd16421ff42f98af88667073c9264319929e0c64678816118a50c660ad815518810c2619a841a85ef326c2598c96853b139c30742798212398a132c347044a4a4414b8481032a0db212ec6ef0d01096e37a88ac84af18042e6420d8dca0aa436d41d18a02400a0dbc24706ed02ae05580c901fa16741594173818a24740838d5b0a7505be37186f1004905b607e80aa828f070c9498a14827f1bc4917413d8a8e070442e40eb861243d205ec0f3201102d621390d280270204009406b8bce347a009c0a51bf1003627d800b8dc640a2001d3751956000c172828d1951000e009800326de02d49df8c9c80074dd405a8c9d001a328c103806b0f7a3b5412b8cab0006004c070936b186e01640ab813d19422174205800a80d70034651936b186e00e405a8c9d0026032c86e81571942436c01082eb274e32ba006c2871955002e03e807b001a329c64f867d04ad000e05a8c9d00264dac61b8003195204149d84003802603849b58c3700b202d464e8cad037a02f477c880510ba1ef400180cb02da32bc0058ca506fe3b6c30481470d0601ac1758fbb1961002e00180b5193a32b40de936b186e016400980e1017a21743de816d195e002c0759399194232ac136813f194502f60018cad016a327400980c5001601f403f800d194e32cc05e8ca3041e356c657816d0f7a3b540dc9379194905b6009936b186e002c075802121b609e205ec07f196602d464e8cad037a004c070936b186e05b465090db26e632941bf8d4b21ba02f476a8caf0f7a1334774938282db4dac0b78c368007000c9ba413f8026032c09f4147816a32741328012827f3ba46258cb080070dec05a8c9d195a06f400980e101964dac61b90dd02ae328486d8105195202f46579035196212b41c48003001a403445940bd807600842598c5b0f7a003476a8256802704fc65880bd002615947878cb8802702f40098cb5027e32c40339373194a09749b58c3701d602d464e81bd036e06fc0d88cad193e32e465090cf010639ac6538cbb0e5604f41ce8f3a817b004c65a80bd027e32c412e9373194a0b949b58c372756051c657803b0966316c42f807f06bd051e05e813f196209749b98ca505ca4dac61b93ab00b210bc0a38ef900fe32cc0b6868310be128c737416d827e32c403f8cb30abe3eea0a3c13f1962051c24c8147002632d405e813f196209749b98ca52756159c2af8cbb19661cac03f849d0d060bdc7608cac828f4dac61b825d26e632940098cb50f820084657813f1962128c25c81d0804300ec25993868027004c0b9813f19620c640a38cb3197604fc658855901d6019c0b9833304b6433c65386bb26e6329410680bd04ba0b940058eef1006202c77f883f104e0a7438183ab0e52165c28984f30c0a05b40104333828e32cc03f813f1962156405e806704ba4dcc65282e5275603ac19991cb05ee1a22199c13f196205cc18cc68325b90bde05e825d26e6329417293ab001603ac1be8eda84b732b40e081b3197232847e98dfd1f2505ce09f84c11961051e09f8cb1098239ba05ed36b186e02d486e8541027e32c403380eb275a32ec05e8cb90a8e153465a8cb3097e3b8485087130b3502f69d68cbb027e32c44878caf017a32d425f81458d2643b205ed36b186e00ec05e813f196209749b98ca50a8612cc9c38cb30f7a05cc7a5413f801603ac09f80bd066504fe00580eb027e0dec766838d027e0c6465680eb036232847d48caa827b0dec00580eb027a3b3209fc38d028e32d49b58c3704ba4eac9b98ca505ca0e040098cbb0f5e12a4657825b1016209c09f8ef11966155c7ec82f70d723ff209fc00b01d604fc0a2438d801603ac199c14906650e0634383808667051c65a83330703004c65d433386661a0c9b58c3704ba4dcc6528c9d028e32d417293ab01d6260c2a9838d094601b48e585db194e32e42ad8e63219e37f2199cc9d04ba4dcc65282e527560ccc65d86870aa60e344bf81411db50cce0a380131969051e241825d26e63294172936b186e4eac0759181028e12b42a28cbb0f5e1a0c1998ca7010a0c0c06f8063193a0e041c4807f10e646cc659438980b23be462d87d7100a00140a08256870306f41c48cac86674dcc652936b186e09748c08cbb0906051c1998cad06120e041c48c9d200e020c64f81bb1eb50e260df8f5a87034dcc652820d00fa15149b58c37095a097417293ab00b2002c0758ef90fae201412b814102890cce9b98ca5041a01f42a2936b186e097417293ab00b2002c07583331df2201412b837d86fe0512199c00b01d606f40a24319837a32741bd937085ff0aec18c42f7899614942cb42eb895a4e1a13cd399194107fe1038039270e08b43ff87c283cf15142528faa828f32c465281e71946051c65d91811ea1079e172805f0e0e150400580eb26fe) (ReplayFast.packedGroup 6 0xe8c4788953028216843bb85e30bc2469461e8927118e25f44a484890266235c1d188f104a605044898131024a07ac43f85e300da018c02b84870f621efc0b3938711660a342698d6883d721fc033806500c6018402b815d02a207ac0ee8c57189e094c12a8c5f12a512264a48cf912a507e6143908c818b249c4be8c3d118e25ac06a80d3018a07e42f191a500da019c032806300c20e8c478887f12a646e40a08d37189a34f412a8489050e134c69a8d3f0c8e00e431693a09fbf0ddc3b485ce9fb702bc0d14fd98dde4152493c06d124d330611d8376924f1ab44934c3d922630f40f7896a987b034c062820100c60184946806300c23304626815518793f561e58fed1c853f3e37b8a5a9f9b1bd48204fc987921cf48ed4fbf81520eba7dcc34523393ede2e7876906e93ed6375911a9f57198c38c8a18945b07dc5164fa9855e0f127d2c6e50552420c1e1875d0ece1e1c7cec79120ad3e563b583bd25991f4e1f292150fa53e4631b8d249f0b4ab43eb4f7d8ed217327bac27120a13dbe36a86db06064b3265cc30119713d9626e8e3e93d727ac3964f638a2e219233dc0830cf5335615e8cd49ec327141fd4f23885e12f406584988c27184c2b09282812b150c28b857d1e4602527adce470b9d3d66227852288ab16fc02284549eaf16dc2da80329993389c3958dfe91d32a0456483cb15591a8647486a11992146c6cb4f518a921cac2c14f4f820a10341a04f3d841a158c82b4ec78cba3b1a68dc6e50cd60a9c36b4c7f9a3631fa78fc2a91f0135462b18d50925b02144964f1580f63e72787c1cd07724d5a6a0c4ad1a8127d6071898293d7145435e47b58b3a1ed483f49e387ca0efa182c391060926564fa89eb13c605944ca4f098cd2141c36e4f058a0a204a689cd1300053bce3cf92af0f413bc606480d903f53bbe22b92809dd701f41718ef89dd304242cd4ee58bda2b4a003ce271b9a387c70c80071bcd1b363d4918a8743449c1f483a10d993b8615488ac9dbb0e8c7554edb8ed216c42d9850f06ed3b6656785f716413b4e6b085cc9d9b14ec62ecc5d0a693b2e05486f11a1d3b1e11f825c9d830a9c335929c9d7f110c8df4ea78ec21e72750c43b0d453a0e9748765210917762f585a90c4e177273fc6f509e539c62bc91b49cdb17cc9594e658266444a72bc089268d38b68bb8ee51db1387626e8d918e3240a26c2c64d1b0918a60f786291d4d361e32d825c8c5318a43234417882e0b5a6c2c44304b9360e221821d04b933ce2b185089887310c0ad8cf29abf34c416b471d8e3a40a26a7c0530cfe3e926a5c231047a00ca6a2c5a3142133c69848cef825a04ac51d4cd387963efa65fc3471d4132f617882ed1bad32ee5a191e913c132e63b1875d0ed24eda65bc119273932d63b78ff28fff198c3ff4857820e215a625cfa3189506e617881b8996703cc9b04cb1a686411a657c4fd267932b603e92a09957039480b4ca98a9233ba386c6df0e1920ee016883a901703644054ca78a9646aa652c5152325328e3d58540994315149e04c9f8de2446a247c7a7091d326e0e28f02992b0e9497949d7806a4b8a2abc5571a9d261e2e98986920b064448240d78dbe035a0e5c6eb251506360e5818c91df1b7c93a483b803639c2405c3eb2431123631c89d6866739bc7e6853a85ff03e4819425181f223ba0f3c6170665001e10382d51daa1ef4405883b0d0e154c0f38e1505fe33a412884a3091a001c17584d119110bfe10382d51daa1ef401f82eb191208a41478dfe84a3081c16a880b10761a1c0f38e15100a206c179821d04a2326c70e852d192a37fc14980f50e560bfc0244c9b840e0b54405883b0d0e3d0c8b78c88992b1a1c8b98ed50f7a326c00382eb1929326e3439173101620ec4338c95851e3222648c6171cd9323e18186d1209d0bde17b8c9b095e12ac2538c9085ef0bdc64784b509623252647ce2d096e323a17bc2f71c5d32763228ebf0c15325e1e5885e989739340124c41825a342a352c5790e5a1a9432246158ed21d8490286151d0930de1d287d696e305046cd4a498f524b0a50ac33903ee10823ebc7a90fad24ce3b6913091ff18dc80848b587d2106a439c26304ce1c9a436c3f3078521ae32d908490d31db48cc48618b424ac242fc779028222d242dc6f120a9215e2ae80ea908b11dc69148378862468a17bc2f71c651ede377832d10e10c263d583088ca704dc0cc4229840e0174161803f00f2200c32987c90f6e1ec47bf81270451209e31c861f0c3607343b087a49027037c31b871f101f187c30d901d0ec21d949028a170f4a42ec36e48098c6e1c7c4e24807811e0b2a3ffc71920521b7437288aa82eb1df40ba469d8d3a32f465f47ef82820e1a0b2c14102c91fae157821a8fcf36d46a9815718e51f961498305860a09a23f1c64f22691f860c88646873b0fa41ce47d78d9a1e823e9c3e50d9a481205cc6e101711ebe3d492f08e87110c89f473d8dea1cac66987a48e2701042288fdf01251c260e887651c451c1e7c58fce8e07134c2c947018e7a1cdc3c346d38bd6496a055c65d03a21bb405c9141041e013c16880aa8d9b1ea420e841b255e1e7a05ac54f01691a864748d848d3b022465e8d450586357a34dc089057e336a21dc43b09311a261828ff0816303e405846858e16409233ec77b0f41)) (q (ReplayFast.packedGroup 6 0x28a602b8a28a01b015c962500980ae4ab270bc0571c2d401e02b9062a003015c9574df980ae37e26bfc0571afd371e02b8dc69a0b015c6824f0180ae3c027ffc05724713ff602b92709ff7015c9354ff180ae48fa7f6c057249d291602b8a448a1f015c2874fe380ae488a22dc05708b53f3602b91449f3b015c8794f8f80ae433a7c5c05721c53c0e02b90f6864b015c1924e9b80ae40da735c0572059391e02b8e6a8657015c19540df80ae037a019c057006525de02b8e46821f043c1808f031f162b3c2fc85e71d362b4c513897721613a6e3d38c4b0eba111474d83a918313e2e7818ebb021d3c16374911a9e072b542f38acf0b4222045654e9b8f4e1df41f88753237a3a6c3cf410f821e2b32772c17f218d3b6686390810731246e0f4835523c627dc378891b05520a5492a8ad89a8b3e6c69ac21d067b3efc19e90b299bb26c482b410f959e043c2f382478b423e3a087cacf0b4234d4180816f021e2b542f38adb155e2b4c66e8a27048e009456c914908863e2a66ec5c108863e2c4fb82250626259416290c314c5091e1aa911b048e27dc18991e306ee075c10e8a7794ee06aa123c0a9048e0aa466e901f13623e7269ac5f90bce204e2c9847715b62b2c2098d4515a50ec655790df13ed0c0656683b11dca0c043d386e90bce2b3c2d085c326261e1a25dc0570dd21e9c3858ff90a0212ec69a8219104e0a8c1928e9f10250c065438ee507621e9c3748d9922363b6456a42198dd21c2c28084bb09e608643af8301091d1a8e73786a291ff015c3d3870b0dbe3fe485287570eb223fc24789c50daa4ab430b81f7034934d602b80dd0196036c7824a058ada3912445c1371d5d0ec654383b115aa3b945668adb140a1ea4781862515a6179c56786470b42075c2e185c1088619142b6859d15b23f344fb829724aa1bd48128d3511153f366ab90b326253c0e56d912714c60d343d48acd1e06355c4fb8acf0b421de48578ad7111623c456c4f038eb61d5c83f861b138a3c0c56c4a0595b62b345578ad3140a18942f38acf0c8e191455a8e8903ae15b44df844303561674859808915b24d544fb4a0595a6281453185e71fc627dc3be90df07923f343d24fe3959e2b342d08e8908863e2c7c7d2b1137d3e2e859906b235d34ce02b80a9216646bc9638d33035128161a68cd31c8605a414a861d0e122b3c2cf8a0515b10ece3be83b29e071bd426e8ec89dcb2b3456a8acb15a649a45674d458aee38c2666c7630ece0d5c2478e9301ad0ec65668ccd07622a1c6a28ad50dd21e9c88d8ed9944e138c4fb4d458762333475d8ad10bce35126ccc7a71c9a1d5c1988fbf08da083c6cc82b925be0c043cf4d9980ae1e9c7268331224211b43ac87570dd21c2c247870d05461d2c6cc879c9a8b168c8d484431a8a0a7e05492c70352137414f4ebb8dd21e9c88d4e658cc64aaa6a2ca271a8a26fa6fdc6e325f936068d48443193930de3718d9087630ec456643b380ae0fa461b43b18762333456a8a8715a236041d98a269b2b294c78843b387662b4a6c0c7a915b6168c49587710742298c1a68e4d13ee222c56c86e3223535a66a48ace91171944445910d0eaa1bd46fd4d578f5239321cec77d07390ec65668ad1199a0ec45438ad515b2447410e8aaf1ad2298c8a48d572016289c6c085bf06d5360610e900b1cca289a6b4c34d0796390c669910d052a05ac4fb89bf1acf1bc405482dc9a7b4bdc39743b195a2168c6668ad5150e1b8c69e877d1ace2b5c3318d910e321b5c26e82950c1618943d283c907621d4475d8d569acf2a1c2d190ad043a355c8578775159d355e1a1834706ee289a69ec6e31a7a298c5578e43052a4bfc56b4d3d8b46193c531834d1f1d34de18082191a5e46224a4cffb1292035a69ac34d14c50e8602b877d074134be3b092830c264002686c1411a5d33365658ad1159a168c56a844f0bce170262fc6630e321b7262bc77b0e32483c6c847398cba1db427987391f45313e04d853a91530aa4454820c989b015c0bf83d50a0e48c261ec0b32266013c05c4a519b023a021a0d29901f60d02525ca4b0776388a525c6e30a021e6c36c49f5a0fe4b9c3b2850103a24b2430f4413959a104c56a494180ae3d5c6ca803292631b243d146cb92c6250436589309363015c7c5497d8f8221024bbd311159925ae38c8d0c92b7015c528495383ce1b524a4c6691b41249e7728ed884b70a5412d491380ae1ea4195870b0dbe123c20f8ccd0ebe13cc7b948f18e32453246bc6e50f0d10ce15280a911ae10cc21e902091af015c5258df8918f1dec33e879d07921bd491083b090ff198c38c86d70f064532244d1970355121e22e85ca83170eec0c540d5a4f60522030c6551361015e06a806100ae09561d3828306f1094e17989f483d710942284131884a359a092c24905bd01963d4842080c3231c06a86b30d5a25dc4be8057074e019403092d7052503be47191db0c4a1bd44e240d3a14a0092062cf7d06ed01b61aa89e280cf3b543de88b280c718142844057818a231c61e80d300ae25ac4a9921b02d23c9c969895a80af244c8d2892712fa12244a48131024a04cc46b83a311e207ac3bb887f00da034c033806500c6018402b89530282094c6ab8d37189e121c7818d5901de432c1a7838684a7469461e892712fa2524244813311ae) (q (ReplayFast.packedGroup 6 0x2b637280ac85e70bcc4c14f358a8a3cd2880c1b525c914466fa8510a05b48548164a29a42a28a287bc77500c1341668283789a0f359c68392c6a1eb4aec0a54ffb99a23fea386c7610e1943ce1468fbe970f1bc40508b868573029c16f82dd06420ae2878c46b08b23fc2871c4630c010e2e3bd838b072d43861208378a1b71da451190daa1bb0d543b88fd70482423286dcaf71ff93e2e1fa83f31f15256e1d382618ed216cc2d8895a8437098410d424d8c4a238a11ccfdf0b9e093411c50d58352459433d50d38ab615748a6421b854a086a867c7a907ca19f27b0c55b0aba3d82865c03308b2015a7c1cf83203e05dc69d80dea193060c7c8861f0ed233827c8c1830c411cde3d383ed03ea069420f81cf0e6e3c9278bd21f0f5e4c0441a4edb9e1e0dd276ccfb706ea3a7e23584591ff91b9e373876d20e53a761bc8241081f3ff41ba433582f637e40d483c5034a027420791651f99060619a818090f321e416c4239847225da748c6ed223535ee0b492909ad303649064d37a1024a9238bc04f03550fde1fb8717259d333e2d98a8c99933d5c30d4ad58486402a546c245046a00ca092c6ef0249265606480dd0b3125ce8818e9d0b3121e643c82da87bf163c2c380de87370f7c546438b87160e6a4a9c76f0b5e1daa2c8c16b1c9516262c4859101bd252615282d887170d4c1c583749253027c06f492586b63b6248dc2971bed226e89385692049217e23585ce906f15a481848258e4a1c8c06f471187e23b62380ccc91c3d1a8e6688eda876b33441da43dd8152069a1dacedb0b990c063519028842f085c15b41d586b6073c1e04147a1023e0a087c7a70e161b7c180848e81a71c440ea8dfc80db051c3d3810f132a0ed41f28b0f15960f744fb80d3137e023c2998f6702d201b444d8a268a830f943be91270a824092036c3b500da2652299c70b0dbe123c79587630ebe254c1e0433f867e3a7a1dac3dd13ee2a1c56a8995028e1e9c087876f20aa32d48528acb15b20ed42998a62876b0a5c1a683b502d2333c56885af1f22188441b92328a8325cc85a4533828e40941f487a7021e1dbc3808f1687f71504069c76f01a50f760878a35028d0c0669b894882cb078c2f68164828f2b541ee83fb028e289c0958da906de298c64a8300828f14cc54383dd12560e84531882507920e9c1ee892b028d209642f8ace8a670f74036c53300d91f6e970879e87bb2abc56d87db0a662b544df892707b91f6e29987db021e2a1c56989bf212a35a456847db955e0fec56a8d7b0bc62b6c1eec3ab1252249456981e1232a3adc9308ea31d22101c2b8872b03822b2c173891b0fb6289c4128da907b935ee557810f0a66178c56a89bf15b62b4c56781e92192498432391951d46233c3be8acb0c4a189c39583c9061a0c4c56887a113ee16bc83f87831af62b621fdc533137d07560ea920d07f543265578ad3137e42ec75150c386420cbc06f50bb950e2abc1e58a62a1571dbc3b5924b0b9214d2851c77b0e321e92299c9950a66043c3d4876f1896043c4ca85330c02428c366876f0f521e1c2e881ab00a20b4a851d095214307d42e68761102541be0bb900ca0db07dc0fa8e67125a05fc1e14e13865a1b32708d0950b9a16cc2444ce58f5210347794ce39c26339428b851519c53396708851b19c9384e6738e1b0a32384a79bc2e31bad14ce4ca810f0a663cda835c7270f4514ce12b876f0f521e1c2d785b3091214cc9164489891206a279bc10f0c0242542e685d10b6616c423d8f3700a21222597c7a1165e1e7a831c601212941663138648a0a314041ea4a8fa1022a3a660c355198140de327906f0b9d3cde8cf847a986f140461b4ea188ba48ca4cac9270c02043c84a8aaf159e2b4c8d38ad086030c0451349138e4e1e9244bd0bd1f791c363b287691d410c0611289f6848f07348fa410f959a0c04087824707ca1ea438693011e6d1c36180810f048e1c341f292150f520cec20f8e7703f603e408380c920a2399c4898301021e0f943d482470676107c0eb8a69242a0ecc81b85f90bce1c3414381cb132a3d9c66b81e705660074018847d0a6e225a828c301021e091c38683e50f520cec20f81fb0192041c07c81d7242a0ecc53490371e563c943628017067617e42f382870e6a072c4ca82b3003a00c423e853b112f104c44b503780da1c3619d818187ca48543d4841f23aa06040fa8b01200e1e7a0c0c3e5242a1ea420f91d503ea401c409912b0f461d7c2ad870d0301091e2f3824690270f943d4920523e21e7a123c301021e204c81b8247159d40e630a81350c3540de1f287a918961d743ab83bf088a48143cf892d1eb707dc04f81aa80db0f941d3806d0f5e487c9af833903f5397619c8f689027180c40941479cba1f5a036c3e51f0601b41aa83a70f5e487c8558327028d043e0878acc80af015c7ad492d80ae24b233dc0570cf53e1602b8f849eaf015c7ab47d380ae1f4a76dc0571db53bce02b8ef29a97015c6a5485780ae215a3ebc0570fad0ca602b83288e0f015c383451180ae14421c0c057070125d602b89748813015c204401380ae004a41cc0571071356e02b8d5a8023015c00840eb80ae03aa818c05724e540b602b933aa04f015c99c502180ae41b259cc0571671407602b93589ed3015c7b4501780ae4b6a808c0572571) (ReplayFast.packedGroup 6 0x17f41af8dcb0a4d256e1d3904901d63764120840f12b611642e74b718506019248dc8f10c463d2c283847f12352a8e8568b3a931b1d9c3738ffc928301cc14080651f0924a622b8a4512363d2c24989290a6d249e784879b1281246e14484da8dcf13fc80146658cd21b7224bc44f163511064f08b1b166e39b45a1438b93c22ca45568b431a922cda1b9c2d705be1b949db42f798fe35ba169cd751c160dfc6f240659cee019213cc02f08f903ae1d382790c0203aa129c59305ed03ae07583a704a61b9c1d386b7071643d418c42538cfe0de20ffcc7d1c0e12b470240eb81d62b5407583a7230e2634682865f03fe1e0c121868083ff03ac74880eb074e461c4c68d05003e00c42e882530bce19bc1b982430d5202e484b87e5124e0b4c13b8c891c3e37346fb8ce91bce0b040ff4373874e094c2e88c7485ef2b3c5318d7316e1094e07583a70dce164c3768243212d03ae3d480eb0ba2179c88d8c9f0dce1adc1d3838b131a01b474e8aa30d6e19941d38ee9088215642ae87610ed23dd41b940eb8dce164c3b882530f0e1adc1d3838b1bb23a7417b82830476108420d86f303ee37b433280311cde125c07542f78dce1adc1d38dd91d3a19940188e7300da0bdc73786930d320a4c1969297123535ce56d8acb0aee2b4a373c6010dce1eac3588d79018a35cc2e64d798d621b9c3d58f0508ed1b9e30083a71f6e179c3b88fc70dce35de551806c84a70e9c1294d738b62014c641ccb508f51a760a0869c84b345cc12c82e51c11246e36e86f284a7094c13ccc83067203fc03242538ee209e412a82528bef43840438431081d094e1bc82530c02090c2fb8dd9123521864308dd2988f39bc8768e9695f735dc639438b84ce0e2a4c6cf5f0a71249e15982b70192036406e8e168bef1adc138838a84f309e41bc4527940627c45038a011a92266a220c5931dd2149c2ac844084f3094c13c8afb260617dc3d58601074232d473b8f73048601b40e381fb01860904207842f1ba517de129827915f64c0c0e381fb0186256c9194279848609e403643a18bee249a13cc3fd07424562129c3a706f20a2412940eb9e023a4c36d86dd0f0603ac210425384f21dc412982558f564292129c3a704aa0de20adc98d188e056c6b98cc304a635e2623cce91c32094c713498d9bce056c6a9425584860952206cc470819095635b83a704aa0de238ec6e523b9095613c86a9074e0904119823b0e3a0954036471d8cc611dc23e84310dc6400c38e9293056109566ea823b046617fc13c8255074e0bdc73786630d2640a436e898d06d937561d390d285ff38e45778b1b22162d0a092c24905fe04926e9ce1923a232226bbcde1095a37920a3cef5028d09e613c904898e331c46ea84ad1ba509e613c8d77050a4cac83b4d77874e17fc6bb83189bdb0bdc0364c758bce2a8a34bcc751bda12b46f7443b8d2e10ea6bbceab21e9350624c82f687170d4c1c54c87806e00d400147e58fca106a641d0e906f10e861d085f78bee17bc590491b92b61732430c861190e12ac6414861895e473a34ac20704524c6a1d0c3a7074119f62c982f687431ea430083a11e2e1a5433e90d31c3e38e42bc8aa1193e4a6c48d8a068cfb41d435b440da28a385213cc3a70bce17ec3d483a10d2a09e420e8e77020a07ec06c81c90cfa41aa13cc5fb0bce0e843d483ed07d210340a68db91aee2acc13c89bf10c22b32559cb2103c6272213cc7010af2387c77482790ab24a8a380c14114e91a563d4841b084237fc1f583ed1cee07ec77480ff1c3e1c04644879b0e4e389434186950d26151c6f38d411c310e864c88b29074243d45598a80a1a71ea48698ee8a2c715cc5774ee99dd22c142105159a2b22b1a8adc1070b3145668ac83a722b50bf617e8726a2b72c9c4c583a114fe050487a8d770bda2d028acc3a722ae2c9c4ef8b4103c62d3c2f18f17155635249308b3521c62bb28abcb2713be221c58c5145991212a470c513d889a19ce2e0874f0ce535966bc8d750e563592886c5af221a10c4310513589ba4922871d09521c6424257acfbf08da46bc09f820f010a014c2188d5b1bf224bc57a51218efa4482899c4430a4519867a9846f0cc2092c02b4df5810a020416e424984921bc41bb8df50ece364a6fac2491bea0ddc7f88767127144c6375808501024d2416d4871861a21c2890c7a70f413f9e7f3832525f2037a88bc76706b20d5c340845f240d444e3b192df19721e7a6f8cdf11fbe11d47f843d38b5247da1c2c3d302860e12847c3290e9506de6fa8249036e423c6f884751ff9252601883311a961bac4a44c9d8c4e3272886c5af24fe3492881c21d1ea50fbe0f083eea203118c8d74ffba35e371c09f4d8b85ce362a7dac7a71f693f6e3d391c295cb15e45724f51813a037a4e8c14d217a031c0e28fda93771a8c2e745118c4a3c9211cc243047104860a5814d023204821f7c9bb03de27420dbd13d0a2209743b381b6867f1ba419f41d587de07527a7c0f51ea13cd60798f349db303cc88042399ff6334411c41cd99a23b620c5c1cd03150bee17d8f4e907700bc41d4cb9876e32e265bc38f196d288e2d88a2289ef13dc36b4633807218ca0b9c09f02e52ce60618b38a03b1da480e4e179ebe385a304c03b0c111a6e186869aa04f03c49c440bd836a02f24c1d215204d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94c10081a1074d085e1238252836f06e4062828706ee0d6414883a300ca3332062c28706ee1da40db80c50d6d06e6143908d000a0a4414683a300ca1dc40dc83770ed21d8c1ac82171a0a052c1af85fd04a6091c681921b0342335c34e8e0b13e1091e8b291971cce486c06c8247122506e61438291074601941bb835903fa06e4129c14b1ad906e60878065050e42341d1812592b60e2a087d0911aaa4252013ce09158500160878fb5051a0a1c0878c6d07460ddc3b4812506960a8c9a58027013a1b943b380a31fe2318c06f8d0306b21d8c14880651a0a166400286b71b96052c1af85fd251a071c73387a50dea06e47748ac2837317f41af8e09037235bc55641b9a27e110c26d84830c9e1cb4332868b134622043eb40058746043c372828706ee1d9c1468027024a028c9a58ff118c602742cc83591a0a0d2c63682bb052209ec03283670cde1acc30185e7093e052c1298c710d2e001410387f91daa06e42078fcd251906e647481b91c72366a748ce731c2a067a739c9b5121a26b2714c9bd15062af46f68eb291cf2a844868a74824b043c7da8287021e0ddc1d1812506b20a349a5829100ca33340db8e7321210496143810f06ee0d643b3828d004e1b9414883a300ca239c0928ccc9be32a841e58a74999b052c75e48e78e161e9c3a588e70da904960878125050e0ddc146934b0d6e3a7c7ef4941954229d464b8b20824b0a1c087837706b20a34013829107461acc4a08125036e40cc063814f056317fc2f3928c821f043c148828d050e0e8c032908d06ee1da41ab8359199a37c46818d05029e486c0b4835f0bfa4a340d0820101920ac466b8e910d3937c6143908d07460ddc66683590ed2043c148806518a237c404386b702963af474f9090821f0a1c846810e92b7256c5308abb157a446455f495b9e0a27bc501844194024464503410f9f8e043c1438377052211044ad4e03955a2b246b7ca81192e2ca2220c35708821d9c00f8d6f0dae1b743c18da10f3935be00f80190ece1c8438f939f1db614246b78783203a026406f8247244e1e82220c2b11d26036406e87210881256e668895a9a0b08e44dd86b691c3385478b44418c761e92087c77107463f1c0878df10d6e0194148828d050e0ddc1ac8e03029611047768f171a0a075c1ff88e08d931b247144d05a1be3414705ce0b13dd380e14383770ed2031696880c49be30a1c359894126660a441d18df11c053f1e143876306ed3bb67768ac29e2f100c8f189f1079627ba782ce1523c53bb65628ee995621f8c55c4edb803e0074390871f0562142436d4ebd83fa35b61af8d6c9d3330fc3d04e9193e2334c4f74e018e32198c3bd86e50d5a09ec1804d39864243540d54d038c723802631c503104f1c7c36a480f904e203a470c8e11a06318c0a98d389ce73a7c35b4e6d80720baa688cd131a21380e0328e030296179c2ff81fd251939963ca8da10da905d63be81751d3249f2140c47b22ea371c1404e319c624d4a383c0330a0e1c1a69bc77d218e0fc469b4e318eca4a9a25fc065245612fa715c4630d6d38a68c4879e815f014405749bb99a226ec22c8e9f0a1e0dda712d095212243c43004e07876a381c300400b8dc61dec38c8e250015043e3d3870b021e1e72712d32f1cc924c649883be9c2f1e9c8524659848208cc7af8065076a26ec32c8d7e9c2b07bc0f089d29c17325c5004e0994f62a9c64b8b229c0f118c4dd4def88ae37b40f789d28abf15cc2af4ded88ae26f26ecc2952469375656c8acb09ce2b426e9cac7059227ca6e5c6e5158a29f44868aa89af31e0c16f4d5f8516357a6b9cb1913fe2a5c5368e0f157135be1ac8c7c9a0b26d41ec8a8286971b941a54c8da20a41a263fd04113dd31f64ad805109110bfe17f85271c6131d630083b484c309842e74b7194ce285664b8ae0931b2a9c14b8a0892e73bb429e422f845e2a22057c0af09111a7653089f30d3a2aea4adc35909120e7484c80af815e031c75e422f9562299c4fc8e0f15d908ae024929e800b08ac002822e9283090c05c491b8b8e450c2e044bf9d3a19a425f86e6850319a414048ef855a1b9a332cb0d163615dc56f45278a4e199458a46c1a1ca1b023ebc77714cd1b063608b188ccb11242268ae88a4f112c2268ade892722c414b890288ff38e46b9445783c6078455f442195020504594440f9c5632342568e28874f03241b9439d86aa3ff425f898c85031b7c47786d480cb1ea41ce80648167268c2e14065874e11fc1d39049048237642078065074e412407581cd21ea17f4144831880cb0e9c6ec87d707da0fac3d4904901d60a0403285fd0166115c52284db086e124c14185371d361082059d04901d608ec05982430ee21ad43d4924280cb0e9c0758dd920921ea405987d707da0fac22c90910d5a0a0c032863b0f3a1ad439342818f5201cc14080650943402420d40b3874e02cc23fc76306e902ce824823b046637643d483a70fa61f5c74980b31d3a28547c2871f0a061992059c3a71bb21f5c824823b04661f4c7498241016626341ba40b381d6256c2fe83a71bb241244a087d30fae0fb411d82331d26090412186b50f522dc48048973067202cc3cd863b1e121ab423f84a109b502ce07583a71bb2412411d82430f5217f43e987d71db608cc749824101663d5c48d40b38166) (ReplayFast.packedGroup 6 0x35721dac601214d0e9e12f87ea874716847bd439d8c261b521cacd2f0da90e2e00d848886f348a4797839486ef1db48cd43359fc60cd40194375855e35fa1b9c3e50a650dc63d483e5083e39dc9808e9a86b30f943d48f13243d0d5e15484f686ab140427981d1054e00cc7ab862120fe04744214353815a014424842d5839e037a114c20704520b52180c4dd0dea3a5a17bc0c723cd0ae62248e888563198c6fd86630ed621fc3098c5e85474ccc121428b9a8201b2140c55d0ab61e8a0f3c1e70269094e3318300848f2ba459884e7168d090e390871f01bd08ee59d8b4100ca452211cc6eb1fcd08ae3d483eb257d034e57380d315bd085e14a81f989ba3f420e6c7190cc612542b087ff143106e64448b1482eb1404711861f0eca1e3c279414b829629bc3ba8a7c82971ddc3bc8b24828f28040478ae0825b2c9c5a085e51631049659d89db03d22b0a069c5e515c102be4e989c70bca2722032cb0d089e2b9a002c1750009009e24480af234100160dc8eab037236b400286ab00ca009c0698147000a239c6b986ad0bce44f40364027821e009a069c0050d52002c0db40279dba019400280d303720494096922b1d3a07340a5839d06f2090c01341cd800a1aa438c8c6f036d04b6032812503fa04b417b412583723aac0dc800500ca034c09283b5039a1802092c065037236b409241b9837207e410b823b21e5085e03281b9074607e4002800b0296381c1ce86a9004f009c8a586ad00d907e60dc91e506b20e2c00286ab028e06da0dcc3a3000a01948f2835706e21aac0dc81f90de2369486d8281195e0dd415c8ffc83f308ac09241b980ca00141d191e50d5607f41ac837106ae0a8c0fc828b0372094c4468e24837301941d1800523ca1aac151837103f2380c0fe87690372085c34583d9061a0f2411c8247000a1dec158879f0f0626ac34e42b1800a1aa43bd87710dea1c94662837300da020487885ce854701941d191e51c06049447089bd122e2ac455d8abf054615dc3fe8c7884832ba45918b471ee22cc2115d0e3045507e67008004836f1ab417f414b95562b1c5938c9714fd051e35480058296001480583551a6d001600287711fde051a0bac1f92525051e0a58cc10296051c012814b0ee20014032814706aa225c0ba81b7211a09042fe84450dc61e1c7af9293242e0a140bd89b10a1e1b9c6378c6311de0eec3c48f831252437448e82b085ef0d7c0598a6d15f22c3488c8b02836f0d5432c8376828f05d40a581b70bfa0d7c03281fd252642341428147251906de002814b1c563d7c8468a230b9e16cc2874175829600147af840e8297052c00283a70ee206dc1a9900b05ee2b541d18174836f0194002814b1d760bdc668840f036e0fbc0f78940881f090c376911706ed0fbe33281b685ef052c00282f7074f019411d8b87015234e47df42f780ca00140a5922b05ee12fa1cec48315710bde8f286e30ee21da43b1876706b20e747b780a50a021222130c6e90f4e1c2c7fc83df211d052e0028ebb029508be4a1853c8297052c6d6814b1d560194115822f02960bdc10e826085ef052c1bc422f800a090c7a980650455052e032814b03fa0e8c17b835f047208ba1bac50106ee1da41ac8c50850307f4140812d847204b217bc0050de2369411d90db06ed0a0671484571d220c34449414b850e052c03283a3000a1dc47f7822a84730d7c2fe84831c2a310410b422f95762ae40968eae845708ac096840e8457199447083ee829700144e58065074600140a590a908c6178c701909111c22aec6f68abf14e62af20a5c6b70d6200143598f530bce01941d18e030296238455d8eaf1571052e1d180051ea6019470188e1025b26f40968ab8800b052c0029292829700146d68edd0472090c10e822b00ca052c0028027050207341af822e8503052c1d08601076a104c3604239800a0de2115cedd045508ce8568a7c845708cc115800500ca0de410e87f9004e091c241844f074d08ce00290868457052c00280650ee20de47db81cd19a21a8c11c8233047609041ba85f722ea1f5c036847b050208ac63e87631ede1e0c3648f09124e1bd47558fb7234242f42218379043a19e417b8575154a29e41e58ac08aeb1cb42ba8ae48a4f2be458b84851599104e293841292b72c645768b2724d22d0224bc49715dd08be360822f089e35ca473c8e71585244e4c68b4691cf29ec5a38aa71c1e28223fccac315622aec55f926915710bfe23b806d0bce17e42c982fe8faf1d94334847b0b9d1a5e36d86d50e4243aa0bac27102e9052e032800503fa1a5c1a9835902960de41448c648d3b3854123926111cd1a5e002837484c3019401383a70cea110c327898104c11a2e70a840688af39cc22b84068ccb100c78b88e8890729b457c8c97152d103e55d8cf915710e9e33c8026871726ec63a434b99ea4642151d091212a3a7c300428b8516357c6988d792225091e5b88a88842f26b44e48c97136906e65638ab115762afc8978abc836f2b245618dd3158903165069149141100161d180050d621ad40368291018a149c23b85ff0bce348c649815d02a636ec7718d88818b001435a8c75000a1ad43588291074601940fe860107424a340a5811b22ea172a002c06507460014143908d03720ddc3b4876306b203140db8291051a1dc410b8d032436)) (q (ReplayFast.packedGroup 6 0x282c0028a591a4e259453e42979416001452c8d2714fa35b43b7829704aa2d340028a591ade2bac6938a7d0dc219747cd821d01721acc22183ef15ad0a5e505800514b235bc5758b3f1a4e29f45a5802515520a5c78c816912ca2d143588027034a2d342f18d7383ae49826b7ca0b1a0e349c53e891f1adb25945a24d5f8bda195a6aecb331ee22c92693c981076534463588b44911f223c35f4d07800a2962664c67f08ed31fe4d6813714d931a630b8da08aa7065401e811100f6017c2a982e901821f5476b87c902e2024c30285130a1117262e4847c95cb2b946884c6798ce31fc63484ab18d531fe25684af1b81319e6de8c67096e36fa626c6470af92a1699983b280d7180c035435786b637141d9435386ae0d4a48fc76d0f523e3247ac3f1218e427c772817b06ae0d4c34ec2af054a009234bc23f00490d5e23980b915090d4e37690211b2637e20e8c6ef0cba21bc15480b906ae07441a945b98256313227bcdf1157d12ee12582370065119e17291c688cb1e0c29f4027a12a17342e885b3004d0ad601282b487070204043853a809f1ba42c586af055a119c027853e855b083c002824e84671ea41f284f7070508668a4911d0886087468340ab81562a0425d80ab150205d46cc8218815702ac119844314f614043718d91227e29f2119c0ab0b7226b453d85010dc64b1c4f78d231b2208ca055c76d0dc602ac4d68465055a39e4530446582ea14049638696855b31bc37a88f508be332463f40ab94de1b8c2808d9114fa00145098c6f0e3e063c15680ab0b5e11947dd8a6d14c6247c2fc8d268b7329d400282ad142629bc2cf85af21f229b2156d07f0a021b8c6c88a7d1aba1e3c15684430d3a16e26aec6e30a02364453e82ad088631bc2dcd13f14f50ab6711907f039e05a428086e311ea16e42ce914101fa037c002872114261b6414a82ad1e32297a6a0d0830ece0832234c469017134fe3ae83c49a7b1aec3984d398d66298a69bc6f71a7934be3b688e70cba3b8415489390dce28a47f1908326ba39247f24d23844a00145094d2181ce3baa62ac5430a2a3ce2129c71904a5310e6908c4302c2055462a4279803609e268bd1651609344e73e8e629a13342463481531a7d341618c81c50292006c017811b0b9a11f267cc1ab0352070c7b64cf58efa0fa41bc912699af0cb411f8fbe95271d845494cd1a5a21732667c5691eed124e016801b049d1076249898a8837106c20e48eb8eca23ac4bb4ccd9a960b5a664c76d0cba24e41aa4cc58c4e4612660c2890d0110e67e98f4b093a10e430d485595ae282c5a6885515d532be56b8b25162e25c45754c938886087405c46978dda197405c85010d2d31f62f28c778c4e159263ac3df0a7531c62c98e328acb168c6c0437184ce21fc38c8fab0f061e148a6856506e1121e2438e83199e4ba2637c65d09e5318e1ef83d098a3117c2398fec989b078c7594c41962e04dc4ee4b7193fe04dc4cd441b906a106a4b9c4631eca4b1a48dc9730b251136226891a95cb000c68982c31a2d26c6334817b1362352c051849095ab04ac4cd4ac182d62932422c5e70c06211250ccb0d03c6271a422c4131089217e44d863b224d0d761ae8a188a07467c2e7445990be23bc281845924a52a9611292f495271d943b4927c86e3099c3be887f1f561c6435686e51cde1c341b8416d809e05b2199ce6f066614f253cca550be628ea23fc47f1686458c56d4a4b86b60fc482946678cce00ca50cc2311d8127d6570848515d5273e3ba8f7a8e231df41ad8710874f0d6c1d349cb8e8214ea1fcc2a500450e2e1fc83de842b028c1c54071a50e08541cb402b803200ac23e92a880ab028c11e807108d601524ddc0a5139d1c4e0bd83c489ff13fc01940e381c61c4a4d5cf2913ad25063b786e30b5e41442808af71c4641fc0be89b109e61e547b741758dc605d472a894082eb05fc0ba49a38b1a3ad24c6c637256920de3d483e5088a087c90288370f3d159e2b285670f45252631b8723229913de27b8f1e9283140474045f78bee30aa494c243259523be4778df8924f05fc626919f2121245e63b81a491f70d8c6a546598dc60aa424880a701421b9c0408fe314524d747c5824309f61b6225dc70b097613cc3b2875f0cb2123a477c2af1451239e280820d11521d9432c48e19f82368a444c7a711110e563b28394912f0f24462489388d61742446c4851c5d222636f911090ff1df438c82670d5a094a407d053152631b23ffc6051cb51fe631b8505101d1fae35a806c8faf0894403432786720c9c65880de892b19bc24a42b18ef60ac2333c0291291086e333821a8f1319a463147258ede3e8a19fc7ab067d1b9e33486e6890f16c424346c992a642aa360c56920d91a8e2b091048d3b1db47d1468b81e6397a10dc361043515062a088fa8ccb1df497d4433810a10ca32cca4b13e917de2548c268aeb17f460c43719b22317c3c286c88177226c89390250efa0fa43d4931d1fd242d41ad88fb03aa0a84728900d06e24b8416f878501760e7a1c1c2a910ea1b12056c2a9015a0d4c00d801f212215743b38383210515761068f3d0a11143e044904489ef0aa445483c32596158c83744bf8f560fea24ac44b00d9120e99f894286570cac780841a88af371c664440f9cfa24b204ac0e901290fbe6628f6b0dea) (q (ReplayFast.packedGroup 6 0x35b411cc281158a09744ee8b3f06122ccc11c85e31a5a2c9211cc281167e09744ee830916662b1411c8aa91d460f2421f81691b0110fe7be83c086130c242f1909486130c243b78fdb169a10fc575825d05022b144ee89ed167d10fe1408ac506121dbc7ed8b4d0b5e09744ee8b3f212a178c8fe874d15ad0c260028a5914160a04562825d13ba0c24620832304ba277414081e115890c261408ac514160c241898b4d1a22001452c8ceb24ad0c260028a5914160a04562825d13ba0c245a28ceb15210c261848aeb13021bb42378921087e091402b443f86123d4c575442d83c20c8e4f4819e861300145058281158a09744ee8513100e33ac5a286b30d62215212ec23915520c8c1408ac506122d34505831304ba2d140028a5919d633fc200829507922242191c25d168a0c8c2168a9b169510b621680a906460a0411c8aa9158a0aa43738f8109220c340298401079228a2216c42d16962bac1918443087d10b659f8309169a2bac2bb8323088608e4554852310c60224273908916650c8e2168322887f0c245a68b3f04722aa44c0843f041a26c46a0443f89ba218a216c00514b208e455492c709ba10fc5a58659149610b221fc281000a296412e8b4504722aa4562903d052a427c2cc433d8ca20862191c309169a0a0459f8ac515d64994592425d967e0c245a685a515d615dc290823915520c8c012833d054a0a545a589810d2e2ccc0bf843f1076097422d910d195d1a5e27392471b0a1b0a2d2c52104722aa4191802505022b144c0800514b223d42cccd4514f9148611c8aa906461a5a19ec23915520c8c012800514b214846b3821d213e0cf2290c2810b322b1446585208b3308e45548323004a1bbc438452195d60c2411c8aa9064600945a68b4b167e407c1df83c314b21d9c1ad817f14fa2ccc7cd84e71b06218a191c309169a0a0459f823915522b144378a0b06260c8c45686f50a4244245754521864622b437a8239155221bc5058309169a0a0456291bb0dce1e448258a290ada2512191c29505022b141848b4d04722aa44378a0b167e0c8c58b85211e422baa290c281158a0c245a68239155221bc50583130cba421410e82c4864708e455486e1167e14845758175064514861848b4d04722aa44378a0b05022b147908b3e885b087419ecf9b14f90c8e1918b32861308e45548b3f0f4e0fec58b8005220e296206bc7670a660edc06b420b868a10541b5860b085a0da4306820b0086169211cc281158a001452c8309047229f41e58296847308e4184c9dd000a4adc52c42398612001452c8281158a08e469a8f0a84730a04562800514b208e414bc297080508e619e823916962bac1408ac5169a0f24290877d167e15dc35d80c910fa08042cc487d87921e843cf86250dea19241ff87308b33001452c87830b311aee11c8b4d15d62cfc19e83091696001452c83c90a423c2c10e877d13021f6c3c1887501be21f42ccc1ab034a02240b490451e321aec14a859890fb0a048b248758f06027498b8d468a431df406c80db0e4e489c3d24239867a2d2c5758309000a29641408ac507ee3c2c10e83ad07924b3c89087150c4a08e431c8d5c875b3c2c10e84011f8a0c3414a8eac867b0cf41e4800514b23c2c10e88c5114d0db658390b2867b0a045628b3f067a277429082951d460eb41b6433d90ea2cfc3be87a50c4a0a04562848f169a0c240028a59068e0eac785836b043a0cf4575857711c619242f181d7034a06ac6b080890b9a148c2df8b1690eb1df42478b4d10ea148418486f505022b140028a591e16087419e8aeb23b62cfa290c00514b20d1c4ee8f1902d205ac5998cfb06d62c5c0ca85af21221884711844309ba14845754875852a21d40028a5910fa229e18486e5050227545624875852a1bd43be848f169a0c2437283ad06da2cfc2ccc309000a2964785821d1ace0b645758417861a44221b6c281158a0c240028a5913ba2cfc78588cf043a0c3420b4309800a29641848b4519d63c2a191cc7d16490c261408b3f14162b143588b4d0d66427456b429783ae3652140c8a715520f9414b82810dd61eac4538aa90612358c14381cb1ade27740d08a8b0f0d0a1615082da85030a046bc4135915221d409a42819a0e2d344538aa9052e349c14080c901ba0a8419183c308da05fc5758599167e2ccc2bb8a45034242f47c082d705b62d2c286836d09ce365c1428d2902a63262522c29705020c8c45386cd155126ee3788a4513763fea140cd07114e2aa414b828101b605dc1e083c30ec60aa43938ff485030a0468388a715520a5c4c087a92062032c49487db16022ccc59285a908f10a0668388a715520a5c4c084dd115229445a58b3309ce2bac09f87a9050240c2683c8a707ca2aa2383c1850e0d229e14b87a910d20a5c6838b17114e1b9457e4d079a0e43ec59248a796962d143288d2714fa0d346c488a7162e16845924d8982961d52453cb451696229c599800514b219446938a7d24822c92453c297168a36243d4885b15d62d345a585af1b2613745758651052e2cfc3618295114e411410e80892251364e2d78b4d0c3618945929267167d362665182969b033c9c5924d7993ba35be6938a7d000a36a452c4297800a296414b89dd1a4e36a453e4d6d964a001452c90fb162d0a5e14b8d6f1ada2d143598cae9adb) (ReplayFast.packedGroup 6 0x378c21485171216153427785db1b5618146a983bb0319025e3a68de501c20324368848b22ee370c107904f07ce0aec1dd818b012d122e289851b1aa210c46ef443789321d346f280e117ce15f42c185130a2e1ca421b8de280e737ac0398696812b18148b0407380f2017c3a68de50a8e126407082e91e9e211c42e8f15037e1aea007c0011bc2017c6f484990e9a379407d80f91bb636d40078de300fe01cc6f582e90e561a2a039cde301ee31cc3a68de51bd2126404a80731bbd02562a3803b16e501ce6f1842900fe03e46da81b501f6376c07b8c7300be1d346f285470932038406580c900e6375c1718eeb0f721a2c77b86830e52122c39385d31fa2379c266806c80e701446f180f91b6a03ec6ed80f718e61d346f28073012a0b4425ec67f055902566398e6d1b8501ce214807f00be1d346f285470932038406580c701922f9c3de87c51062409c4278f43091637742c186830bb61ca43938d530f2e1b3c06a400f81f236d40da80fb1bb6017c3a68de50a8e1264070800f0f7a1f143e08831109e3bac04a857d1e9e375c21185131aa237aa007c0f91b6a06d407d8ddb00be1d346f28547093203845f380730afa160c7a785130e5237ac21b8dd705c63bac0078ef7012910de6a88f3f0d22250a007c0f91b6a03ec6ed80f718e6017c07080cb001e10943ea81631bbe3bfc6f38051099a11ea04ac4990e9a379407d8ddb1e9e37ac2a380e10afa144c45e85830e5203e46da81b501ee31cc06580c717ce122c43385db0d06354c79f8dd7195a20ac3188605250614243b5802f0efa053a039c0f901ee017c3a68de50a8e038442384bd01f6376c0658be705ce0ba41718ddd1bd6375c36880730a161e5c4a1407381ee31cc3a6852d1bc900063a68de51bd200040398de3086e169466c80f701f631cc6ed82e905c602546f58dd7109635443e0852d8a5a17522d2cde9000201cc6f185a50fa2213c04a86979bb6041408085208b4b37a400080731bc610dc34b8c73020203fc6ed8db505d20b8c6f58dd70b4a354234bc0731bc61a5c6ed81050e911a5e24c809510961a363e089d68317064c6d540738e9a37942a38073109621243e0883f0f92062c6ed80fb020a33646da85170b31062e24c874d1bca0b9c1718ddd1bae18bc66c818b1bbe275c7918c728317331c7e586050c0e063c0c58daa8c5f03dc07c85208bab00846ef407389321d346f280e10afa145c28a8cd91bbe03ec6ed82e900e500063a68de51bd212640008cd901ee03ec07c8c731bb617547a780951bd6378c05b8c551bbd175663980590e9a37942a380e1108e12f678a87e7210236aa04ac4990e9a37947a793071bd500063a68de51bd2151c24c80e1019601e40008d5300b606fc42e87dd108e21642be85130a36145c6ef8de31cb6181431785d5206a379a000c74d1bca37a42a3849901c2032c06480c3000236d407f8f7918e6376c01a806f1f5e1f1428d884f1bbe3d3c039c0b71bd5002663980350e9a37942a384992629000603c874d1bca37a42a38499019212f441e80bd00b200040048c730202376c0398de30a2e025427882bb05860afc35c8dc3209e375a039c05918e601cc73744bd89321d346f280e10196211c2be851b0a2e377c6f190351cde379c25e816318e512663a68de50196128c24c8de7096212ac6ef8fc31bc1160602d8d528933160425181450b02032c6f58499206a377a24cc4991bd21d346f2854901c212cc639810101ee03fc6ed8cd91b6a1cac28d85c90c8227ea24cc74d1bca15242c084a301c2032c063890f1cde377c6f18499096601fc28a802f003e31cc73a810101ee05246da8ddb19b2354c2e482e900b606c477d458189461d346f280e115f6378408080f701fe017c2a284a51bb633646da8ddf00f21a343e4852b1bd60ba437387d48a5704046ed805f0e9a37942a280ff1b6a03dc66c80790d1a1f1c8138ddd10aa04046ed80f719b201343a68de501fe36d434687c7101a1a5c3e8884f0a8a038432081b50b021ca429546978e9a379406585130a2e378c23dc4311aa2142c23d8dd70d7219fc8608dc28d1b01342e485171bc610c43468d148b9345dc1448dc28a571d346f2854500be17242958de28d1b1a5c61c867f1b8514ae02680f719b201e407f8db50202376c1448dc3058614ac3e3902b1a2914ae218874d01c22f9c813885d1bba0b8c6eb8d510da23cfc2958cb90d221a3435486c91fad172602680f719b201e407f8db50202376c3a68de50a8a017c07080cb01922f9c28b84290512370c01f917705861f1c7a3883d204e0b8c2788ddd1bae1ae43938cb90f2e1aa489184350b9121563cd8de890771e6c6ee474d820631cc083874988e636d2373c1af03621aee6d590811aa51a5e23d85a58a2616668ae8d148a4336d4244cc7308e7057468a445b870239ac09f443f83520a544cf436d82fe3e921aac3cb06d905d60ba802485030294239853c849300bc8ba90910a11047e3a48a5c81b342cc06c80a90352070c12482812666198432e89390eda21bc66b8355091243340c6811f0ed61df467c85fd06be0ea44a74309958e29fc1e58aaa85031ac466b934522ca036433082811626179c3018b13235e02a4377867f1f7e0c8414682770d521c9c80980068503335c3598d1681b3335c377845f123a080406c8d3284bb)))) (q (q (ReplayFast.packedGroup 6 0x3a403c80091b6a013401087bf0f8a1f043e4884f1f9621942bf818f05761ca441a82fb035a3774262872e801f012c6398cd9105e003a029c04b18e6376c66c868d0a361f2c420884b10ca45dc65482bb057e370c6f58dd7041e323c18182b31bc61ae48c9404b99b201a400f804b00a6370a04bd14f1aa5014e28d804100a60a3c6ed91770f961f44416884f195237ac6428de1188a07ac6f385bb0bf501a666c800100ea014e26c84c71bce31146f0404d8a92151c6f590011bd10026004908108e631cc0008d1502be379c026801b09b201d2026c4d91a2a00046d5819121d245bc6e18cd9051e376c7cb901b1bb9003e3e289d68003062c0008cd901ee1482000cd150e9a37940078de9031636d432085470932038401e819700d2377c000896101250006000874d1bca032c289851722c2378a000c00f00021da4302861d009a18bc66c404d800201340c7811d018e061c1de8dd700fa3c3c6ee8cbd001e37a40e0809718e603fc0298db4812f1d346f2800f1bd2151c24c803527410136000804d012e36d206ac119229d0136000804d1bba32dc004c0091aa501a628d89611f9501360078de90e9a37940eb8001018e013476c83ff1bb604043f38119029101360078de9036a1d346f286410a8e1fd44288630801f06340c58db501ee3364029800f1bbe1d346f280f719b2146c0808ddb09323f2c3e8884f195237ac3cd81011bb60134000818b1b6a1d9c3b180c717ce377420c83ff137203541bc8d53028226a2026c18b009a063407b81a6809b06340c7800f1bbe00040c58db5035e1d9c3b184990e9a379407080c717ce040407b8ddb19b2010428d8fcb022e1f343e787d10fee207c4278ca91bd61e6c6ee83ff05ce07cc18d857101aa16047a3400f8002062c6da81af09321d346f280e100d231cc08080f71bb6336403c81591bce243c2678de100be151402981151a2a068c01e811701221f1c026885d1bba0ba40074115831636d40348c7301ee33640ac8de700a6133c0808001093206c465b81151aa506c66ed8db51bba10644db41af836606c46ee8cb71aa505660c58db500021d9c3b180c717ce056406a8d5280d301a40c6c18b0a41025e3b38763018e2f9c07f809718e5062e06380ff18e600043b3876317ce025e06a80971aa5045e00087670ec61da40648be705760afc7ca8dd6822b030c07f80091b69030e639809782a63452004c1511a2900060008c73001201ce6f381611a29000607b80ff19b236d40008053832e3452000c0f719b21d346f280531bbe146c0008de10202376c24c8fcb0fa2213c6548deb098e0512029c0011e463782000c0f719b201e407f8db50202376c0048de700021d346f280e100a6377c03985130a2e378c218918f18d218146d58193035e025c0b8810d022a3cbc6a940978a8a017c32187f31dae1fa442780c10fea32cc18781f280e71d346f280ff1b6a03dc66c80091bce3cd442487c90b31014e07f8db501ee33643a68de50a363cd4425882d11ee3452004c001001237843178cd900a601cc6ef874d1bca146c0808ddb0932025c6f58ca910921f242e4409780be1d346f285450a3620ec07f8db50202376c03c90270f8e1722039c05301fe36d40808ddb0c5e336403c874d1bca00246f0854500be000407080cb00e6144c28b8de30862463c63486051b5606bc68a89050aa63b5c6f580c109163cda039c053099e04046ed862f19b21d346f280091bc212640398dc322ee1f444278ca90a5637aa039c053099e126433f806c80a718bc66c80091bc20004639848900a61d346f285450bc6189424c80e113ae1f144278c4c80a718bc6398cd909321a3428980010c5e33643a68de50a2e378c28d8ddf1e0e030c06580c9091236d47ce8ddb0932212c02985771112133456d40538a2618bc66c874d1bca000428b8de30c2612645f38f4f1bd622f4421404d87920ffc8138419120d003e3cd8dea801300040658be7098610ec7e940018e9a37940658be71bd2000431e8de7001237842618145093e1c343474009818e0324065874d1bca37a43208db51d36336407f8c73006a04146ed84990012378c0078577012e37ac1748db71bca146c6ef8ddb05760b0c15f8dc31bae014c25e400f8012378c06380c901961d346f286411b6a3a6c66c80ff18e604146ed8547001e0aec16182bf1b86375c647904f1bd61ae4174872b1e8a1c14426400f818e0324065874d1bca19046da8e9b19b203fc639849913562192004c74d1bca19046da81051bb6031c06480cb1d36336407f8c730a8e1264214851700123d8c3e587c71dee20f4485862709dd00263a68de50a2e126406482bb05860afc6e18dd7209e1ae4278868d108100066f480011bc2003c66c804d1b6a03fc03980091bc501ce07f8c73006a01cc3a68de50a8e12647d78097820a376c07f8c7300f2017c3a68de50a8e126407080cb018e144c28d848b1bbe375c21882e30a161ae404b8eff102a1f548aa81bb1aa61f646d54097857e0b8c02f829b218208146e18d5b0d1a34840dd81bf1b56045c6a9404d80e601e402f874d1bca151c24c80e1019606d404b80bd0faa211c2398eff0afa31cc28985170a3604046f18ddf1bb60134268847a812f01cc3a68de50a8e12642398c730202376c17382e31bba375c21b884b10923bdc41f87c9012e) (ReplayFast.packedGroup 6 0x75c35a85e3025e07bc13f82ad05662b2455d862712e6238c55842b38ede1ea46ab88d70cae06ac5948b090a1e2b82156c1e313c22acc6f786270f52216c47189c084ff04bc0f781e303ae071c5598def113e44641d989ac838f178c0e382790cae2aea13cc27f004a1ea41f2918b034a05dc4098e5d0ec21d7c22c41c78bc6065c13c86b3035e44640e342799f36195c53741978d66065c13c827f076509e64f984e31505065e4bd83b3158504be35a8b43025e281c0e28a75055609e411281968557281c1ab909f157e0a541898cff032d04be0eb812f053e384c6f7429f964216a44b790b3034a06ac6a38ae702d205ec0bb80a3009a4312097cb210b5225b44b481d715420d1c13c829f15ce0dac091812b13a604bc15581a50412267a155c2bb1b2a06940b48f191c9618441768f1c853f1dbc2318d57053e37ba142c6ad0471062e0bb818a84f33c2c550424b94aa29cc5204237840a04ac75981991b5207fc0b490c7043f29d45398a6e840b274c53989c883ff2a645398aa083e749b453a41eb949a27346d48a70838f2bc459141af835e27ba0e2c965032f1acc59d418d8256274a013c025004d05b672b903e81ab3b8c7d9841e81932b642428b26818b2c0c2fa8ad081370014513405398fe284a027c65f0d01005e3d380d502ea014c374911b01aa005c28080c50e720ab4027811510ee026a00bc0530dd2446c06a86b1022a005c0648c910f0e1d7474340c981aa1ac402986e92236045435a905501371ba404d88a50a69005e374911b002e063204dc6e90b1622940b6853c80a71ac4029809b018b1ba42808e310e12126c36c870703061c3c20483df189d026e3748053013641cc3ae89e281371ba4064809b0a7614d402884430706035435a86ab00a612340368b0b196a11f413c80310b6a115c3108e81131a454c40083290bf2179c3a58197018a319c0ff879b07fe373a0d7cd2314f5065e56391491585026e35a873b091a418c2b686e900560f7c1f985110135063672a861a81931ba4029911b002e185c69f8ff28137179c04d864515a5026e2f38645161a2c848f58b3a80a7014c28086e9013624ec27c808501aa1e1c3ae8b110782338415583df0f36423a04dc6170f0e1dc400b40538dd21e1c04286e90eb61d743ab8f9100a6026c29d40538eb63e443ab875d010a014c04dc21f07bd014e3ad8e810c42061406a88010776021437487290c0a144c76685350192038407d80f901361d2c05b818d0d720abc0198423032e014c02c815d17222e645ca8b9b172e12b4173807f0a8606cc7a0405396d22d745b08b6716ca01fc2a1805f00a5065e5c48b55178a2f1c5e1803705d625f427a418d8ede0acc018893e81ab1ba40c680d521921e9c4998c9f22620cc40cb82df05b20284150892d07be1d2a0cbc0d50dd21e9c3c38933193e44c4864818d032e0a841688c74832f0cc43ae91310dd20b6c1df80a11c8e1d2c2c38f8a81ab0634374861709f203540cb81af0f0d065e3ae833119c20f041e28f8f0142163c0cb41af8662035427e80870dd2352c16f8edf014e0a9401940d5831a13f427c8617010e1ba4016801b06c6260c67083c51f1e0c9415080a105be318c3d3801b12661ad406a418d831a22fc476861b0eb616d40d780a70ccd06c61af8d1e835f4324374853b13960a141ef41978dd20b6c16f83d1054a356a0c6c8e7000a005a0c5c66f0316359c236823d04623c344dd418b8d3a061e15089ba82bf3ecc74c4121a3de0482055c0ab14e1056602481aa829308fc0e8413b8cba083411b824b266a141c019411d85420f841e1411b82d2419a08cc3f70f4e1ba43a5838b22bd045e054843f1acd00a601480850032021c12786e50db50456018801f049d040607690c100723d2207bc0a305b5035664188a4818f4b5464540c38dca209a04bc1490236172a039c7a9205d01a6358806c80a73ccc8138816809b090c66e40458d564b72007c60702e100262b480de800300046398073001236d40078de5000231cc5f38d1502a6354c64d8045099201347b98a95160901360048db5000231cc68a81531aa60714068804a808b003c6f284d3008100060078de5000213543004041a45a180a000c00f1bca135c6f380091b6a000403a8d150036055404b400f808a01046f0805f001e00246da800103f607f40d681c30392071c1fe8dab1bd2377403d804d10023fdc15d8d8b1bb501360048db5000201140fd81c50186354a022c00f001236d40008d15008a31cc0a98d53038a08040e2808100970ecc0a64045801e45bc25180091b6a34540d08dab022201ec0c780411bc200042ca84d90ba2379c3fe805f000216541448ddf1b86109402285bf194220cc3fd87df0f621154110813a8083003c02084c722dd010668a8c730082377c0048db502a605846a98de7038a03548a7802f09862f9c0a68a9309661274706806c808300246da8be71a2a054c0b08d531bce071406a84b9029a2a4c3478b0a801f003c6ef8d15009631cc0b080410c02379a025c0010b29010668a800f1bbe05842668de6801f336407480010a36003c25184a509663784639828900ea0a3c6e1801f1bb60b0c8bb8c850f9e37ac40f82e92721003e66c851b0082110c2b6804b00a6003c02680871bc614dc2138451000a22ec0998d14809b0c3463980590a36)) (q (ReplayFast.packedGroup 6 0x168c22185cf129508a606a891500f201f44b2906112f20856358898e841f420c154836307860fd402641cb9172053a06ac0d512ba0014450907915fa252a0a7c00511b1035600288d901aa22e448040d58f5200141f2861501aa22740bf8e81160241ec68183c30f3e24b436086d11491035646c807b00f2228482a905f129503363b285b30b5e16c421f855d042a00ca052c2d12121025e37185350a7e0294218407597362e443958ba080d71ad430086b50082025c3588a6907c641dc1cd87ab00ea39dc975806b196a03348ba814f0631033635a916d222a218403640758d6a072c04b86b106761eac1fe818f097e312c03a84770bce35da04bca6907c60f8483b833b0f560ff408381fb031e4d3425f85890d620cac1ef85fb08ee15640368075081901ae678806a80eb1ad4144827d0bf6179c8b78f9880831ad43d580410dbe072c3c3404186760ff439486b10d6a01d483b804106f629a404b85e70c060c646ff8c89071e0e441c9800105263cec6fb820f00e1025e1d986011a0a033404b8318808301d435586b50d620cec3d580d50632180c0208cb519463f0447087e481ab0cec3d580d483971dbc2f392c080eb41dc239827d00021ad48b78289067603fc2ca8075003e44540e583d107421cec3008ce91b9a38646ff82291c4d072e14486b522de072c07f8075003a0adc00f859508e61ac4036827d0676142c20c847b08fa279c4fc8a0915aa112c68e447d99b62b94095927888f7277c4cd9341136910668b781cb06760ff40c78f730082174420c447385121ad48b7827d06760ff4065859520ee11cc0c780410ba2179c7cc447381b64baa233c93d14a911664e08ab103d22b9a22bc0a9123646ba1a5c34b1a1111565608a1c88a33cb416f443f80621b94335843e88530214214443f854e10a221dc0331fc64bba21bcf9d034d10c604384fe88531b5c67986da884708fc6fa43f987f2009220cc04919c6034c7cc41b199e206c2207c35f252910265c9878687ef2b544f3400983920022145c4db05150f9e72885cc875f0724975415982b24a221d4c47708fa01441d74077a42a01da1d3c52f0b250e2e7818ef2870f1df486383f1213e1d4c0e7840f0f3d0e16324864503ae178c0d585d1070702248994379966e17b42ef40d181a225d466743759f160efa1b9cd590d0e363a1aec6ad04b90ca678881911e350c96171820921b1092e372824a86371bdc896913f1d921cb42d085a921ee45aa17dc4011e160c3410e88c505b10bae1b9802485a316bc1ea907b02fe0acc2188e531f4a4682159d08b02e904ee999813a81d303a486b42ad8cd60e9a06ec0db01b908c69a78486843708c410d400d8e360032155c08506e909661038258853f1d7c732428591da115a06ec0dd1ec109fe161920084f322b414a8e3a80cf00e4033846684b72abc18989f68497451c225864d07dd08e696b8658846f0364697421f9c76096c820420b844a45ea102ce51266104ee09d81d0838f32ec2038ac8828f051c4e441c58d661bca0cbc9e7026627fa0c5c005075104be31b856320d104867e78a5c81c7048459580e303c627340f78abd0f52075c0028a4d025e384c54e832d23ae3652097c005149a280c0978f0b04f22a72097c1971499038e09086b5166e2cac2f1812f0242038c58e85e3031600145268a03032e118c4af8f0b06d23e6c54e834314e200940b78445213e0d5c51189a3040249bc1ba4197844a1acc598418b800a29345018b2b139a04ac0b28a71033e0014526864713d218948938abc81c71ad40908b37000a293458e85e30ede16ec0cb84630de2355c0e281c701c62734511812b149e343a071c513163a257c00284a3031e03648d780a91d962cc426a802f0846062c1ee90c71dc629c41d48141198635c40718c52838f29343788463153a0d1c0ff80d9235e4b1c4d18b310b0a071c10e90ad0509071e05486f11ace286c51c41c5800a29343b78d57157a257c59581c5153a0d1c64b8a7106ba071c0ffcd011399071e10a8056838b00145268a4b12d619645388239043a059485689cd10de2cc20cbcb2b025f49845714121832e04840978b210b52001452a87a90ede3f6446b8b3b16823254491412f832e04843d4885b025e1ad42f186470c4e059e594926115c104860cb812f0d6a00142f181210c96191c2b6862716522904930823722022b82090c197025e1ad400285e309462c844b4896d14aa2afc2d48403046e063c203830d038a0eac14f91651cce071c53a812107520d146a28f9b0ef205041c291ed04160e1c0b385e11aea154431941c7949619944398a16838b01541e48b210b52001452a8aa109ee3c2c10e8fbf15ce0714312925d243907163be896f0f421e9476f86f5052a393c5a086b306ba428c59d80570e8608e20cbc12f0d6a178c0cb81c51686281c8f18abe838b191c3138b291d5228020cbc5e3000a04bc125876f032e08140958da91d6607fc2a0821e832f178c002812f0496071c50386b516860ff40e28a750556449c44d8e67032d071e1fe85e3000a04bc12586b5038e07d442f8a7316522804537926115c2259448f8b22825f1ad400285e3025e295452e8a4103c607bc31389a7143e1ea413f89e7055a28bc48f872514ae296c1648284855b238c52a427f948229543b7897311ae28bc8978a5a825f) (q (ReplayFast.packedGroup 6 0x6c406386e510f23cfc311827d01fe272454c85b9163909f655089d300d63acc59541b19482297452a8a2f134e17b42bb8c7880fb001c1d28ee308221ea400281f701f2041c44481b11482297452a8a13145e17b42bb81411996366c03e85fd0dca41520d8c0070822041c44480f903ee0e9412e81d7000a031c4d986e523ba087455180ff215a2c8a07fc18d021d031e07f810f018e06362f6818d24c22a020c6c5ed02ca49844f0410f94ce2b9c0b289c081ff27240a38416818f24f4035c18d14a9001e3d4800700d60f9498087d31602106a035c06b018e32c49a58538818f01ac00380c70f5207d40fb83370c6e0c9c25040c7821e06c2035c357192a0ecc67a88b111560204138827707c1001e3d480070efa0fa4597400789aa001403586b704ba128c0ad801503ae3b8c003871f0e4209f426c83190e421c7c77180c7094600540eb800507fa0a2414780ff09a219ec22a84ef1f3109f674d831903ea34c2003cee309aa001403586b702b60c6414484d709a2131c13e800709df17441af44d984e209dc720871d07c213620adc0e30bf9031e25187a907ca4c041ab87d30f5e106c8238ee30ec21d8c13b8339051e39741218e850ace0684063815b19a217f222ac4ef1482284c22a8d0c89df04ac7598da914bd0a7e3d4829e89b72a9c1128a1c89b3281c1c490591401135635986b1074318042c9847f0742387a262c7a307021b721f0ccdb07c2335466f44c38dc2330225fc7a10ad21e7a14fc79f0f4644ac3c4829e875322941d4422f886a08ba19fc7a90f3e0cfc80444bd8f521b9488f9065048640243cf4337866e23b43d49009202e1e8c3b08d0304850cde282833710110bd631c81831129094e3bd8252843f0c4c39487330d6611fa079c0b908860c4c32e84bd0a26421482087330dea152445684f3043e0a54163803f06261bd44568295058e3a5c26e820305ea3a2c07942f5928e2c0c86f91e30c220bd477e44bd862638e4399427f84fe0dba1d1c77507450a1645f828482331d1c39d81188973189c92f44a588c2013a24fc5f90cf9127648c839e89371bb4947449999e2342a246c6ef0eba39e203cc079105102f603c80bc827b01e409e448b80f24e82244c0791da1121e03c8c5a88fb01e43d640c180f2030223dc0790fa911ce03c885c888f01e477c443f80f21eca215c0791d8510665108a24882f04ac0c78ab3033d082e5008b2904162c8c079c6b300f21974189840123c606cc4a88acf0e66410490180f30ade1bd417a8ae10faa22b474b8c6f0f920a5426e8b1d1c760b1c10e8cab210a40ec57c420b965228048f181d70626082c1128a77139109e62bb904b056e1bd410e8278881b244415b42b18d6a2b3a0e7d2ff0f0a0ac200ac015166e073c3f543839656233c55e41cf8d5e2b420b8c6b10fd504d63b189e310161dec1f287a90e4e1e8c670912a802b10341f18ad1002a04d459a8171153a073c3b1877b13c607fe6ec825c839f0cb43d483e5165e1b320b8c3e30f52073c42d8170839f0f8c5688b2b15c615dc1a381ff068e0dac1d581cf02662c0a0e7c0e30ba20e0c708413592be1ca437286b3166204d454e8b2b039e2b8c2bb8f0b043a47740448f5915fa2c0a0e7c7a90e4a05c658183471e1633ec10e8117139904d61f281cf02690056568840d07c60054089c113043a105c54e834706d62af4089821d082e2a7421586e505be05c4054847282e3044c10e86e5157a1acc5988417153a106414a842b05be08841138ae305f63c641e7811108e601e40448959031e05c43f68b2b0f6615dc223852288570c3459588cf139a045c55b8ae288331b947d382dd061a2cac55b88cf15c602a44e644178d662cc44b5825d0cb22b8c89f87e308862c0c116c0e30ba1044e785822d05522a7200acad1081a0f8c0898015045b3c2c7cd8a9d213e29c200acb35002a2cc44af822d16063a3c4668ae3139a3c2c1b48f9b153a0d0c53882a50542431c222817b137508b6071895f045a01547ff82a5083108b64e6812b06dd044e59a8ad102260a5421f411387c62b4400a8b31043a2cd432886ad04ba44fc37b872f13d60c347c48ae2802b01e459a8959057619bc354825d246a0a5420b8a9d2276427c53883451f36369c8968043041208b4089842b0029105e354825d166a48d414a86f70dde0d1c785836b043a11cc06c841715c511ce09589cc882f0b6420b8b2a887f48d41ae440d87c6103456844199e162a72206c6b31662280c11290ad06b90f8e0028a4c857f0afc16082c317e90afe5e682bf179d0f8666d869b058237221efc781083e3eb21e8c6930d6d06c600285fd03610e4e3ca86d487232c8c6a48b30871f1ea4115894901bd0b562ad82d4865705dc0d243018bb201fa168c34711920ade2bb80b90886218c180872c84671db43708e78839f0f943d4823305521b14965809d0786073c1214229889e4c8433b421586de38b490041cb8efe099c97d419ba27601fa0a7c3c924c2238c1ff862501ab1e2c398407f8d52097203eca2f134e023c4f3407b9de239aa03cc0d5122a01f444e807b00f207840cd407d92da01f44ae807b1e4e255203ec07d11e6072c772890080fb053c4b68229115e01fc03e82b7131240f44bc80d9126a413410a42b7917224041a2886f06da25e44ae896b12fe1ddc857913f0b3e) (ReplayFast.packedGroup 6 0xd7c57c8ae1016611240798ace81672b843bd825d01662ca43588b2323060ac2059cae10ec2238c89a886280c30d7c101806101662be4570815b1eaa2b3a0adc5c101e72b8422786b3164502ce030820306be1df40598a6d14ce0ae453185c1089e1acc53d40c7a3062b8a059c7730ef6097403e8203241202cc030835f018e2c0c58a8adf0c4e238c3588b1a818f0184063801512e22b8a063c0b300fa0d1403082030ef609741af87730ebe189c0638ae901e6056c38586df1eca1b520adc8e3169103ce0de8754818f01f41a2806104061dec12e835f0ee6031c35987550caa2bb415c8ad8818f02cc03086b30d621b84313877b04ba0d7c2fc8c4702b62b2c4718ada81670184101835f161a2b9c2e0844f08922cec3598ad280c3080c03e877b04ba1df40638061037a03cc05981f281e7080c8fb8a6e81671dec12e80c700c206f403e835f0efa059c5368a710c4e03cc059834714be29b463f816f0ac903ce3bd825d018e01840de820301e506f63278655168d059e03e8203068a03ce3b9875480c3031c3be866f0d660184567801502ce446456940618ef609741af877300c21ac40794061837a2c840308b40837b06f47388b26837b39c458c8cc5166903ce5a18b290bba2cda063c77b04ba0d7c37180c701e61acc2fc8c470d622ca459b8adb1686056e242875f0c4e38fc26e83931c6903ce063820300fa1dec12e877d01e62a0459482ef169103ce07986e304060d7c3af86b50e1601b436a84dd037a056c4cc8b3a837b2664591415b9c7e266459840f3818e1dec12e8b0d15f22c6c58186b50bba01b2063c20300fa1dec12e835f0efa1dcc0638a6d068a03cc8578b1481e72c3457c8b030c4e1ca435985f9159a149c62385791c6a344c71940c78e52080c03e877b04ba1df43b980c714de482459180f3153e2722079c0d9123e082c55d40c78dc6080c03e877b04ba0d7c3be877302b6031c5988c771675031e06386e301e6247c63e80150363280c0c6d09d157903ce3bd86b3188e17e4063825d06be281c5698485123e2afc18980f305063812063c7730efa0d7c3bd825d00fa080c0ad818d14ea2cec06c80c6831b45fc03e41679a7229ea0adc64f23d63a2400a844302b607cc3138a11241226b427592c682b729ac3718c7c80fb1dec12e800514aa290451d815b14ba059c52b9269145e01f44f382c914b61b8c0c08c7d149906063af876109e61e5483f414b8c4e439c3f08eae80fb1dec12e80051482295c9348a2f11b61df4509877302961bc469b90ad14b6087403e4167800a28ec520875f02ce08fc37786b30d02289c2218e8a82cf056c0028a5d13ce059c50f83130d66295484d8a2682cf056c3bd825d0ec6059c3708a3082cf00144f38a5b0242195435f829513c649e20adc00502b61ac452b415b800a28ec1af913d15fd052e50e834d0b4242ba09ad0530f2e415a087cf0b163e1702055c0ab14fd0386537888b1359031e54f89d280fb1d7c3b18c6d05524d7479e90c280b7016c03e815b07ca1ea490286c10f3d01f602d83e50f5201f4063879f0e6a4152063c761167a173203ed30103f6041c07c83e50f523bc473b8835000e016c90a81d7000a01f430a905520721a8c310908107ce06142f18601018e1d8c3be89e3038a0a94865846b01c22b840878a2e81c31df4350842101c205040b38b2081c3498453a40c78f3e1f6c06386a70de5031e3b7821b2196007c66683bd224501f61f287a9026a2cba02dc3e5000e075c3d4835f00b61e8c90286c5112a433c3b0875702d24dec03e80250c3606041bb82ff0946005411d8f2702cd01f61f287a900b61e8c3628303219e001c0028e7719e21c9c35886b51089016e1f29215076618941f280070f52016c01281810d821e7c3b18b011d0a080c0b481a113660bfc251860d0029016e771835f0bfa0f9490a9301075600141fe8835075e07ec03d8cf101c203e46218cf71a323124695805b037a0b9c64383db1042208c3e0881d01824e1c2b7831c800f001c3bd87a90e321e7c20583e522ce3394478822b1cd6222431292ed03ae001403e81f7018e2954517857b14b9031e063810f15c1031e44480c7150236a44f040c783ae3b8c0638d65031a1c02063ca99256e272203ec77b0f521c643cf83e522ce23c47c281cd0741001e0eb87a9000e424c205807d018e07d412187a30c4a09f40a58b2115c215ec594414b83ae001c1d280c7081601f484981f5048609f40a58a8114ea498c533415b960242840ad86008297001c12e80c708161ea403e909303ea090c3d1862504fa06c40a58ae722fe2b7c82a86e10dca2ba4144ca4713f1052e0038141074a0974063840b0f5201f484981f504861e7c3ab87a30c4a09f40d88ee3082200140a58b010c6e417425e80df22b60b841448d7d1b3e0a7c37e8291050e1adc62c8d4d094600e49b2848707ae136c4f8429f96922594507428987120c644b28b488297001c0a083a504ba052c063840b0f5201f484981f504861e7c3d1862504fa06c43af8ee31cce0a7c6b48e690ace1b8437284c51c820a241c4831906f22d0a18cc577148e2cea144c3731b3d06c60028a41036228ba13ec6df11fe0a7a0d8c00514aa499c52e40ff835e42b2063c07d000e0e94208840b2126075c3d4800503f639dc98081c903863cac3d190170ec2))))) (q (q (q (ReplayFast.packedGroup 6 0x1dbc3b686b70946043c3c28089058645dc16f87cb0f82275c7588b6a80771db426586b6806b0a1c138803b18222d7c02c810f17fe03b43b6876f0ee2000417284cb1a9e33240a68069114a304c289852503e612bc08a8c15006a306415d854b02163d1c5e081d903ba3b9a0fdc2e51d9e22ca01dcb5f00761dbc1388001029a130403484b5258105360878bff01da30743b687590eae3dd460984a305e500ee087827103f61d5c3ae8bff16be000460980ed00760b94254842500d222cc35684d30f7a1efc60c8831130e306c3cd8397181e053479f8bf71f6245c41bf810d200a2ea20a6cc1916be12a401d810f17fe03b460a854b0c12121c0d685d7029a2ea20fdc76d09820f420f9cc110a622df20e2c03b00722f52087c785021e07141418df4838b0a3408780850f0a1d6404386db0eba371420e8bf6821f043c08281f3038a08020f9c76f0822066a087c28d051e043a0a7c14f1781043e5e087810f0a043c5af41c58eae1e0406d838a83370d7c2ba414f8f021e14087c15d081103ae5ac8b650d0e2dba05dcc17095a304a04dc22f1d9501b620c8a5480d3026c036810f159601a456d80bb155e071437780eb150e3c2c17d821d21761df4569847f05a2053c2f1819b212a179a0cdcad9159601a456d8ad11baa491c89d84431b0e0972075c06915b603ac4df81c5021e21bc56c819b01d626fc0e2886f00d2043c0bf818115a611fc2f390ef0c9506060bf85af0301066e6ea819a838b27dc08780bb155e01a410f8ada821f01a456d80eb137e02ec557892b021e2a1c03680d913ee096c86f91e30792075c0d581a5231a02240bd906105960a5410e802306a5043e03686a901d626fc03680d913ee01a456d80bb155e09740e28ad91e16087408791e2839b42142378245046a015a0e2c0eb137e01b406c89f700d2176456d410f81760eac0e290bb0efa03ac4df806d01b227dc376876d00d22b6c557892b0cba02e48428c51159a1dac7228ad30b3e190c08741c5817601a456d80eb137e01b406c83b081d74adc0348adb150e36a453180eb13ee292c84f8ad9052a071491a825c838b01a456d818f150e01b46d48a6301d627dc86383f10efa427c5258ad9038a0a9414a835b125638344758acd026e223a0e2c76d0dea1bdc3d2825d0cb60812075c06901762abc56d907d15a502ee0758a27038a2a1c1a380bb1a0226fa0e2c0eb144e02ec4df83571b52298a05dc06d00d22b6c56980eb144e02ec0e68ad88177071454386b9004a036437781f3038a2a1c35c802500d202ec81c41f38d7207145438ad11baa2bf423c85a3159907160348adb038a27dc03681f306022b620f9c0eb144e01b40348adb15a607365428a63081a247c56541c581d6289c0348adb15a624ac1968f0b038a087456c81170e3a3e9c565847f0112028c15382b70a46110c02b8412838b01a456d806d0d5207fc3db41bd8caa0e8a0c0d10d246502ee03481810ed224ac31280bb02fe3a0408e8a2d0ac20bd406f418180d2189405d817f1d0902ee0758a27137e2b4c05d813726262b3484a85e30c8a355c23f40bb81d6289c6d3836f14c6087405d416781ce0b0c18b410384f63062078c60f049d027e04f891d034d03861b08fa88193027c37184310a76163435b404d85521b9406482dd1e3e0cbc11e804d1a82021c107404d85521b9406482dd047a3c7c197808300990326040809d0146083c026c17b02ee0132059c4bf218502ae87d8b2680fb016c1ac406186be1df43bd875f0ec2097403e8061016626340c080ab01c203c40b380c902062c8459d86b321ee2b4a081c77b04ba1bdc0818b230d66239456741038ef63ee412e40c98e5209745a08b27168e1bb435985f915b210e40648579230a3a2c71986250886166c582861d0d02040c85e828718c9059e07880e101560184059818100fa1dec12e877302ce482c59341678ef6097432783450ee6482416485a1140233ec10c89c881e3038403e80ab068a018405981810ef609745868af9163239c456686b3162a42b4113831a81c302cc3ab80e11fde2c6a070c07d248a02ae03080b30c0a01f41af877d14da02ac3bd825d0caa1df453785a10ee603845808f7b14bd02ce1af877d016629b45378a6701e229ec359897114c503c63be888314dd02ce1af80b3161a2c8457380f111062cea078c0b315ce2c8458686b312e22b4a059c0f101661dec56f825d0d6a2b348c186b1162903ce02d86cc816703c435880b301e606f43bd825d0b4201f41a28167089e44b457641bd81e603c43bd875f0e161b7c36a8f4b0d6a1dec12e835f0bf211dc03684131c5e460c4fa40f3816601f407883450ef609741af875f01e61c2c36f86d51e961ad42fc847700da104c44640f38b4209748968b4681e302cc03e834501e643ec58a8adf06be1dec12e807d163615dc32789470ee61cb437f86fd215e49844718675227e2adc2d685ab0c5a011c11080f1091104d63af8763026903ce3bd825d01e62c6c0de8b191ce21acc56641bd8ef60d7c0798adf163615dc35985f90a4e311c63840f3816603cc0b3c35f1d11056e02d921e81e702cc2d0807d068a1dec12e875f088603cc8968aed0d66130c5658c47093d03ce22180b300fa0d7c22480f301721acc2fc859308fe0a1c70f40f38b420d143bd825d225a1acc56c40b380c2) (ReplayFast.packedGroup 6 0x19c3b88a5d265a0dba05bc10f26462fb45de80b700de1f0c3e2881f109e3ccc7988be917e21e6c5f982e90a923d3c85f81df090d02de01b8b8c80f3075c087803500ba4c8c038802100be01e405b803900de36dc3e182e7103e100c18f4039806e00e45c540b78eda1dc415d80bb1692276405b40bb8ee229743b680bb179501e61438078816f1dc452e876d169202dc05f896503f502fe01b91c8816f1db48568b4880f31e043c2932d081101765a9932d006a2da405b8b63017e2d9c28a84270f0a14d4038805f16b22d7c143814d16ae2d4c103805d0eda1dbc3b88079264a28aa03cc133024601e205fc03516d21e14038806900421ab43958b6f1e7e2d6c98c8b57057a043c16c8b530ede1dc40cb40b780e201a426680cf16d501c6010805f006a1db43b784a300e22da45ac80b716c602fc5ab86b70d061a545a88f9f16ca12ac2ff8b6a817f01c498c40b7806a01c45b484a3096202d640c8b6a80e3128c01a8071016a309405b40b5806a01c425180b5185212bc05bc819185d02d63b6876f08ee00d402f8bed00421e142178f9f114a404c5c18bdb0d061a52038c4ad096e12cc251876f00e217fc61340718ede47843b7876d08ee1e14038402180be00d4087876d0ede301c5ae8be5264600843de8ed5016a128c25984ad180630146a780b70d6e2f3c6069042816b043c01a8c0716ba017c5f2932300d200843df87c90f7a01640878bff172205840ae815318122efc5d39081016a03e477a8c0105e204f46058c3f1cb20e947de40b5821e2edc5c88b7b032a3f2c2668c028043043c010806f006e2e42010c10f0042300c3b6876f0f0a128c2568477180a01c67cf833280bf00d402f827b182d017e13d8271021e00d402f9323016a1db43ab87810d6e128c0388e41017e2ffc5e88bf701d6406408082e3183a1ef43e186b9060e203440f872725c20c9498f80db1f4102fe0878271016a017c01a932300e239045e88bff057a2fda038c76d0d6e09745e8810f17fe097c13184a30eda1dc405f80ed00e20c4c08a8ac281db043c3c088b480e3043c5ff872b183a09742518bd120321f0c40f87bf0f921ef441e80390eda1dbc038931f0206282407689ff01fa2df43f1917681db1e6c0768c1b0a8e121a07ec10f17fe1d5c3ae87810732303c25f87a107fe074c07e410397a200e40878bff0eae1e043c282df05b23cfc60a8543091606b40768c0f097e0ffc07ece9b178103b6182879b175206fc60d4071821e2ffc3958c1d0eae1d743b787710eb60b9c171830f181e2fdc4f98ab9143e0c141f8879b1e7e2ea40388a830c36305435c81131e36055465291a8817f40643e2884f00721db43b7877114ba2c6c5a482251b6e02fc3f1857e816b017c01a8699016903ae01c87710e562974174876d1b6e02ee1128b48816b1ab413d80bb00d101ee2df8f1a8077043c15f8b7b16ea0af45bc403580f6134c05a807b094600ec01a80cf17ba132c2608c2701d6040c5f740eb8072043c60488b30f7a20c461584250f8203b402c82e500ce04c423e837b186604343cd8c310aa24e742238fdd02862eb2073c1071f99033e3b7835e816b01ec01d8b6b09822d9405a879b16da174c4ab885716aa18fc59040b580f6130405a805f01d502d61ae807b806a1db403488190d6e1a0c05a8b6b16ae033c5b184a716ca156434c807a819f2d5c5b5810f16ba01a43b6876f0f0a11dc29882df038a2d4205ac76d006a206435b868300d2033c2ac810b00d200ec40c876d006a1adc34180cf0d261a6405a876f0bea17bc57c40b58ab201640878c0918662fbc07682e904b21a544018805170a20fc07e85291f3e165c6168c270a2602d42a78bfb088e06b47c740cf80d2043c3b6876f02c60764073405f84f62d7a01dc03b09a6206201dc03b0d5a033c01d8683006a043c3b6876f00d2058c02f8b6b01cf302461584a9184e11dc2988b8518321a5413d8bee80bf01a401a810f0eda1dbc0ec8b5d16c22d94173805f094e2d8c23b85250a62144c5b38b510a9600fc07382c31e8e06cc0e08b551f262db20ecc069021e1db43b78785096a12bc6118c0508ee14c416f8b81038b0b0c2f8416396ae2f5c2578bdc82172f7425a8fc317a9033e01d87570f021a4c3cf407b821e166c2c98b8701fa31ec6048bef0d2a2e1201dc7570f021e843ac87570f021e1401d8085010e033c36d87da807700ec03d810a822b089450f410b8eda1adc269810b022a2dac0ae8bc8822b043c3c0841f0ede05845b18b550b7e279455c410b97122d4c0b18b9c80f71db435b84d3021e01ec5ae8c0902c22e4203dc76d0d6e130401a803b029a01ec0858bd680f700d401d814d0eda1adc25181c501da01bc3df87c91cd6265428984d3098245dc08a8c2b00f62e0208ac03500760534085407b80f604520e2c76d0d6e130401a803b029a042c5b2414d838a2d8c0238b56821739ac4ca85130eda1adc26984a3007600d40858b5717aa2f74076806f0f7e1fec47b8b8a821739ac4ca85130eda1adc26984a3007600d4085814d0aae01ec08a8b6b185a03b403787bd107a35a43028ca680f702a403d411583ae18942b6876d022a192459d41158ede1dc408a414d8a261db435b84d3094600d4087876f0f0a1dc416f8b7f16a22e1421280ed00de1efc3fd8453022b3ac41128a788217)) (q (ReplayFast.packedGroup 6 0x178c84a82410c4e003a092c12524c1051637890551fd20d6c054809b0002050e2388334827b3c2c10e81168277238c8ed8ab70aaa0ba40014001800208ba098c0010905048e00088d68237000412a411980023d3208ac0011c2d044e0008942822300047ed410f80021502086c0011aad042e0008fa2820700046254101800220e207ec00126b503e6000861881eb000446f40ed80021d02075c001086903a60008e7881b7000410840cf80021e1a063c0010ed503160028498817f1de43f740bd9b5229d205dca55134e28746a48a40816f00043c3878d0ed502d652b80b194f62cec591816513b5026e000835b004a02a43be8ee5013501e6520812b139101d6231909108c608b2038c01d003e19b2037c3330ab2484a02ec46f269e47640e640598e161cfa001c8e324c2000c0da842a806f239c09d402184ce1dfc1cf40158f9211ea007c021002a01740078b31166e0164571844b006e45241258b3480bb087401b86eb06620b7c044805915c6003c598844b247a2caa010c05d000a29347858a9d006e0084007911d166100de0028a4d001e00dc598402194962cd2007c0210dde0164571800f166a19743598ec70d6201a422183ef166d003e00780210d52097411f86ef0dee019e7ae8295202a0b62010c005149a280c0108a9d0d622cdc02c8ae316560c041688b348043016403e8021004a280c3588b37157a01645718279165501765388f9b07c50166000895f00420054251806700b23fbc02e8b370f061ea4595857900de280c0548733061a3efc2368451047a10cc7508d7e80df000400a80591fde2cdc02e8b2b0f52063202cc05900be2cda02cc001000a293454e802100de2cc402c8a030de2355c55e835514e2045c10e90ad223a097443f8b3480b301bc02c8b3080df2cac00a802101b2247c0d84067800a29345818133002a128c06291cc80bf00047f7405d8002312c010403b889a01a201ac3d902364d42010c035157a2cac01d86b1000a29344e6803500761ca459883831d460b9c0108b03026e242410a4021800a273401a8b310706293401d8021140604ac13f4021939a3a8c1e487a71bfa005442d802080b3001492c8a4c80973afc8574045877e0f0c1a1816902da0da201dcb37165600ec00a8579139a07a432585eb163900ee01a8abc8073000472640358072325401a4039806a00e459b839b00722cdc54e803b0d622cc201dca03000a138c5264039802a00d481286f511ca2caa01bd259140500d600281ea80571acc0344021818e097200bd18302e1003e3588b3680130fc489081d5259e1c5400b863a800703d40f6864a8003000c148800080071dbc0cd40018012494405a8003001e000408787810f0a05143a5400f801e000e00180690eda1dbc23b85f90041000e00188191855000e3b7876d0f0a00ac03484ad0bf230bc000873b1866163c001855b0eae1d743c0833f02321e7c7c586890d562fbc343825c800700043ab87810e8a000a010d30f0bed003e022800080131ad400040038006000408787810f0a1d2c3b786b500d2051400485ff264d002600086b5016a000e9858001800201e401a805d00e2008402f8003001e0a1c004815d178d00260879323006e01bc3de80590ede1dc4395815d177a2eec172806706f60f7c678891702a60022007c001050e000c0008079006a0174038802100be2e345cd810f26460164172807517122e2c80c80670f7a0dec05e83df0f362e7a004cba3176202f43cd8bae800700d40018b9b004200d402f800317da0004087805d264601c43b78771006e221403787bd050e3b545ed806706f6062c678840b03ea307c9dd804b1755000e03880690d5a008403c872b0002043c01a805d26460164038805f050e00e403787bd1daa000c5f98be105ca019c1bd818b2652102c610813d277630d45d881c90095000e087932300de1efc3e487bd0fd2000c5c68bcb021e1dbc3c28771110a00ec0c78f7f16ee03e40d08bb5022200245f182d9057a065a004c3031e7e00245f58bf10376003a01dc76f0ee233c2001c10f264601bc3e1881f0f7a01643b7877105ca00ec0018b75171633c407c80811daa1fa40c781a1176604440588bcd06063cfc0048bd917be06ec87f40b19d8a3fac1bd8bd30816062a001c2e51daa043c991805900ce0dec0c5932907fa102c18b82bb057a000c0fb81f501622fe409e93bb17fa30fc5d240b18606090c15a40038ede1e143b88cf100062e3c07c80b11e7e317201dc2e500de1f0c40f87bf0f9200ec033816706f60ff40c5403b8ede1dc45c58cef01120244074803b1e7e2f62000c079021e00d402e93230042017c3ab875d182e000439582e5183a02fc3de80b70176306c3cd83970f021e142048ee3019d02ee2a380ba819f054c5d440b7817e1f0c40f87bd006a017c010805d00f2043c1498c170e56307400082e5264601643b687570eba1dc405b8bc1062e02f415d8c1b09261e6c1cb900502ae2ea205fc03500e2017408793230f021e140378037081102ee02c8f1508e62ee40df9081175102de18783130f86207c3de8c1717821cac05e8f87183a306c3cd8c0e80f3017403c814f00f21dc452e810f006a017499180710042017c05b82e501760ff41d2831d1502206c3e0901900de00dc59640bb804200d402f807100ba01e405b8fad06f6) (q (ReplayFast.packedGroup 6 0x2435b812f800a296c02180a507e20d6c1e08169004e277c5a081e9025e194c58c412f8156010c05283f106b60efc4c582a511d61acc12b40ab80122d3c01389df168241f45064009804e277c5a08043014a044450686b1006a002457686b5011e157c03440a594fe009c4ef80051b52296a021c00514b62aac1a380271a02277a013c00514b602945558347004e2b1c055812f008600d44e18a0d1b3228d44ad412f8156009c05283090d6202ac0138ac7000a296c0528aab068e00d44e183ad141902ae0558a0d004e2b1c0028a5b014a2aac1a3815506d20c241128043006902ae0138ac71682001452d80a515560d1c0aa836901560c2410e8b190086045c01a816115d902ae5938b4f004e2b1c5a0800514b60294555834702aa0da41e48309043a1df408b8aed0aee0e1431286270f4a003c0978c8c804f2d044c283fd02ae2bb401382bb01562c646518b4f164e17b409d402782c628340028a5b014a2aac0138b4f0d6204b2013c15716822bb43d4800514b60294555898b0e5215dc1c28027076618942f1926103ae06940d58d95217a01241e4834b083e1e8c17b801082af1ea40528aab000a296c48f803902ad058e58c80ab800a02ac52d4157941a04b62718034814b04b40528156825b058c0818aed014a003c35883fb006a2c6422785a3025a17020b1c0a50f4e055a052c17f034a00940888b4f1682075c05282b3025a498457641579682055c0078b27070e189c2d48e9514fd05869348b2682af003c5a08025169e001452d87a9158e058c53f8d4515da05b40b0404382ae003c0b1804282af1df47728b411556055c1e48165168203643588aed169e15dc0b392bd0f49059e5a086250c8a0e1409640438d62059c06c8aed05762aac0ab83cd168219bc0028a5b068e2d3c1b48f1b008605b44088f1882db05a40d481a50112075c82286070af5059e5a08165941a1ac49088b4e82c73b9400790c702d22d040b0cf27164d055e1d5800514b6055614b8aaa809f1bb422f804e82a724bc00740938b5e003a00ac0150125053e0c183c2812f467c04b4143818e3cf4106928301f3083415480f8819b16bc2d887650dca10a40664109a122003a076cfbf0de2033c6b382a5023a46bc08480ed08ad047622e8142823705dc0bd80a90de211b42288186822b137407ac61b001d036e692800e81af0c3c6a140b1889201a202cca5b13ce28741808a5c808307840958322806b001452b805913b604ac0ab80590162001452b89db0256010401a8ac28163001452b8059016102d63be835b07e2127202cc0db001e01045618b3b03de44e4591404181ae010402c87a9016a276c0858913019e2a9c0028a571676058478c807502d2320491640598082016206bc041022a016202dc05b1c2501063d4814f1676001452b8aa7068e010406b80db021a276c0b3811c81af003c3d480390232091c6c64059816a276c1fe817100b22c8a05ac00514ae04ac0aa800514ae0d5c0ab4059800a295c02c90fb1629016606b8aa715fa1b9408d8b3a8083010436f8a3100821b7c38580f513fa1a14002848f00b20fb41f5855b04c205b405a4041808203d41fe805f02e101064ed8153000a01040028a57074a05566d48a7a82a7045402d833b0d9905360b4843a823b33ec58a40db82a62a9c59d800514ae058c06d8a0902ea05845a38d7b1a49036e0b1815502a62a9c08e8ac3029a0f2c53d912116921df44978b3b000a295c4bd818d0b5e41a40b28ae9022e2bdc27e80db006506360b08b3a82c7058c0c68111169106360c68ae90c4a2cec0b281b911c506360b18153154e001409e8a5682c7054c553811d15862cec504811b00be058a0bacb3b02a62a9c08d897b128205820b1d211169105561e4814d800a295c0a98aa7023a05320a9c11d158605fc0a983c9160e06920a9c97b02a605fc56e83c30ed234ec83d8d030c6e037c04e9088823b0554086800514ae04742d78b1521f62c8a08eca5702c62c54099815702fe41ec740811d145a0e048c6416396762ba465181651691055659d81610b5e0554553817502fe140c84c41559676058408d807500d22c3c5a485af12f625046818b471eb625ec1c78e7104b9053614b8ac28237282408d818d02c22b0c0f7877d08060f240b18b490f4e123c591814d0c51046e57483ab07fa05c4002811b14ae2d240aa816102ca003a0c6cac314f6001452b8fd51e1505b608d816c82e32b0c0b6c00512f62cec0a98aa712262c8c07486f30e6e17b40b681d703ee401c020840b221e3c920b6ca53000a3c6452b416796922ba41c8816582ca137483490950c4a178c471416590c6110c848416394122cec9088ac282c32c54002910714ad055e78d8aa682ab2a9c2dc89db1abe2c8a0a9c0d70049053e1f2803900b623e208ac0050f52040c1ab80b481af0134504814f1586035c0078115169205fc52140d7809a28240a78ac301ae1e9c5a492111675035e0858605000a295c0a78b23158616a40a983c907e2437c53d8b490ef21b7c38583fb072a035c03080c70c9a10520a9c14f158614cc5a483131586169c59d414f8576053c1758b48829f054c0a7800e82a71ea40858ae907ca249c3658b3b037209320a7c7a907ca2c8c0a7876300c20f0482a8169224a24c20a7c7a90216001c36683e512f612fc1958e5c829b) (ReplayFast.packedGroup 6 0x1aa411f806704b907ee377843b0976467c34041f7829a06ea0fad11d001107ce2738008833f369c0cf81ed93de023c53341eb9b4e26b20f3cda7150106fe2b081be83bb28bc09589c083b338843038db0832f2d0c71f8b28831b14740b24121861a0cc419681c68223024c2e640bb8d4e00d2045c03d13ce269c52a81e9002e478c52e403d934e005c52e803d145e022c50f818d14aa27b405d8121022205a400741118116287c00b8a5d007a28bc4d38029143a04440c68a5513da02ec0908cd3207e284c044877d1d46233c07a83c9061a06843d28d511f01063600b8a5d007a28bc4d3808b143e18940c48a5482eb3a9452041118052269c00b8a5d007a28bc52d811102ea063452a81d5026105d60148a1d02ea16420c6c9a7002e29740458a1f007a28bc52a89ed0bc61aa401a812101ea137443184430b964c92090c09314f1044600b8a5d007a28bc12e8121032d022e01e8a2f002e297401487a9011629540c680930246296c0ea912701ea009c08841d58126189447185e31da6172c78381b8804f1dec4e280f50e46009a0c6ca2f002e297452a8061026227140b5c6f523b504c652a801714ba18940c6408b807a269c0148a1d02d61ea4517812314b6022c520403d821a269c52a8a1f148200f43128ab514f201d40e0403d807a005c52e8a1f134e29540f480bb001e06ec04984dd036229e452d864b22760d740e640bb805202ea01ec513021a29540148a1d002e29744d381690576235450f91f903d240fc01e8131119e035c1e783151e8e15c4324862b148101a6254806883a712d403441cd8af201a20e2c5ef00d107062f58068837f1814286400f8c3a003a0ddc61f001d06e6310800e8367188c00741b18a02003a0d6c505001d05e60bc800e8307060c00741a18a0e003a0c0c639001d05fe31b800e829b05fc007414b8b6a003a08dc5b7001d03e6041811a81db01d407640e381060b52053c6ed050100fe6e28836805b005c0f34029805200fc016801714ba043407189a7147600e450f8a550de2236c5208a790b42465455a91fd0b8215b4312806908863bbc45f84650112029c0a6903e81c700a4845803f801e00fc51d802914aa290453c86270296269c322856d1eca04fa01fc02914aa005c01f8a5c805300a40048a2f14aa038c71b800e81c7068452a80e3006a28bc00b8a5d01f24c9443140f981f21dec0d686f500e6005c52a8a2f14ba00a42d781b10d5a06020d8ca1f134e27b44ce8862835b00a400480e3006a3b240d0c01714ba28bc52a85770052002426e84e7001e068453c805b143e27b44d389630c4a497c52041a1945e00a400484e7001e137452a801714ba0f5483489a700b6189450f818983d215ea07cc01714ba28bc014800901f2038e071807e8057062401540e3802e2974014800914aa39c4015402981c600a437a819b945e005c52e8197a3b62952071c8db12d6097411b865925ae00d2014c02912d609747709057006a1d9411c8a2f227e460c221932500d2038c2e5403f80ea065a00ac19b002a297452a81a1001e00fc5208a7914763a24221859d0f6a15b43b28e7f0e59068652e8a550342065e0cb8068834309740aa8075002a1b8c89f84431476168c52a8a4114f232720cdc6ad14ba2954034819b213a287a0cdc0690ef6297452a819b0f5215ac352419b833600520cece3f1481066e3718afc832f15e43698a40807f30dc848825d088611bc89f8034802b297450e8009032e1bd437b825d0ef600543d490250f3e284c1e48cec802b065c52e80090df61be415d9285143a295428988d5143e0c4c16282c7007e437c83e91e3079e07c400a419785764a140048a5d143a065c8208a1e832f29543d49255006a065c7ae825d118e1a9c31280690ad63ae20cbc07511ca01a20cac577145d063653c88e2830b1c643bd8072829f39144cd40fb8f061bbc8a680f9806a097437b838c806f119c9868a5480531b94154802918da12446fa80fb06da00dc494824307e61fe406f403787ea053a014c037000a04d40c28029041a03e428388fa830b0aa43b386691b8a0f140c28d4a830f2adc52a404586ce265c0f48ea3080e0f241868045052a0aa4004923504ba1aa401a925500c21cf20aac6b30069044626e913b04b902361b389691686119c55f835b06d60dbc09383490ea208744078009218e427c0b482950332067444786c301ca076c04686f90df6139424440a181422ac205bcda714cd028657389c1147e45e41e48154805b005c05086f10b5e26340678111003a00b41b082a5205a0dd405b821316710286378807509fa4cdc22e90690142398c940411180ea0ed423882850f26260a02fc99b03d227ca00bc05f02221ac401a80050d56097400b8289145d005e35880350d56005c12e417d8eca0e720bac5a9148105c64ff81971d62171a0b6c347068a297a0b3d00518c90596517822513f1058e2b9806882c30d8c3894157961a2ae475189c682ab11642018ab08277452400441318806287a097c03508264522055d0ad04b902960be800e80e3234c00740438626480c03440278262142a004c009158e262c1d980a48013010c052835b07e20f0454780ab014a009c4ef812f22ae2c9c004804307e20d6c1df82a507822d3c5a081e90efa262c09d807515da15dc82c800f030a254c03890ca8277)))) (q (q (ReplayFast.packedGroup 6 0x10143208e4480ab281c5238a54809b082c520404b84ba005c0028035033647ec4f781af150238ec5304047834a1eec730818b0525006e0108061240a003400080251a76021400b8f3f0f4a0fd41db8113003613ec53280de8037038c031400d80420184000802525fe364426e80470622182c312800d21460edc089400d800200840238311000a009400b86a91b2213747f092ff009618440b482af030a00347f19216801b006c006860b0c2218940b490a3034a039c04b404b806a1374356847f0826063433c40478002009400b86a91b2200840d881b6807f23bc019879302a500860088001004a005c0028afd00424bfc6c886a909ba00040128039007e067452a403f806a0a5401f822519fe011c1898f9b1501011e4b28a60807f000426e80250072281c71f8a00804300040128011002e0974010803f13de0d143bb8047006a012c89f4047940e283c02e840d13f100fe0108001004a2bf40088017001e00d401f805d008e2a04530827914cd011e000802515fa008400b800f006a00fc32e80471f361acc10e805d094a1a0423f8aef088611d428e82ab03f1011e0008025008e0004012805d081a2ac2023cf9b1c8a087423481cc807f2d0c55f83130d66017423f8732807348ac0a680930372038428181a11afd008657e8005143e00445098a550002279c82a8025148200843c9879100e216a4313802309d63a5a011c25d0eee005c0028a5d0626235401a90af227e42b4305840720820d441a78427008e153c0f881df0dfe1222010c001004a001400b8afd245629540088a41004203841e183c11c821da428180230d6e284c52a8a5d00ea3ffc51789d103161c0c2bb82d280472bf49158001004a03841e087690a0637e423091fe804305a4793814c80231df41f8866504f62492007ca4704b90006026800f0efa0d6c8638169029a427c14a800100461bd450b862501da0a947f48011003e03ac02b4011801e3fa41f8909f054a37e400790c70002427c14a80230dea285c0a6803f002e01340b4862501da0fc401080550d6d0006007909f054a0a8414a90c702f60d6c222877d1fd20fc402686b9007e1bc4054809b028a26ec000810101960ea2007c011001e1bc405480390f1a019c041817b07760ee40fd4067801e02a40d4400f810206940078625007e00d40268651000a00a40b4814d00ce0a745704081813a003c00883f507ca459434f814d07ca48ac1f9879907ea013435c803f006a1a7c0408f9d012606e47298113076e28dc16b409d8022003c1fa83f3007e01340028029002e02cc0a6817f035202060408f50801f00441f2804d0d7200140148017007e0274059814d001e07dc0a5850b01c745940d240b3806a194403380b281a317cc8d440b396522b845908af9089e489204ec01107ca0f2401f8035009a19440028029002e0aec1d580710166019c55d8b2912a229bc5708b2108020c547cd84e708063b2410481df0df20a62033c5a900ce139c305926d0c4e29d2033d26d14cd004690a8011052a0a8403382cd059e032c06880e3013903b68738e7b15bd038e0268005005200fc01a80b3029a05fc21b40d180220a541508067059a0b3c065803f009a00140148763078203440a6409d813a1e92065d215007e00d402680ed00c2032c6e887a4819706ac082845a80cf00440338fbf01c60a8490a804d0d7203e407b845b0392032c34f40f781ee2bd207ccfbf007202a437882a5242a0f7438b83bd01f237e4219800100c2047491940f7807202a437882a5242a005c08381a902ee03e480884570f4a047403040e38de20a941509215029a0f041ee860f06c605cc22d81d880cf004414a804d000a00a401f803501a205341e0876900cd034601a82950167194481e84e714ce4904570409d807e00d40268651135e0042011c03f006a49540264011a42a00fc01a804d02c20f0c1df816902ee05343b1801108da008c3c18edf01ee0b6c10e809d04a202cc3d28825015502ce00b86250f1e02cc18580df01a2080a059c26d04de059a011c7a1097e1a7a008c3bf0ec60f0c0bb921500221e0c0594011877e1d8c1e181770046058490a801104e60be41358275218609a46b382dd0e46028c12881670f49004600b83bf0ece1d8c1e1814d02ee485401f8035009a0c84861832f01c61e9441285630022097409f81ff1a6e2bba071c169002e18940718561199e04fc101c25d03fe3a94570404d809a00220fdcd670002352a0ecc153001e052c21d4067916e06e201fc86f03f600fc033823f03b20d6c3a9909f142e111414a820304ba21d441242038dea3d7400441bf8b2606fa0ecc6b103f621bc002800900520364354825d0caa07fc53383d315c106fe23f81d91c35019e3778422807f00fc91581bf040601fc358862510de002403384e7227608168688b1a80cf21bc00486b101b22bbc37b8066840700fc377886f20aa11d4230879307f235fa01fc6ef15fa0184246803e837f21bc004820709ce036435881bf0112080c23f851e84071a9c0ff825c837f081c43780d9037e1ac41028202840f036443780090d622bbc03386f700fd0816377823f1185080e67186b30b2507ee0a6886903f605fc0c08793242a0f0c15080df013a06a20fdc14d03ee054c00780870eca10f40fd41ff89ce230437b819680cf036435886ef15de) (q (ReplayFast.packedGroup 6 0xa5484f80b2803f018c05b400d81021b9400680050052007c041408181022a2400b8aad15322a84043c5ed226d021622787e310c6387412e4081802e02040a4823f155a2a2415b8aa081031b9407486e5006a02145448a83002e2a845568081010e21fc12e40878136021c54b409b812644fc04bc4430b96178c93b4081806a0214544808104ba025c54b8099812640da04bcaa1010f49a454c40818dca00d40428a891542005c55687190ef6198c6c88d1b010213740438a97089e218a043c0050126031c1b28cd104910216372800d010700145258029006a495c10e8c6d015a0c3409080831b4e299c55b8a7481074c3455b8062810306b40614033834a351c0d580a502f20a8c0518e971a360684019400f801e0004012407183fa37bc6dc406f9cde14d4037859280db271c55c91f9161901961b38da720fa265a031cadf026e270202eca0f039a281a023c0551439005600b82250029001e003803524b2283a003c0071592283c02389e1001e018c55680891e160b0c1608f191be6101a023c00715922d0c5778a0f031e023c61e804705221acc23f8593187642dc0e99194808f2bbc0478064800f001c4f0805d008d0196359847f0b26339a023ca0f006a01945568357008d01960968a0e800f003c5568a0f00ca00d40318f0b01120b0478c8169000e068a032c00f155a138c5074063801e2ab45a18aef00c63c2c649852280c71acc0b1405d950a36a4540405791ba1732026c055145e297402689e680ab279c1d5801480a7014451d8a7911020552028ca3b0ad602c42e0400f801e1b84006404f8116287a025c99b121227fa024c2b7043a416c10b88d0807f274c31280af0c8900e64d68a7500a607b490040218c4e062200fc1350cba050c57981d0803b1df47f680c68033012452a401381620342008c065227d003e00680050002009436f800f003a012c0108011029a00e486380f1034a007c0308e61002606040bf8e9b031617f420740138f061b1c0fb40118002012c01286df001e008401780110026075c0188a730bc6224c0e040138f0600640d281ab02d205dc02880991d4a173c12186251d4d004601080350002012c00d80250dbe00bc3c1801303ae06940b48ea51e4e189452a8b0d0ea60042009c01300632afc8f18b42802729cc82c85e90aee034a007c0131b8a0004012800d0dbe003c331801b039e1dec15780c712ee06da009c04b000a0004012800d0dbe1e0c007801b004200d43b4876311e21c6431291670f3e3f8c1db83b90d5a317c00984dd0c1600fc188400f801e08740558034801f005c025800f24560d84031400f804200d4000804b000a0094027803904ba01540338dc500c600c407082ad11de05a41e4800f00ba015c0ba40638002012c002825d0036008401a804f12ee019c02a8063215a3c840b2406389da2972027c005000200d412e864f0036013c4ec84970ced013e025825d003600d40108a47143e28bc026c313030d012e00d807c8093065452e404792ca2a0201fc4ed14ba287c0368e44805f013455d4021804200044ff8a07004a00340b786e113f200d49348a00804300040178021029a024c281803e804300040108357088227ba01fc14d213100be0008021004a008e3d4810a80430004006816f13f200943708035000a00844ff844f02e100860008a07001a05bc4fc8025002e0e2401c83850c4e2802008c0110037040c3c1800c802308947cd822914cd00360008017004a00840068011029a03840678013003606c40d68f4b010e00fc8cf81a50f76183c8ad80b90bfa0a2a00fcd3b10d9006e0a681f703721e4c43d4013829606840dc401180020084188800d00c20044012801b09ba008c3b4876706c21b5436d80fd0dea0a5404283bd01d200bc025801f1bf2004c8cf853c805f000400b8021004a006c26e80230ece1b6c07486d50dea01c41de802f010a1c7c030876901fa1acc02380a71fc6117c02740478bce0c4400b859308fe011c0d380490c9619143038daf18c236cc0ae83ff0b862ae2023c1d70bce192a017c0170daa1c841a08e610345008e0748001004a006c26e802106220034008802f07820f24023825d002e001474b86d5006a193402a806700c642b40d791fb0046279a033c9f3148e287a017c02f000200940108061055e42e4188801702d2183431287a50dea019c038cb43140e410455f406782d23c9c55d8001002e0094002804c805f006c26e800100420c44006825d000a004401280171fa21b6c36c89e3077e0f1401a864d0dea1e441e4816900aa040c0cd802f0c19006e00d800100420c44012861102d20f0c1e287670dae011e3c880ce805f47ec0318a6080370004010831100c2009400b860b0c4a481430881690036011c33487890daa1bd400f86b3005e19fc14381bf009f14d404f859a805f013c340847f08861cb428e8aee803f1bd400f802f000200941578085052a0084188800d04ba004400b8035009603241218445068642bc3bb80fe808f008400083110c161894308816900c24814008800d1c8234ec042801700ce3f8c307804680cf001401080010622182c312861102d2006c0309205001a09740088025002e0f041e480cf0f223a5c36a80350c9a01540318a6123ee287a031c03504ba01748568057035e47dc4f3405d950229744ec8f9a80af) (ReplayFast.packedGroup 6 0x1e0028001002e2bbc52e834706d208740038b1b165217a44418e89006a110c05880b900231a9c00481bd04b9001e008800d002e2b2408880070c4a2372003c0070022001400b8a5d0002042404983ab01b603d40b491f31e22158c1e48a3311d1001e00680171592001452e8001068e0dac008801f06d208744c880070dca243417d8a8107921df400e401f802e00141be401d8246024c02b88750c4a036c3d28179048500460068005002e29740008aef1652065c6a484e713c2002400386570bc617a406685cc801b005c5a18ae7001a002400b8011229236741ae8494802300d4354825d0dee1acc014400d803e007455f8001001a1b94010803500221c6498282951c8621fc53a401184ba0264008402d812628f2010c00514aa00740008f0b043a007c4b7800d0042048c43a8033040232fc0e481c301b62c32010c001000a29540358f1a803f00040028a55068e0074006801f04ba008459087750b5242bc43480348043003400e8001157e001452a8f0b043a007c12e86e5002e243417d8a7507921df401087a50dea00a435980350c9e004489f8443164246fc4e7402988fe1cb2010c00d003a007c12e86e50f1e05f40108e97006a40dc00840218c4a13742b0860b201e02548df8b0c803f000455f86e50e32364498287ff052a3eac721826714e9007608c800d80020074503812d0466003200ec00514a900360068001000a005c0268a1e801b00041d58a07157e003401a8225148e3e6c12e837114e9003610f8a06800300140008029001e007c0ad80370052007c0ad80050002003c00b804f001a283c4f0808b15920df413f400d803e005c006825d0d5a0e82006c01d0aee00348da8008803b00a400f815b006100360108029003e056c000800f009e005c55b91db0dea00e401a865d056e4ccc74b821d048a13740d0802d151a0c4c08d801d001900e60028067148e026c025401f803e01f4014401f800a0004014800f003e00de52a8a0713a62afc035842c803f00a40078def002e007c0008005005e00c42f6804f24c2001a018c029001e000400b8aef13f22b9c04189c0805b2b244de8abf1562416c4f9401f800200a4010801f012602d40c580f307ca01dc7b38339030600b47b4817f01e9007e014800f003e0e940fe8def06be17f4062401f80c200840148001002e007c3d480f307ca01dc7b38073067212fc0c1882505f9007e00280010052003c01b804f003e00c401c8a60806300a40078005009e000400b8da7023e264c4cb857700ca053a010c02100520014018800f134d00c60188021000200a4022899b1382272402d800900be01f412e8a47006a26f4359804280bf06144de90df0792315c7b289d280b7139c71f89d2808b003c0144031804200a400b800f13c1008600b802116860084014808107e201140028001002e2b9c55f8a0714aa25a4590808f062616a41638401100e0a5410482ed0446049c1e3803102d2076c02d4021808a00040c78017009e017c04b808d013a27cc4fc8021140102761898ab1157600ac82c8f27006a06448e4408d811a0e2204bc001002e2bbc00381f3032d02362bb83131561017e0228001031e005c045805f0aee020c1c4405f831e0004022808b00be051c82c81931e4d022e00b81c680bf063c0228001009e1cc437a805f13f2020e83e8ab080bf00140c780170a3e13742738009005e3a5c82c80350fae017a027c005009d020602280050102287c002818f0115020602280011b5227bc0208a6080b7079426f8610808b00a40028357008a02f452a4045805200041ab8005002e01145208019097101160f1812b033d00ae02481f320b500a6544800113e2001450e8017155a2a842bb802902da297c1b484db081a002403f86f7246a0af43984029802e2ab4550857712060ecc7228a82804f024c0ea80f4801b3e6c4f74001801a00045448027002e00245508aad0aee00a400b800915422ab43548035229200ac541844f152e024c04b402b89ce38fc54c4027801a00045448017155a00245508577005200340008a8915321ea400b8aad154221a40158a97000a325452f91190bda024c4718625004d00ae9348034805346d412e400180b6000400280290012005c01580450102431c84f8169052a223c0e5825d0dee278465d819881030014014808d0102020a046c01703cd02060028029000207ac00b80811b4e299c04e84e71c7e023204ec00508ce47e40c481690c4a036a040c0050052369c530404580020114036c017000a37bc1be807924c601aa022c001000a0772015c001000a00240158cf1213e0a54863816907e20004002802900c202841b5806d111e1d442e286f50d86146428a87a520be00fa015c001000a00a4004802b003e00dc04e84dd010200040028029002e047c02288632276271c058844f013f02ec12e409d800200dc0028029002e027408f804518fe15dc01f8f9b043a03d401483450002271c2cf912d139202bc12e92691d1204942218d86813b00140148081810242c4041cda714dd02066d38a6c805700140148001001200ac27380630142007a015c001000a00a4040803510d2268400f802b0dea1e4435e8e4f0e9e0a548d6402b800200dc041862500c21e941e4802b02ad00de00280368107005c0028205201e00dc55c8189138d020600b866f207a))) (q (ReplayFast.packedGroup 6 0x34000801b00ea0714007c0070c0201c2006c0070396062a003c003000e000403a810d001a00243548035001e00947b390cf229239442219232801f00d400280010006043403a87a9000e1dec00b800f25b200545008a0700ba070457e83b313de18040af91190282366c04983a72465003e01a81f5001b008c0004007802e000c00080750c02000c03a82310d6d000e0078003000e1ca400680050002004402a8a1d021e284c5208003000a018451d800d24764812008c001000a003c00180070e52006c023400f801a0434000400d801a00140018a3b134e221c520400d8002006c002800d00062872006c005002e000c50f800d1a6a036401a90ad04ba1ab451d856b007500360028054800f005c0028a5d0007000c099835f2399000e57c8001002e000c87d8b0d1636001c06c891f246d001e87d800100061bb42fe835f000a33c450c8d0b01d207f2001c03521f617f41af8061000a2c340018cf11432271c78d8d0b1d6e2a5c87e81fc80070004002800f152e3c2c10e8015022e27fa000c01300020d7c003400180020034009801f000a000c00e83ab002e28bc51d85f3007a269c2d085c324d2264c01a804900b1001e00980030032271c006801f000200740088061000e1ea447192610c4a1e841e483288033003400f8013003a000c0088061000e1794077401195be034c0318eae8007001400e8003002228ba001c013001a17f41af80010006001c00f80610f5232fc78d8adf129a49841d981d702be0562001c00d003e00740098061000e1ea41fe800105763254196815f06be17f400c8347197e2b7c4a38a6d017e33f4471814105e218ac0018d6a8033001c3d4801d002600342fe835f00c232540af80010756005c00280191426497c0a086251b361e743d080cf132a164c06e86e50d5a1c9a00fc01d0026005c0028a5d21f62c6a00ec0050026001c57c8a4112ae0ecc9228a6e8027003400083ab002e00140098a4115c22ca400e89c9003e051c500904509ba008401a8481148e099414a825d18be0022010c02b0092009a00fc007002600744e48005148232546d48a6e803b00340098ae1002e2ca42bb80070f522bf400e812300120e14312816b01f500760038001001a004c57080051482005c594895714020ecc5378f9b12ca087401a82b706020022009c00d002e00142f68013003a006463c89a6803b004c00e8005000200342f683ab002e007c1be8577226e238c9308111021218940ae81510c02133c26480db2046316200fcf1b000100760008005145e077478d4013801a17b400e86571aaa0442008c00d0bda001c3d48001002e001452e801924c2238c0eb8625224e284c1a68cfd079223f2003c021001a004c0088007000200a478d806d010e15dc55d907103de178c8f185d10b9a280422180cd003d00a6010800d000e004c00280871481008600680130022001c049802109ba03d431288e30bc60442010c011001a004c003802d10c5004e0068017002611fc5588005145e000457081c1232a2704010864b03ae0ffc6ca40218026005c23f8733000d004e0008011001a1acc009844300422b844e08d4902110086359800d0022004c2218ae10bda007632b8108802700d40008ab1142a299c1d5913f04ba0dc409d40118022004c56f80d31d122b82009c01302aa004456f801d00020d1c1b585bd1e16004c33887550d5a09743ba8ae0803f491c00440118022003400385770002007c57c8f27226e352482c816921de02ba00fc01f0002003400e834706d60044003857700260184010800905a200d44e180850f061b9443e829716e1007e0068011000e15dc0098ab9003e0024010d24709ce113c89d809e803f2ae4000800d003a3c2c00382d1006a021411286e513e50046000801d00260034003801f15722aec934803505a2004200fc00d00c2001c00f8021138e055c46781e91f91008600f8001003a0d1c0068007005200847e28295005e07a40f881df11320dac78580d70802437c09c8129120a0874104830d16e21fb43f88ed705ae10fc40a80c101120a6c2749044805f100c010c01f001a001c2bb801d0002008493089a5015d00a6000801d001a007c00385771e2200849308653015d00861e4800d00c2001c0f483ff007e035200fc007001a007c312835f11c5007e00680070aee007c0108169037613748a8904480430004006801d1e16087403080071e223c641e4887d052a1e9437a904b0e6227fc1868ede803f00340038577000200740308f0b043a007c0b48f111e320f2443e82950f4a1bd48258731061a0ffc76f8eb124c1007e0dd84dd208a218c044807b1ae6068a00ec005145e28ec02985a11481004e002800d000e00745178a3b00a2004c058859f02620454431401d803a00240978001001a001c00b847f003a002400f80210bce2ae493089ed03ae271c18089ff0dde06940d582fb02d202241ff8f191a7a4112010c0130be602c493088e30b8e477c43185231d1217040da80e50c4a04e426e84e10c6a167c42981b30f9205a49488090803f2b7c2f98021236a01fa00ec001068e003400e893715be0dac78585f300c6087400f8021806a104c339401f801a005c23f80050be6192c0eb80b9088646a47448033005d0076006800700020b4400680170002001c20988630d6e137462b889718bd) (q (ReplayFast.packedGroup 4 0x2b2403a800715762afc71e81cd24b5003600480070016000c007800d1561003e289800080130004004800b0006003604992e900ea1802004c001001e006c00b80091336000c500800b0462178c6968a068013003c004801b001a2782004c00b000611bc008821d10d602e412e88a300110046189800b00060b2c72280890ada126a007c00f13e2279c0098000801f0004008800f0027002c00191031e15003e54c801700022ab400784dd1c7e2a82007c00b00062814746400d83c2478c0208a5c8017005c001800100ea1adc0068001002e001401a8007001e2aec5208a991652004c0058a01154a0022009ca99000a290400980791e35004e0008005027a2902007c77b0006000403a8017001e004c37880a90666005400486630e32094c7ba82771f7d0056000833d0069004e0068003000201d400b8035001600440048967140e01740e0925b0006024c54d9232801f000c0008075038a003a008c001002e0014023400f801a000400b8005006a003c0089259008d00464f389f107ee3c6a007c0110012001c001800100ea005c378800f052237bc0fe8601229231ac221806900de36fa007c003000201d400740118006000403a800706e2062c007400d8002000c03a80170d6e0014000801b001a1c440088a6f148201e46d340118006) (ReplayFast.packedGroup 1 0x2c0028003000e198400040078016000c9a78000800b00140038009001e2ac4001800d002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36451 : (runProg 6 (evenMask 217) (s36451,get4 s36451 0) p36451).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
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
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6482 := (m.poolC false [20, 46] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h58 h60 h61 h64 h74 h76 h84 h94 h107 h110 h112 h116 h124 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s36451 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3498,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z809 u76 76) u112 112),(R (R (R Z5283 u60 60) u107 107) u124 124),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6498,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),Z7701,(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124),(R (R (R (R Z2293 u76 76) u107 107) u112 112) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4058,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1008 84),(R (R Z5506 u60 60) u124 124),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1764,(R Z6840 u28 28),Z1764,Z1764⟩,Z2611⟩,⟨⟨(R u71 Z366 71),(R (R Z4415 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),Z5765,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1905,(R Z7062 u74 74),Z1905,Z1905⟩,(R Z2847 u63 63)⟩,⟨⟨Z638,(R (R Z4704 u60 60) u124 124),Z638,Z638⟩,⟨Z1359,Z6074,Z1359,Z1359⟩,⟨Z2054,Z7264,Z2054,Z2054⟩,(R u126 Z3200 126)⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3609,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z873,Z5352,Z873,Z873⟩,⟨(R Z1658 u94 94),Z6598,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z7760 u28 28),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z289,Z4191,Z289,Z289⟩,⟨Z1051,(R (R (R Z5570 u60 60) u112 112) u124 124),Z1051,Z1051⟩,⟨(R Z1817 u107 107),(R Z6886 u74 74),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z2657⟩,⟨⟨(R Z436 u74 74),(R Z4486 u112 112),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u84 Z1209 84),(R (R (R (R Z5800 u60 60) u107 107) u112 112) u124 124),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z7141 u74 74),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u127 Z2866 127)⟩,⟨⟨Z680,Z4947,Z680,Z680⟩,⟨Z1421,(R Z6166 u74 74),Z1421,Z1421⟩,⟨(R u57 Z2086 57),Z7287,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u127 (R Z3260 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3665,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z904 84),(R (R (R Z5388 u60 60) u107 107) u124 124),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1706,(R (R Z6738 u28 28) u74 74),Z1706,Z1706⟩,Z2463⟩,⟨⟨(R u7 Z317 7),Z4276,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1082,Z5640,Z1082,Z1082⟩,⟨(R u116 Z1850 116),Z6906,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨⟨(R u12 Z503 12),Z4574,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1232,(R (R (R Z5848 u60 60) u112 112) u124 124),Z1232,Z1232⟩,⟨Z1977,Z7198,Z1977,Z1977⟩,Z2920⟩,⟨⟨(R u7 Z725 7),(R (R Z5010 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z6310 u28 28),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7479,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3353⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3822,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z947 84),(R (R Z5441 u60 60) u124 124),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1746,Z6774,Z1746,Z1746⟩,(R u121 Z2542 121)⟩,⟨⟨Z334,Z4322,Z334,Z334⟩,⟨Z1129,(R (R (R Z5723 u60 60) u107 107) u124 124),Z1129,Z1129⟩,⟨Z1874,Z6988,Z1874,Z1874⟩,(R u126 Z2803 126)⟩,⟨⟨(R u12 Z561 12),(R Z4650 u112 112),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u121 Z1279 121),Z5994,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2018 71),Z7231,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u12 Z770 12),(R (R Z5054 u60 60) u124 124),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1581,Z6398,Z1581,Z1581⟩,⟨(R Z2213 u171 171),(R Z7590 u28 28),(R Z2213 u171 171),(R Z2213 u171 171)⟩,Z3424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u1 Z817 1),(R (R Z5301 u60 60) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1637,Z6518,Z1637,Z1637⟩,⟨Z2313,Z7729,Z2313,Z2313⟩⟩,⟨⟨Z247,Z4067,Z247,Z247⟩,⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5540 u60 60) u124 124),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1782,(R Z6844 u28 28),Z1782,Z1782⟩,Z2633⟩,⟨⟨(R u71 Z370 71),Z4427,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R Z5770 u112 112),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1919,(R Z7077 u74 74),Z1919,Z1919⟩,(R Z2851 u63 63)⟩,⟨⟨Z647,(R (R Z4715 u60 60) u124 124),Z647,Z647⟩,⟨Z1372,(R Z6110 u74 74),Z1372,Z1372⟩,⟨Z2062,Z7268,Z2062,Z2062⟩,(R u127 Z3242 127)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3632,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z885 u20 20),(R Z5366 u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u1 Z1672 1),Z6634,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2405,Z7778,Z2405,Z2405⟩⟩,⟨⟨Z293,Z4239,Z293,Z293⟩,⟨Z1058,(R (R Z5579 u60 60) u124 124),Z1058,Z1058⟩,⟨Z1822,(R Z6890 u74 74),Z1822,Z1822⟩,(R u116 (R u84 Z2696 84) 116)⟩,⟨⟨Z450,(R (R Z4507 u60 60) u124 124),Z450,Z450⟩,⟨(R u84 Z1215 84),(R (R (R Z5814 u60 60) u107 107) u124 124),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z1954,(R Z7158 u74 74),Z1954,Z1954⟩,Z2878⟩,⟨⟨(R (R (R Z703 u74 74) u94 94) u110 110),Z4953,(R (R (R Z703 u74 74) u94 94) u110 110),(R (R (R Z703 u74 74) u94 94) u110 110)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z6194 u28 28),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u57 Z2095 57),Z7309,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3690,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z908,Z5393,Z908,Z908⟩,⟨Z1723,(R Z6744 u74 74),Z1723,Z1723⟩,(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z321 71),Z4291,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R Z5650 u60 60) u124 124),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z1855,Z6911,Z1855,Z1855⟩,Z2749⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4582 u60 60) u124 124),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u57 Z1244 57),(R (R Z5860 u60 60) u124 124),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u7 Z1987 7),(R Z7205 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z2924⟩,⟨⟨(R u71 Z740 71),(R (R (R Z5027 u60 60) u107 107) u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1553,Z6334,Z1553,Z1553⟩,⟨Z2164,(R Z7512 u28 28),Z2164,Z2164⟩,Z3373⟩⟩,⟨⟨⟨Z141,Z3854,Z141,Z141⟩,⟨Z969,(R Z5466 u112 112),Z969,Z969⟩,⟨Z1752,Z6788,Z1752,Z1752⟩,(R u121 Z2550 121)⟩,⟨⟨(R u7 Z338 7),Z4340,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),(R (R Z5741 u60 60) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1883,(R Z6997 u28 28),Z1883,Z1883⟩,(R u126 Z2812 126)⟩,⟨⟨Z599,(R (R (R Z4665 u60 60) u112 112) u124 124),Z599,Z599⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6010,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u71 Z2023 71),Z7243,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2963 121)⟩,⟨⟨Z774,Z5209,Z774,Z774⟩,⟨(R u127 Z1586 127),Z6414,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u12 Z2246 12),(R Z7594 u28 28),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3521,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z845 65),Z5323,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1649,(R Z6538 u28 28),Z1649,Z1649⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7742 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z268,Z4098,Z268,Z268⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5546,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1791,Z6858,Z1791,Z1791⟩,(R u116 Z2644 116)⟩,⟨⟨(R u1 Z392 1),Z4454,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1196,Z5775,Z1196,Z1196⟩,⟨Z1923,(R Z7083 u74 74),Z1923,Z1923⟩,(R u127 Z2856 127)⟩,⟨⟨Z653,(R (R Z4724 u60 60) u124 124),Z653,Z653⟩,⟨Z1384,(R Z6126 u74 74),Z1384,Z1384⟩,⟨Z2075,Z7274,Z2075,Z2075⟩,(R u127 Z3246 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3642,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z891 84),Z5374,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u65 Z1692 65),Z6690,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2425 u63 63),Z7808,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨Z297,(R (R Z4248 u60 60) u124 124),Z297,Z297⟩,⟨Z1070,(R (R Z5606 u60 60) u124 124),Z1070,Z1070⟩,⟨Z1829,(R Z6894 u74 74),Z1829,Z1829⟩,(R u116 (R u84 Z2705 84) 116)⟩,⟨⟨(R u12 Z455 12),Z4543,(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R u84 Z1221 84),(R (R Z5826 u60 60) u124 124),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z1963,Z7181,Z1963,Z1963⟩,(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z710 7),Z4973,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6230,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2117 121),(R Z7357 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3750,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R Z5399 u112 112),Z917,Z917⟩,⟨Z1734,Z6753,Z1734,Z1734⟩,(R u57 Z2512 57)⟩,⟨⟨(R u71 Z326 71),Z4302,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1108,(R (R Z5685 u60 60) u124 124),Z1108,Z1108⟩,⟨(R u116 Z1860 116),Z6920,(R u116 Z1860 116),(R u116 Z1860 116)⟩,Z2761⟩,⟨⟨(R u12 Z547 12),(R (R (R Z4613 u60 60) u107 107) u124 124),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u57 Z1251 57),Z5954,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u7 Z1995 7),Z7214,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z748 71),(R Z5039 u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1558,(R Z6362 u28 28),Z1558,Z1558⟩,⟨(R (R Z2188 u74 74) u110 110),Z7542,(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,Z3380⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3911,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5486 u60 60) u124 124),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1756,Z6802,Z1756,Z1756⟩,Z2570⟩,⟨⟨(R u7 Z342 7),(R (R Z4362 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),(R (R Z5754 u107 107) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1894,(R (R Z7043 u28 28) u74 74),Z1894,Z1894⟩,(R u126 Z2818 126)⟩,⟨⟨Z621,Z4679,Z621,Z621⟩,⟨Z1316,(R Z6030 u74 74),Z1316,Z1316⟩,⟨Z2038,(R Z7249 u28 28),Z2038,Z2038⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z778,(R (R Z5233 u60 60) u124 124),Z778,Z778⟩,⟨(R u127 Z1592 127),Z6438,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2253,(R Z7633 u28 28),Z2253,Z2253⟩,Z3447⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3546,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u65 Z856 65),Z5334,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1653 u94 94),(R Z6554 u28 28),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2339,(R Z7750 u28 28),Z2339,Z2339⟩⟩,⟨⟨Z284,(R (R Z4113 u60 60) u124 124),Z284,Z284⟩,⟨Z1044,(R (R (R Z5557 u60 60) u107 107) u124 124),Z1044,Z1044⟩,⟨(R Z1813 u107 107),Z6869,(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u116 Z2649 116)⟩,⟨⟨(R u65 Z427 65),Z4470,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1205 u20 20),(R (R Z5784 u60 60) u124 124),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1931,(R Z7124 u74 74),Z1931,Z1931⟩,(R u127 Z2862 127)⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4933,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1390,(R Z6146 u74 74),Z1390,Z1390⟩,⟨(R Z2080 u112 112),Z7282,(R Z2080 u112 112),(R Z2080 u112 112)⟩,(R u127 Z3256 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z899,Z5379,Z899,Z899⟩,⟨(R u65 Z1700 65),(R Z6721 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u127 Z2443 127)⟩,⟨⟨(R u7 Z309 7),Z4271,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1075,(R (R Z5615 u60 60) u124 124),Z1075,Z1075⟩,⟨Z1846,(R Z6898 u74 74),Z1846,Z1846⟩,Z2719⟩,⟨⟨Z460,(R Z4562 u112 112),Z460,Z460⟩,⟨(R u84 Z1225 84),(R Z5839 u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z1973,Z7191,Z1973,Z1973⟩,(R u116 Z2909 116)⟩,⟨⟨(R u7 Z719 7),(R Z4982 u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1485,(R Z6254 u28 28),Z1485,Z1485⟩,⟨(R Z2131 u107 107),(R Z7449 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3326⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),(R (R Z5410 u60 60) u124 124),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1740,Z6759,Z1740,Z1740⟩,(R u57 Z2525 57)⟩,⟨⟨(R u71 Z330 71),(R (R Z4307 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1124 u94 94),(R (R Z5703 u60 60) u124 124),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u116 Z1864 116),(R Z6961 u28 28),(R u116 Z1864 116),(R u116 Z1864 116)⟩,(R Z2769 u125 125)⟩,⟨⟨(R u12 Z553 12),(R (R Z4641 u60 60) u124 124),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R u121 Z1271 121),Z5978,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2010 71),Z7222,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u12 Z759 12),Z5044,(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1574,Z6378,Z1574,Z1574⟩,⟨Z2200,Z7570,Z2200,Z2200⟩,Z3386⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3951,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1004 84),Z5496,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1760,(R Z6819 u28 28),Z1760,Z1760⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z362 71),Z4379,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5759 u60 60) u107 107) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1899,(R Z7054 u74 74),Z1899,Z1899⟩,Z2828⟩,⟨⟨Z629,(R (R Z4687 u60 60) u124 124),Z629,Z629⟩,⟨(R (R Z1340 u74 74) u94 94),Z6054,(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2047,(R Z7256 u28 28),Z2047,Z2047⟩,(R u57 Z3034 57)⟩,⟨⟨(R Z805 u76 76),(R (R Z5266 u60 60) u124 124),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u127 Z1598 127),Z6458,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),Z7656,(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3500,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z5290 u60 60) u124 124),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6502,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R (R (R Z2294 u76 76) u112 112) u124 124),Z7708,(R (R (R Z2294 u76 76) u112 112) u124 124),(R (R (R Z2294 u76 76) u112 112) u124 124)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4059,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5519 u60 60) u124 124),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨Z1765,(R Z6841 u28 28),Z1765,Z1765⟩,Z2613⟩,⟨⟨(R u71 Z367 71),(R (R Z4416 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),(R (R Z5766 u60 60) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1909,(R Z7071 u74 74),Z1909,Z1909⟩,Z2848⟩,⟨⟨Z641,Z4711,Z641,Z641⟩,⟨(R (R Z1363 u28 28) u155 155),Z6082,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2055,Z7265,Z2055,Z2055⟩,(R u126 Z3201 126)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3610,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z881,(R Z5356 u112 112),Z881,Z881⟩,⟨Z1659,Z6602,Z1659,Z1659⟩,⟨(R Z2347 u125 125),(R Z7762 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z290,Z4211,Z290,Z290⟩,⟨Z1053,Z5572,Z1053,Z1053⟩,⟨Z1818,(R Z6887 u74 74),Z1818,Z1818⟩,Z2665⟩,⟨⟨(R u12 Z443 12),Z4498,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨Z1210,(R (R (R Z5805 u60 60) u107 107) u124 124),Z1210,Z1210⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z7148 u74 74),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u127 Z2868 127)⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4948,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u84 Z1422 84),Z6174,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u57 Z2089 57),Z7289,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3666,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z905 84),(R Z5390 u112 112),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1712,(R Z6739 u74 74),Z1712,Z1712⟩,Z2472⟩,⟨⟨(R u71 Z318 71),(R Z4286 u112 112),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1088,(R (R Z5641 u60 60) u124 124),Z1088,Z1088⟩,⟨(R u116 Z1852 116),(R Z6907 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨⟨Z512,Z4575,Z512,Z512⟩,⟨Z1235,(R (R (R Z5850 u60 60) u112 112) u124 124),Z1235,Z1235⟩,⟨(R u7 Z1981 7),Z7199,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u116 Z2921 116)⟩,⟨⟨(R u71 Z733 71),Z5015,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6322,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z7491 u28 28),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3357⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3823,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z948 84),(R (R Z5452 u60 60) u124 124),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1749,Z6782,Z1749,Z1749⟩,(R u121 Z2544 121)⟩,⟨⟨(R u7 Z335 7),Z4332,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),(R (R Z5730 u60 60) u124 124),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1876,(R Z6993 u28 28),Z1876,Z1876⟩,(R u126 Z2806 126)⟩,⟨⟨(R u12 Z564 12),(R Z4651 u112 112),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u121 Z1280 121),Z5998,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2019 71),Z7234,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u12 Z771 12),Z5196,(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1582,Z6402,Z1582,Z1582⟩,⟨Z2242,(R Z7591 u28 28),Z2242,Z2242⟩,Z3425⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u1 Z821 1),(R (R Z5305 u60 60) u124 124),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨Z1638,Z6522,Z1638,Z1638⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7736 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z262,Z4082,Z262,Z262⟩,⟨(R u84 Z1013 84),(R Z5542 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1787,(R Z6847 u28 28),Z1787,Z1787⟩,(R (R Z2634 u52 52) u179 179)⟩,⟨⟨Z386,Z4438,Z386,Z386⟩,⟨Z1177,(R Z5771 u112 112),Z1177,Z1177⟩,⟨Z1920,(R Z7078 u74 74),Z1920,Z1920⟩,(R u127 Z2853 127)⟩,⟨⟨Z649,(R (R Z4716 u60 60) u124 124),Z649,Z649⟩,⟨Z1373,(R Z6114 u74 74),Z1373,Z1373⟩,⟨Z2068,Z7271,Z2068,Z2068⟩,(R u127 Z3243 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3633,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z886 u20 20),Z5367,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R u1 Z1677 1),Z6638,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2406,Z7787,Z2406,Z2406⟩⟩,⟨⟨Z294,Z4243,Z294,Z294⟩,⟨Z1060,(R (R Z5582 u60 60) u124 124),Z1060,Z1060⟩,⟨Z1823,(R (R Z6891 u28 28) u74 74),Z1823,Z1823⟩,(R u116 (R u84 Z2699 84) 116)⟩,⟨⟨(R u12 Z452 12),(R (R Z4508 u60 60) u124 124),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1217,(R (R (R Z5821 u60 60) u112 112) u124 124),Z1217,Z1217⟩,⟨Z1956,(R Z7163 u74 74),Z1956,Z1956⟩,Z2888⟩,⟨⟨(R (R (R Z704 u74 74) u94 94) u110 110),Z4962,(R (R (R Z704 u74 74) u94 94) u110 110),(R (R (R Z704 u74 74) u94 94) u110 110)⟩,⟨Z1447,Z6214,Z1447,Z1447⟩,⟨(R u57 Z2097 57),(R Z7322 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u126 Z3305 126)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3691,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z909,Z5394,Z909,Z909⟩,⟨Z1724,(R Z6745 u74 74),Z1724,Z1724⟩,(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z322 71),Z4294,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5661 u60 60) u124 124),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1856 116),Z6912,(R u116 Z1856 116),(R u116 Z1856 116)⟩,Z2755⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4583 u60 60) u124 124),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u57 Z1245 57),(R (R Z5864 u60 60) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u7 Z1990 7),Z7208,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z2928⟩,⟨⟨(R u71 Z742 71),Z5032,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1554,Z6350,Z1554,Z1554⟩,⟨(R Z2183 u110 110),Z7518,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3375⟩⟩,⟨⟨⟨(R u12 Z156 12),Z3866,(R u12 Z156 12),(R u12 Z156 12)⟩,⟨(R u84 Z997 84),Z5469,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1753,Z6789,Z1753,Z1753⟩,(R u121 Z2551 121)⟩,⟨⟨(R u7 Z339 7),(R Z4342 u112 112),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),(R (R Z5745 u60 60) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1885,Z7012,Z1885,Z1885⟩,(R u126 Z2813 126)⟩,⟨⟨Z609,(R (R (R Z4666 u60 60) u112 112) u124 124),Z609,Z609⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6014,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2024,Z7244,Z2024,Z2024⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R u12 Z775 12),Z5210,(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R u127 Z1588 127),Z6426,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2247,(R Z7596 u28 28),Z2247,Z2247⟩,Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3522,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R Z5325 u60 60) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1650,(R Z6542 u28 28),Z1650,Z1650⟩,⟨Z2332,(R Z7743 u28 28),Z2332,Z2332⟩⟩,⟨⟨Z269,Z4099,Z269,Z269⟩,⟨(R u84 Z1017 84),Z5547,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1792,Z6859,Z1792,Z1792⟩,(R u116 Z2645 116)⟩,⟨⟨(R u1 Z396 1),(R (R Z4462 u60 60) u124 124),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1197,Z5776,Z1197,Z1197⟩,⟨Z1924,(R Z7084 u74 74),Z1924,Z1924⟩,Z2858⟩,⟨⟨Z654,Z4921,Z654,Z654⟩,⟨Z1386,(R (R Z6130 u28 28) u74 74),Z1386,Z1386⟩,⟨(R Z2077 u112 112),Z7275,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u127 Z3247 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3644,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z892 84),Z5376,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u65 Z1694 65),Z6698,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2426 u63 63),Z7823,(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨Z298,Z4254,Z298,Z298⟩,⟨Z1072,(R Z5610 u112 112),Z1072,Z1072⟩,⟨Z1831,(R Z6895 u74 74),Z1831,Z1831⟩,(R u116 (R u84 Z2708 84) 116)⟩,⟨⟨(R u12 Z456 12),(R (R Z4546 u60 60) u124 124),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1222,(R (R Z5830 u60 60) u124 124),Z1222,Z1222⟩,⟨Z1969,Z7187,Z1969,Z1969⟩,(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z713 7),Z4975,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6238,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2119 121),Z7365,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3752,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,(R Z5400 u112 112),Z932,Z932⟩,⟨Z1735,(R Z6754 u28 28),Z1735,Z1735⟩,(R u57 Z2515 57)⟩,⟨⟨(R u71 Z327 71),Z4303,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1118,(R (R (R Z5691 u60 60) u112 112) u124 124),Z1118,Z1118⟩,⟨(R u116 Z1861 116),(R Z6922 u28 28),(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2764⟩,⟨⟨(R u12 Z548 12),(R (R (R Z4614 u60 60) u107 107) u124 124),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u121 Z1265 121),(R Z5958 u74 74),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u7 Z1996 7),(R Z7217 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z5040 u60 60) u112 112) u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1559,Z6366,Z1559,Z1559⟩,⟨Z2194,Z7548,Z2194,Z2194⟩,Z3382⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3927,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1001 84),(R Z5490 u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1757,(R Z6808 u28 28),Z1757,Z1757⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z343 7),(R (R Z4363 u60 60) u124 124),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),(R Z5756 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1895,(R Z7044 u74 74),Z1895,Z1895⟩,Z2821⟩,⟨⟨Z625,Z4683,Z625,Z625⟩,⟨(R Z1336 u94 94),Z6042,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2041,(R Z7250 u28 28),Z2041,Z2041⟩,Z3018⟩,⟨⟨Z782,(R (R Z5245 u60 60) u124 124),Z782,Z782⟩,⟨(R u127 Z1594 127),Z6446,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u12 Z2255 12),Z7639,(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3449⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3547,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z859,Z5336,Z859,Z859⟩,⟨(R Z1654 u94 94),(R Z6558 u28 28),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z7754 u28 28),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z286,(R (R Z4114 u60 60) u124 124),Z286,Z286⟩,⟨Z1046,Z5562,Z1046,Z1046⟩,⟨Z1814,Z6874,Z1814,Z1814⟩,Z2651⟩,⟨⟨(R u65 Z428 65),Z4474,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1206,(R (R Z5786 u60 60) u124 124),Z1206,Z1206⟩,⟨Z1937,(R (R Z7128 u28 28) u74 74),Z1937,Z1937⟩,Z2863⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z4935 u60 60) u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1391,(R Z6150 u74 74),Z1391,Z1391⟩,⟨(R Z2081 u112 112),Z7283,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u127 Z3257 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z901 84),(R (R Z5380 u60 60) u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u65 Z1701 65),Z6726,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2449 u107 107) u112 112)⟩,⟨⟨(R u7 Z312 7),Z4272,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1076,(R (R (R Z5623 u60 60) u107 107) u124 124),Z1076,Z1076⟩,⟨(R u116 Z1847 116),(R Z6900 u74 74),(R u116 Z1847 116),(R u116 Z1847 116)⟩,Z2735⟩,⟨⟨Z465,Z4566,Z465,Z465⟩,⟨(R u84 Z1226 84),(R (R (R Z5841 u60 60) u112 112) u124 124),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z1974 u110 110),(R Z7192 u28 28),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u116 Z2910 116)⟩,⟨⟨(R u7 Z720 7),Z4988,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1487,Z6294,Z1487,Z1487⟩,⟨Z2136,Z7464,Z2136,Z2136⟩,Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5413 u60 60) u124 124),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1741,Z6760,Z1741,Z1741⟩,(R u121 Z2535 121)⟩,⟨⟨(R u71 Z331 71),(R (R Z4308 u60 60) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1126 u94 94),(R (R Z5705 u60 60) u124 124),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1866,(R Z6972 u28 28),Z1866,Z1866⟩,(R Z2770 u125 125)⟩,⟨⟨(R u12 Z555 12),(R (R Z4642 u60 60) u124 124),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R u121 Z1274 121),Z5982,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2012 71),Z7223,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2952 121)⟩,⟨⟨Z761,(R (R Z5045 u60 60) u124 124),Z761,Z761⟩,⟨(R Z1577 u63 63),Z6382,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2207,(R Z7578 u28 28),Z2207,Z2207⟩,Z3388⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3959,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5497 u60 60) u124 124),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1761,(R Z6829 u28 28),Z1761,Z1761⟩,Z2596⟩,⟨⟨(R u71 Z363 71),Z4383,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),(R Z5761 u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1900,(R Z7056 u74 74),Z1900,Z1900⟩,Z2829⟩,⟨⟨Z631,(R (R Z4688 u60 60) u124 124),Z631,Z631⟩,⟨Z1341,Z6058,Z1341,Z1341⟩,⟨Z2050,Z7258,Z2050,Z2050⟩,(R u127 (R u121 Z3055 121) 127)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R Z5270 u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1600,Z6478,Z1600,Z1600⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z7660,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3501,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z811,(R Z5294 u112 112),Z811,Z811⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6506,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2295,Z7714,Z2295,Z2295⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4060,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1010 84),Z5522,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1773,(R Z6842 u28 28),Z1773,Z1773⟩,Z2629⟩,⟨⟨(R u71 Z368 71),Z4422,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),(R Z5768 u112 112),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1911,(R (R Z7072 u28 28) u74 74),Z1911,Z1911⟩,(R Z2849 u63 63)⟩,⟨⟨Z644,(R (R Z4713 u60 60) u124 124),Z644,Z644⟩,⟨(R (R Z1364 u28 28) u155 155),Z6086,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨Z2057,Z7266,Z2057,Z2057⟩,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3611,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z882,Z5360,Z882,Z882⟩,⟨(R u1 Z1663 1),Z6610,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,(R Z7763 u28 28),Z2401,Z2401⟩⟩,⟨⟨Z291,(R Z4227 u112 112),Z291,Z291⟩,⟨Z1054,Z5574,Z1054,Z1054⟩,⟨Z1819,(R Z6888 u74 74),Z1819,Z1819⟩,(R u116 Z2693 116)⟩,⟨⟨(R u12 Z444 12),(R (R Z4505 u60 60) u124 124),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1212,(R (R (R Z5809 u60 60) u107 107) u124 124),Z1212,Z1212⟩,⟨Z1951,(R Z7153 u74 74),Z1951,Z1951⟩,(R u127 Z2869 127)⟩,⟨⟨(R (R (R Z701 u74 74) u94 94) u110 110),Z4949,(R (R (R Z701 u74 74) u94 94) u110 110),(R (R (R Z701 u74 74) u94 94) u110 110)⟩,⟨(R u84 Z1425 84),Z6186,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2091 57),(R Z7297 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R u127 (R Z3263 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3670,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z906 84),Z5391,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1717,(R Z6741 u74 74),Z1717,Z1717⟩,(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z319 71),(R Z4287 u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R Z5645 u60 60) u124 124),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨Z1853,Z6909,Z1853,Z1853⟩,(R (R Z2745 u61 61) u181 181)⟩,⟨⟨Z519,Z4578,Z519,Z519⟩,⟨(R u57 Z1239 57),(R (R Z5855 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u7 Z1984 7),Z7203,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u116 Z2922 116)⟩,⟨⟨(R u71 Z736 71),Z5017,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1498 u94 94) u125 125),Z6326,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z7502 u28 28),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3359⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3824,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z950 84),Z5458,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1750,(R Z6783 u28 28),Z1750,Z1750⟩,(R u121 Z2547 121)⟩,⟨⟨(R u7 Z336 7),(R Z4336 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),(R Z5732 u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1877,(R Z6995 u28 28),Z1877,Z1877⟩,(R u126 Z2807 126)⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),(R Z4658 u112 112),(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨Z1282,Z6002,Z1282,Z1282⟩,⟨(R u71 Z2021 71),(R Z7238 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z772,Z5198,Z772,Z772⟩,⟨(R u127 Z1583 127),Z6406,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2243,(R Z7592 u28 28),Z2243,Z2243⟩,Z3427⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3517,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R (R Z5308 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1640,Z6530,Z1640,Z1640⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7737 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z265,Z4084,Z265,Z265⟩,⟨(R u116 (R u84 Z1014 84) 116),(R Z5544 u112 112),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1788,Z6852,Z1788,Z1788⟩,(R u116 Z2640 116)⟩,⟨⟨Z387,Z4446,Z387,Z387⟩,⟨Z1182,(R (R (R Z5772 u60 60) u112 112) u124 124),Z1182,Z1182⟩,⟨Z1921,(R Z7079 u74 74),Z1921,Z1921⟩,Z2854⟩,⟨⟨Z651,(R (R Z4722 u60 60) u124 124),Z651,Z651⟩,⟨Z1375,(R Z6118 u74 74),Z1375,Z1375⟩,⟨Z2069,Z7272,Z2069,Z2069⟩,(R u127 Z3244 127)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3635,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z887 u20 20),Z5370,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u1 Z1678 1),Z6658,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2408,Z7798,Z2408,Z2408⟩⟩,⟨⟨Z295,(R (R Z4246 u60 60) u124 124),Z295,Z295⟩,⟨Z1064,(R (R Z5584 u60 60) u124 124),Z1064,Z1064⟩,⟨Z1825,(R Z6892 u74 74),Z1825,Z1825⟩,(R u116 (R u84 Z2702 84) 116)⟩,⟨⟨(R u12 Z453 12),Z4531,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u84 Z1219 84),Z5823,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z1957,(R Z7167 u74 74),Z1957,Z1957⟩,(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z705,(R (R Z4964 u60 60) u124 124),Z705,Z705⟩,⟨Z1461,Z6218,Z1461,Z1461⟩,⟨(R u57 Z2099 57),Z7332,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3694,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z910,(R (R Z5395 u60 60) u124 124),Z910,Z910⟩,⟨Z1726,Z6749,Z1726,Z1726⟩,Z2507⟩,⟨⟨(R u71 Z324 71),Z4298,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1103,(R (R Z5670 u60 60) u124 124),Z1103,Z1103⟩,⟨(R u116 Z1858 116),Z6913,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2757⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4584 u60 60) u124 124),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u57 Z1248 57),(R (R Z5866 u60 60) u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1992 7),Z7210,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z745 71),(R (R Z5034 u60 60) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1555,Z6354,Z1555,Z1555⟩,⟨(R (R Z2185 u74 74) u110 110),(R Z7527 u28 28),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,Z3376⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3868,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u84 Z998 84),(R (R Z5471 u60 60) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1754,Z6790,Z1754,Z1754⟩,Z2556⟩,⟨⟨(R u7 Z340 7),(R Z4344 u112 112),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),(R (R Z5748 u60 60) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1888,(R Z7038 u74 74),Z1888,Z1888⟩,(R u126 Z2815 126)⟩,⟨⟨Z615,(R (R (R Z4667 u60 60) u112 112) u124 124),Z615,Z615⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6018,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2030,Z7247,Z2030,Z2030⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u12 Z776 12),Z5216,(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R u127 Z1589 127),Z6430,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u12 Z2249 12),Z7614,(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3524,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u65 Z849 65),Z5330,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1651,(R Z6546 u28 28),Z1651,Z1651⟩,⟨Z2334,(R Z7744 u28 28),Z2334,Z2334⟩⟩,⟨⟨Z270,Z4106,Z270,Z270⟩,⟨Z1023,Z5548,Z1023,Z1023⟩,⟨Z1797,Z6864,Z1797,Z1797⟩,(R u116 Z2646 116)⟩,⟨⟨(R u1 Z398 1),(R (R Z4463 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,(R (R Z5777 u60 60) u124 124),Z1202,Z1202⟩,⟨Z1925,(R (R Z7097 u28 28) u74 74),Z1925,Z1925⟩,(R u127 Z2859 127)⟩,⟨⟨Z657,Z4925,Z657,Z657⟩,⟨Z1388,(R Z6134 u74 74),Z1388,Z1388⟩,⟨(R Z2078 u112 112),Z7277,(R Z2078 u112 112),(R Z2078 u112 112)⟩,(R u127 Z3254 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3645,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z894 84),Z5377,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u65 Z1695 65),Z6706,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2427 u63 63),Z7827,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4262,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1073,Z5611,Z1073,Z1073⟩,⟨Z1833,(R Z6896 u74 74),Z1833,Z1833⟩,(R u116 (R u84 Z2711 84) 116)⟩,⟨⟨Z457,(R (R Z4547 u60 60) u124 124),Z457,Z457⟩,⟨Z1223,(R (R Z5833 u60 60) u124 124),Z1223,Z1223⟩,⟨(R Z1971 u110 110),Z7188,(R Z1971 u110 110),(R Z1971 u110 110)⟩,(R u116 Z2905 116)⟩,⟨⟨(R u7 Z714 7),(R (R Z4977 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6242,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2126 121),(R Z7413 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3323⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3753,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z935,(R (R (R Z5401 u60 60) u112 112) u124 124),Z935,Z935⟩,⟨Z1736,Z6755,Z1736,Z1736⟩,(R u57 Z2518 57)⟩,⟨⟨(R u71 Z328 71),(R (R Z4305 u60 60) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1121,(R (R Z5696 u60 60) u124 124),Z1121,Z1121⟩,⟨Z1862,(R Z6949 u28 28),Z1862,Z1862⟩,(R Z2766 u125 125)⟩,⟨⟨(R u12 Z550 12),(R (R (R Z4615 u60 60) u107 107) u124 124),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u121 Z1268 121),Z5970,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u7 Z1997 7),Z7218,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨⟨(R u71 Z751 71),Z5042,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1564,Z6370,Z1564,Z1564⟩,⟨Z2196,Z7557,Z2196,Z2196⟩,Z3384⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3931,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u84 Z1002 84),(R (R (R Z5492 u60 60) u112 112) u124 124),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1758,Z6814,Z1758,Z1758⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178)⟩,⟨⟨(R u7 Z344 7),(R (R Z4364 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z5757 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1896,(R Z7048 u74 74),Z1896,Z1896⟩,Z2825⟩,⟨⟨Z626,(R (R Z4685 u60 60) u124 124),Z626,Z626⟩,⟨(R (R Z1337 u74 74) u94 94),Z6046,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2042,(R Z7252 u28 28),Z2042,Z2042⟩,(R u57 Z3032 57)⟩,⟨⟨Z787,(R Z5249 u107 107),Z787,Z787⟩,⟨(R u127 Z1595 127),Z6450,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u12 Z2257 12),(R Z7647 u28 28),(R u12 Z2257 12),(R u12 Z2257 12)⟩,Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3548,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z864,(R (R Z5338 u60 60) u124 124),Z864,Z864⟩,⟨(R Z1655 u94 94),(R Z6566 u28 28),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R (R Z2344 u110 110) u125 125),(R Z7755 u28 28),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩⟩,⟨⟨Z287,(R (R Z4115 u60 60) u124 124),Z287,Z287⟩,⟨Z1049,(R (R Z5564 u60 60) u124 124),Z1049,Z1049⟩,⟨(R Z1815 u107 107),(R Z6884 u74 74),(R Z1815 u107 107),(R Z1815 u107 107)⟩,Z2652⟩,⟨⟨(R u65 Z430 65),(R Z4478 u107 107),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1207 u20 20),(R (R (R Z5794 u60 60) u107 107) u124 124),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R Z7129 u28 28) u74 74),(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,Z2864⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4942,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨Z1392,(R Z6154 u74 74),Z1392,Z1392⟩,⟨(R Z2082 u112 112),Z7284,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R u127 (R Z3258 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z902 84),(R Z5384 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u65 Z1703 65),(R Z6733 u74 74),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2459⟩,⟨⟨(R u7 Z315 7),Z4274,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1077,(R (R Z5630 u60 60) u124 124),Z1077,Z1077⟩,⟨Z1848,Z6903,Z1848,Z1848⟩,(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨⟨(R u12 Z499 12),Z4567,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u84 Z1227 84),(R Z5843 u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z1975 u110 110),Z7195,(R Z1975 u110 110),(R Z1975 u110 110)⟩,Z2913⟩,⟨⟨(R u7 Z722 7),(R (R Z4989 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1490,Z6298,Z1490,Z1490⟩,⟨Z2145,Z7469,Z2145,Z2145⟩,Z3351⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3818,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,(R (R Z5415 u60 60) u124 124),Z943,Z943⟩,⟨Z1743,Z6761,Z1743,Z1743⟩,(R u121 Z2538 121)⟩,⟨⟨(R u71 Z332 71),Z4314,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1127 u94 94),(R Z5710 u112 112),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1871,Z6978,Z1871,Z1871⟩,(R Z2771 u125 125)⟩,⟨⟨(R u12 Z557 12),(R (R Z4643 u60 60) u124 124),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u121 Z1276 121),Z5986,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2013 71),Z7226,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u12 Z764 12),(R (R Z5049 u60 60) u124 124),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1579 u63 63),Z6386,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2210 u171 171),(R Z7588 u28 28),(R Z2210 u171 171),(R Z2210 u171 171)⟩,Z3390⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3966 u60 60) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5501 u60 60) u124 124),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1762,Z6835,Z1762,Z1762⟩,(R u116 Z2598 116)⟩,⟨⟨(R u71 Z364 71),Z4399,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z5763,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1902,(R Z7057 u74 74),Z1902,Z1902⟩,Z2831⟩,⟨⟨Z632,(R (R Z4702 u60 60) u124 124),Z632,Z632⟩,⟨Z1352,(R Z6062 u28 28),Z1352,Z1352⟩,⟨Z2052,Z7260,Z2052,Z2052⟩,(R u127 (R u121 Z3057 121) 127)⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5273,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1606,Z6482,Z1606,Z1606⟩,⟨(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124),Z7666,(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u76 76) u107 107) u112 112) u124 124)⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3503,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R (R (R Z5296 u60 60) u112 112) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6514,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2310,Z7723,Z2310,Z2310⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4064,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5530 u60 60) u124 124),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1779,(R Z6843 u28 28),Z1779,Z1779⟩,Z2632⟩,⟨⟨(R u71 Z369 71),Z4423,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z5769 u112 112),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1914,(R Z7075 u74 74),Z1914,Z1914⟩,(R Z2850 u63 63)⟩,⟨⟨Z646,(R (R Z4714 u60 60) u124 124),Z646,Z646⟩,⟨(R (R Z1365 u28 28) u155 155),Z6090,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2059,Z7267,Z2059,Z2059⟩,(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3613,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z884,(R (R Z5361 u60 60) u124 124),Z884,Z884⟩,⟨(R u1 Z1666 1),Z6614,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,(R Z7765 u28 28),Z2402,Z2402⟩⟩,⟨⟨Z292,Z4231,Z292,Z292⟩,⟨Z1056,(R (R Z5575 u60 60) u124 124),Z1056,Z1056⟩,⟨Z1820,(R Z6889 u74 74),Z1820,Z1820⟩,(R u116 Z2695 116)⟩,⟨⟨Z446,(R (R Z4506 u60 60) u124 124),Z446,Z446⟩,⟨(R u84 Z1213 84),(R (R (R Z5812 u60 60) u107 107) u124 124),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z1953,(R Z7154 u74 74),Z1953,Z1953⟩,Z2874⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4950 u60 60) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u84 Z1431 84),Z6190,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u57 Z2093 57),Z7308,(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3689,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z907,Z5392,Z907,Z907⟩,⟨Z1718,(R Z6743 u74 74),Z1718,Z1718⟩,(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨⟨(R u71 Z320 71),Z4290,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R Z5648 u60 60) u124 124),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u116 Z1854 116),Z6910,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2748⟩,⟨⟨(R Z540 u76 76),(R (R Z4581 u60 60) u124 124),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u57 Z1242 57),(R (R Z5858 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u7 Z1986 7),Z7204,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u116 Z2923 116)⟩,⟨⟨(R u71 Z739 71),(R (R Z5019 u60 60) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1499 u125 125),Z6330,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7508,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3825,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z952 84),(R (R Z5462 u60 60) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1751,Z6786,Z1751,Z1751⟩,(R u121 Z2548 121)⟩,⟨⟨(R u7 Z337 7),Z4338,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5736 u60 60) u112 112) u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1879,(R Z6996 u28 28),Z1879,Z1879⟩,(R u126 Z2809 126)⟩,⟨⟨(R (R (R u12 Z571 12) u28 28) u140 140),(R Z4659 u112 112),(R (R (R u12 Z571 12) u28 28) u140 140),(R (R (R u12 Z571 12) u28 28) u140 140)⟩,⟨Z1288,Z6006,Z1288,Z1288⟩,⟨(R u71 Z2022 71),Z7241,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z773,(R (R Z5206 u60 60) u124 124),Z773,Z773⟩,⟨Z1584,(R Z6410 u28 28),Z1584,Z1584⟩,⟨Z2244,(R Z7593 u28 28),Z2244,Z2244⟩,Z3428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3519,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R (R Z5310 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1642,(R Z6534 u28 28),Z1642,Z1642⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7741 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩⟩,⟨⟨Z267,(R Z4094 u112 112),Z267,Z267⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5545,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1790,Z6856,Z1790,Z1790⟩,(R u116 Z2642 116)⟩,⟨⟨(R u1 Z389 1),Z4447,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,Z5774,Z1191,Z1191⟩,⟨Z1922,(R Z7081 u74 74),Z1922,Z1922⟩,Z2855⟩,⟨⟨Z652,(R (R Z4723 u60 60) u124 124),Z652,Z652⟩,⟨Z1379,(R Z6122 u74 74),Z1379,Z1379⟩,⟨Z2072,Z7273,Z2072,Z2072⟩,(R u127 Z3245 127)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3641,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z890 u20 20),(R (R Z5371 u60 60) u124 124),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u65 Z1689 65),Z6674,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2423,Z7799,Z2423,Z2423⟩⟩,⟨⟨Z296,(R (R Z4247 u60 60) u124 124),Z296,Z296⟩,⟨Z1067,(R (R Z5596 u60 60) u124 124),Z1067,Z1067⟩,⟨Z1827,(R Z6893 u74 74),Z1827,Z1827⟩,(R u116 Z2704 116)⟩,⟨⟨(R u12 Z454 12),Z4539,(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R u84 Z1220 84),Z5825,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z1962,(R Z7178 u28 28),Z1962,Z1962⟩,(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 Z707 7),(R Z4972 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1464,Z6222,Z1464,Z1464⟩,⟨(R u121 Z2115 121),Z7348,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3696,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z915,(R Z5397 u112 112),Z915,Z915⟩,⟨Z1729,Z6751,Z1729,Z1729⟩,(R u57 Z2509 57)⟩,⟨⟨(R u71 Z325 71),Z4299,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1105,(R (R (R Z5678 u60 60) u107 107) u124 124),Z1105,Z1105⟩,⟨Z1859,Z6918,Z1859,Z1859⟩,Z2758⟩,⟨⟨(R Z545 u107 107),(R (R Z4594 u107 107) u112 112),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u57 Z1250 57),(R (R Z5869 u60 60) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u7 Z1993 7),Z7211,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z746 71),(R Z5036 u112 112),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1556,Z6358,Z1556,Z1556⟩,⟨(R (R Z2187 u74 74) u110 110),Z7535,(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,Z3378⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3899,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z999 84),(R (R (R Z5479 u60 60) u107 107) u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1755,(R Z6796 u28 28),Z1755,Z1755⟩,Z2560⟩,⟨⟨(R u7 Z341 7),Z4358,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),(R (R Z5750 u60 60) u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1893,(R Z7042 u74 74),Z1893,Z1893⟩,(R u126 Z2816 126)⟩,⟨⟨Z620,(R (R (R Z4668 u60 60) u112 112) u124 124),Z620,Z620⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6026,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2036,(R Z7248 u28 28),Z2036,Z2036⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u12 Z777 12),(R (R Z5220 u60 60) u124 124),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1591,Z6434,Z1591,Z1591⟩,⟨(R u12 Z2251 12),Z7623,(R u12 Z2251 12),(R u12 Z2251 12)⟩,Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3545,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u65 Z854 65),(R Z5333 u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1652,(R Z6550 u28 28),Z1652,Z1652⟩,⟨Z2336,(R Z7749 u28 28),Z2336,Z2336⟩⟩,⟨⟨Z271,Z4107,Z271,Z271⟩,⟨Z1032,(R (R Z5549 u60 60) u124 124),Z1032,Z1032⟩,⟨Z1803,Z6865,Z1803,Z1803⟩,(R u116 Z2647 116)⟩,⟨⟨(R u65 Z424 65),(R (R Z4464 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1203 u20 20),(R (R Z5781 u60 60) u124 124),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z1928,(R Z7107 u74 74),Z1928,Z1928⟩,(R u127 Z2860 127)⟩,⟨⟨Z663,Z4927,Z663,Z663⟩,⟨Z1389,(R Z6142 u74 74),Z1389,Z1389⟩,⟨Z2079,Z7278,Z2079,Z2079⟩,(R u127 Z3255 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z897,Z5378,Z897,Z897⟩,⟨(R u65 Z1698 65),(R Z6713 u74 74),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u127 Z2441 127),Z7829,(R u127 Z2441 127),(R u127 Z2441 127)⟩⟩,⟨⟨(R u7 Z306 7),Z4263,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1074,Z5613,Z1074,Z1074⟩,⟨Z1836,(R Z6897 u74 74),Z1836,Z1836⟩,(R (R u116 Z2713 116) u124 124)⟩,⟨⟨Z459,(R (R Z4548 u60 60) u124 124),Z459,Z459⟩,⟨Z1224,(R (R Z5835 u60 60) u124 124),Z1224,Z1224⟩,⟨(R Z1972 u110 110),Z7189,(R Z1972 u110 110),(R Z1972 u110 110)⟩,Z2908⟩,⟨⟨(R u7 Z716 7),Z4979,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1484,Z6250,Z1484,Z1484⟩,⟨(R u121 Z2128 121),(R Z7446 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3325⟩⟩,⟨⟨⟨Z88,Z3754,Z88,Z88⟩,⟨(R Z938 u20 20),(R (R Z5406 u60 60) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1739,Z6757,Z1739,Z1739⟩,(R u57 Z2524 57)⟩,⟨⟨(R u71 Z329 71),(R (R Z4306 u60 60) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1123 u94 94),(R (R Z5700 u60 60) u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u116 Z1863 116),Z6955,(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R Z2767 u125 125)⟩,⟨⟨(R u12 Z551 12),(R (R (R Z4616 u60 60) u107 107) u124 124),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R u121 Z1270 121),Z5974,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2007 71),Z7220,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u121 Z2949 121)⟩,⟨⟨Z758,Z5043,Z758,Z758⟩,⟨Z1565,Z6374,Z1565,Z1565⟩,⟨Z2198,(R Z7568 u28 28),Z2198,Z2198⟩,Z3385⟩⟩,⟨⟨⟨Z194,Z3935,Z194,Z194⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5494,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1759,Z6818,Z1759,Z1759⟩,(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨⟨(R u71 Z361 71),Z4370,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z5758 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1897,(R Z7049 u74 74),Z1897,Z1897⟩,Z2826⟩,⟨⟨Z628,(R (R Z4686 u60 60) u124 124),Z628,Z628⟩,⟨(R (R Z1339 u74 74) u94 94),Z6050,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2044,(R Z7253 u28 28),Z2044,Z2044⟩,(R u57 Z3033 57)⟩,⟨⟨Z798,(R (R Z5256 u60 60) u124 124),Z798,Z798⟩,⟨(R u127 Z1597 127),(R Z6454 u28 28),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u12 Z2260 12),(R Z7648 u28 28),(R u12 Z2260 12),(R u12 Z2260 12)⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3550,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z869,(R (R Z5350 u60 60) u124 124),Z869,Z869⟩,⟨(R Z1656 u94 94),Z6582,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z7759 u28 28),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨Z288,(R (R Z4116 u60 60) u124 124),Z288,Z288⟩,⟨Z1050,(R Z5568 u112 112),Z1050,Z1050⟩,⟨(R Z1816 u107 107),(R Z6885 u74 74),(R Z1816 u107 107),(R Z1816 u107 107)⟩,Z2656⟩,⟨⟨(R u65 Z431 65),Z4482,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1208 u20 20),(R (R Z5798 u107 107) u112 112),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R Z7133 u28 28) u74 74),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u127 Z2865 127)⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4946,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1393,(R Z6158 u74 74),Z1393,Z1393⟩,⟨Z2083,Z7286,Z2083,Z2083⟩,(R u127 (R Z3259 u125 125) 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z903 84),(R Z5386 u107 107),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1704 65),(R Z6737 u74 74),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2461⟩,⟨⟨(R u7 Z316 7),Z4275,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1079,(R (R (R Z5636 u60 60) u112 112) u124 124),Z1079,Z1079⟩,⟨Z1849,Z6905,Z1849,Z1849⟩,(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨⟨(R u12 Z500 12),Z4570,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1228,(R (R (R Z5845 u60 60) u112 112) u124 124),Z1228,Z1228⟩,⟨(R Z1976 u110 110),Z7197,(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u116 Z2916 116)⟩,⟨⟨(R u7 Z723 7),(R (R Z5000 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6306,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2151,Z7470,Z2151,Z2151⟩,Z3352⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3821,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z945 84),(R (R Z5429 u60 60) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1744,Z6763,Z1744,Z1744⟩,(R u121 Z2541 121)⟩,⟨⟨(R u71 Z333 71),Z4318,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1128 u94 94),(R (R Z5715 u60 60) u124 124),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1873,(R Z6982 u28 28),Z1873,Z1873⟩,(R u126 Z2800 126)⟩,⟨⟨(R u12 Z559 12),(R (R Z4644 u60 60) u124 124),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u121 Z1277 121),(R Z5990 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2016 71),Z7227,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z768,(R (R Z5052 u60 60) u124 124),Z768,Z768⟩,⟨Z1580,Z6390,Z1580,Z1580⟩,⟨(R Z2212 u171 171),(R Z7589 u28 28),(R Z2212 u171 171),(R Z2212 u171 171)⟩,Z3413⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3967 u60 60) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5504 u60 60) u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1763,(R Z6839 u28 28),Z1763,Z1763⟩,(R u116 Z2602 116)⟩,⟨⟨(R u71 Z365 71),(R (R Z4414 u60 60) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z5764,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1903,(R (R Z7058 u28 28) u74 74),Z1903,Z1903⟩,Z2832⟩,⟨⟨Z635,(R (R Z4703 u60 60) u124 124),Z635,Z635⟩,⟨Z1358,Z6070,Z1358,Z1358⟩,⟨Z2053,Z7261,Z2053,Z2053⟩,(R u121 Z3059 121)⟩,⟨⟨(R Z808 u112 112),(R (R Z5275 u60 60) u124 124),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1614,(R Z6494 u28 28),Z1614,Z1614⟩,⟨(R (R (R Z2292 u76 76) u107 107) u124 124),(R Z7693 u28 28),(R (R (R Z2292 u76 76) u107 107) u124 124),(R (R (R Z2292 u76 76) u107 107) u124 124)⟩,Z3495⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36451 ok36451)
