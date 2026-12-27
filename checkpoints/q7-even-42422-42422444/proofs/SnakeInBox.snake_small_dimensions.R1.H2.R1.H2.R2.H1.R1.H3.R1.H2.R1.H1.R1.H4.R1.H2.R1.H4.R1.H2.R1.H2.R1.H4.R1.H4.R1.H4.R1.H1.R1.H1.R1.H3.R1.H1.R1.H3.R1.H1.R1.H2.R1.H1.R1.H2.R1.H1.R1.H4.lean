import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s23308 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 900825483422728244) (lf 90117) (lf 90117)) (node (lf 55528894275589) (lf 1103492970386636836) (lf 55528894275589) (lf 55528894275589)) (lf 8707854107422429315212) (lf 140753864851676)) (node (node (lf 106507) (lf 8855419042361449857082) (lf 106507) (lf 106507)) (node (lf 1062944631225090188) (lf 101164197412872) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1098999269653250196) (lf 3309873)) (node (node (lf 14161207443) (lf 8855446071655795523656) (lf 14161207443) (lf 14161207443)) (node (lf 2039993) (lf 7453250308979743342630) (lf 2039993) (lf 2039993)) (lf 53332622901280) (lf 1117002667811340360)) (node (node (lf 120409073868947) (lf 1117015860944126048) (lf 120409073868947) (lf 120409073868947)) (lf 125907840311429) (lf 16175177901) (lf 8412670144302153367576))) (node (node (node (lf 1335431) (lf 1117002666804314164) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 134701986414640) (lf 15503581351) (lf 15503581351)) (lf 16040714439) (lf 3187075)) (node (node (lf 139275) (lf 8855337980866691924032) (lf 139275) (lf 139275)) (node (lf 16040452267) (lf 6272559594774731063308) (lf 16040452267) (lf 16040452267)) (lf 66526963769417) (lf 3285391)) (node (node (lf 954846693886673028) (lf 9150566957436944203852) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35738356244527) (lf 891820485338775620) (lf 35738356244527) (lf 35738356244527)) (lf 15369789603) (lf 123152416636939)) (node (node (lf 6375612447) (lf 134702523547656) (lf 6375612447) (lf 6375612447)) (lf 13893181639) (lf 1080995317645164718) (lf 8855464059666025971736))) (node (node (node (lf 9463472261) (lf 1035951066443415604) (lf 9463472261) (lf 9463472261)) (node (lf 101166882275464) (lf 134703462678598) (lf 101166882275464) (lf 101166882275464)) (lf 16174882961) (lf 3211535)) (node (node (lf 1433735) (lf 1008911876761583680) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 101164465717260) (lf 106114751766673) (lf 106114751766673)) (lf 999919527894007962) (lf 954857688062918700)) (node (node (lf 18143619768329) (lf 8412724220483030745172) (lf 18143619768329) (lf 18143619768329)) (lf 5033746499) (lf 65428391796839) (lf 9150359763266782461976)) (node (node (lf 10625612834976808763408) (lf 134699570495500) (lf 10625612834976808763408) (lf 10625612834976808763408)) (lf 57730333745161) (lf 974899) (lf 9150422824656682041388))) (node (node (node (lf 1122439) (lf 7527172404258653405242) (lf 1122439) (lf 1122439)) (node (lf 102266259726498) (lf 6493929528659879837704) (lf 102266259726498) (lf 102266259726498)) (lf 1728659) (lf 3195173)) (node (node (lf 1187981) (lf 8043735289215570313288) (lf 1187981) (lf 1187981)) (node (lf 12550824083) (lf 101165136805910) (lf 12550824083) (lf 12550824083)) (lf 123710025195679) (lf 900825487650652224)) (node (node (lf 6789122479188201341064) (lf 8855446081551400173658) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 55531042086981) (lf 57731273498697) (lf 8043645190834743672856)) (node (node (lf 2885984291) (lf 134700241453078) (lf 2885984291) (lf 2885984291)) (lf 119860459299010) (lf 2039929) (lf 954857686116761644)))) (node (node (node (node (lf 155659) (lf 1026926274868150324) (lf 155659) (lf 155659)) (node (lf 125905692565667) (lf 1103490771497566246) (lf 125905692565667) (lf 125905692565667)) (lf 7449731147) (lf 2097374)) (node (node (lf 1155085) (lf 1008908578226700346) (lf 1155085) (lf 1155085)) (node (lf 3288719399) (lf 882780300735184904) (lf 3288719399) (lf 3288719399)) (lf 14966907031) (lf 3309887)) (node (node (lf 1220629) (lf 8855464086054305038408) (lf 1220629) (lf 1220629)) (node (lf 136902151184537) (lf 91266445148198) (lf 136902151184537) (lf 136902151184537)) (lf 17248821471) (lf 1035944471588290644)) (node (node (lf 14832328845) (lf 1080989262411546724) (lf 14832328845) (lf 14832328845)) (lf 8412634141899923931268) (lf 1080994217999302828) (lf 9150539907251877609496))) (node (node (node (lf 1597603) (lf 981901273039798324) (lf 1597603) (lf 1597603)) (node (lf 11879637157) (lf 16443179096) (lf 11879637157) (lf 11879637157)) (lf 16174932173) (lf 3318163)) (node (node (lf 253963) (lf 8486421113790339317824) (lf 253963) (lf 253963)) (node (lf 11215908654132681342992) (lf 7231790286609372577804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 1794139) (lf 83571943604235)) (node (node (lf 1252013892092182534) (lf 8486529206778466173004) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1581121) (lf 909835983359918150) (lf 1581121) (lf 1581121)) (lf 1876069) (lf 1080989263955099748)) (node (node (lf 4228112407) (lf 1103492968507588616) (lf 4228112407) (lf 4228112407)) (lf 15503843527) (lf 62129789796400) (lf 1116976278525526040))) (node (node (node (lf 10000375941) (lf 1035953265466703924) (lf 10000375941) (lf 10000375941)) (node (lf 58827831894059) (lf 134703731245130) (lf 58827831894059) (lf 58827831894059)) (lf 1080977173958426768) (lf 3178773)) (node (node (lf 1695919) (lf 9150611986836148224064) (lf 1695919) (lf 1695919)) (node (lf 16174817457) (lf 8781541968785162420236) (lf 16174817457) (lf 16174817457)) (lf 1810651) (lf 105557411659787)) (node (node (lf 48930482233365) (lf 9150593983432754987092) (lf 48930482233365) (lf 48930482233365)) (lf 15235326147) (lf 61029808136231) (lf 981868287690702872)) (node (node (lf 10805829785) (lf 1103472078591655956) (lf 10805829785) (lf 10805829785)) (lf 13490495625) (lf 64877763379250) (lf 7822320301741961707564))) (node (node (node (lf 1122313) (lf 8412616119798322495546) (lf 1122313) (lf 1122313)) (node (lf 24741897609229) (lf 675614717875765256) (lf 24741897609229) (lf 24741897609229)) (lf 46734814781461) (lf 3211559)) (node (node (lf 11879587985) (lf 954873079279550536) (lf 11879587985) (lf 11879587985)) (node (lf 3557064724) (lf 891795196571336726) (lf 3557064724) (lf 3557064724)) (lf 15101321423) (lf 1026926277217255488)) (node (node (lf 828750302635278472) (lf 9150612001129799385178) (lf 828750302635278472) (lf 828750302635278472)) (lf 125907571876035) (lf 66528037642341) (lf 9150449835259330035736)) (node (node (lf 12013838499) (lf 1103478676466827296) (lf 12013838499) (lf 12013838499)) (lf 5167988748) (lf 8121139288) (lf 8855419034664868462636)))) (node (node (node (node (lf 548883) (lf 1116998268757737524) (lf 548883) (lf 548883)) (node (lf 125905692565637) (lf 1103478677137915946) (lf 125905692565637) (lf 125905692565637)) (lf 1695947) (lf 2105569)) (node (node (lf 9731940485) (lf 9150611983537613340730) (lf 9731940485) (lf 9731940485)) (node (lf 4228243499) (lf 909801897425715208) (lf 4228243499) (lf 4228243499)) (lf 14899789974) (lf 3227975)) (node (node (lf 10182981044251920580612) (lf 9150620998433449492552) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 34088820293674) (lf 891809490222497840) (lf 34088820293674) (lf 34088820293674)) (lf 17248821409) (lf 1117009263874179083)) (node (node (lf 120957017735316) (lf 9150666050922397696102) (lf 120957017735316) (lf 120957017735316)) (lf 1630279) (lf 62129856929839) (lf 9150566928849641881624))) (node (node (node (lf 1409359877) (lf 1080980466318344244) (lf 1409359877) (lf 1409359877)) (node (lf 11879637129) (lf 16442392638) (lf 11879637129) (lf 11879637129)) (lf 15101173961) (lf 3227913)) (node (node (lf 647199) (lf 8412670166292385923136) (lf 647199) (lf 647199)) (node (lf 106114751783085) (lf 8191020978444014092300) (lf 106114751783085) (lf 106114751783085)) (lf 51683154018330) (lf 981868290710913048)) (node (node (lf 10671562903) (lf 9150621000632472748108) (lf 10671562903) (lf 10671562903)) (node (lf 4362469408) (lf 1071965570348154950) (lf 4362469408) (lf 4362469408)) (lf 55531914428452) (lf 1080990363466727526)) (node (node (lf 10805829783) (lf 1103463281961631756) (lf 10805829783) (lf 10805829783)) (lf 57729259987013) (lf 17248952559) (lf 981879282806980652))) (node (node (node (lf 13221666949) (lf 126450951569460) (lf 13221666949) (lf 13221666949)) (node (lf 90068884532267569981440010) (lf 134706147213416) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 1728595) (lf 3227927)) (node (node (lf 2214731789) (lf 7822338331533634011208) (lf 2214731789) (lf 2214731789)) (node (lf 1466419) (lf 891794095985967124) (lf 1466419) (lf 1466419)) (lf 14832804045) (lf 9060565044)) (node (node (lf 84122774184073) (lf 1035944469642133588) (lf 84122774184073) (lf 84122774184073)) (lf 14161633475) (lf 131407143297191) (lf 83569997676568)) (node (node (lf 10805780625) (lf 1103489670777962516) (lf 10805780625) (lf 10805780625)) (lf 58829040083011) (lf 1859795) (lf 9150485875051465343020))) (node (node (node (lf 9740205143286557491204) (lf 9150485882748046737466) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 24741830492172) (lf 7305649318299359805448) (lf 24741830492172) (lf 24741830492172)) (lf 46734747664404) (lf 3326247)) (node (node (lf 1543675923) (lf 8412697192288196706376) (lf 1543675923) (lf 1543675923)) (node (lf 12349489318) (lf 7453250302382673575962) (lf 12349489318) (lf 12349489318)) (lf 14967070879) (lf 1116998269764829248)) (node (node (lf 85232590957989897410068490) (lf 9150666044325327929434) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 117111747322053) (lf 13282160193960349040712) (lf 8486403077401597247512)) (node (node (lf 15235080355) (lf 134700912541728) (lf 15235080355) (lf 15235080355)) (lf 13758980237) (lf 140754200461496) (lf 9150593961442522431532)))) (node (node (node (node (lf 1204357) (lf 1026930672914726964) (lf 1204357) (lf 1204357)) (node (lf 1324114368627269638) (lf 1103489672657010736) (lf 1324114368627269638) (lf 1324114368627269638)) (lf 13893198023) (lf 17249018049)) (node (node (lf 13758472325) (lf 7822320312737077985344) (lf 13758472325) (lf 13758472325)) (node (lf 11879702699) (lf 5682263784414951669772) (lf 11879702699) (lf 11879702699)) (lf 53332287332377) (lf 3211615)) (node (node (lf 10268876933) (lf 8265096220299510841420) (lf 10268876933) (lf 10268876933)) (node (lf 12550815914) (lf 108857557303358) (lf 12550815914) (lf 12550815914)) (lf 7181475939) (lf 1117012563415990362)) (node (node (lf 1302559) (lf 1103464381204840456) (lf 1302559) (lf 1302559)) (lf 12027736546106405347334) (lf 16175194319) (lf 8855446045267516456984))) (node (node (node (lf 2483134469) (lf 1035947767908483124) (lf 2483134469) (lf 2483134469)) (node (lf 12416589961) (lf 1103503967650562116) (lf 12416589961) (lf 12416589961)) (lf 15101173905) (lf 3178765)) (node (node (lf 1302673) (lf 9150539929242110165056) (lf 1302673) (lf 1302673)) (node (lf 132504104607919) (lf 6272586616372495335436) (lf 132504104607919) (lf 132504104607919)) (lf 999920078253867210) (lf 1035911486239457304)) (node (node (lf 1253401) (lf 8412697198885266473044) (lf 1253401) (lf 1253401)) (lf 140750441808032) (lf 1099004218327990436) (lf 7379472332187444281368)) (node (node (lf 14966579351) (lf 134702523580428) (lf 14966579351) (lf 14966579351)) (lf 57729259986953) (lf 17248952497) (lf 1080958476085526572))) (node (node (node (lf 73735) (lf 136347495776308) (lf 73735) (lf 73735)) (node (lf 837765199746654370) (lf 630578720528236552) (lf 837765199746654370) (lf 837765199746654370)) (lf 14295916739) (lf 3195163)) (node (node (lf 3288604689) (lf 8486421118188385828936) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 720658409657204758) (lf 1532083) (lf 1532083)) (lf 1576312102422429726) (lf 864793387331960843)) (node (node (lf 88520954912905) (lf 1117009263874359380) (lf 88520954912905) (lf 88520954912905)) (lf 55531042021443) (lf 130857387475110) (lf 8264979098121896673304)) (node (node (lf 15100813457) (lf 1103512760522489876) (lf 15100813457) (lf 15100813457)) (lf 120410282221763) (lf 2040053) (lf 9150503889449974857772))) (node (node (node (lf 10268844169) (lf 8265096210403906191418) (lf 10268844169) (lf 10268844169)) (node (lf 130303739076749) (lf 792708307113869320) (lf 130303739076749) (lf 130303739076749)) (lf 1098999269653364932) (lf 3178801)) (node (node (lf 12013707411) (lf 9150566955237920948296) (lf 12013707411) (lf 12013707411)) (node (lf 11946737814) (lf 101165807894560) (lf 11946737814) (lf 11946737814)) (lf 1826975) (lf 954873081225707592)) (node (node (lf 14698111123) (lf 9150612004428334268512) (lf 14698111123) (lf 14698111123)) (lf 117111478853765) (lf 60480320782378) (lf 8265060162915189489688)) (node (node (lf 1351717) (lf 134702523777060) (lf 1351717) (lf 1351717)) (lf 13758931085) (lf 2105565) (lf 9150666019036560490540))))) (node (node (node (node (node (lf 155653) (lf 954868679756480564) (lf 155653) (lf 155653)) (node (lf 10773348923200854310916) (lf 134701180977188) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1695823) (lf 17248936159)) (node (node (lf 221195) (lf 9150566947541339553850) (lf 221195) (lf 221195)) (node (lf 1062946280693858444) (lf 891787497708175368) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 14967005383) (lf 3162431)) (node (node (lf 12013756563) (lf 9150593976835685220424) (lf 12013756563) (lf 12013756563)) (node (lf 16711622809) (lf 7305793449980110340134) (lf 16711622809) (lf 16711622809)) (lf 6510329888) (lf 112157300195339)) (node (node (lf 981886983952621714) (lf 9150666047623862812768) (lf 981886983952621714) (lf 981886983952621714)) (lf 125908377182341) (lf 15906676941) (lf 8486457120597125791768))) (node (node (node (lf 1597575) (lf 954875276826345524) (lf 1597575) (lf 1597575)) (node (lf 1892519) (lf 134703329247300) (lf 1892519) (lf 1892519)) (lf 16040845519) (lf 3195139)) (node (node (lf 253969) (lf 9150485886046581620800) (lf 253969) (lf 253969)) (node (lf 16040452263) (lf 6493920523659648335884) (lf 16040452263) (lf 16040452263)) (lf 53332287234073) (lf 3252619)) (node (node (lf 1237015) (lf 8486511192379956658252) (lf 1237015) (lf 1237015)) (node (lf 35738356244511) (lf 8781541999571487998020) (lf 35738356244511) (lf 35738356244511)) (lf 15504007363) (lf 1117015860944044039)) (node (node (lf 2080595991) (lf 134699301715976) (lf 2080595991) (lf 2080595991)) (lf 127007486189767) (lf 1974385) (lf 9150611964845915668504))) (node (node (node (lf 10000343173) (lf 123152416636980) (lf 10000343173) (lf 10000343173)) (node (lf 101166882259080) (lf 134703462809670) (lf 101166882259080) (lf 101166882259080)) (lf 16175079569) (lf 3244303)) (node (node (lf 1695879) (lf 9150593972437638709312) (lf 1695879) (lf 1695879)) (node (lf 132504104607917) (lf 7305793435686459179020) (lf 132504104607917) (lf 132504104607917)) (lf 15101305051) (lf 94565113888779)) (node (node (lf 48930482233367) (lf 8486511196778003169364) (lf 48930482233367) (lf 48930482233367)) (lf 13356277955) (lf 61029942616135) (lf 900803493190074392)) (node (node (lf 10625756950164884619280) (lf 1103512759985618956) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 13490512069) (lf 811091) (lf 7379562415175108132908))) (node (node (node (lf 1237127) (lf 7822320309438543102010) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 828744803935240200) (lf 1417261) (lf 1417261)) (lf 14698569875) (lf 3227941)) (node (node (lf 10805715081) (lf 8265096218100487585864) (lf 10805715081) (lf 10805715081)) (node (lf 29140413874196) (lf 7305793441184017317910) (lf 29140413874196) (lf 29140413874196)) (lf 15101321423) (lf 954868683179196480)) (node (node (lf 720660063086346376) (lf 9150593986731289870426) (lf 720660063086346376) (lf 720660063086346376)) (lf 97926090784102505085681668) (lf 66528037642343) (lf 8412580072309605793816)) (node (node (lf 2886000675) (lf 134700241584150) (lf 2886000675) (lf 2886000675)) (lf 119860593516738) (lf 66528440295513) (lf 8855392013067104190508)))) (node (node (node (node (lf 286731) (lf 1035933474257109044) (lf 286731) (lf 286731)) (node (lf 11611185285) (lf 134701315194918) (lf 11611185285) (lf 11611185285)) (lf 6375989319) (lf 1949918)) (node (node (lf 9887652990688889487364) (lf 8855446063959214129210) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4228259887) (lf 891787498916200456) (lf 4228259887) (lf 4228259887)) (lf 14899888326) (lf 3350935)) (node (node (lf 46732801122323) (lf 9150611991234194735176) (lf 46732801122323) (lf 46732801122323)) (node (lf 1531963) (lf 101166479114282) (lf 1531963) (lf 1531963)) (lf 15101321377) (lf 116555346771979)) (node (node (lf 10805747853) (lf 1117018059967381604) (lf 10805747853) (lf 10805747853)) (lf 8412670170696942895236) (lf 1957999) (lf 8265123213309972791320))) (node (node (node (lf 873787397950718084) (lf 1008922871206674484) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12416508069) (lf 16443179112) (lf 12416508069) (lf 12416508069)) (lf 15101190345) (lf 3326211)) (node (node (lf 385035) (lf 9150503900445091135552) (lf 385035) (lf 385035)) (node (lf 11216124826914795126800) (lf 7305577262904345001996) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 52232909840411) (lf 900803497418096664)) (node (node (lf 1252017190694215686) (lf 8855464088253328293964) (lf 1252017190694215686) (lf 1252017190694215686)) (node (lf 35738356162593) (lf 999907975236354118) (lf 35738356162593) (lf 35738356162593)) (lf 57731139018789) (lf 1117018060974129252)) (node (node (lf 6375596055) (lf 134699301928968) (lf 6375596055) (lf 6375596055)) (lf 8486430125394151096454) (lf 7584202800) (lf 9150666008041444212760))) (node (node (node (lf 11074117765) (lf 125351439925300) (lf 11074117765) (lf 11074117765)) (node (lf 58827831861283) (lf 1103512764146368586) (lf 58827831861283) (lf 58827831861283)) (lf 1080987069697327248) (lf 3195157)) (node (node (lf 927837191354318982) (lf 9150620994035402981440) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 16174686353) (lf 675621313871790100) (lf 16174686353) (lf 16174686353)) (lf 15101305045) (lf 116557292929076)) (node (node (lf 48929945329673) (lf 8486529211176512684116) (lf 48929945329673) (lf 48929945329673)) (lf 13624729795) (lf 4353927054535982596166) (lf 1008889885857579032)) (node (node (lf 12953329823) (lf 1103473178103300116) (lf 12953329823) (lf 12953329823)) (lf 110514207752328) (lf 2007267) (lf 8043681230626878980140))) (node (node (node (lf 9739988966106397196292) (lf 8486403096093294919738) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 26941055082509) (lf 7305604282303086018568) (lf 26941055082509) (lf 26941055082509)) (lf 48933972254741) (lf 3227943)) (node (node (lf 1319057) (lf 8855392028460266979400) (lf 1319057) (lf 1319057)) (node (lf 12416606359) (lf 82470352125974) (lf 12416606359) (lf 12416606359)) (lf 15101321375) (lf 1026926274868150283)) (node (node (lf 828750302635262088) (lf 8855473103149164445786) (lf 828750302635262088) (lf 828750302635262088)) (lf 117111747289283) (lf 62129454227529) (lf 7822320290746845429784)) (node (node (lf 15235063971) (lf 1103489671583268896) (lf 15235063971) (lf 15235063971)) (lf 42336164282380) (lf 8121024600) (lf 9150566939844758159404)))) (node (node (node (node (lf 548899) (lf 954873077803057204) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 134701583630378) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1695943) (lf 2105537)) (node (node (lf 11611021453) (lf 9150620990736868098106) (lf 11611021453) (lf 11611021453)) (node (lf 4228243495) (lf 74773770731528) (lf 4228243495) (lf 4228243495)) (lf 122059885166742) (lf 3260743)) (node (node (lf 10268876947) (lf 1080973869248757832) (lf 10268876947) (lf 10268876947)) (node (lf 34088820293658) (lf 108863999901766) (lf 34088820293658) (lf 34088820293658)) (lf 1153045214564941984) (lf 1008926172358901850)) (node (node (lf 120957017735308) (lf 1117024657037197418) (lf 120957017735308) (lf 120957017735308)) (lf 12027628456416746422278) (lf 16175194343) (lf 8412724187497681911832))) (node (node (node (lf 2483101701) (lf 1117009263874179124) (lf 2483101701) (lf 2483101701)) (node (lf 12416508041) (lf 16442523710) (lf 12416508041) (lf 12416508041)) (lf 16174915785) (lf 3260681)) (node (node (lf 647215) (lf 8486457142587358347328) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 666609717644263436) (lf 132503030849709) (lf 132503030849709)) (lf 50033282596890) (lf 1008889888475185176)) (node (node (lf 1253527) (lf 1117004865827848268) (lf 1253527) (lf 1253527)) (node (lf 141300197695649) (lf 122052770775128) (lf 141300197695649) (lf 141300197695649)) (lf 125909316706469) (lf 1117019160485757030)) (node (node (lf 14966595743) (lf 1103472078054785036) (lf 14966595743) (lf 14966595743)) (lf 40136939708425) (lf 141303419363505) (lf 1008900880973856812))) (node (node (node (lf 13221798021) (lf 1080990361923141684) (lf 13221798021) (lf 13221798021)) (node (lf 102816082665643) (lf 5460866824533992112136) (lf 102816082665643) (lf 102816082665643)) (lf 6107603027) (lf 3277079)) (node (node (lf 3288473613) (lf 8043699260418551283784) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 891794097059708948) (lf 3959857203) (lf 3959857203)) (lf 1810645) (lf 136347495333895)) (node (node (lf 101715094462613) (lf 8855473099850629562452) (lf 101715094462613) (lf 101715094462613)) (lf 15235375299) (lf 130857387704518) (lf 1080947480969248792)) (node (node (lf 12953329817) (lf 1103490770289606676) (lf 12953329817) (lf 12953329817)) (lf 58829979623499) (lf 1859763) (lf 7822338316140471222316))) (node (node (node (lf 9740205143287027277830) (lf 8265060181606887161914) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 26391299260428) (lf 738665111585325064) (lf 26391299260428) (lf 26391299260428)) (lf 48384216432660) (lf 3162411)) (node (node (lf 1812127763) (lf 8486484168583169130568) (lf 1812127763) (lf 1812127763)) (node (lf 12349489302) (lf 765696606027989018) (lf 12349489302) (lf 12349489302)) (lf 14967070927) (lf 1116998268757737483)) (node (node (lf 12550660251) (lf 8486529217773582450784) (lf 12550660251) (lf 12550660251)) (lf 125907840344261) (lf 61030076604459) (lf 8855337958876459368472)) (node (node (lf 12013887651) (lf 134700912672800) (lf 12013887651) (lf 12013887651)) (lf 112713566560397) (lf 16712106168) (lf 9150611975841031946284)))) (node (node (node (node (lf 1335429) (lf 1035937872303685684) (lf 1335429) (lf 1335429)) (node (lf 1368227) (lf 1103490772168654896) (lf 1368227) (lf 1368227)) (lf 14966972619) (lf 17248952545)) (node (node (lf 112711552835717) (lf 8265042170506912530496) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879702695) (lf 5903624713299868942348) (lf 11879702695) (lf 11879702695)) (lf 66526426865737) (lf 3277151)) (node (node (lf 14295441557) (lf 8855392030659290234956) (lf 14295441557) (lf 14295441557)) (node (lf 12550815898) (lf 108858631045182) (lf 12550815898) (lf 12550815898)) (lf 7181492323) (lf 1117012562409111563)) (node (node (lf 2214846491) (lf 1103469878763061256) (lf 2214846491) (lf 2214846491)) (lf 12027736546106338197510) (lf 16175194287) (lf 9150593950447406153752))) (node (node (node (lf 2483200005) (lf 1080983764853276724) (lf 2483200005) (lf 2483200005)) (node (lf 101166882275492) (lf 134703328591940) (lf 101166882275492) (lf 101166882275492)) (lf 16174915729) (lf 3195149)) (node (node (lf 1433745) (lf 8412697187890150195264) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 7453178237092054122508) (lf 12953460909) (lf 12953460909)) (lf 999920078253867162) (lf 1080947482513244184)) (node (node (lf 18143619768341) (lf 8486484175180238897236) (lf 18143619768341) (lf 18143619768341)) (lf 1597507) (lf 9003074083391570215076) (lf 7822194189957278826520)) (node (node (lf 1318945) (lf 1103490769752735756) (lf 1318945) (lf 1318945)) (lf 57730333745221) (lf 1153054011731837104) (lf 1116987273641361452))) (node (node (node (lf 188423) (lf 1117024657037197364) (lf 188423) (lf 188423)) (node (lf 95669055742114) (lf 7305577260705321746440) (lf 95669055742114) (lf 95669055742114)) (lf 14295916691) (lf 3178785)) (node (node (lf 9731940489) (lf 918844282260521032) (lf 9731940489) (lf 9731940489)) (node (lf 1466531) (lf 7305658333195195957270) (lf 1466531) (lf 1466531)) (lf 15101321435) (lf 981886979388424203)) (node (node (lf 101715631349909) (lf 9150666041026793046100) (lf 101715631349909) (lf 101715631349909)) (lf 46734412161093) (lf 1071983720075411622) (lf 9150422813661565763608)) (node (node (lf 15101075617) (lf 1103469879702585366) (lf 15101075617) (lf 15101075617)) (lf 981897982156300482) (lf 2007269) (lf 8043735273822407524396))) (node (node (node (lf 13490069641) (lf 9150539925943575281722) (lf 13490069641) (lf 13490069641)) (node (lf 792728653582860428) (lf 882806691161735176) (lf 792728653582860428) (lf 792728653582860428)) (lf 1098999269653364884) (lf 3211569)) (node (node (lf 14161191059) (lf 8412724213885960978504) (lf 14161191059) (lf 14161191059)) (node (lf 1581241) (lf 891800693055733792) (lf 1581241) (lf 1581241)) (lf 1843297) (lf 1008916276754251848)) (node (node (lf 14698373275) (lf 8855473106447699329120) (lf 14698373275) (lf 14698373275)) (lf 125907571875973) (lf 58830449360938) (lf 9150503878454858579992)) (node (node (lf 55528894275619) (lf 134701180764196) (lf 55528894275619) (lf 55528894275619)) (lf 14832738445) (lf 2007277) (lf 900822184887795764))))) (node (node (node (node (node (lf 286725) (lf 981890277923356724) (lf 286725) (lf 286725)) (node (lf 11611185315) (lf 134701181108260) (lf 11611185315) (lf 11611185315)) (lf 5302214727) (lf 17181819102)) (node (node (lf 352267) (lf 8412724206189379584058) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 7305793433487435923464) (lf 1433647) (lf 1433647)) (lf 14967005335) (lf 3244351)) (node (node (lf 14161240211) (lf 8486529204579442917448) (lf 14161240211) (lf 14161240211)) (node (lf 12953526425) (lf 891803991590617126) (lf 12953526425) (lf 12953526425)) (lf 6510280736) (lf 1117004865827602439)) (node (node (lf 10805797013) (lf 8855473108646722584676) (lf 10805797013) (lf 10805797013)) (lf 8412670172896167502018) (lf 15906676909) (lf 954846691000483864))) (node (node (node (lf 1335443) (lf 1008918473160097844) (lf 1335443) (lf 1335443)) (node (lf 15503515811) (lf 134703463465030) (lf 15503515811) (lf 15503515811)) (lf 13893214409) (lf 3252619)) (node (node (lf 385041) (lf 7822338327135587500096) (lf 385041) (lf 385041)) (node (lf 1450033) (lf 828743704692031500) (lf 1450033) (lf 1450033)) (lf 66526963769369) (lf 3187075)) (node (node (lf 10256524826167014998022) (lf 8855446073854818779212) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1432179870104141854) (lf 999906875724726340) (lf 1432179870104141854) (lf 1432179870104141854)) (lf 15504007331) (lf 1117015861950873696)) (node (node (lf 4228112411) (lf 1103489669972656136) (lf 4228112411) (lf 4228112411)) (lf 15503794375) (lf 62129856913457) (lf 8855473066865280729112))) (node (node (node (lf 11074084997) (lf 1080987063388209204) (lf 11074084997) (lf 11074084997)) (node (lf 1400875) (lf 1103512763877933126) (lf 1400875) (lf 1400875)) (lf 1080987069697327304) (lf 3260687)) (node (node (lf 1433759) (lf 8486529200181396406336) (lf 1433759) (lf 1433759)) (node (lf 132503030833297) (lf 7453376395475658784780) (lf 132503030833297) (lf 132503030833297)) (lf 14832853205) (lf 1116987274648551468)) (node (node (lf 48929945346057) (lf 1008922871877861460) (lf 48929945346057) (lf 48929945346057)) (lf 13624713411) (lf 61029942616103) (lf 918817891967991832)) (node (node (lf 10625756967207516225552) (lf 1103464382010146836) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 110514274869385) (lf 811059) (lf 7822284272944942678060))) (node (node (node (lf 1368199) (lf 8043681238323460374586) (lf 1368199) (lf 1368199)) (node (lf 26941055131685) (lf 7305586267904576503816) (lf 26941055131685) (lf 26941055131685)) (lf 1744981) (lf 3309861)) (node (node (lf 11879456905) (lf 8412670170690432434248) (lf 11879456905) (lf 11879456905)) (node (lf 3557179428) (lf 891795195497594902) (lf 3557179428) (lf 3557179428)) (lf 1843423) (lf 954868679756480523)) (node (node (lf 828750302635278484) (lf 8486529214475047567450) (lf 828750302635278484) (lf 828750302635278484)) (lf 112713432342723) (lf 62129454243913) (lf 8486367048604578218008)) (node (node (lf 11208532131) (lf 134700510019610) (lf 11208532131) (lf 11208532131)) (lf 1679437) (lf 66528373178456) (lf 9150539918246993887276)))) (node (node (node (node (lf 548875) (lf 105560230330420) (lf 548875) (lf 548875)) (node (lf 15369347237) (lf 134701315325990) (lf 15369347237) (lf 15369347237)) (lf 7449731143) (lf 2105593)) (node (node (lf 9887797105876965343236) (lf 9150593969139103825978) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449485359) (lf 8191246156226359771144) (lf 7449485359) (lf 7449485359)) (lf 14899888278) (lf 3195205)) (node (node (lf 46732801155093) (lf 1035937872572366920) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576050203) (lf 909820590197129258) (lf 34638576050203) (lf 34638576050203)) (lf 141302345490593) (lf 1080980467862077524)) (node (node (lf 14832377997) (lf 9150666049822886068324) (lf 14832377997) (lf 14832377997)) (lf 8412670172895966150788) (lf 62129856929895) (lf 981868288764755992))) (node (node (node (lf 1089541) (lf 1035944469373550644) (lf 1089541) (lf 1089541)) (node (lf 11208532105) (lf 134706147819630) (lf 11208532105) (lf 11208532105)) (lf 16174932169) (lf 3178761)) (node (node (lf 647179) (lf 8043735284817523802176) (lf 647179) (lf 647179)) (node (lf 11216124835161333678096) (lf 7453151215494289850380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (lf 51683154083914) (lf 918817895927611416)) (node (node (lf 1252017190627065862) (lf 9150611993433217990732) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 4362584112) (lf 108858631192646) (lf 4362584112) (lf 4362584112)) (lf 57181383442500) (lf 1117018059967332363)) (node (node (lf 6375858207) (lf 134699302060040) (lf 6375858207) (lf 6375858207)) (lf 1646665) (lf 7584153648) (lf 900814488306352172))) (node (node (node (lf 13221601413) (lf 1080989262411497524) (lf 13221601413) (lf 13221601413)) (node (lf 90067113590792198824411146) (lf 16442523736) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 1080987069697294480) (lf 3162391)) (node (node (lf 1187857) (lf 1116998268758081600) (lf 1187857) (lf 1187857)) (node (lf 132504104607889) (lf 720657310145576980) (lf 132504104607889) (lf 132504104607889)) (lf 15101305037) (lf 119852807651339)) (node (node (lf 48930482233353) (lf 8855464092651374805076) (lf 48930482233353) (lf 48930482233353)) (lf 14161600707) (lf 131407143526599) (lf 1026904284635496472)) (node (node (lf 15100813471) (lf 1103478675661520916) (lf 15100813471) (lf 15100813471)) (lf 1663051) (lf 2007251) (lf 8265042159511796252716))) (node (node (node (lf 79791760533807327459983364) (lf 900822187169611834) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26391299309604) (lf 828750301493461000) (lf 26391299309604) (lf 26391299309604)) (lf 48384216547396) (lf 3260711)) (node (node (lf 1450129) (lf 9150539933640156676168) (lf 1450129) (lf 1450129)) (node (lf 12416508055) (lf 7453223280784909303834) (lf 12416508055) (lf 12416508055)) (lf 14967070927) (lf 1035933476472012864)) (node (node (lf 1269787) (lf 9150621008329054142554) (lf 1269787) (lf 1269787)) (lf 125907840311491) (lf 66527500738633) (lf 8265042148516679974936)) (node (node (lf 11476983971) (lf 1103490771094913056) (lf 11476983971) (lf 11476983971)) (lf 5167939596) (lf 17181909236) (lf 8486511174787770613804)))) (node (node (node (node (lf 77978150488493595035746308) (lf 981894675969933364) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1324083581831888902) (lf 134701583761450) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 1827023) (lf 17249018097)) (node (node (lf 13758505101) (lf 1116994970223198266) (lf 13758505101) (lf 13758505101)) (node (lf 7449468967) (lf 1071931485487562760) (lf 7449468967) (lf 7449468967)) (lf 53332287332425) (lf 3293511)) (node (node (lf 117108257235091) (lf 1117002666804592712) (lf 117108257235091) (lf 117108257235091)) (node (lf 32438948806682) (lf 108864000032838) (lf 32438948806682) (lf 32438948806682)) (lf 1859683) (lf 1035947767908483083)) (node (node (lf 120956615032972) (lf 1103458883646619656) (lf 120956615032972) (lf 120956615032972)) (lf 98531217785703672605851654) (lf 132507192058063) (lf 8486511163792654336024))) (node (node (node (lf 4630585349) (lf 1008926169741606964) (lf 4630585349) (lf 4630585349)) (node (lf 12416589989) (lf 1103490773510832196) (lf 12416589989) (lf 12416589989)) (lf 13758963857) (lf 3293449)) (node (node (lf 81605370723245044590002182) (lf 954868681233039424) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 8781316788803793485836) (lf 12953460911) (lf 12953460911)) (lf 423388398255423514) (lf 1026904286984699928)) (node (node (lf 1237139) (lf 9150666036628746534988) (lf 1237139) (lf 1237139)) (node (lf 140750441873584) (lf 130849266532440) (lf 140750441873584) (lf 140750441873584)) (lf 1099008066820260036) (lf 1117024658043895920)) (node (node (lf 10671579287) (lf 1103475376589717516) (lf 10671579287) (lf 10671579287)) (lf 57730333745223) (lf 16175194289) (lf 1035922479140732972))) (node (node (node (lf 7231862348606289805445) (lf 1117019159478976564) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 102815948431523) (lf 828739306377019400) (lf 102815948431523) (lf 102815948431523)) (lf 1745107) (lf 3293463)) (node (node (lf 2214731785) (lf 8265060189303468556360) (lf 2214731785) (lf 2214731785)) (node (lf 3959840803) (lf 81370840498196) (lf 3959840803) (lf 3959840803)) (lf 1810637) (lf 136348502523956)) (node (node (lf 101715631349911) (lf 9150621005030519259220) (lf 101715631349911) (lf 101715631349911)) (lf 8338874188302428700867) (lf 130857387704486) (lf 1116976278525083672)) (node (node (lf 15100813465) (lf 134700107235348) (lf 15100813465) (lf 15100813465)) (lf 58829979639883) (lf 1728691) (lf 8043699245025388494892))) (node (node (node (lf 10268778629) (lf 9150503897146556252218) (lf 10268778629) (lf 10268778629)) (node (lf 95119232770189) (lf 747672310840082440) (lf 95119232770189) (lf 95119232770189)) (lf 117112149942421) (lf 3195179)) (node (node (lf 10134659219) (lf 981894677043822664) (lf 10134659219) (lf 10134659219)) (node (lf 101167016493206) (lf 7453376403172240179226) (lf 101167016493206) (lf 101167016493206)) (lf 14967070879) (lf 918844280247222279)) (node (node (lf 14698143899) (lf 1026943867457142880) (lf 14698143899) (lf 14698143899)) (lf 112713432342661) (lf 60480320979018) (lf 9150485864056349065240)) (node (node (lf 15235113123) (lf 1103475378200330276) (lf 15235113123) (lf 15235113123)) (lf 14832738501) (lf 2105589) (lf 9150620983040286703660)))) (node (node (node (node (lf 1597573) (lf 109958276907060) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 1103492971191943216) (lf 15503515811) (lf 15503515811)) (lf 16040714443) (lf 17248952513)) (node (node (lf 13758734477) (lf 8412616123096857378880) (lf 13758734477) (lf 13758734477)) (node (lf 16040468655) (lf 6051198665889813790732) (lf 16040468655) (lf 16040468655)) (lf 48933972287513) (lf 3318163)) (node (node (lf 117108257235077) (lf 9150539935839179931724) (lf 117108257235077) (lf 117108257235077)) (node (lf 12550750362) (lf 7453376426261984362564) (lf 12550750362) (lf 12550750362)) (lf 15504023779) (lf 1026943867054456843)) (node (node (lf 2214846487) (lf 1103472077786349576) (lf 2214846487) (lf 2214846487)) (lf 13490512067) (lf 16040911055) (lf 8486529178191163850776))) (node (node (node (lf 4630683653) (lf 1117012562409111604) (lf 4630683653) (lf 4630683653)) (node (lf 96768164659336) (lf 1103512763743715396) (lf 96768164659336) (lf 96768164659336)) (lf 16175079625) (lf 3244301)) (node (node (lf 1695889) (lf 9150566950839874437184) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 7305658327697637818380) (lf 11879686289) (lf 11879686289)) (lf 999920078253801626) (lf 1116976279532273688)) (node (node (lf 13745439023113) (lf 8855419056655101018196) (lf 13745439023113) (lf 13745439023113)) (lf 4765294659) (lf 1099008066820014244) (lf 8043555118842196099096)) (node (node (lf 53330676293657) (lf 1103492968776024076) (lf 53330676293657) (lf 53330676293657)) (lf 48933166948361) (lf 974947) (lf 7379535393577343860780))) (node (node (node (lf 319495) (lf 7379562422871689527354) (lf 319495) (lf 319495)) (node (lf 102266259734699) (lf 666607517547266056) (lf 102266259734699) (lf 102266259734699)) (lf 1794259) (lf 3244321)) (node (node (lf 10805715085) (lf 8855355999663247949896) (lf 10805715085) (lf 10805715085)) (node (lf 1466515) (lf 7453250300183650320406) (lf 1466515) (lf 1466515)) (lf 123710025195727) (lf 1116994971229945914)) (node (node (lf 101715094446217) (lf 8412724223781565628506) (lf 101715094446217) (lf 101715094446217)) (lf 55530505183301) (lf 62129454243941) (lf 7379562404179991855128)) (node (node (lf 8265006124671624741008) (lf 1103489670912180246) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 113263389532354) (lf 2007253) (lf 8265096202707324796972))) (node (node (node (lf 13490135177) (lf 8412697184591615311930) (lf 13490135177) (lf 13490135177)) (node (lf 1062946280693907620) (lf 891813890416492552) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1098995421161226388) (lf 3244337)) (node (node (lf 10403111059) (lf 8486511190180933402696) (lf 10403111059) (lf 10403111059)) (node (lf 12953526425) (lf 891800694129475616) (lf 12953526425) (lf 12953526425)) (lf 53332690018337) (lf 1035937874518523976)) (node (node (lf 102815008776339) (lf 9150621011627589025888) (lf 102815008776339) (lf 102815008776339)) (lf 125908377247941) (lf 16175177957) (lf 8043735262827291246616)) (node (node (lf 29140078338053) (lf 1103489671851704356) (lf 29140078338053) (lf 29140078338053)) (lf 15906480269) (lf 2007261) (lf 1008908577555300404))))) (node (node (node (node (node (lf 548869) (lf 1008911876090232884) (lf 548869) (lf 548869)) (node (lf 15369281699) (lf 1103512761596231716) (lf 15369281699) (lf 15369281699)) (lf 6375989323) (lf 2097390)) (node (node (lf 614411) (lf 8486511182484352008250) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 882780299661443080) (lf 3288719403) (lf 3288719403)) (lf 14161600663) (lf 3277119)) (node (node (lf 7748434236364146507923) (lf 1026930673317609544) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711688377) (lf 891803992664358950) (lf 16711688377) (lf 16711688377)) (lf 15101321437) (lf 1008922873824018516)) (node (node (lf 10805797005) (lf 9150621013826612281444) (lf 10805797005) (lf 10805797005)) (lf 7822338331541218279556) (lf 15906480301) (lf 8855392002071987912728))) (node (node (node (lf 1597587) (lf 1117004865827602484) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 134703731900490) (lf 15503581351) (lf 15503581351)) (lf 15101190349) (lf 3293443)) (node (node (lf 647185) (lf 8265060184905422045248) (lf 647185) (lf 647185)) (node (lf 62126769446957) (lf 666609714825691148) (lf 62126769446957) (lf 62126769446957)) (lf 66526426767385) (lf 3219847)) (node (node (lf 10256524826167014998022) (lf 9150593979034708475980) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1432179320012783646) (lf 107759119564868) (lf 1432179320012783646) (lf 1432179320012783646)) (lf 1035953273856082082) (lf 1035953267681312868)) (node (node (lf 6375596059) (lf 1103490769484300296) (lf 6375596059) (lf 6375596059)) (lf 15503777987) (lf 7584202856) (lf 9150620972045170425880))) (node (node (node (lf 13221568645) (lf 1117015860944044084) (lf 13221568645) (lf 13221568645)) (node (lf 58827831877675) (lf 134703731114058) (lf 58827831877675) (lf 58827831877675)) (lf 1008919579920498832) (lf 3293455)) (node (node (lf 1695903) (lf 8855464081656258527296) (lf 1695903) (lf 1695903)) (node (lf 12953460881) (lf 891789699013197836) (lf 12953460881) (lf 12953460881)) (lf 14832853197) (lf 1116987273641295883)) (node (node (lf 18143619751945) (lf 8855446078252865290324) (lf 18143619751945) (lf 18143619751945)) (lf 14161584323) (lf 57731273252903) (lf 954846689523826712)) (node (node (lf 87046201075363972919787536) (lf 1103469879568367636) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (lf 13490512009) (lf 679987) (lf 9150449846254446313516))) (node (node (node (lf 1630343) (lf 8265042167208377647162) (lf 1630343) (lf 1630343)) (node (lf 26941055131661) (lf 675614716802023432) (lf 26941055131661) (lf 26941055131661)) (lf 48933972369429) (lf 3162407)) (node (node (lf 1187977) (lf 8486457146985404858440) (lf 1187977) (lf 1187977)) (node (lf 3557179412) (lf 8191246163922941165590) (lf 3557179412) (lf 3557179412)) (lf 15101321375) (lf 1008911876090232843)) (node (node (lf 828746454143238280) (lf 8855464095949909688410) (lf 828746454143238280) (lf 828746454143238280)) (lf 117111478853827) (lf 66527500755017) (lf 8855301930079440338968)) (node (node (lf 11476967587) (lf 1103472079396962336) (lf 11476967587) (lf 11476967587)) (lf 5167988804) (lf 8121139304) (lf 8412697176895033917484)))) (node (node (node (node (lf 286739) (lf 1080969471201902644) (lf 286739) (lf 286739)) (node (lf 15369281669) (lf 1103512761730449446) (lf 15369281669) (lf 15369281669)) (lf 7449862223) (lf 2105585)) (node (node (lf 81000834017446539126980612) (lf 8486529196882861523002) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 891787499989942280) (lf 3154468903) (lf 3154468903)) (lf 14094483606) (lf 3162439)) (node (node (lf 46732801122309) (lf 8855473093253559795784) (lf 46732801122309) (lf 46732801122309)) (node (lf 32439015923739) (lf 891809489148756016) (lf 32439015923739) (lf 32439015923739)) (lf 15101304993) (lf 1117009264881107028)) (node (node (lf 87971266199692) (lf 1117019159479009382) (lf 87971266199692) (lf 87971266199692)) (lf 8412670172896167501956) (lf 62129856929871) (lf 8855419023669752184856))) (node (node (node (lf 872488965) (lf 116555346772020) (lf 872488965) (lf 872488965)) (node (lf 12416589991) (lf 134703462531134) (lf 12416589991) (lf 12416589991)) (lf 16175079631) (lf 3211529)) (node (node (lf 385055) (lf 8265096213702441074752) (lf 385055) (lf 385055)) (node (lf 11879702701) (lf 666609716570521612) (lf 11879702701) (lf 11879702701)) (lf 51683154083866) (lf 954846692946640920)) (node (node (lf 10268893331) (lf 8855473095452583051340) (lf 10268893331) (lf 10268893331)) (node (lf 4362584096) (lf 999907975907491910) (lf 4362584096) (lf 4362584096)) (lf 57181383442468) (lf 126450951569419)) (node (node (lf 10805829787) (lf 1103512759717183496) (lf 10805829787) (lf 10805829787)) (lf 48933166964805) (lf 132507192107185) (lf 954857684640104492))) (node (node (node (lf 11074183301) (lf 1117018059967332404) (lf 11074183301) (lf 11074183301)) (node (lf 90068884478223274941366282) (lf 134706147213400) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 1080987069563076752) (lf 3211543)) (node (node (lf 1140957193) (lf 9150666030031676768320) (lf 1140957193) (lf 1140957193)) (node (lf 8855301943827497320592) (lf 101165002588180) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 1843421) (lf 123154362794036)) (node (node (lf 396334361072549908) (lf 9150611997831264501844) (lf 396334361072549908) (lf 396334361072549908)) (lf 15235342531) (lf 127008828350631) (lf 1035911484024455192)) (node (node (lf 106113677910169) (lf 134702523645972) (lf 106113677910169) (lf 106113677910169)) (lf 58829174317131) (lf 2007219) (lf 8486403088396713525292))) (node (node (node (lf 9740205138888510980100) (lf 8855337977568157040698) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 26391299309580) (lf 720650713075810312) (lf 26391299309580) (lf 26391299309580)) (lf 48384216547348) (lf 3309863)) (node (node (lf 1204243) (lf 8265123239698251857992) (lf 1204243) (lf 1204243)) (node (lf 12013854871) (lf 7453232287984164061210) (lf 12013854871) (lf 12013854871)) (lf 1827035) (lf 1080969472745799744)) (node (node (lf 10404224882845061103626) (lf 1117012562409242714) (lf 10404224882845061103626) (lf 10404224882845061103626)) (lf 125908377182403) (lf 66528037642313) (lf 8412616101106624823320)) (node (node (lf 12013854883) (lf 1103492970118201376) (lf 12013854883) (lf 12013854883)) (lf 13758980293) (lf 140754200461496) (lf 1008900881645305900)))) (node (node (node (node (lf 1106053) (lf 1008916274136809524) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 134702523875376) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1958095) (lf 17249018081)) (node (node (lf 11610988677) (lf 9150666026733141884986) (lf 11610988677) (lf 11610988677)) (node (lf 7449600047) (lf 5534689831825006821388) (lf 7449600047) (lf 7449600047)) (lf 66526963769429) (lf 3342663)) (node (node (lf 14295408787) (lf 9150666034429723279432) (lf 14295408787) (lf 14295408787)) (node (lf 102816351084699) (lf 12348883032) (lf 102816351084699) (lf 102816351084699)) (lf 6913040483) (lf 1117012562409111559)) (node (node (lf 120957017686156) (lf 1103463281693196296) (lf 120957017686156) (lf 120957017686156)) (lf 12027736542807803314182) (lf 132507192058031) (lf 1008889886529028120))) (node (node (node (lf 1409392645) (lf 1026940568519524404) (lf 1409392645) (lf 1409392645)) (node (lf 12416491657) (lf 134703328460868) (lf 12416491657) (lf 12416491657)) (lf 16175079629) (lf 3326217)) (node (node (lf 1187975) (lf 8855392024062220468288) (lf 1187975) (lf 1187975)) (node (lf 16174686383) (lf 7305586270103599759372) (lf 16174686383) (lf 16174686383)) (lf 122610245001371) (lf 1026904284635267083)) (node (node (lf 1302679) (lf 8265123246295321624660) (lf 1302679) (lf 1302679)) (lf 140750441873568) (lf 1099008066820260004) (lf 1117024657037197323)) (node (node (lf 14966579355) (lf 1103478675124649996) (lf 14966579355) (lf 14966579355)) (lf 48933166964745) (lf 16175177905) (lf 94565113954348))) (node (node (node (lf 1105927) (lf 131948912394292) (lf 1105927) (lf 1105927)) (node (lf 102816082649251) (lf 7305541231908302716936) (lf 102816082649251) (lf 102816082649251)) (lf 14698586323) (lf 3326231)) (node (node (lf 3288473609) (lf 8412634141893413404744) (lf 3288473609) (lf 3288473609)) (node (lf 3959840787) (lf 7453178242589612261398) (lf 3959840787) (lf 3959840787)) (lf 1826911) (lf 136347495333899)) (node (node (lf 101715094462601) (lf 1080980466318524500) (lf 101715094462601) (lf 101715094462601)) (lf 1613893) (lf 127008761233574) (lf 7822257240352062128152)) (node (node (lf 12953329809) (lf 134700107366420) (lf 12953329809) (lf 12953329809)) (lf 120410416455883) (lf 134155586912434) (lf 8265060173910305767468))) (node (node (node (lf 13490004101) (lf 8043735281518988918842) (lf 13490004101) (lf 13490004101)) (node (lf 97318390243469) (lf 7305703361494888349704) (lf 97318390243469) (lf 97318390243469)) (lf 121510330671253) (lf 3244331)) (node (node (lf 10403094675) (lf 8855419050058031251528) (lf 10403094675) (lf 10403094675)) (node (lf 12349390998) (lf 747685504979615776) (lf 12349390998) (lf 12349390998)) (lf 1827023) (lf 918844280247222283)) (node (node (lf 12550627475) (lf 8855464099248444571744) (lf 12550627475) (lf 12550627475)) (lf 125908377215173) (lf 60480320978986) (lf 7822338305145354944536)) (node (node (lf 8338730055520019054755) (lf 1103478676735262756) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15906480325) (lf 2105581) (lf 1116987273641803820)))) (node (node (node (node (lf 1204359) (lf 1080973869248479284) (lf 1204359) (lf 1204359)) (node (lf 1433767) (lf 134701986283568) (lf 1433767) (lf 1433767)) (lf 14966972615) (lf 17248821441)) (node (node (lf 918828891648401540) (lf 900825485704495168) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11745452199) (lf 6124985642184786214924) (lf 11745452199) (lf 11745452199)) (lf 66526426865689) (lf 3342697)) (node (node (lf 14295408773) (lf 8855419052257054507084) (lf 14295408773) (lf 14295408773)) (node (lf 102816283967642) (lf 891820484265033796) (lf 102816283967642) (lf 102816283967642)) (lf 15369789635) (lf 1035951068658057312)) (node (node (lf 4228128799) (lf 1103478674856214536) (lf 4228128799) (lf 4228128799)) (lf 127007083520195) (lf 16040911023) (lf 1026904285038542872))) (node (node (node (lf 4630814725) (lf 1026943867054456884) (lf 4630814725) (lf 4630814725)) (node (lf 101166211170440) (lf 1103492972668338246) (lf 101166211170440) (lf 101166211170440)) (lf 15101141137) (lf 3162383)) (node (node (lf 1302663) (lf 8412724209487914467392) (lf 1302663) (lf 1302663)) (node (lf 16174686381) (lf 7305703363693911605260) (lf 16174686381) (lf 16174686381)) (lf 990912328639266970) (lf 864785690750451723)) (node (node (lf 48929945346069) (lf 9150566961834990714964) (lf 48929945346069) (lf 48929945346069)) (lf 5033730115) (lf 1892455) (lf 8264916047727113371672)) (node (node (lf 53330676293649) (lf 134699570364428) (lf 53330676293649) (lf 53330676293649)) (lf 57729259970569) (lf 974931) (lf 8043618180232095678508))) (node (node (node (lf 581639) (lf 9150449853951027707962) (lf 581639) (lf 581639)) (node (lf 102266125508770) (lf 666607518621007880) (lf 102266125508770) (lf 102266125508770)) (lf 1728707) (lf 3277089)) (node (node (lf 11879456909) (lf 9150503904843137646664) (lf 11879456909) (lf 11879456909)) (node (lf 12550824099) (lf 792716003695263766) (lf 12550824099) (lf 12550824099)) (lf 15101321435) (lf 1116994970222805003)) (node (node (lf 101715631349897) (lf 8486511200076538052698) (lf 101715631349897) (lf 101715631349897)) (lf 55531042054213) (lf 66527500755045) (lf 7822284261949826400280)) (node (node (lf 2617548835) (lf 1103490770423824406) (lf 2617548835) (lf 2617548835)) (lf 119860593524939) (lf 8121147495) (lf 8486457131592242069548))) (node (node (node (lf 7379382255801213173892) (lf 8486484160886587736122) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1062946280693907596) (lf 101164197281800) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 9003002017000365523092) (lf 3260721)) (node (node (lf 12013723795) (lf 1008916274808094792) (lf 12013723795) (lf 12013723795)) (node (lf 1515673) (lf 87967910264864) (lf 1515673) (lf 1515673)) (lf 6510329944) (lf 1080973870792310856)) (node (node (lf 120409073901723) (lf 1080987063388291168) (lf 120409073901723) (lf 120409073901723)) (lf 117111747289221) (lf 16175177933) (lf 8265096191712208519192)) (node (node (lf 55528894341157) (lf 1103490771363348516) (lf 55528894341157) (lf 55528894341157)) (lf 130305886822541) (lf 1941725) (lf 1116994970222805044))))))
set_option maxRecDepth 524288 in
private def p23308 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x492339c08504ca078433943ff86920d1c2eb4279809609e41ff809e983b01ac5c98ba28cef184427286048cc7198c33b4bf981a600e41358baa97ef147c0154beb8cda2d840964bb984322ed41ca40f381e604b25b3c05d16cd19ce1438672975702045d54b8980ba2e220cdc0d103352ec60438bb897370a245fb462180be1882335c05d0cd52e561458b948d4f103c26c46a5880e2ec2351c19d18511a860338c1c824f0674093469f833a2e6a34ec08117f101be02c806e80d70164035407180b201c2036c05900d9085602e8214811f0204047424f810a093a0b8c08302e10e5e02f8396872b017c1ca408b8102022a1c9c05f07250e6e02f839a8733017c1cc421980ba0862096c05b025904a602d81288257016c095412580b60492046c0810119094604282508cc71a8c331469b8d4a2faa345c68b0d3d199634e86648d1b1a8434d465f8d42197a330c6a70d1918ae3538660802b18ac00a46278c4e00525e1c0d500b22f0a603c05d180d2e8e079805b17452d6e0758b5a8a6f176c29b447b8bba11ea1d5c067075501fe030807e8a6b176c29a453d8bb614f229cc5db0a7114ee2ed853a89031774240447d8bba11f223cc5dd08f111fe2ee847e8be717642f94c2f8c221802339c673049d2f0e5e1806a977b035c5de4be18b0e09f233dc28b01b20cac15446758cf619d25ccc1a500ba2f82344cb990d3a1a225c3c5f9066919ae14981a5061a2e1c193866b0d461a125b3cb87048e2d9a616c08101a609ac01c808a985708cc17c4c2981e204ec0924c27804e0e32612c1b71831308e0d880ca984304bc0834c1f874a123a5a7c047169d085e02e82168c8b06c40d9848c816b191405a4bb380ba2eca60ec0ed1837104c0654c1981da305e20a80ca982b10840654c13856a032a608c2b70195070619581c0981f03840cb4c0d810a1892605c68f0c59302617f82f0980f0a3c5c34c05829a070a601c0ed18030a64065463f80b202d431f86a50c5a01bc0028b888d230b140654643816a18fc32186a50d4618b4348806d000e0e4a5ffc0650536032a5fec48905f12fee20883e297f300bc0474bb981ae10145dc4bf781ae102c2a38bb897eb10ec0654bf381c20a0a5f8c2a104c12fbe05a863f0d4a18b4037412780b205040934bb9877201645dc4bed861e17225efc14117bd2fae31f80b497d30c341934b899712085a5d6c05917592f9e149866e97cb18c433e407380b201ca5d6c03300d52e6e0a080d5051219ba5cac32b055919be02c8b990d3a19bc10a800f000a2e525ccc0590c6a19545d646878d421a1a311c015016a2e6431146978d161a5a320c641016905be18680b5173605ba5e1cbc303812f8e318863c97c303cc092424d810a09325efc05901aa06740e08125174e19725eec1ed053e09825edc453093e11ba323c64701692f6616982e68cf3038406546738ce619e41544bd785a60c525eac2fb06692f4e0ed833897a3079c12f4bcf81ee060a5e6c22b05f12f2e2528b3c979303345e3c41701952f16351866a97871974318c6a30c612ef602e8bbc978305040e0462580b61892328c2d305c9189605a86430c4a19440964bbf8cea19ec1554159808605625dec03100d518ee353863a976702d432186250cd608625d2c6a70ce9199e02e8bb28337066c05a808d0c7e1a9431c462981c20fe4026809e8c43199c33786210c5218b434a8ba49777190c05a4bb9816a18fc32186210c4a18b43488ba5974a01ba5dbc6a30d212ed6337869d0d292ece0f1821697630d041cd4baf85f608ea5d6c06b000604925d5c08b055218ec33dc6a70cf52ea620880ca974f1a8c32846818c521a025d2c00707291936352864c970701ac05a8b830c592d9e5b382a897232e443334ba3834604925d0c6a50ccd19663538658973f079c130468f8d4a1a3a5cec0b5173719645ccc6a70c812e5e05a86430c4a194409346538ca61a843364b95824a01ac5c9c64d17231a94316464b8d4e192a5c7c3f107bd2e36314866e971714642ba4b898cde02d43148646970f078c10a4b8581fa060a5c1c6a50c7d2e0630785930c0d2dfe2ee837109a211e20f7c1ef03e2175a171c10903f20b8a5bec13305e92dee22080ca8c2b0a9419645ef8bb218542f745ed8bb218542f643038bb20c0c2f94b7983d200aa5bbc453095d2dd60de832e96e7177422a84d3023611ea2f8c3a706a90c1e30c85d9060e17c25b8c5d90bd90b3618d831d05be096a15cc2cd0572032a5b7c025004e149a5b6c1f516d70a8412d444f853e096a222c445017a113a5b4c019004e0e1a241c4890906041a1edc34b07b524be20c834b07c524ae495892f0aba15a4498492f926a157c497492b925a24ac2b1892896cf199c33cc6a50cf11a0e352868296cb184c300415980c2038c0ac807e96c71a4c5b0c6a10ca507ae061802a83d307a40f585d696bf17442464b5d8bb217c25adc50b082a11325acc0e9059d0f6e20c83da96af1444287860096ab14242838600969b0d145a64b538826019c1e1834307552d460308413078e0eaa5a7c06101ce0f2403f4b4d87de10441ed4b4b89aa18025a4c3d309592d1e150825c84b307b412c4b4587a615e25a1c5d505fe088c17a4b4187a612ca215c42b087e032a59fc45908b600aa59ec5e9167717041724b39854e16b259bc2a704d9) (q (ReplayFast.packedGroup 6 0xee41db85091665365e0d4866e88ef008c00b8477151f13341c34a898e3e338c1d680c3016e019c0308d970892368454483b50776269c5478a849513368454483ad162e02dc0618449151f36245aa4a8980ce01841d7ca8f075e2a226d0c0b7075a030c22485070a1201844d5806715160eb43008a931b120ec45434d9f802e33346cdc5810c01365e03380611b2e366c6cecad31515366e6cb806700c2366454283bb151d366603083af076a2a226cbc71f19c60eb41fb8b55162f008c00b85dd0bb60e2a540c023002e0e2c2c1838694f72a041d88a7a8e3f35fc38f4ad3950e0ec4549471f962e35e439287070936365c56983ad018602dc226806500c229d45498d730a8e1c7a6cbcb171af21c94383849b15a636361dc85ea95ab0efc5964ad3962e35e43928d7f0e0e126c1d68d790e4a019c5968d8d0ace1c7a52fc5c105cd296e52f8a5a95a313442404a5b80c2019c52d8ad307822b4252fca5f07720edc56a4a5f80c2365c1da8a5e9b2f018452e4b179af22c5c27f4d958a3a14da6c9c5d1091d066e041819a9b2331fc3164d8f875a363606180b71ae6113258bc4a1092a35fc3874b1589a232da589cb1307820edc58a4b1396260ee458b4d8b8b6e0902663c45509a2331a6b4c1df1ad1362601180170afe15f41c44d8788a611b263dc013000a31ea6c2c57d0a69360e2c286009b03019c0308a950a922a2a5f2cbe5055535fe03380631afb11542474beb97d6085a6bdc0c3016e11342bf84469af30c046b54d77899205ec0c84d75860217ca37dc6fb0d5606f43704d7380ce01942c985589ae313243004d6f80ca018c16c82f89adb14742ab4d6b80ca018c17b4b93972604aa6b4c2891711188631082169acf077c6b2c295042d358e0908d6189a611e26afc04101b601fa6aec4210755317e3078c5e9ab712ac0b84d59835a0a5c19340f3834603ca6abc45f06a6175a276c1a902590f5e26383d709d93556671842a9aa703ac2894bcf83262f3c63b4d5189ca342a6a7c3cd0ae935362c986049a97177c2f24d4988aa175a6a3c61f0c0135161af8d438a3214b26a0c35d0ada14b269fc5691a7b14bc69dc5bd0bcd11a62e184690a6134e60c981910092027a69bc51d0a6934d62b08d338a2e14b2698c58d0a3615d2697c587013a09fa696c36906f600aa613c019184d34ae1d2855697232e440374d298a2e1722693c5d10a6d349603e81689a470d842964d218afa180268fc07d1a3b0e941e54d178212345a68dc5ff04fd346628c852e9a2f125c6524d1587a615d2689c519048e0f4c2bd4d1188a61264687c10d08dd343622b84be9a17184c3044d0989ae12ba683c02f18fb101463e4d058a3a175a681c4e50a25340622e84be99ff00bc0368be30d3933f60e9833699f70a942d54cf988a611ba188c2470621102620483410a920e6a67bc549073133d61ee83e3098e3272679c293035a2eea678c0e90366032a022c04500fd33be2b68569121d33b62b185670abe2422671c06319c533ae28c853099d317442ab4ce7854e0cb263acc75072533965578145152d338e033849099c310843024cdf809e048266ec4531691336e081818299b3016c5cb467580a600aa30bc61716e1093614382a90cea093266bc40d0a860e521c7c419071d335616c831899a7135404e819699a3145c2974ccf899618025aec4cb08f11866070844a861318641848b5c871f0d2c1d5427183fe09c21c2c385003a0e3a666c0e1013d332e262845708f533260bd8194998f0df423f4cc586ee330e22a847c9983125c2f44cbf893e17a265ec61b0c0132ee17f816a868f174429b853500a60d1c1c34cb9899632de22a847a996b04cc1794cb382f632c616c831a995f187c0ed8336995b147c29a4cab826612320f9c1f303ea175a654c5210055329e30e8600994b11bc651c5bf0bd132360de850497ef16f4296472f8a422fda38ac72f191a13bc38a4c8d8e5e135c646472f8e5e182a650c1bb0a09327e22b84b8993b117425d4c9b8b161812348c2b30d2132662cd80ca992f07640e680ca992b0a9c137472f8b16021c04285790e5d324e2bc8c918b16181a647c4ef0c11323604180870961322e04380851909322615d8334990f105422180ca990b14642bd4c8388a612ca640c05d0d2a2edc5c68bbb0016085a63fc08708121a6a63ec341077231ee1ca8c0b981601ba5b1c1b301d6305a352c05b0d4a2d8c0964c79806a035c1df806e98ef133c0cb4c75981601b2639c29d0b6a105c2d044ed89da31c622e84b898df161c2004bc38656067c5e14c6d83520492635c45d0986136c25c4bbf84ca07845df4c69806601ba2a6c54d0bad319e29385d698cb134c300434f869e0d342eb416f810a0a440b74b919722085a5cccb990ca60852631c4130755318622a847898bf16643024c5d88a612b262dc50b03b931663088c5789ca1822611c063184516e62da82ce8b6f16e42db860098ab033c017806a98a703242234c518c26181a331c4d10c01093e0f0824f0cc6080a627c45516fd313602983869897194c10c4c4985a60c42623c4d108f531163168bbc98870d0c1c34c4180520e2261fc3c100e530f63388697072d30ee0128212987307a41094c3788420d0c1d54bbf850e2efc1274c29985218f261ac63100d530ce1a1838898630d0c1c54c29974e) (ReplayFast.packedGroup 6 0x962541c5490c412a062e184b294fb10441ee4a7b810602145eb4a778a3615ea53ac1ff1a7d29ce16c82f094e315a42f54a6d8bee2dc2321c6430002003463a4a6b8ba6155a534c14117cd299606b862094c70cf41cb4a5984ca19ea52bc41d05421682310cc7b0c41295622e84ef0915277e2778c9c911f184430446c1855e084a358c5690ac6223a356c36119d51aa62b585650ade261a327c95506c224c2325c55d0ad615a44884649921633b448245e58ca604aa2dbc1df052608522dac5d707fe16c6292802a8a13125c2f2444f83da113a23bc1f304c10fd631586688667177c2f341118a92359201bc063022200dc19983b707722baa199c06300c2299c1da8a68838713540cb418d8b06176c0c4c4cd185d03c60ce81c280af183c302403780ae11dc01b813d02220ecc1db810900c601840c4816315aa03c465c84db0d5e361c358418987fa015a078c11107720edc59940578222015c01b8d79075a0edc1d98da70772030c05b8065088e35ec22684d50c022c246c785b10e66152459a4057822200dc1db8d8c806f11dc01b81110212015c1fe83ad018602dc2238b151af22c9c24a849b0e49015e09f8109075a019c031806102c6124402b8509197236640118017162e36945a5838680af1acc6bc84a10d7900f6674848e806f11dc078811102120eb40318061066600dc5378163033a015c2028125152235fc32786490d5e18ec543835b007a1ab40c483f114b1015e199806108ee0424031803702c629bc0c680570221070e06c8cd880af1aa40ce8061135603c41d6805707ea2e5c06881c314b10fd6032806114ea0a2414a8a79152a16d454986bb060215bc35e4037875a030c05b847702220ccc1fe844707ca1134032806114ea03c40c683f514b200dc094864f0caa18ec5c6808d01a629e42da8a951b0208d46b38a7287f7183c30043f580c226ac1d681c383862b4a199c0611356063423b83ad017e02dc09c813b14de0ccc1fe81dc86670ccc0ed80c3016e111c6bd8b4a831b11dc030818d07ea04f409f8a7e87eb0444031806114c60edc570418d80c206340888a7b00c2063403289a1075a030c05b83fb07ea2c7c1fd83e508ee01840c683ad1342070c52a803700c6298c07883fd14da0674614818887f711dc08483ad018602dc0118017088e32e41c341c39b4a030c05b83f9088e112430d8a8f0c0106360338b12822304440338b13031a044423b806703860fec58783c116210fee23b81110b6e03c409e806700ca0fec1e08b07177a18b43268c6d16350fee09e83fa8c93008c00b83ef169a332c1c345b780ce018c57283c115d1141e0d5812488cb0a9c19843fd8a16338a1fdc0d700ce01940318ae5160a2c641448d9683870ff40e183fa87fb0eb40338da514b50fee0338109075a030c05b8023002e0fec52d8447070e0e24287847b0ba208d429b43fb89aa0eb406180b716ae16dc22641c3875a019c58b846483470efc51a418d8222019c0c68afd00ce0f0457d418d831a0674031806703422b9c4ef811108ee04241d681a316aa141c1fe81968347018c033814701aa00c41d680c3016e111c1f28ae9077e2b8c03583f90c5e2adc31d8188831b044423b83ad018602dc0c684471af611340e181a307f613541f2814701aa00c403380570c0216dc2d88649077e01ac316862f0c76062455f8ac915860a241f78c7f158919260a38031158e2c440c48be317790fee08485fd032d068e06180b7075a11346bd844700ce0fe41f883fb0346119651a83bf1485068e0a380d50062019c02b86010b6e16c40d1829508ca0efc58e8d9100d5119614a814701aa019c02b8b29162231fc62241c3818602dc1d684470222019c23b806503862af41fc8b03077e2c1a0e1c06300ce019456d80f1018602dc22383e50062062431e8ba7024d068e59183bf166106360888477028e0354018818d186a19720c6c4fb022211dc0a380d503850446033806108ee29f40888a8a831303440464111875a04442328023002e019c030846b150a0e1c540849b092a13540c4818d0212065a0c6c06100ce269c3008ad500ce0184546850d1af21c920c4c3ad0046005c1fc838682230184033806314ca04fc084864914ae04445358189030e058c65b86ae82230eb4030806700c6299409f80f103460494327864b0c92295c0848111007a00ec5428a71031a058c357827989a632da0c6c0b704f2018403389a70046005c0c68601066608d453b8cb70c1e368c1c3809d0d81192601b806100ce018c53280f1022219243268c6d15052c9e38384a10e1d2a3e011801709962a3a592c5d108fd0ff62fb80c3016e0ff46cf8448811f09ac0474b2183be085258fcd8b089911de23b8ad589ae338a544c3b507762a1252dca5b163e0f045904a5b877a2b5238fc3b307720edc5934477875a296c38f8a8916560ecc1db8b2d08ee141c5924b2d95122cac596871e9b53078c5c44b2f83fe0ba2596c3ad07660edc6d38b2f1659369e58b8a36965b0edc1dc83b3075a18046d28b2696571c7c5448b2b165e0eb403385071b52290459683bf1b4e2c7a333c28f0ccd36a654483c1077a1c7c5958507165e0eb40338b211486369e3008da5818602dc1fb8d890891368e37182a70e19368639a82a70de12cae0338b2a965f019c6d0850916572cac1e08b2e9b43))) (q (ReplayFast.packedGroup 6 0x249426b88a7166e182471581f90bee349a460c4d70c111fbe3f784530bb632c46fa8cd502da397c2578e3d12fe135c46082a71c0a182a3f0c57d1b291f4e3f087d292af15f429e47e19c4e176c6588df519aa05b4122844f1cbe38f454089570fc2147469548a5860a05aa3e9ce5b1c4e1f4c2ed8df519aa38f472f88a5123604cc15387771cdb06f41984e5b9c4e32c466a816d048a396a735ce33095939a626b8a849ccf249c72989631682260206ec191032a037404f4e65927e256448e83d31c2b32c470a8cd49cc7114c5a04e61803600a41c34e3d99aa0b642ed8df51a16314472f84f7090a0a8468285a096db2c4c2ed8df519aa397c2278e271c7a17dc304860709122db421182a10aae168272fc2d90c1e18243038b6d090a175a71eccd5089e0b642ed8347179e175c12d851f053238f4107853d1cbb011c11e4e5b923224dc4a28a8187a62a0272cc4971bf717a42df846c9a0b176c6824cad841e14f2589ccb30b0637ec1b98cad01322c4c29a85d3063137ee6fd8cb09caf0db429d4dfb8b0605ec04c8dfb06da35bc16c8e31179e0c6272ace551c9d392e24b849b093e1db26fdc17b0132160c26a83fb1c9637ec6568e30813313542c1801d01320e045fd4e55893212744814e519ca222ba729c96308a62522571cae31042211c24a883295c7394c57184a11025394e40b849b1055394625088989c9f1e6c3ba84950f111aae01b86aa9c7b2f3c71e4e4d9b420c6271ece3d1c61392e05b80c308992c4e58980c104ae38c2713ce1307060dbc22a8e271c9335bc7184e4781120fb2722c4a10e85390e25388169c83146c2c685769c7f15bc2b288549c7b030412d4e3b906a20945a088429c7315bc40d4e3790ae15bc40e4e359b420c6a719c4d71a1538c66d0802b02ee0c6a6d0c2df05c200aa362cda10d8938be0c8819501ba07725fdcbfb08010b3630982cd063a38b615086069beb0b646fa82f89c570b64305831916da175a714c5d50c160c6415085d50c120c642fb8b1287f7176c2be83fa9c4f176c16f85210bad38961e983e69c4715bc2f54e218946323208dc4d3023612020ebc1d70671387e111851d0aa9387616882e49c3733ec19c4e1982da2d0270bca5b0a6938560b68245150137166e282e49c27134c6304b0f82122c3a59ac583166938462ed8e0f8b062d2a706c16d0965382e2e282e49b6336c466a4e099b5a2cda702c58b0b55254615385aa8fc31f8445a8951054e3812703c51d0a7138162b185ac9b6b36d466a4989931215a42b78906931326242b689129c0717fc23c4e0186fa37fe2c185349bfb042465b4dfb8a4214d26fcc51b130d37de29285d69beb113c18c4df18ba237c26f9c4d106fa31826f8c2250ab537be0848a5e9bdb159c2f34deb85b22a4a6f4c0510711379e29082070a6d379622b84c508f1297e52f85e8829f06f40a74de38a42082429b4de186ae33aa6efc2ff1b9537761a28a7c9bb7014c027847e9bb3042423d4b139626096a6ebc2a51b5d2c4e2908b129bab0d842364dd380a60e2a6e8c5df0bd1373e1ad84951b0d37360b68cb09b97088c5394dc9892e371e0ff8b3c9b8b0b4418c4dc3821a32926e0c1ff1a3136fe2e585529b7b125c4204ca98a7a14dc1c08ca89b770b2419a4db983f214da6dbc08904e536d62278a729b63113c6d84db385d20b9c2e385c108e214ac2f34db185f629ca6d7c1bb066130461658c109b5b091466a4dab84463022599cb3314f9369e5c5858b180936962358cea9b470d8464283eb04d21ab26cfc1f91b2936660848ca49b2f0a9413e4c9b993615d26a5c55f1a95364611185569b1f0afc6b24d8d83f20b926c5c463030212ea572cae508e136062458419869610641ee4d7b8baa0c6a6b2c20d04f9356e2c58b8a9a9b13441f7841108f2116422b83e29a9310442264d4588aa122a69fc177032934de2b4856d103d34d668188fb094e1e4a681c4a1094a1dba67bc5690ad62452679c2fb05ed33be01b87008dc300dc3704ced82122f62674c16d17ad332e013801d024131fe24b85ea98f710d40654c7588be00aa622c2a506612f6e0868bda986b04241734c29857e0a0a0e4c0eb0392032a602c2230ab12fa61a983e297cf15a42d34bbd883a0a845de4a81950215ea599c35316652f3e0fa81e70a6d2ef6130802907c52eae2b185e69733125c24d88fe972f158c6a54b95892e126c4804b5588a6125c2374b3586e634da599c3450a692cc62b485a8965b297c2f34b2b9aae0f8a594c553164f17442454b238a2e15742964b1f88a611c258ec4610bad2c6e230813509252c663078608962f0e9452a4b15818a0772589c1e70a752c460d780ca961f07e41744b098ace25ca583c20d0a792c1624a849712152c0e24a849712292bf61af8cea95d70e942ac46f9806e1be2574c56b1a892b9e2378ae58b8e0b9a571c495092e2082570c49709321d5256dc4cf179d2b5625285ea82df06940b74ad381a62eaa564c41d19e92b1e2af8332958b11746554ac386ba34d255fc05d19e52af606a8c048d4b06ac3524ab785222fa254ac2931731296e2e9831a811f00e4047471f8e3e296a0d3c1a71ab52a4e2ee8d489523103467b4a8f8abe33ba546c6111a052a2e06c8b948d4f06b43534a878aba3342351c05b0d451a76067869c950b183c6a64259853e) (q (ReplayFast.packedGroup 6 0x37362b089909b77008412d4c9b86c2326a6dbc4e5150936d60ea8a8c9ab7356c33b4227844e032a6d9c7f903fe216a6d7cc59029d36960fc8530994b0a9c6d7417382e60c6a64dc35f11bd2f2e1b08bca986b166c3034bcb86be234a3e2c55d0b1a1f1221cce2d0631109e21c842701952e5e269847a965f146c2bb48b7894a1e020a7c2d9029d17c61b585f0915b30d465b480f8bae16c629185b08f73149473247b580fa08fa3cfcd75108d0b3608482cc8f0b37bc65b47678ea22dcc417476185f607d630e8dba829f053c6b78a9308aa134c2ee8cd504f207d408f847907fe38c21cfc1ff073d113e26b8500873f0ba417281090b8a399c23f42cd86ae12020e1c2230a460e7c2ab414f829e113c0e182cd128220fc659895d115a2f6c3c941c39b620b34227814f0ec2125c65981c31096329408688ad0f3d070e24b8cb11bea33546da816d05da09142f485bd0b7e177c2bb81c30b16259430584890ab11d8645888ad0f021cf62528c8c859b053c6ba844f129e113c6ba884f12f232cc4b48d11115a1e8a15cc9511319053e39e82cd029e0ae43d98db3021a22b439f42b9829e1cf41668cb30572210c0ff8b3d093e22b43cb42b98a321d8441a845305711d860ff8b2f1b4a2cf239ecdb1029e1f7416688af105607fc66a8245166e251c5c08ac712850b36659814f1aea258c7298d751302146415cccb119aa05b412281c3895e3a1c2bb414f99661e140a781c3092e0ae4652810d03ae22b439e42b9892e352c2f587b50ad22e043dc41d7892e2cf46c3852b0bd5070e3c2814f092e36c40e18dc7092e32cc0eb8cb119aa05b41228b7714e2135c45b86090c1e215a0ebcd4b10722e04538883a8387125c65981c303ae352c68888ad0eca2e04538876683af125c6a585eb101615a45c0880e838720144568dc30ec1053e3c28cb31aea053c3dd87eb1a2222b43a0414f9aea1e140a78453059a075c5cb8da303860ae40ff8d1119d60d7c4568e5b0f5610cc3ba42b990b6209c30782b90c12173c26b8c9b06352e5e42c8d111c09070e0e1871983fe38220e1cda3054e209c19884d5054e114c0dd8b9703862ce2166c785029e114c1668dcd1a15075e0a78d75102234444568768829f35d4659883d03ae22f44568df50f22048c0868499029d075e6598719059a184c6858c5102e6135c27b858b03ae386c4b84b978376114c27e8b77095a25440b685731ce2064a0e1c46f08da04242958db7038522de24b88b50b16182c30384d70c1e14045bb81bd115a1e3a3f1c24511691f1668c85a904ca22d23c2ccb3089e38546d88785158e1f7c5c087e314e21294456873a8f0b1f144568cb119aa05b412288b70b1622d4417878503fe2f2a45bc60b0c0e135c3078e89172d1f163e2855f0ad222cc5c088b69d1312bc2df85e90bce12942b487869d0f135c742c58b0c1538566598d750fca2564387893f1066385416686131a1605cc30384d709ee162c0eb8e1b12b538560ff88b919d60d5c66a8e15048a0f341e98271166e2474044895b09aa15fc20042b98c1e0ae2741c46b05d10ae62bf8b4a83af166c15c81d701953a061b0835f11b939fe1b0835f11a939f60b681909877013c61d4da387a6368a73dc3a5180939e62fc8c609cef06f42814de19bc2318273ac499021a2b9a739c10d05d106160c28af89ce3022464a4e6f854e39b2733c3570a61386e28181bb1c3522d628c85768f8b1f1445a4e5f8846182271ec4f70742124263dc42518f530560338c149c7707fc1724d0d96e61d42401c4d302f634323e2c8b1100637043e24e2b86c2350a714c1910326389e02481209c2f128c4764dcd82da34226c6c0eb03ba106e063844a87bf106c1ef4d2788be175a64dc16d16ed2e5e3be8e6d127a0a9c3ed4b6d81ba2c4e0268194889f35d42274a739a5a14d252dc22b0aad249615385a890530d5c236482386f614e23f7c2d11b191f4e08682e6889f32cc227478d88ba175a365c41b07b9113e5b6844f0d9620f471e88351c4e20a424b87b10bb620146fa8cd51cbe20ec1538b970b56326c41c46cb9c4e113c365883308a62164589882707a62db43c68e6b10211e3642c83d30f761b54641816d14b61e3442d8d31054e215449285aa8d972c4c2278b6d1c7a1f4c71387ef1a4e1b2a3d7c3571b0d1b2e41186cb0f5e200c1e98a7310620a9c69885ab105a326e2c5851d114d29ce1e9860f0f1a05b45a084b10b86135c64d47ef9c4e349c41747d39c4e20ac2298dcd1c751e362be831b1c2e0b7c1708d2c889f389c589878d0fa624fc4b1844f093222b43c8444f8fa6258c71e8cd5117a113c5398505037a0bfc3c847d38fa6114c3f78e291c56126472d4e65843a155a72dccb102da2d04456877a9c57389c6e68e669c53260424c8e058f5222b60998df48fdf1fbc3e9ce271cc91e363e98e05115a125c16c8cd5048a113c52f810d0f1a17a42de85bf0b8215dc23682e50b160d5c0fc86070bee14f23c6cc090f1922b67028e270fb6176c6fa8cd51c7a397c22788ad127a29cc1538331037a0bfc3be4e059c4e24dc6fa81330f161f5e24f8dc28fa72c4c5b687d30fae349e24b87ef8bb632c40b68d8706ae2ddc26b8e291c551f5e3f784530fae25fe6e68b40924b162c453c3a50aa51f5e22987d70bb632c46fa8cd502da397c12284af1c7a) (ReplayFast.packedGroup 6 0x4343d5855d0f4519e62e6848b091e06e478681091e3e032c07586789e4f127c3d24f258b963642452c10902cd074e0e988a49e47166c2dd416785fe059a790c5db0bba3c842b1856912953c862ed85dd129a157c4a941638b9a04c424681b302c53c7e2e683a11e3b10542454f0d8b9a018c033848e8cf317f433c819695d70adc10f82408f2f17643d3810d10a91e362fe81c90196037e06f81968edb165c764473f8bfa176c2fa876f11f6075428943818e960e043c98d750f362e043cc85691e1e1cfc3b685f90f1a181a3b6c79707021e4c28c8b810f3235d43cd85690e96386c111873f0f1a14b41ab85eb1e1a2bac3b64f1b8b1622d23c6cb810f321e341c087930b162cc43cb8f19854a1862632c5dd18c932263098c888f1b0e043c98b810f3235d43cd85690f1a161c39f874b1e1f07fc69e4f0d9e1a126c787478d8bee1e345b8879a8f1b0e043c98b810f3215a43cb83810f261de43c68e2b0efd1e3622a878c9e2f095418f478d97021e641c087931c0629b43cd856906ae1e32620c58b0b4d1e366a187968f17006c62043819e2e14742c1853506fa1dfc1c0836d06ae2cd42ed8f19002e392c6c3878d0f153c5e28e8d911e2d3c666ba879a9e2f2e042224f158b0a0a0a789c20d1e23161429b4f0f88f21dfa761cec3005533c62118cf09e1b126c22a877e9e1713e43044ee1836e0c6a5fcc32b05162fe2010c0290042006c7264eaf88aa3aba666c5dd098a180206dc4d31dc1010602080da8097012c6664f0988aa32aa783ccb909963c1602884789da316147684f038b0614f2780c2a11d913bfe2fe8190976b0a4c10c4a63976a298a5dcc54705262ee2579c08501062bca77ec7b90a4600aa541c40d1505397e067806e95bf397c2d04a798ad2350a0e2c1c50cbe19fa530ca61029a050456f4a6194c2050c53c424d868210141ca41e183c20994126467395462a743398aa0827704ec5524efb8b0a14d277cc0e30362077277bc0430241359e07181dc8d1725cc4a58497130d15c62a28d670ce21a2c2b84ef599020e54779c00d1713004c5c44ef1868a1b2a777c5f704f93bb62c0827c89bb137420884b89dd704cc0b44be581ae2f940374ee98a3a36425bdc48b091e06e45bd4d91874a3642772c0530425165615b82cb045e032c2ca8554844f089c2ac45238a460e9c2ab473b9dca1cfc24b873a9dcf1f943f884990e813b96252849f0fb93b8e111823a9dc32cfc23c4edf848a3122769c461091d07f60fe86508c331464769852e87e30fc430c4e6589de399276ec0631c6a03f40154a658512299276dcb631db3104c2454ed784a6053a6cdc1af01d62ea25f7c05917dd35ee202834107251c960d5812c8e27035c037470783f208fa367c17b1af51ace0fc823c8627366c0a7430585a60c4a17ac30502d1005e6bc872500ce019403180170042364c2478d7f0b9a175422e870705ea1c4c17f86b317b61b3a76ac60f0c0d3b4e45a81f9048a09f274ac5810c3a0b0c2dd4b258b0a2c9429d4ab7834a2ada61ac60f1869396e04e8e5a9c0b13247024e538afa32b2583c585160d023e069808e95b3130c56c4acb89922b2a6f1c5851bc52d9e1248b6685eb3a5417a8d271ca50b065da821885630b0415880ca9da308346ca4ecf808601fa766c59f0c0d3b2e29a8de71a593b260758bc69933166464c4cf1853a33c20b3c07d0266059a5cccb9911d212844a24d9d8e3e3672763c1351b253b1609a848f083e12325e6cbcd05e53b0e72a8b1c9d8304bc17a4ebf8baa0bca750ce5505e53086610806505fe3a82610cda10056044c0bb84611841036e06d809e9d7b14f429b851f070d3aee1c18cac9d731484103821b05b607da75bc5371d6b174c1794eb385fe3942758c1db18ed32f62be85db19793abe099848e9d5b0bfc65a4eab997a053a754c5d305e12c5605d8b149d4f06bc0c14ea5832e064c07b8cde9d4701440904c5384c202ec629435588be0d52750c2d916f920d64158d8710693a5e140828305660982718c24717ad3276252891895b3136c64e4acd8afa14da3c6ce550f192b2e0bc8e3094df091c1364a6794ce219c24d887894cf125c74b4a5d94ce2b3452e814115951d5e24b875694cf29bc533814715b129be09d813d14dd3a4e74987ba9ca7018c0154463871e1b2c245441f883e0eaa0f5c4c903d50f76230810683d7118c0bc81eb0d9612fa0f5c4c91ca612ec1ee817903d53a7e0ba84ba9d3b21ec32888329d3739542eb4e9985a60c4274bc4a110c53a5617a81010bad3a4e3ff824710b13a463e684970f91395616d8e549d1f1f443f884950fc9399622e8e529cab0b740154447882a111a471ce550ed612944714e55893e125c3b64e4f9cca38ba70bce551c9e385c4a44bcf979e0982746c46105ba175a745c4d3167e00ac08b847a997b133c65e4e5182660bda44dc89b114622e424a88c29137394424d84971135190e02f86429d1303e407d85d69ce302f406381dc9ccf06dc732c1b30321396e26a8c6e9ca7132425c4e3188c612ea716c1370925351e2678d469c3715a46e04d2583aa04cc17f8d24884f0b642134e159c2a126c24f87389c2b1f24253873a9c13157c2b488529beb09146fa4e0582f612fa6fac3cd0af536ee3fa81ff10a9109e0a7861102e60c647168dbb084d37be42d856b1041)))) (q (q (ReplayFast.packedGroup 6 0x2a6a6d4c0851b5137762a4840d176e2f141ca801302212e461f78ddc8c7f15145c8863e9d9f08dc5524e9f952e12245584b918002002c5c84e4b952e385e672866e9aab08ac5524d15955e0ed45594cff82222aaa0e2c67b0656067c0e24cbb8126065a654c1630195321e16580e70485238e70b877f91c6392c25384a10efd317e24f84a5128122fe45f849711612f0606a8bc08e771cec7734c0f89923a7a5fec60f1e152dfe5288a430a9228325bdc053071929160678cfe872301342ed85dd068a0e4231fc2950c7d283e520807513a5282650485450a8e2912504ca0f0a8628225a5c075132d154e02685529473039c7674a358a36345250cc22304811e5e26a81928f2b1324680478d844639423b6c4cf185d1cfe1bb8c608d47091c45a469d8b0e2d2a33cc2651545191654e852b1551165e1118ea90aad16562c18ca888cf134c1fd43f396fe0dc422c8bfa87532f8c34e4149829220ca1d0ce091092158c426414986c2209a09fcbff0aa901d61f9813f00ea0e842358149021a0ea424d85cd0916074c2ee8c5911c50fce09f8075074211ac0a4810d0752125c1f984e507021e521f9c13f00ea0e842358149021a0ea424b85db09ca2b1c3c943a98bb2176c3d18d430f5105262ed85d9029219144278f251a6621520a4c5db0936127c3a183a90e9904fe23383a100ea17642ee813f07e61e2209fc075027e05240a58a2b08ce13ec1d0807513c627cc4d682fb1df1119e62c85dd074217644a4877f094e238c79289430bb62b1c4a0442f83b6144a1f9c4a10ed63c941998782875317643aa8f25158e1d3a1d0c2ff07410e9e1de8a3a874301d4515439187e60e320e9c3c314750746074828282cb326433b416389ee317a0aac5d90bba2b8c2ed8e8f03fe02564a78b0512f1024624d816280f323ec58288e480eb04240488075012a01e40758cba812b02540b2810902a905962e681d282c712844a04075812201d404a8f0d021217f42e785f50bba17ec2e6816311c605941c8848f0916139c26d8c870a160adc2dd82a106322e140c84165812201d40b180950212176c2ee816508d61dac47281490296157c47381d118ee357c4cd41d1885e3c342fa85fb07421db41d48c9682cb024403a8163012a176c2ee8437070a28d45118165093e052447289eb0abe07444734165812201d42ee85db012a10dc1c28a2302c63c3408485fd0bea1d0c3b7876b0abe043c3b88165134a01c4316864d03a2144c4f584890d4627720e8cf0d0b9617d42fd83a10eda16542dd41658bfa172c6af8233032a065c2aa81af0ed9058e2ed85dd0936355203ac0951e1a176c2fa85d90bba17ec0e883b507820eec03a8e17085e110c21b8385146a269403f8d5f003a318c0b183a10eda0ea40654163821231da03ac3a70212058c03a84670aa619e42cb82ff02c919e60af8a228b2f055c51145538bb6177461844678b9a123c0ab8a2482c73c342fa85fb02c626944d3841316a6032c2cb83a9856e16ea1d3c5db0bba01e44d2843b0709074608485d90bba23b4410810d0eea0e9c2fe81d1181d0e9e2e6815503a7105476c41559e1a173c2fa85fb02aa3bfc15b85bb054630220aac5cd1955025678681090bb617642e686790e7e1e5c2358467122e242c3258b7b012a055426b848b0752113204ac5fd0bb617642ee80bb017202f403c81d10f1a074c0cb889b012602547478385054e28620aacf0d0bfa176c2ee85cd0aa6122c2468a39074e0ea4098838b019601d402680530442065c0aa823e8aa73c342e58bfd1dfe0ea421185529dff072406581b71dfd2ff62e585cf04422ff42ab4b7b8bb217f42fa81d50a263bfc26b84db02da2ddc47c44678e7e1e5c2338679021217f42ed85f50bb212545bd897903aa144c77f84d709b605b45bb896896f704242fe85f50bb215ac4c181d50a263bfc26b84db02da12bc4b847978bb617642ee8b7a8e7f176c2ee873f0f2e15b42b7894c8e7f19e409c81090bb6119c24d84971e4e23ec39f81d509ae136c77f88f102da12ba793c1090bfa17d42b4890103aa144c77f84d709b605b425788f68cf3176c33c8f270936127c3b985690edd3c9e2ed85dd0f2e3556253856d0f011e5e2ed85dd11ca15a447546798bb617642ee86790f2e2dee4a7895b0ad623b23cbc10d0c8919e62ed85d90f461eac2b587748c8b17643aa849d104102462ed85d9114a3c9445b8091039a3ca43cb41cd8bb617642ee8f2a8123024406280bb1e1a17d42fd82b7193216ea048cf25116e02440838f2d0882073478685cd018e2dec2e78bfd088207342e684e3826e12321d0c5cd0c890736786842d0195041e7868107192e07342718d54820f3c342fe85f50a26139c21540919e1a3c9445b81090b9e173433c83a10436024409a848d020e06dc065844108563cb245bc5db116e127c79a843d1e4e1e7479bc5630f413cd624f84971e5e157c3c948b78bb61774790843d1e66157c45b89409e67250c25287829e533ca4427855d10b53cc63aa81ff0f45024633c83a1073a3c9478681090bfa17340158091019604dc733848c9e5f125c24f8794812304242fe85db088202440cb8c971e5a3c84793849f092e1e4a796c5db0bb2177479585d91e522b844234f279e4215a42af8f268f33125c24f87989e57253c4ad855d12a93ca62ed85d90f2e) (q (ReplayFast.packedGroup 6 0xeb40b78b610c660f1c52980ff1546339476c8072800b1c4c002821482df017454b816f033a2a6c0798a530253017454b80ef19ca04a20b7c05d152e03bc09640ff80ba2a5c077802701fe0a7414d8299156a2a7c5538aa102de2acc2a28667171a0f1c32a8a5319ca31b20b7c3ab0a7e13b4080c6530ccd03fe02286a081fb19e454f405d851e03bc01380fd1532020c08081a501fe2ad414e82a105462a8c5538aa1153e3b64186805d02de2aac2448ab115922ab40d38407173905be08080ff156a0a8c54f82a11542078c147816f1e4e085a0b7c10101fe2ad41518a9f00ba03f454c8aa705422a84186829d15463b640d280c901060a3c07780270cd22f1432c83db177503fe0b88669020205bc551829b153e0a6455081e319fe03f407f858b0906182a0b8c0fd153204040b78aa3154e0a64550830d05362a7c0f181a501920a3c0778027174a196412881710ae60ab20b7c5e5153e08b4529805901fa2a640808aa7053e2a8476c80ef0c5605ba116c0fd153204042f28a9f154e0a7c550830d154e03cc54d832b1db207841168a9c8bcb3b640d280fd1532020c2f28ab1081e19145298f291db235a40924645834a1914559864787822aba322ccf515651796315805d1db2069407e8a9901060a3c3238681154e179452980f315362a2c2d28ab28bcb069402e80fd1532020c1478bbb09122aac6018ddc834b03f454c81a5154d15365db8d7a8203040455343db82e21014156c4a907c62ab2080c0fd153203fc0808687004a179455b8aa08203009c07f810107b618cc07e8a99034a020c1478ee7153e017420480b5003e011420180cb0a9a2ac433f866d004a03ac60c8a9b15460cac15685a30b4214fc33386448a9b26c42058aab0a9a3cb46ae4409803e01145e443db81fa2a647738a9f003e011455a83db019a032c209841508222aac5588aad09561022322c5e5154110262048c4b0d4d0f6e55a80fd153206947738a9f00ba020c14786450c5602d45dd868d176e0f6c555854917120e6a1edc0fd1532009c00f804509122ac435384a909562ab46318c7b07b5191629f8ab501fa2a640d28ee7153e03fc14780250bca2a846d4862b81fe03f4207840d1562120c55545e5863609822a7c54f0bad0a3e1478679154616de1458aa68ae3007c0738c1a851f007c54f8295156a011420b828e867b06b4553432585b637c46fb42978d422aaa12dca9b033a0334551804502822a94553829706560c94342863104561a22088ca9f03be2aac08886710d2e10342a48d150731086614e8bc680db03540a6806c837317945da4157971a199a022c045154606e477c8a52808b2acc0dc8a5301e62a6c2b88a9f03320a2406c8045075a0f1c1e48aab1552151c19e8ef5187a0862022c1b914a615c454f804502ae2a9c55282370b6e2a720abc13903322a940ab85e5152d011605c8571153e0a2455981b914a603145a7807f008a191400d801d005a2a740ef8a63042e19a4315820304c6099412d8aa094c714fc2a38b5115550a4e33e8a8b154d06e65598571153e06e406a8a9b036206bc54b8a99154e2ffc60e8a950caa2d840028b8d0c66298c29f8bb4837329a42b88a9f033206e4555854707723bd41498aa683732ffc5c18aad010e29a45578571153e06e455883c100e618c455f8aa6970715c454f8a6903322ee41d683c3155200d467a8ab517060a2455183a518e52e0e5ff8571153e01740cc8b8301062a640da8e4a99eb0a5431f4bb9869615c454f81b9018e03144d8838f0a7e2ee45548035077e01bc3168ba10cce2a844978cf508ba05fc23b4bb987de1062534c0a703722ac42058bb9155506e62b88a9f033206e40d98a9714d22a9a10cc0b30ae22a7c2a382189773029c2b88a9f03322a9c5dc8ab1037206cc54b8a6994d22a6a5dcc0a7016615c454f8199018e135c2038aad0696392c0da8cf48ae32ee45ff85709db3036406b8a9b01e6294a2b8cd550ae1298e03883bf07722aa45a98aaa8ae32a742b88a62983b06c40d78a9717462a622b8c23914a600cc06b8aa505da2a5c60e85711db22a62625c68d0d252ffe5578ce5029a06c454d4bb98472294a531c679154515c633c8a53154e0664551828b0ae11a265d68a9c8cf308bc552457181aa0cac3448324852f0a2c14b8aa3156a03b420b8bfe88430a8c21085a081e703cc11cc233154903ce5578571153e2acc0308c4b15520eec0798aab067a08e455082a1154e2d8c558840b177108e654f8ab301e62aac2a38c4b15520eec531866681e70f1c54f857101e62a840f18ab31896038c786804500fe2a74322801d005a357429f86670cd218ac5528203047219e22b8c57118973c345a7457195662a7c55a8aa918962abc1dd8ecf0ae1312e55985a51dfd15c654e86450ae12fae625812a96430eb41df83ab06862aa2079c42101c601841508aa70196308c14981af152e2a640798655171a2c84092400f8352016c5c98bbb0c4a2f140074b938012002c5f5406b80662e4c0354f2d875a033407580e71536294c557814d00e53ca62a28ab2824b3b3c54e40118022004c0928653042d1a56349869516c22e34092800f801e085a601c3b7155d0a3e144828f1546300c550467587fe19d2793c54715653c360af8aa49dff2a8c77cc23915490aae13282aa9dcf0bb45524ed9835e) (ReplayFast.packedGroup 6 0xa845508085005a2eec6d486310a7e31e45a98aa8805b000c0168aaa801f2acc0078aad010e2ad40018aab000e00440538a9f05123b642a28bb3005b2a9c0d481ad1d3d003e55a800700062aac00880a7153e0a240528a531db22a9c007838f075a2acc038863f091206b4558400f8a7e029c0018aab00222ad45538007153e0a240528a531db2003c54b8489155e2ac40d68ab3078218fa011c2eb1549001e00880a7153e0a240528a531db2001c0388aa6800f000c5558067014a294c00880a7153e003402289b1090e12245578ab1081e101c55a8aad15660d2c5d483c105422a846038ba10c5a1c4c63c802d155239542da8b528007001c0588002800f029452980111db2029c54f82891e4e040455940038006018c0118405000e2ab2011c011014e2a7c1448ed9034d001e0528a53008a2ea46018011014e2a7c14480a514a63b645418ab515660a842a38aa10cce19c45d086970c5a0e5c0038712800700440538a9f014a294c54b80230a7e2acc1dc8aa7176a19b45d08b610c5a13b40018712804700440538a9f05123b640118ab5081a0882011ca970022029c54f8289014a294c76c80451566151c1dc871514ca2ec45cd8aad1562016c0118aa10cce2e843168ce500e5008e7808a5700461bf421986ca814f02cc14f8aa105462ad40088ed9014a294c55985a51aaa2a745df80a70ae619f45568631172231e455440b380ca01145d48aad01e602cc55540f380ca011460d40b380ca01140598c17156102ce0328ab30022029452980450196105c55a8543051a0cf45d840a7850e0aaa008caa3156603f400880450a8a151c55a8aab053a3052008c0a514a6029c031806500ce004454f8aab07722a9411a8a9d03be00cc037862d0d1e2e8410b80b30731029e0538ab5014a294c0228111024a2a7c2ac80f31802032c55081030cce2a9c3368ba10d0e1a3431680ff014a191c52941258446044607e80a7156a02945298045052a03cc60080cb1542040c3338aa70cda2e84343868d0c5a0444555840d020104460528a531642029452980ff80e603fc67240f3852a029452980450192100c079829702030ee431040f3814a294c1608100814f011402e40a59dfe3b3c0538ab500c2039c02280a50826032c54e81291566169414280f3153615140ef8217178a0a4a053c06101ce0114052841301963b6415280f315360a8c1508a9f15422a9c1958ecf153a19cc5b381e0814b039c0798a9b00c2011455580a5014e2ad420b80cb05460a8454f8aa1154e199c5e2867d14b20492053cecf153a08e408840a581ce2acc03080450a8e150c54f8ab505462f1a051c033019a01ba002c2890c622f140024071952e06a4725401199ca2a5c76c8aa3008a01a408186a115560ee405380a3014a01c45588c1900ca2a7c2a380110d2a0e52038cce5152e3b64551804500d2040c3508aab0772029c0388101073201942a38a9e80e30ee4349869716c218dc283800300e1040e5298ed915460a7414d8299156a2a7c55085450cce19c434b810315560ee4548410394a63b64551829b153e0a7455a854505322a84333866d0d1a1a1c553810301ff0034022848915623564353866b061612a407f4103952e339476c8aa305362a7c553829d156a151405181b8820301140668ed91546086455a86a101962aac20880f106822ab207fc183153103c61dc8cd680bb03b410c405b9536294c0a080a7016202cc02d80650cde2a7a02dc04500b60a7460c405b9536294c551805b08060114065869f04b62a7a02dc2a30d3e2a7a006c02701fe2aac0b78a99001a100c205840515622ab425b83e2801b05bc54c805d152e0a3c077801f008a0034558810300b62ad40c08423019603ac61280e715362a8c529814101e1016e07f8aab00b62a7c2a4800d1562040c080805d152e0a3c00f81a5033a2d8c54d410380b62a7c07f8aab00ba2a5c147812d024e040c55a412d80b62a7c07f8aab00ba2a5c07780a31db22a8c14e8299025a2ad455086550a92055a093c05d152e0a3c07782a1154e2a840d48c0c820715240078aa680b7040c14f8aa1010a0a3c14d8aa31db2017454b805b154e06a45dd8ba701de05c454d8cd9024e04ec1198a5282e303cc529810305362a8c76c805d152e2a9c0d4829f1542021414780ef19ca3362081c00d1562040402e8a97003e01145b184151536032c0ce80e714a605040068ab102de2a6407f8aab00ba2a5c14780ef19b2190c04383b3155a2aa425b8b4c8203007c02280cd182d0036006805d02de2a6408182f2801b03fc55580ef00ba2a5c39286570d2e040454f81ab051e08bc0b88aa307263b64006862482e308cc55983b914a5040610a8aa301fe2aac1168ab50a9205c402e8a9701de0a6455081010e4905c60b881e2845b0854551805d152e06ac14780ef053a1024312818182de2a640138025010a021c5508181155908862a481a4842b3b640f1c05d152e06ac07f8aab051e069e79381a483031074130818107c506966408ef3073505c607f8aab00ba2a5c077801f008a0334065841508222ac43528aac82df05b402e82dd07b904a611c8a9e81ff104c02e8a97051e009c00c804502de0eac29f80ff14a603cc2b880e7153601fc0ce822102722fac54f40ff81fe2a8c76c805d155e33940948b610c6630fc559416f80ba))) (q (ReplayFast.packedGroup 6 0x21c55d464b891e364c2ea86448c932cfc23f464786c20fb2322cd271d85190e3088ecc8c7f177433145518aa22d7a318c49b092e1f32315c1ff0ca118963fa87f90aba1fca310c0ed0899179630983388a0f16142838de31a5916e604e858717f5137e26f888e8b6f135c5a4448388aa16da1d5c34309060eaa2dbc4791d5e3c241a1841e8b67115465b8eaf023a0d0c23c45af8bbe20e2273c51509cd15660de85588ae31474008455991821402273c3570021138e27384e28a0f141c29a40b18162179a2a8c41f1b25141e39782110a7913f6102820b005513c622a8b5c89db174c2aa44e99a6e37ba270c2d30fa513762e982dd14e512de24f8c9c895f260c24c895a894707e43284493841a255a243cb531b2511de2e785d508ed120e27b8ce0823b045408e802a80e7035c039442f8366316a211c4c309b907ae01281ea852b187c14a411189f60442210c5510841001e076800688230bec64441cd9e420732207c2c31dd9102e0178e5e87e310441f841a98c2206a2204c4551e0d06d60da8b84880f079c62943db8b023a5a0f5c01903d50e4e06b8c7c870316146c7437185b637da1a6c343069a11fa143c04f16f105760ae8a38850b047c08b85b084b7179c2de85c10a5a0b9c1ab810908f9089e24b84fe805b157c48640138da235d442c802d10ae0a1c0b180130afa212c2b6855f103a21441d28a850b2613e42208226802700b442b8d7510b231644218b8110a2177c0098cc1105d004e12d8751050e00b442b8d7510b21b445c0839310a220742af884b00260454092425b9aea216462c8843094a096c2278c59108635d442c84a5005a0a1442b4287805a215c6ba885917020ccc428425b84b600b442b82870701096e12d880d18b2210c0de87511aea0dc442c42879aea374442c402d805a35d442c8c5910860f6c63f882e805b168c6ba88590ad2212c14387b7005a096c40689510807162c70f43db8b4635d442c84d307b638dc2b4873f10950f6e1ed8d0c87bb13bc2628a550832327a1edcd7510b2316456a884287330a942d6431389920c4a1cac58118c90c2634e814e85130bec0f1425b98b2210c12d8399072a2074184882f060e2164252875118a20a241cdc3a51d5d0a262c5828910ad0c261cc8c591086125c24c8308873331644218e3309fd0e5e2ed8d2084b70c1c42c825b072e135c142439784b6316427f884284b7316442185ed04b621621cacc59108612842518309861221621c9c56707032e0442843718942207424b882f08aa0dc43688eaf073a39547564371823a0d261bc847c86130c243a8433d844a07da19bc21f04461682186c45319f212bc160c1091cf90a1e42b802d0ad20a1a156c3a516510aae1118cf285333a941414297874a351214ac4cf085d0a4e2c38600851f176c6c14289805a169a143ced110950a165428dd110a1096e24b84a50ecd04ae2ee812a84a3161415d8d648473354c224423589e2303a116c52504c10886268847881d303a40ee421988aa32dc23c805107120d241a1848f05d62a4a10ac2d91969078e0ce8d0a83c313bc56241df9c1614ba0e3ce8111d60d7448d41b98b6616bc30041ad8ba60b7416d8d2d1b0906ae5fe8c98835313a42ce8604834f0dcc781419d8c260cdc19a8cf10c0d060617e8cfc82e3302c6bd416f84362df20abc2471c8104ee07d8c74800b0014354813b0ada159c4c2413b8d5204ec4c6414189c2303a09dc5290d523732096c72f0a7104ae30d8cce825316041058c28824f183c15b8f22824b3b2c6f3872f1a5a32b2059c51d104502c62ef811112be02cc1118e7b11de02c42538eb3070102c608885df12be02cc5c080b11c3e29c44ae4111816619da081c2bd04790406099822305fe0bda07fc56d0bd503f625385ea81e7161c14140b381e602cc2c98c41016102ce2ef80b281e7177c07980b10b2602ca079c5df0ad215bc0598c5911de3ba44ae40cd89d6223a059cc5912bd02c662c8960815f13e471640a788222e3a052cf2f1e65028e2fb833480e33afc249406b836e060a02dc2d919b501163bb8779092e1dea016c8510ac6215a011c37115a1004e1bb847d0ba23612008c5850a75003e1ab81f919d500362c3814e801317e40cb4007853a16e2002c649151e192c48b4003801203f45528007000a2a5c0528a53001a2a6c0a08003019a003c54e8bad0c5a1934057812a801f001c14482351545003600180e900132a8c2db8007800e002454f80b1000a2a5c00180cd014a385c52940098162001454b8003019a02945298d55153a03ac54d814100d5001e5538003000e03b45514007800e00240028a970006029452980eb15360cac5ef4007800a2a5c0d48003019a029452980590d36196c0028a970352000c0528a5301d603b454d8aa306562f02002c00301da2abc0528a53000a0f045594005814a294c5518ee7153e001432e8007155612245588aaf154602945298003019a03ac54d814d034213f40e3832b154d001e5518ee7153e0a24003862d0d1e2e8468a8f27042e004c1cb4007814a294c5518ee7153e000c06680b7001a26c40038ab1090a2abc1db80a300de2a7401a802303d219d455440078512000c2058007034203ac54d4007800603340d34003800e000c55580670022029c54f8289014a294c76c8059008a104c0078ab30196) (q (ReplayFast.packedGroup 6 0x1a1c69781e708e32fc430343fd813a396c0ca83cd1c190cd673484fe85af05b41228bd683bf0054016886903be21c2155c015086e00b20efc865086e219c0eb87fa805b35d401640bf83fe077a016c02d017e23ac47288ed0556204a16ac2bb0d0d0aae2b484111e1e1f2205fc02d017e001468582fb0b2e12241554289802e0a220cec8690ad221ba05fc02d017e067441084110fa2370448a419d802e00b405f82d511ee207c685819d05fa2f6c3b942d58c2631442c585a9054a354419a82fd0187238c53840bf805a24246208c50805b005401688eb11ca23b447480bf0f92386c40940bf91da15a42c3881314e22b1c59688e700ea088c0c48eb311c500b601688f111ee23e42b48359102900b6016801505ae02fc331800505aa030c48b83fd0fa20a9c53781ff10410ff6111845309d20ff42768677120639d4604877487fb005c2ce859f0ca214ac2388109021a334c0e48774818715a427481d718b2240205fc015005a0b5c1fe89151a32350c1ab80bf104237043e880c30a8311ac17340c39042114c2378d0f0212030c3ba81d519a513962c3809d05010ff600a802d05ae0ff4450889f100237043e185870966162c33b812a89673c642d443fd87fa17ac62c8b9487fb00b400a82d706b20ff42fb8587192224943d643fd86b20ff4538867715c50ff61ac858b124a16a415280130c321eb21acc359072f2fdc2f34359965a11ac53842d79216242416b800504460d6427688190fae30243b74359802e088c2ce859f10320b4c3eb865105ce1dbc0fc810905fe072411d823f19a6039416742d78b4e242c2c583fd0bd500b600a886910de21c442e886d0ad20b5c2c387bd005a249216bc56910ba0b5c016c58b00590b5e68c81f9116a24942d482451b2e1ef216ac8a10ad2228a095c89b14e1030e0fc882103fe1f4472d868701da352205fc2d3104100b60618a70802b00542f6812a802b04ac01688d111a621845c088df08a6235c37b86f511b2145c2af85df11b634646a18d29017e0e5c01f835905ae0b542c580150966152c34b8d7a84432e7c13f402d825600b447888e111f22f2c47a8d430abe23cc6db8e5911dd00b6110812b0bc600b4187c8ed158e2e04473402d805a2a1426b845316922a1426b8915044e36dc47f402d88a619fc0168915122214641e9857b17162d0418785410b9100b6272802c8cff0d846a18d331219186e1e98b8a8bc7088409588e51216114c48383d316822d2426b8a85120a177c28d8bed14ed0ff6582867711f50886434887110ca218c1b0886d07a6361c1108b8a825735d409588df11ba236c46888d714f215a45f3858b0cee31fc73f43978a3202fc2e4858b061e22d2095c12b11c223a447283d31716162c33b844482570e5c1fe812b11ee244c48b84e58a320f4c229836108da350c5a08c850bc62fb2095c3fd06c204ac47c8a7911e904ae1fe836102563894331412b86c2350c095891487fb241c48588f107a6114c5a08b4902da135c44788fb092e2d5428283e9021206ec044818e872f21b4434886f10e215a471542218b16030a095cd3b1a45030e33b8a66818317e45b840bf8a1219dc46a40b78d9e3812033c5d51c0901964768c9b1215018e6e387cc80c33a9c0cb403d8ed6239c6ef8862806f0dac1104017802e01940318cf2803f186c1cb401780ce0194031803d0d0a04ac34986b91aea1ccc00b849f09c9005e6ba8017003e06ec2678a8c803f35d400b83fd1aea005c0338061006e1bf41e587310d261ae406080b700ca018c00f8aff14ba27c4344872706ee337c2678c2f047a161416740178e66018403380370dfa0f2c39886930d7219fc06180bf016e005c0ee844b037a12941b98aff0d121c9a342c12b0d2600dc33f8d731aea1bf435c8733087a1cf400b44e59afe1c22095cd7909ca04ac34980370cfe030405b806300c21c0435e872b0d2a1a140de8017087a0b3c3628a608d2b018429f80650d2a08f40fc86d50ca235bc36e4695854a0afc39a86890b591a16395851700c219fc0328685188a08f2342c72b00c2019c01b870107960d5c6d244e5818602dc03380610d0a0f2c1b986950896139467146958d0a019c03083cb06ee04ac21e85ed017e1a4c05b81dd002e19fc03380650d7a1c3c0de84990d351a160958d7919dd04ae2ef8ac702562eac34a412b958e177c349806700c217a409583cb0d0a10f400b84a50d6a0ddc357412b8bbe17a434986ab0d4a127c09584f10df104ae6c486f902561a963498037017e02dc0338065002e1bec0ee84a50d372bdc57d854715fd1a56349803700ce018435d86ff0e520f2c1bb8cbf0e191a4e17f8d6a8d1b163400946898ad215743994687813a03ca342c497087a005a33fc687002e1b8434286ef1ae61bb403380610bda1bc42ef83cb158e1ba41bb867e8d0f1b84342843d0ddd1a166718d750de21a142728687002d1a162b186850dd91a1e6bf8c7f0dc51a1603380650ad235b4374467f99821b8a33ec051162519e6481856b130519ce2148bf4820b041406e46718b1a169a337c5dd1d1211d4143466d8756123a335c2dd1d5906ae0d58ed48cd317ec2fa85ba8ccf2f7413e46639312262c67b89928cbb187c289465b8c623a3a32cc983172a251a32bc18f029e060a1c3c38b070e160c6ca465592be361c4a146538102) (ReplayFast.packedGroup 6 0x8f210ac1f90cea0a1c739847d116101762b784f700ba32343a6405d8ade04ac1d182231b220e9473d85d10b3e02bc065807b042a017411e421583f22cf20c2c289030a158c17f8215118a1cf43ce421585b215bc111812b0746335465881730386085227bc5e1092e13dc25287810dab134c30d8d90842b053c76b817709fa032c081c07b020506162b18dcb1092231410a879d094a06f465887d71296134c22a818508f5186e1428cb68b3b0bec6e542f18d220bc21d1c3a30b3a3012280c8fb0ade25da274c8a505cd0cd622f86ca847702743cb41b98576015e30f8bd2802b04ac2f680570256314430780150bba134c0dc8bd480af08ec02b890b0256183c303858b09d2245211dc057121604ac00a882110e21b7419a41df872a053a02bc057047604ac00a81df0c362b1c2808b810f9e07fc17282d11d59186e3078581199a18fc5638b8111e6236476a858b0c36243211dcc590476053c095860f002a1604666863f11e2235c5c08ed5120a241c2c58a34847708ec09586e1158e1b54280865103fe2e043e746e1802a04ac36ec60f07291b565c0886a8a032e0440d423b8476206443482d302560054173810917023b546618c371d5d08ee09580570ede077e5638b810ee1015e62c80150256183c1ca84d30272015c27b8455047612940ef4057802a04ac30783950daa36bc307839509a6115428086dd073e20846a580568a031f0c1cf880080af183c1ca84d30dba0e7c40b87fb037a140426b80568dbb15643e646d58256183c44e855911f50bf656f860683c70bf40f146b588aa1b2a337c4ed08f513de4858d0311f513a66d688b4857b0abc15e80ca889f13dc065406180c206521fecf0b030504ae144812a86b30d5c661412b825636bc095801509a632c466a817704aa0d6465b8455023e11e41b5802a86b304ac16c801509a6177465b845504320bcc08f847907fe3b7212dc109058d04ae6ba8c59002a0ff412d812b06b213a416984d311590d6600a8b7311f622743b781bd11f6242c681844e84b700545b9801508aa00545cb810906b2005462c866f0bd61ad4252825b0e851ad612d88168cdf0054269890b061e20621fec01509a6177465b84550916047c23c83430d260dc46ae860a86b321c45ec8820861f37f459642c799a6375c343423b90420e7c3e84227968e182a0cec23f033a08ea0ebc23f0476011c0cec0e500fd04ae0ce8870802b0a2400a403d858e1ad200acd75002a2394187803c802b075c095803d002a089c1ac83fc802f005c3374649802e1922368c0171621192e00b864a8ce7005c3394645802e19122d9c0170b650a1e00b828689fb005c27e411d802e0472283c0170a0d137600b84dc850b005c14241e3802e078a367c017182104b600b812c835b005c0d6413b802e04ea2d8c0170b611b2e00b880e8357005c0d54675802e19d202ec01700b91b1600b8ea08d7b005c65446bb802e3a6a35cc0170e5d1ad600b8c1281b7005c06d46af802e3bf2355c0171e011aa600b8e4c82cb005c0b242b1802e0ac2353c0171d911a9600b8d9a8d37005c76d4695802e3262092c0170249072600b81c88d27005c7454691802e3952344c01718f51a1600b8da08cff005c71a4595802e16522dac0170b69198e00b8d2c8cb7005c34845e3802e325a2a5c01716c5142600b8c248197005c065442b802e10aa015c017005513b600b8b3e87fb0ff400a806511be32cc2f143fd89da125c0efcac703bd089e095803d002a089c1ac801500ca361c65988f8844f00f4095822686b3005c61a81630c1e0c242e7817317e9089e00a82271966352c58c84d719622e040b68b7711e5089e47d822709ae2c620efcb8111f9075e2f6803c838f133c6da412b807a030e3078c56807b04ac62c8d75002a239447680c302720c2c563803c818723ac06188ec825735d400a8cb30256135432d812b09aa133c2848359025613542848015196629c40e38d8711ed04ae62c83fd03ae228409588a283af0ff462c80150a96075c48b890303be238c237c2d91d59077e00a8cb311f2114c0ef882083af0ff462c835907fa31640eb43fd98b200542a58cb309da23c422980151b0e11bc1ab810907fa053a2a5cc59002a32cc284854b0cb7237c03285e391f20f9c1e989148a97075c1accb950ad20d6457141d7802a32cc538890111ee075c40f4509802a32cc46b88f108a625fc48341df88de04242f187190fa1005600a81df08ba13bc7328a85071f0e3c24542ab88ba13bc6c08e6483bf35d400a81df0a960aac28446198b0e2d92284c4ef098e117425c85091229178e6508cd28b2f05b44ef42ab802a13bc15580150a96131c0ef845d0972244c284c3cd1d0a2e2a155c2ab002a142453881de8a97077c00a854b11d623b42b484df0a1217aa2a5c1df0556152c48b81c7172a37ea2a5c0150a96237c03283e7079a39922a5ca710a13078447142ab89be00520efc8e5002a242c40c87d703c21dba031c36117ee1422016c4ef1a15005600a85ed005900560168015061e239202bca8500ae1f3c486858b0d45005600a82ab00c623c447c88150f9637244774063805a077c00a82ab00c62b8c32d862b09db2c1447d406389da018c41083358c561f42031cd4b066a075c0314335902e0cd440d44ed921637445c08904802b00b400a860f057e))))) (q (q (q (ReplayFast.packedGroup 6 0x594175837702d10bae0b2805d025a04ac1c3416580ba119c096412b88aa176c28e83711d1a04aa097c02b0d72349a096c12d02ca01741d582eb18b204bc1ef816906ae17a42ef8dfb10590eae0b282eb070f04b423c416585d6017409685e10afa183c5fe8163186a1bec0b280cb0882148c1a3835707562b8c24584d709de13fc41a42eb80ba176c28e82231c3e3b447468d91070d06b624282f8825b0174096870d00ba04b462c847f06f60da434881ad0bb604d409286b90bee175c2428608835b017409682eb035a316423f837b06d21a4422d82f90bee049426e860b08422c6a26ec05d025a0bac0d68c5908fe0d5c09783df09ae13bc2f485df09fe195223fc12d00ba06b4175816887bf02942b1870082d305a409a81250bee160c103c59505f905a60b4820f040e2f342e984dd0d2237fc2fb839d0c120d541cac4ef07bd05a629c853d0ba617dc22d412f85fe04cc097837b06d21b12097c1331c7a01f417f81691a4a03ac097844a835b06b409640af97fa058c61a80ae85d70e54096c05d08fe04b422a82eb08c70e0c1b7869115263b1435c445b85f2087c17e42eb80ba04b438c85ff08b504b662c812d06ae017423f85db05d6118c10782070a66191434883430de9118e1ab805d0cea1c3c29b851f08c51c3e1ab85f707561bd652a86f488c701741a384630dea13bc38485f90e1d19d61b6872504350e3e10f8b588437160c10d42eb825a11fc02e85db0afa2ff40b18c350df6379c36780cb16d2039c1c787290cea0bbc17582408e53321c176823c825b11fc0968727804e1c962308ec4825b316438c828900ba16142c185ff0bee11fc2f0812d0dda1c9429c88e30ba2118c0e58709026e1c9c52f412d80ba176c00e851f1a4e1fbc096472580ba1bb43924727821238bc0a783fc8e1f1c3c245472580ba14e423f813303951c6602e85350a7a147c376847f0ba23b12387cd5d0c09148e4ab8d851ca6174c35c84eb826a2f3223fc05d0bb6147474684eb08aa0dc4095c4ed1c0e04ac23f44ed86de13b2275c05d0bb6147474682231c3e3b441c3c5230dda381c1c38289000e13aa384c4ef18e1159e1bb870888f311e42b18e3888f3207c2b3885288b7172422d84788e1b0ddc6628b0f0b911c265ae85c908b7116422d86ec825f0bfc2c18dff024a04bc75a47018f32251c25287868deb1bd42b1856f11fa23cc38088e68deb1bd447b890111d61c06229849708d91bd62b3897b12a625ac2508d868ddb083c103802a8cb3118409a848e8c9703ec75145c98a7214f42e88e028b2b02ec064844a88ff176c29a85ff08fd13b628e838309d914062508658888701f417f8242835b01742be8125026a118424781ad179a0f0c29e43959dd2017208dc37702350e3e2be83470396123c6c283430afa36146268536828f29fc567814715f1086e29e836d0b29072e28f855080bb072c061805c82cb110c0b241cb8c96017430781cb0436134c1ca81df071e25cc4ba883f110a146c16985df0b920b9c2288dd8871f157c42087ed0c56221a10dc05d03961bd402e81cb0c96157c4a1821b002a058c37d8701124602946518dd4843715b458441cb80ba0e3c0e5860f072a134c2ee8bfd02c611545b98c610d9e1ac41b38c390d26086c28041cb83960e3c02e81630e021bb46e8864b039601744a585e10d160e3c0b187010f3a370c42441cb8abe0e3c02e864b02c61c040e580a50c96157c02e860f0e1215643a747098abe156459e87830a5637ea0e5c05d071e058c380864b0abe1bec0e588b31152125c3b2836108e60434405470185fe01f457581c91dd50e3e0e5864b002a15b42b388c5071e2dcc710879c871f192c00a856d00ba159c4a580150df624a46e789651cca13bc22e838e8dff162c6a746fd8b163b5237ac64b12e6159c00a85df0dea1e4c62f85e88df715fc09386f997fa19ca37bcb6f1d191bd617f807d15d61bc65fe86e08ddb317c37646ef8f261bb624b87808dd30d9c34941cb8ec201720bac1cb099205d469c423588ba08d2371c6b1005513b62ee84ed0d751b8621680ae8903095413e43e187c20dd404d8bfa823b1344240847b08f20dac08e448189a21164276811d06fe120230dc4d30c351ac6782847a8c972e0402e440988120e242784501969e08f223fc28708fd13ae0298e5c815f1104065405d98b202bc02e85e1000a157c2b4897b09d6254c5b987a5094a134c65b810914be3822275c5690abe25ec24b85690abe13ac3d28dc31c1113ae6cc8166815f02bc02e856d002902be6c885d104460e945358e7b1e4a3b1c1d1859f015e1b2c0658077079603b427544f7826a192a02ecc5900b913ae029823c87370b74760421589d610aa02ec05d12ee14042b18973044620fc6c886d50ba6250460487d70f25017602e884d0bc20854002839b0f4212946e1894d09a61e121cdc05d0736125c5b9894c873701745b981671b32253210ac05d042a125c25084f7129a0e6c484421580ba2134144805d118e04043d08dc3129a1b547108908830b0954724412b8446148a02ec289030a158c02e86b1109204ac3ce8bd90212043413c894a82571784002856316e6059c68b894a80bb15bc111812b0746040402e88090ec636441d28e7b0ba2174c2cf80af01960be403d8d910a4a174c2e88f250386088c09a821501da) (q (ReplayFast.packedGroup 6 0x3dc77b438f80ba0e3a3b2c0530ec91f261ac8396871f11541c78d608d53350c68c835703f21aa2207c6ad03f23a54207858b0fc51ef62b985aa88d3163423447b599d234023d6cdb904d91e2e3a082470eb5197611182f889b707cc27244c389b6130c32e476f806231f20d7c197035e065204fc1a7013d1d5e15d820d0d0d1bf679887408ddf08a413f46c58d8a161413046e99bc600ac108821a8d8b161429082090a7506be0d780e88d3b262c3c08d308c8b38944b64539848e1bf42bb45378a6a14dc02986448367175416d86b1096d01c609b81b300e1148e25b8349823e0d22167c85b0aba2152014c029005508fe3e484a51c85084e2f08ae3183e11fa027c04f042504ee099816702260464015813b073a123a0b7c2db02dd037e11f8243043e0b3c5ac80de89db117c015439b84aa00821bcc2230736070c27e82cc812f173c34e4061812e018202ac097041601dc1bc811f00a912de37480da87c3027426a8cd307c2064a23ac177063d102e5f1840a88932b045228a7e867300f419c43e181ee3a8a1e4cccb1d462fea1e2c6ef093e129441540458bc212dc02243058eae1dbc43c42c197b20b0418243a383fe09b21c7c357072d0dc63c58ee4867b088c29342cd84461ed20fac52503e9097e292833c806f116401b41f7803a0f820fac2df03ed05ae1ab84f0820b132c16640b3813e3b4404f80b30a3a176c7038e8d0fa503962ed84571bca0dc427640b3813e14746c881f481231f8477182231c3e08fc0728090813f027c583816b013e16140598125020a3c420b5c09f0166141c0bb8cb0820b04d47638e3d16be0f1427c810481470f24291409f816617240598c59013e017412f85eb0bce1e642ef847f165a042417f807d014605aa12fc0af0167097c05984630f5902ce12f85e118b2199c05988e284bf07d42698c6108c607d662c85e103ea199c4718133039614e20facc59029e178402e8e6104be17ac3188b9914ce238c12382ff1615041615e852281671f2c78840a380fa110c1c7823e813f1124051851d1c0e02cc6ca8f111aa2053c2ff85f706d214742ed81810d761a4423a810516da0e8c04f40dd8ba21b1423e40a388920bec0518b0704a2378c3de87cc81470bec22481f501460ad43f740a385f632bc0a78243170e028c03b8537024a3ad401380f5036a03723f7c61305f9016e0da805a8fdb17dc09244498bc2199c0f1844911c6134c6308cb7022e1f4a224c057197a112219bc3371ca11126224829488c7115423147d387061f3e1b7870c80c3134c00c811f00c11126076844882c304cc0b0433d85b60cf23e6cbdd1d523c423e5c13303951f265b98e450e951f0e3098c648f7b0dec1b48e488f6f06ec04480088f5b134c00886c516491e86072828285eb2114250881e826304c417a43a9875231520dbc1b70195106e05c841a8f331e642f5477987fe1de23ccc33301491e5e43a83d311051e4e06282fc8f0f164c45347858f220f4c3bd4783882e10543024781925a25a41e9898a8ef307a46334777848e1dce64885768eaf12943ab47718b0212023b7c49f0eb11dae493891d09321dea3b3c94906c2249a04ac35f012916e626a85b88e4b15ac3924765809a09823a3c2530d1110066ab84008857138c21545c986ee1722032c74700c9060e0c1898a8ec7253c24c89788ebf1fdc6a187f28ebb1e2c1ff8526875f0f2c1d780148ea3132c5ae86b118651ca648a88df07a623e20c1c891048e1fca04fc061013e02e40c144b392b21ca443d44698aba12ca04ac47308d211b2048c29d059d01e603c809101291d1e3a3894f06b60d7c496474786ba0d7c48e473d8aba1eaa397c72f0ade15b43d04735971637e42ba44af895e1eaa399c3610f110d3e1a7848e881313c41a184088e3f00cc0b84449882a11221d7cd9d0e3e2a241d74335963a0cd401547319c2a1f9424e87408e5f1eac2b587a28e5701441c54621882618821d7c71f075d1ca612387e48e4b0d7c38cc46d0b8614b2280cb950a0223aa387c4c9051d1c3635c869115251c262788b9118d505a62c082bf044605a4141465b86ae0fb218bc4c70e1107262c2816317fa30d424082110412176c32d81c901963084049851f1a4e063c18b827e8903196c5f980ca805300a415f84fd0b02120237ac14f10f11bbe3a384970e950fee26a83fa8d97147454946c5823e045c35c46af87321a1a227c4f9089d1a6e064869a839714740e5464b81561aba23ac4750c9510be2648cc883d703ac2174027804e07aa095c51f0255194e04186528d6b00cc5e146af81522e4a0e2c0d9038918c63188e8e87eb0fd410146a989ca37d472d46319d2218c425087dc8cff19fc24f849b0eb919fe3af84a711310abe2c1853684c30a0c14082af04c119d6028838c8a03178428043a388ba1b2a03dc3a5079601ec1d1844a8ccf01742f5465580ba179a082c5ff0bae3a2408241f7843a07da0bac0b902e907de12a81f68c7f211424b88308bd30ddc58345b1874a1aba2b1c177005504a604b81288a47199c11e417d804e0064354867f04a605f406544dd8d2a3b52242c0a50abe11e223fcdbd105911e662f86ee87bf15f42ed8ca68757161c31f43878a3a3802175c5dd0d6905a66af823c82cb18a4758412d8b62155202dc05b05f104ae1b68dfe80bb01740968c590256) (ReplayFast.packedGroup 6 0x1f5c3ac816701f90896084827881ff2cb43fe40fd81fe03f4112888d14ce2cf43fe42258ffa03f407f8091060639cc3ac40fd81fa219c0fc8483111608942b78565111a221c5368d94890707e407f80fd0fc2221c2f6888d14ce3742112c1f91116089444380fd055e3654536888c844b19c444440ff9aea223433380ff023b35d444640ff90ce129c3ac80fd1be602cc0fc813303962a4c70e87fc81fb12746ba888d01fa1d6407f8a67023a134416d84830266089417c40ff910a35d444680ff10cd03f64428d75111a219c2b680fc893b127444685ed088912764338873110a0d742b6839689031fdc2c687f88767290c1d98a3a87f71d043dd810d0fc90fde02e8f2a852f0174004423f8d1a216a10dc21b052e1d3210dc3f7047e1d4c5c0874f04360ccc3aa43f787f6086e10d823f87ee316411f8439878a199a1fdc05d0ea90a5e14b83f79aea1d5214bc5e1052d0f8e2668292852f1d541f1874f052e164c3a9858b00ba169a14bc67700ba004c3a585e70bd616fc25083c50e860a5c6278b1709ae1d145a4874887c72b1c3aa423f847e134c39f8742847f0eb47118c59047d0ea629e85350a3e1bb21d1c7850f510e863c8893f093a23e21b9c4cb0a250c7e3cb8894806f00dc371409b85063bbc04d82550055019e033831e85eb357c3e5401798b2017400b863f0bd50b3e24b8666802f017400b884516e62b543a94017802e21342788357002601746a1401785ea0b3c059851d09e232e41b7801685eb214c2ef82f50ace37b440f42f58bc2214c2ef81010bcd0b3e17a82cf0ccd0bd662c8844859f13ec62782f4843717b43a9418589aa02740c284e482030e841674091812218345b88091929201744a2809110f232c466a816d048a179c2f585bd0b7e177c2bb858b0436182c68489368123252402e85e70bbe250c2f580911cf604044714091928a252402e80910fba162c41585e70bd619442de85df03f215dc2ba8943048a164c10d8947126e16a41e982a517c2246214ec4a3016502464a2837312920a744a3805d012222bc2f385bd0b823144415858b05ca15dc13285a886e7024418388ae853b02443b088ae8123251414e809106e6252402e85e70b7a14e21b9c5ed01230a74123832904c6251c153836d12920c044158651074639040fc89410122250a1b6c2a700ba16b214ec2630de9070601284f6827f02ec14e813e81b303640e0406d806a01b2021c0f500860544090423984723cdc3d142398abe1cf200fc50f0a22142c278845507ee1a6c2458239003e1d421acc701095d0c4e1a186908613153431e42d793ae180210dc5e103c2074405241eb80ba3c3a0e8c1e1162e238a0c2c2d7032904f609e83a8825704ac11d8cd301ee083410d412b8256061404e84d50b0a08346f186e904c2044c69f418586da147c77d412b825616142ed8b5682570fec3ab8e71030a04ac0e8418581d606120e8c6e90eae39c41f1875703d62b2a0c2ce5b06e6113205ec10906b214c2004c0091126061414488cb017a26443fa82a70612261c42a8dbb074607261228dc4830b02f418489870012224c0e481d1131e14641ab8d430a6200140fc837506ca061427241d1931e24c40e4835710aa00240e88892839321540048893039224c4189898f03a30fb41f3808907a607444b68955085e042457241c990aa10e40e489548873353472d43138612261c709864e8613316421c893106260024449814f061209144c78481196625b2240c3d31c4a139c2bd4439862600241078892862700244498c590fc50c260048cd5112507460048893079a0f4c401896c839331644be8009112639d423787a6817b31644be80091126183c42a81df12aa02f44c385db0afa38446b8893112da053c6e78e7512221e9c2838113039102f6004889303a205cc62c860f03be25544c7814f0b0210e435e80bd0dc2120448881f915f9074662c80091126183c0ef85cf061224c4327898f062619120dec255084d01061e98d5a8013010442a82d30512232c004865105ce07e412d400998b216642ca8008818f182430384d70b16140c19585aa801316644c889310082263c42a82d305ce0424063865103f20bf42fb85f903a2032c4008009032202240b683e917ae15cc12281bc900325f40dd850309ae1fbe20b860a83a317e42fb809303a232ea063c0c5018e1e4c2d085f91cce182a2ccc04110aa30d432881f91daa16645fe87708cd719440fc832d18920a941228eec837b010442a80df8ca207e467d827c8083215402089871b761942020cc590fea21541698289119625f4335865105ce07e408487ef132211944a881bb037a162c3d3860705fe17e4004804101bd1fbe56687ef131d19ae3fa866b13221fd440088548cd70a244be8855119619440fc8465037a1e9c335821a9003263c3fdc65103f22b343f7c5150a710b3e167884e8d73177c32a409981321ae211fc5e1047d190e2ed86131c1d08fe11f8ae2825f190c40f812f10de128c6ba8917002a0abc199890e825f00546ba8917025e02cc107c18d19623354659817701321ae412a814e825f33540f38cb102ee0b6400a820f0bb604ba3f1c20d029d1ae62c186b91cae39223e6cb3b0bcd190e6ba805d122d156624c8558855f14740d4c2af016503360d480cd0c86032a108c211041200aa3e5c1970326))) (q (ReplayFast.packedGroup 6 0xb640a3805d0bc217ac2f385df0e2a316436581ad1135075e0a3805d0bd6316400e86e7092e1b920c3c01d0e15051e6ba81870d8e051c0eb86f30102021464a8737197a1cb413886d6830f051c26f8d750e3635d40f441479aea061c38d81470d8e07a604180871906007438841879aea061a0a3cd750dae051c131814e83bb020c04286d917ae1b220ebc1d7060e1c6c3098083010e230425841d7860e061e36b8cb3028f29ec36f412d86ae0d8470987da818307ac02e80c081d3169c06dce8709fd03062f580c1094a086c5638b7308fe04cc5b98b43042503060f5811c80e3238c0a340498b1604b201bcb23002d007e01586851e2d007600e807108aa134c6ed85dd003e07a401b877901b500de00e820b003e0a3c00f82ea803b2dcc038803708aa177400e8c4f018209e408484d3022e0d24709835706ce01240158c590dba0f740f98cd501d202240c38257001234cc3c083e71259061e02e892b02020b9c169831f07d503a666a828104f617dc3c983fd01d2064a060c01d003e2a4c18181f105762eba024c6d5003b012400e8cb9018213440b484448183115400e847a8093012422a801d188d012600e845508fa01c400f85dd0eba2a4a00ec071003e11542ee801d0b0e1604549804903de030429383ff09e21112060c223009301c400e8587023e17fc10c819c803b01c400f84550bba03040c3801b003a01241308deb0a4e07742a782f8830f01c400f84550bba2a4c0eb818703de0cf20c3c1d7003e2a4c0608355030e01c40ee82270a4e05a427886210479089e060801f1526075c292855083bb03046be41d7803e03042ee834e830f007c22a848f091a0d0c20f828515250306038801f08aa177409a8e1300a20ffc1c484db005501c62f485851d76007c549851f08aa3414393870c806f0304180801f0bba0d1c1ff8a93196e11543588117005607c4178401f806e007c16d811f01b500de661801f89a601c416d82dd003e00ac1b3836b06863abc6af87d308aa123c10c82ef048209dc0eb401f803e0b6422a803709c61c2456d403780e20b6c16e802b030e00dc1b38444830f0b6c16c83db0b020b7401b84fd057e0d9c0c3403788aa134401b4187880e09fa00fc01f00e3115426986b0803f17740388187099606cc00f8600830f01c40c381dd0b020b6c2ff85b3075636320eec07118c9061e15d8bd500e3115403884f10a1a0c4c24540718d2217742fc85f716ca17e416d85b306f617dc16c839500e2062c0ee80c5026e11dc37782f680e317e416d85b306f617dc16c8455069a0da4038818703bb077407480bb044d0e562fc82db0b6617dc16c845507290dee16e82db06f600aa1cac2610316061c1a6836886f70b6c2fc830305ba39e41b587d304310da67278e2d1c5d0d566af87a100fd0d1e0608c60866b36cc17443058ca2086a147c1350cb90a1e39782cc841315f41048d8512ae0ea42e984ea84132e0422f8209035a2e042be86fb0c1e0d1c336420982c62ff4367857d0df6183c5998e650356038410480eb026604d43e98ea30cad08262ed8f15051e082468d85330a6e0b64238422788ee09fa103c51d0f0d06b611381ad0a7a17dc0d38e0712ae081a12bc05d165a17ac10d84a50239089e0d685db044e17442e9851d0a3e02bc12b8c61198a17e4143813508b5095e12b81ad1aea0a240fc8b07060a086c08e80170872204473787ba860b053c17e8651060a2cf217ece9d0ca239cc3ad4257844e174c0998bcc844f06b4113839d06aa14d42fb8583072a1822113c5db090506b624381ad06f60da43488663026a118417c848d043e113a0d6c02504ae141c2ed837b06d21a4429085d71d722f740d6822684af0cd40578cd5004a095c3f682fc87370e6c0a74487866a02bc2ed80bb05fa17dc0928e8d026a121a19ac37b06d21a442ed83a50a3a1ee419a404591c62c5c3c88789074a1ea402284f9026e1242022c45311c60e940228e7b1b22180c593404591c6182476684d716921a2402244ed9da613b4247452f939e18021c5c6510a1d03ce1c2838b009a03ca291c21b17b2143a035c06b0921144e13d8bdd04791446044865a844b08e4080810d044a0fda11cc2390f4a1e740e7c5690011019e0bd80668263073c098450f9aea0c3e3ad821b00ba17ac62c830509a60c3a231c1f900ba1f321dec32d0ca20a940fc8edf04f90b366ba821b0eea017400a85eb0f9a2cb40fc81090166331c321812b11c619fc39c8cbd025e185c1b687748383133c14740d9833e036200cc0190381081617f82cc80db0ef4036409f855e027a0b7c2ff02dd07d610281f4802f005c42d445f86ee118a1a7c45f069d0116022876a89ef317c3b144cd875a1cc2257c5630635129e5978008893b228c15387d089073a343764325841a04ac059411d9aea120c4208013095e211424e8325108e017408e84cc893b12743cf8d3b095e2114253883f064a14bc273c1f90d5d1336768883e895f120c5c08840894f120c4208ed10649120e241849d80ba1e7a241cd750666211a192c79f064a1ae4420432597021ecc009805d029e03f412388450bce0db42de88070c261dca08ec5a71aea2094423858d1082162c28c8483023a0e942ee83250605120e6a0881686071154291411d9c56024207fcc910d4503f608e805d01fe1ff411281090122) (q (ReplayFast.packedGroup 6 0x143c3c5879b17ae00641e6816d008a1354680879100af12ac28140458436012c3d4800f029e143c3c58bd702da00641e687950745003e02d876900320f34007812b07461324128824500d5003e02b809d09aa00641e68c6f07c206ec1ab804b0f36003c3d487a30a3214b428280450471015e00787ab0f46098c02d8019079a1e243d4821b0ef60e8c1b084c900ae01ae03580b7061d01ae00c83cd0f6a086a02bc519079a09142b980670a1e092429883ed04022b4c2d5400f8f46016c3b482c300320f343c487a9081e1dec26a809d0d0e003c6374019810a01ac3d58019048a1e243d4805700b61da416185810c3a012c3cd870f02561e443bd8dcf0eea110428380250b7610b40be8bf080d7006412280850f523214720806b0f45006602d8769010a1e2404381f901421e8c15d8be104f600643bd40a180b61da41288084810f0214043805b04a21da2043c05b0ed202143d182bb0f521e243568d2f0ef5021602587a9010a053c3c540858f52012c3c48085010e1bf42bd85c30a36002470380451051021e10d80ab07150216025814f03f2021202bcc850f45012e025805b0ed2187c26781db00ae021c38780270e8205d405084570846016c19c87688143086c3d48e2902da05ec718850e812f381c00440878f22021c3c4804b00b61da43bd87a9052a135c66e408780960e8c3bd80a109e1015e043816b010e016c3b487a90436025c22b8423028202a40b6817b0a1e38c43a082b100ad02a656c809780b61da40ed84cf00961dec1d18097032602241f54097810e016c3b481db02da012c1d1879100b61da430f84b109ae0dca043c08702121e8c025877b0f120d8404b804b010e332c53e8c6a812f2c7c3c840878f52016c3b481db099e012c3bd819102da021c00e8789012e398c3c8409780b61da40ed84c2810f016c3b484cf03b606440b68eb101121ea43d1804b0ef6086c3a08e31061e35dc1d183eb02ca330c399404b8096016c3b4821b05aa1d0404387a3084e02a2043c05b0ed2187c708404b80b61da402580870212025c04e8eb0812f025c3d187a903f233ac1ab877b0d5a13c43c4404b83f2086c17480970e821e8c02d87690436042475880a9084e012a04bc1f904360e2c04b80ab80b636c43b440978bb6016c3b485851a8d021e0fc82e90435020e02d82890ed1016e04387ab0c1e086c3d480ad0f46020c055832900b61464354809d09aa021c3d58581012e10cc21d8429059a158400482bf02d2007414c8bcd162a308a041c0870f56020c21b877a81071ea405687a30156020c3c883d3003a1e241b083e6815b021c00587aa815702ac04180ad0ef61ea43a080870f561e4410d814f197a1e8c37e85191b460ba429881050f1102ae04180ad07461ea404387ab0436143c3c580ab0ca229dc3d181f90fc20022056c7a90e82021c3d5821b0afe02b43d185db1d561fec28740ad884e02ae3a0821b015318ac28740878f52021c05580a90e821bf41538a6f084e0c3a055c0870f461ea4041821b0652016c1d18d5a8153086c05481090156143c32881f9058d02ae04387a30f52161c234800903ea02a408485190b461aa416382870416070c72440a98106086c2c3852305d20b9c0fc82d10636135404e82c702ee00741e44087810e04ac04387a901060e8c053cd3100d5021e3d480830e820a9c043850f0f1629bc05383a31c8215e42018008810f1d04153821b010e1dec05381c904d9029e2c187a903f236540d38009059a16342b28924810f1d043d480830f220f4c6988009010e07e470380a186ae0f9a043c21b03922cda042c3050a1d020e0418cb3061d020e18580830f46086c26482ab02561ea43c5859717ad020e26f821b065214a402d821b098e020c22b839f003a1d02041c529043632cc28782fd0a4607e437e808182120612035ced10011016e3bd87a30f52016c3c483610d5a2b940fc86fd02120f9c32383a30112132411a81af032e10bc6b3851280b71e8c3d48519003a1bf405e82e880330224323400198b2000402d80190e06051c02e80c10e421b0c031818680b70004645814700ba00040098f0f0d86051c02e800103ae34f40fc825b165900660a380190b7a195200cc087010a15ea005ccbd041100060a3805d0caa17ac2ef871518b2002c00082d91bbe051c00c81ad03b900663bf86cb1a69002e2f08b1703c207440728d348003051c32a85df0e2a000411181470caa177c0438085001606d40f585f5003224bc56e864b1601002e04180870102021455c80a715e100065ee80010016031402d400b836a2f7423b82f880032f7403581470caa177c38a80a104ba08b4000892f177a156a000c263001600040558083010e2bb457783f5042d02860a386550bbe1c5405080ad015202ac04180870192167c30581e915de192c56b81a509122bd2035c1470caa177c38a806b03ce2f745e88b9f17e209d406280c900b6194c0f4c92f17d2156a035c14700ba021c04281ef0bea07c40f48019836a006403541f1828e017457941ef828e017457981eb828e01740438085036a0ff476981e9925e2c320eec6b7094a1c720ebc1470caa07740eb8083010e16fc0f581e90d9907ae53d81470bbe1c540eb859d03ae16fc0ee8083010e1b6c0f4cd0b09ae12d20eec02d03af1b240eb86bf028e017478786eb03ba) (ReplayFast.packedGroup 6 0x58c5fe82c5012608843b840b78a2e146c4c540b5931a36cc66840b3912207fc3ff40b19ba603ca056c3ff080102ae28f8de30b0a084401587650a7901860308029815600a47708381041a094c20a87708157174c78940298bb6378c2c282d90a6e147c2e88493057e0834141804d005204d424640a58942125449f409f80ee35d445c4079833e0a2c06c865f013d01de62c807708aa2dcc5cb810904ad01de02e85eb0caa16f40528c5900f21dfc0d683a508f219642968357044616c403b83ca80f302940558ed10266029402e85eb18b219542e085bd016a178457180b100f1029662c80ad0caa177c2e085bd00ba17ac2f080a508fe1a2c27480b1802a02cc2508090815b0c94055cc59015a01742f585e1015602c431880b70e7502ae05680ab00ba17ac3808501016f04cc05acb43183d02c602e85eb0162030459c85e1113606b445f40ad80ba17ac32a85df015a3164052847f035a04cc0e587cd03f206a2056c6550bbe01742f585c10b7a31642f0868b08fe02b4059c5410a5902c60f18d51015601742f585e10e021dfc0d683c508f229d4208873a8157316402e85eb186a08245fe80ab0166024424d80b081672ff41048c3500ba17ac25080b18dc20052056c5e10d1603043ef40ab8c1e01742f585e108aa02ac2528b7303be2e5c1878ced043502ae10486550bbe0e3c5c08972815302a462c8091117220cc1318959029e21ec25982d30ca20c445ec81ff0212253c104895b192a11943db80c6815335443b0826312b6053c05489590c26098c43d84b301fe055c4a7800918a2323c6ca858b127e160c5a2891c815307e474e400180022fba04fc0010169021e000864080f700043134055810e28a2011c02300aa01ec6ba897080f7008c02a807b013e17b44b4883d0b021fac0ff857f124225bc054883d0b021fac0ff896f0bfe3782054c6ad127d027e011805500f6005409386f080f701ec6ba88f880f732f403d82070c1e17b400487eb12de146c3bb814f110501ee2be8063085a141c3708061017205f2031c60f0b360acc2dd40618afa0e040938bce80ab018403d80a9123e220402e80ab12ce027c02a806312c102ae14e883a815302a440a8015053a2192054c0a917021ae441c40a9815202ac43e82070d7221fa055c055015219440fc80b312ba01742f385eb0bbe125c4b289390c361e1a054c0a917022b1c43f40a980aa01740548f0f015a1b745c08bd9114a1e62054c5e7170216ba03dc0a9002a10cc058805d003a24f42f5849f092e1e3c0e3896080c30184055812b0156018403d8014815701840558015086602c602e809e81570184054c0a9025e2cd435c896a815310cc5c086b911e5018603080b6813f20ec3f48f0f12cd0186030809f18b20174054896712c2247c031c063003a24f2054ccd504a60b6458c8ee10dc1027e62c81ac80c304bc02dc00b0029008e04f805b064a027c02d802300ab044432a4023804600744ae82cf1271008e00a80a90046018402a8a71092e007443b40558ad22cb41cb810906ae01545388497094a11bc3be405599aa095426980550c9101ee66a825305b202aa030c5690161008e2b480b1015200542b48d3d03f201845388497094a2f640848ac7004624ec102877c80c315a42d18a71092e2f641cb8109158e0d5c3e4807b1275016e6ba805b18b2258c3098d0b0c0e135c2c58503037616ac15285e480b735d447c809f0152016c0308651018901864b780bd12d2018449f86ad12421944172888305a2094c055c1730d11018602a84b704aa02aa02dcd7512de02a447c80bd12d2146445e8717040207ec02d8245116a15ec030892107a2037c072c01d127d037e00085910b1e38ac1b085a515ca0fb419683310216067c068862280c325bc28c81f90b0e1aa404e82c709aa14ac1f9810915ca24fa02dcd75015223e405e896903f225bc45e8cd511060b4c173805b00121574338405b8212097c102805b021a24fc26980610cdd02f64b78ed10012390412280bd018b335444140bd9da200244b78e41048a16342c280de813f0a246d7809e816f01742f38111029d027e6ba80a9016e031404f87eb12d2220c45e81ff017903166ba80a9016e027c0628a7506da22ea062c7e70f7e15a405682d3072e0b9c2f5846b189e1f6a056c7d5025a0e5a04fc0ad013e02b43f58883117a0b4c2e4896f127e091c1738e41021a0024102805a815b07e405687eb110622f405ec2a714de25ba05bc0a910ca128c6ba88f9002a017419982af11e502b6231809e8157194444140a9851235d441e881500ba201405482a70f6201740558333107102ae02e80ab040a088c10d8103019a2b5408e40ab815620dc5638839038613f46c883a51d8d02ae106809e815335d440a883d0152177c41c8ee91cf620dc2c58b30815335d42f3883c81430284134826b142102864fa826713ed021e03a89ce810b06c4355406b86960d4c2ad404b9876337a022c23906b2121427b855d0011006620a81b6801f00643c487a900b61da400780450f56012c3bd83a309920f7c3d186fd0d59012e26a80450f56086c025800f029e016c3b483df0dfa0bf2022c00f0f52012c0a7878b0a1e086c00c83cd0f122f5c0b68e410012011426a8d010f2212ac03581bb032238a418680f501f6307c471406b8436012c3d4800f029e)))) (q (q (ReplayFast.packedGroup 6 0x18f45db8cd7049a26bc29f80fe80db00642ed85d900da0012060c99d0a562692050c007014226dc4d98265136902ee01a8007088500fe01a803e80df173478e4019803201b601a8007044608f2028c5fd0bea17ec00a80d901f6014402fc07505ad006600c805b8bea1822029c00701ae012c0c580751399013e205808e8097001c06b80cf136d00fe003823c8033105401a8007009600f451d89ad1442281406b801901d62d6c285844b075a0f94037862f0c76198404789c107e2292419f83630bfa17d42fd8a4d08d6062c16b4019800e28844d68035140a035c0258a3b007a27cc01f86350d02006411e403f80de01b40644019800e2884519832b0516173c52c867b0182285413189c1053e096407080190635000650189ab146229044f880d70516067c03780010c6a10342028681149e291c52c8a57142500f601e89a5007e2672025cb53006a001c4d68a21140a28cc52180d70066012c5ad854b0a160eb42ca806f07ca0fe431789c10c76023a025c9ad0066001c510828b13e6067c025840514920e445fc89c0809726b40038a2101ae016c0004035806a014c07d804f045617642e5855700ee00242ed85dd009602ec2a3805f148102ee01a804f0456172c02980fb0aae176c2ec804b0bba282c02fc2ff18b20112025c5f5009e00d411585cb00a603ec2ab85d900ee002402584170b42182415080bb06ae001c2ed85fb135a28845198a1500be112c1fc89c104fe099c3af405f949a001c51080d700a603ec52180691492101402f850b13e6053403c405b876e2932025ca0916fd00d601a82ff009d00d602785cb006a296c027805b006a037c2ec85dd0456017400480f70095037e2ed85d9020e0892042c5470011012e4e98547139500d6042805b01be013c00385db0bba26ac50f8a3701ae00d463c862f0c76042c4ea822b19be012c50580f504c6278404589bf03161a7c4f8410b8bb617641d28224810b016c06f804f079602145a585cf0bba08ac66f80f505f102162ee808501ef08ac66f80a781ea029a042c0f3029a052c0a289d1138a271c11589cb01ee176c2e785d90bba0e940228101039a00242188545125627645ec8361010a041618c889081ef0e9445b40f38bb617641d2823880b7037c1d6804f000e17f42fa85dd0bf603cc0e989ad1442293401a805b05ae1c4c316864d020a337c07a80f713c627940a28ba2820b001c510815313c608ac506815b0209041e2e58a5a81bf005406f89ad01b20322082c69f13e5037e06f801502070efc1dd89aa81bf00544d280d9146d01a62ed85dd068a0fbc1c6404f809e2684511805301be28ac07d8a2500d214fc2a18a2d082e03fe15185a080e700bc0b840699446014c07d8a250772001c50b80d70bfa176c2fa85dd0bf601a45bd8345144e1dbc126852f0d2e332c31b813900e501a60038a1701ae288c1f780691a0e289a07dc5db0bba0f0c61840df800e0902027c0df000e17f42ed85f50bb217742fd8a17134228b41468035048228ac0f285a5077e2f94131804f0a5e28a42358a1907ed037e06f835701e7176c1d740df800e1084120406994460fe44dc402d80d200b41d940d987820e9a064ca37018b0efc526403d806a00cc4fe402d805a068c4d3402d87620ee44d24007805a04dc00385cf0cb900b600385cb005a032409f402d800e088c00385cb0d42155a003c0070bb6176406c802d056a001401e85d90bb6001408380c481b300b417d8a2a818b07342ed85d902021774022822515cd016e03a8a4c805b31642ec80770012001c2ed85f501b2001408081cd00b603144bc88c90ab2020c03e8a2900ea00b438382e8818b016c2ec85f50aba3c2c5148f1f057a01d419a405b8bb217d402d855d0189016e2ec85db0bea25e402d88c881b328ac2ec80070bba01dc2fa839912b603164c188cf00b7156417f8082807b01f40988f1f0079001e02d85cf0bb20b2403b8009018a283406c82b7057e1a845218549000e2942062c2c900b6176403b8009056e031435085cf01b304dc17c40c5857e001c50440a78b9e0be204cc0511861016e118822905360afc11782cb14522684515805b0782025e21e801480b7173c4fc8a2b00ba055478f80cb026e0bca016c22f0bb6173c2ec85dd145632d40224015802a0c042f98014804302b42dc401580ee208400a8021005a025c438865103f20aac48a88df00b604bc47c87291c4a34c41ab85710011025e02d812f005a008448a8cb30e52029a016c05b025e00b445187d1194a1f4402d812f122a025c0698870812f00b402d812f0fa2008424e8099021203140fc891511be35dc0a78c770e5202241f58d3106ae025a062c65104da07244384099818a008446f82e70b8e32cc65888f902da2d0448a402180b604bc01688a301b221c400a812b0fa2127423281bb0042042417481f9041d008626a8197032235dc0448177192a09cc12281f90042026206cc0150b0603646cf865081b3002448a801502561f4402d8157025d03165ec8870805b005406288711aa2053c0958585005a23e439487c31cd6114c47640c580b604bc41080c50fa2005448a80d385a60b9c7188651021205b40fc81570012365470385ff0b062db2062c82105a6016c6a882e70ca204240fc818508890306069826b055102f603b8d75129d02e62c08c350356) (q (ReplayFast.packedGroup 6 0x18ec043400f80ee00fc011803d005a25a44b8856b001e24841ae8d4312dd00f60078921005a25a41ae81f9007a160415f8e47050500fe4b7802d12d200f400789210d5a039201ec83d001e248401689690fd607fc17282e90b8a0424298835706c2330c49f402d805a00fc0148971007a25ba01fc96f005a08342c2800f007e25c4233812909260afc0518ebc807f00b401eced1001208342c2858d165e091413e82a50b521594011402d907a1fac6d78883001625c4069896e801f003c37d8970801f003c0168023007a25a42b580bf107900f66f9800f907a00f4007893f021a008c1d683a115cd00f60e3802312c61bec4b880a5127e1c944b4812b0c861fac45e80db12a100d604a8014805f0d7c00a402d803a1faa003c00107c5001606e851f0a420e0c25740038aca15bc00440018b9a17ec2ee85d90bea17f40008003006a001403e83c71b7e123c03a804313b2274c16b88b7000d0016017802d000600042ed85cb0bb200fc01e8004807f00b4000815d006a17f42fa85fb00bd00f61198554806b000c00085db0b96176401a802f149a00142aa8233145100be001802e806b00041e38a4d0006293c2ec8a411b7e150c14b40078a860022001c001007a08dc03b803d000200d40018233000d000e03a8002806b01141e380008007011403b803d0002000c11983c7000f282c52685cb0bb229042ab8084800700d400180010bba00f411980a71ded000e2fd8007007e0a0c01a804500ee00f400085fd0bb6172c2fa85d90bba0b5c001873b046610f46958624807f176403b80350106176c2ee80470096013401f89c90a56316427b403f80021774021803e809b00042fe85f50bba17ec16b818b008627cc0a189e2809700042ee89d10316010c4f5814313b9011e5a78000806b00d4022c03d05fe0112001c007139227341358002808b011400085fd0bba0bd2022c077007a000400385d90bba17ec071815f046e056403f8d5f0036011c141804507f62dac05040458bf6001c14185fd0bb617d42ec82d7139227344e880030a5609ac3f9403f807a00042e78c2a807b00b4000807d000217742e680551dee03d41e3848e806b01f4000402d80020054515802d1446011c07d8a25076a28a2016ca2b002a0eec5144001800202bc016402f800e19a2016c035007a00bc0008437005900d601a8015007e00ba01ec0350b9a016c00a802f076e00f4247803f8782014201ec0750bba1764471848913a6054c512402f806a00f44cc802f00ea265c0a989a0807b0054091803d134a040c4d6403d806a176c2ee85cd00ea123c04c8996806b26ac02d80070bb6177401e803f143e28dc1c28553068612241f289bf0e56374c4f089d5006a280a01fc0c5002900b600a85db0bba0e14016403d948200541dc8a4c806b09ac09e403180ee0192017c007133e00042ec85dd0bf601d44cb80f51c4e337c4ca8283133a09ac39d84cd012d006603b8082800301b400083cb074a00d4003801900da000401789ab133e030411e85db0bb2177402e898d0b4a26bc151805b042a02ec022402f803201b40008035000e176c2ec85dd005e287c68e8c5908860112017c035000e08f4036800107960e94017806d075a00d4000803d0032176c2ec8101039a017401885a5051a26345f281ff007d00c600c805d0bb2176c017806d00020f2c01a80070bba1734018804b053e110c2158044809717642ed898d000e17ec13e8db30842281a018c0190bb200cc018403f9d0627f2019c55d039d00c600c85d90bb60734080802f00da00041e580310066108451e403388d62f62018c019006a001c2ec85db048600bc03680010796104c2e785dd00620a7c02e844305da224402280f3063610fc0a2814d0da2276a018c5db0b9e176403b8104805f01b401a800100320f2c5018a370a5600fc01785a50842293a017c5db0bb201744c6400180da0eb400c8035000e0f0c01f821f005e280c4d58a1f148200cc5c88a470726016c29f854b000100be03683c3000e01bc026802f00d2035402989e8805f00d4017806d0786176c2ee804f184e013403780d7006200cc0398a0f0bba3a8c0c5813913da1ad4517403181ae01641e185dd13fe1014039803113923a8c0c5813913ce01e44fd402f809a01bc01a806d0786012c034808f13fe26cc0178072811f012c1d680330e2618bc31d8073185a26ea039c3ad02e101a601a806d075a001c034404f809a01bc01a801900da0f0c01f821f075a001c1f2842507f2012c027806994361c7c4fb404f8096013c4ff80731365013e01987130c5e18ec04789bb072614fc2a185a113850136037806d075a00d4003804d07ca0fbc1fc8a01143a013c4de404d80de00d400c806d078600fc10f83ad000e176c2ee806901c20e440268a3f140228741c680330e260cec31686330d1e197c0788a4b082e112c06584fb0bc6066455e89ee80d301bc01a806d007e087c1d6804b000e01a45008a1d137a31a45f18c2c80d317f42ed85dd068a01a2037c03f043e17f42ed85dd00de26a41a2839107de01a603486750cfa1a940cb406f8192001c4cf806d078601bc06780e10c52112c13184fb0bc6266c0e289a2819f01b41e189a7006a2674003899f075a26541848c2c819301b41e189a7068201bc01a899d000e267c01f83ad00320f941fc8995011e) (ReplayFast.packedGroup 6 0x161400f82110cfa14ea078c0c9018603c207dc10d01fa126457340f79aa2111207ace310025026e28c85311a8603cc06c407b80f6026c23d40278012009c0034015892a0052079c56b0029003e25d800e81e312f400740ed897e003a075c4c1001d039627a800e81c713cc00740c982f6003a061c4c9001d026e262800e80cf1174007405180361d92025c4590be100e600c8ae11919003601c800d098e0144277831707ae277c6c583d90135003601c8055023a0074052806715c62b8406184d50b0e07dc497809d0256015421284350096175416f848b001a113a061ce5b06ca0dd46108685037a0c62033c00f003a029401c8055023a016400b84d500a602ac03387af1cb5019e0078453002604ac0038ae9013a0f9413183cd125e12b4646850509ae00640dd849119a6054c0a88448807300e40038cb3003a02e4009800f01ae389201cc0770172016400b80130b1a28d40078d311c820f3412280668047030c2c58c510186005c00985910b1e098c06d80a7023a0f9406480ab054e09b4137803919ce119419181bf0045030e13180db0026005c07180ab116a001c2c180c281c7047430988b5000e038c59780090c122cd426b8ae309fd038e45a8007189e00542d383871c7d030e15385770a2a1eb2038cde5001d018e1ae801480b317b402c800b000e01c461a80c30df2018a061c00b000e2e040048c3515861bc400a407197fa002c00380131702002461a86730dc2005400e80e280c702ec04a862b01710166061814f0b02018c0728b810186183c01481df02c63b545fe84dd0dc21dc435380e7045604a42f7846f00b20484038801881cb2ff461a85ed01ca1b8400a8b810012004c35e80ed0016001c2b086b31a31039606186730dc2183c0738695088e1812071c0310ac2350a02ac58700a90386170847481bf02f405c8e75015d026e0bf858709fa0af404d40779da20022003c077000d00fe03b803e807b01dc01e40b380ee02ca054c0770151034e03b80d281bb01dc1fd400980ee002206dc0771d25036603b8db281af01dc0a440d580ee1d9a067c0770cf1032603b86d2818b01dc39140c180ee217a05fc077118502f603b891c817701dc3ec40b980ee209a05bc077115502d603b8934815f01dc49340ad80ee1c12055c0771021029e03b87fe814b01dc41940a380ee1f92050c0770fe1026603b87c6812f01dc4c1409580ee21d2047c0770f81020e03b889680c301dc43d405780ee1eea013c5610029004e03b8013012e22541698289119a015c01380071c7602e43fb405780ee015c3fb8289119a004c04b889505a60b940ff8027000d015e03b899318b20a244668981002600744ac80271cea001c047806f0105009e013800f012e015a013c077002632cc2648895004e1fdc005899317b2042423281bb00c2181c70f85f7032205e40928003802a000c59c406180ee264c2c58950804f04ac01380ab1e25015e254809900c201dc2548099025624cc131889518b2025419089810a52004c169899305ca2f6401d8109010a015c1278bd680af05b40ca8191011206ec02b83e8813301dc44a8c591302004c16987f70016264c15382e517b207e40848e6d08ca020c0dd82ff013217dc2fc8191036a3ada04cc2ff0c0e1e0c19b409780ee004c62c8981029e00744ac8e7508de020a04ac30b0026025403b80130cd619443fb800b03fe001a04ac077112a264c673832f0fee06ec1de85ff0581023e00a8b030e49021e277800e80ff2b2c007407b88ae003a021c2d9008501e6332807a8047008c0464075879a01ce25c800e80df05bc09d406d86b60052003c073112236bc0368083109e01bc03f800f0c22001c03a407398b201e403940819c42005203cc06d0106213c037c07f001e25e4688807880db2dcc040898d129e01bc4968c5912f201fc007898b1b9e01b400a40858bfe17e406383bc8103253c03f800f08a6183c037892d13161e045a484d7170218142c5873480df3164237889112f2213c4c58b7300be1fcc037860f0eee2e0405b800880eb1e0400e88c100e901fe11a884f099232cc27789df1cca22440b680730ca22f5c0fc8245191e182c777841d057901e600e894e80e70a24039407598ba253a039c8c90fe6213c5ec810900ea183c308898d12f211940dd85f900e501d63f988c90616181c2c582b91702262c0c184a680df1fcc427898d00de1e8c27d84d5029e22445ec810903c6232423281bb00e726343f988c9054e13ec0a781970112060c137406f929e39d4427406d80da31644bc406d909e01bc496806d0b8e0b44169889119660c6c70c800e80df213c627894f1cea1e8c27d84e905a20b4c4488173029e1d1c66a406d909e0b9c084806d04f202f2036c92d109e0b9c08484fb0b460aac007869d0f023374731800907d2135c0b68089055a063c2cf841b0d4d01a62c384d105b20274010800106fe1a4a032c07712b501160228de880bf19445ec81f90101017626f800e80030004056405b80021db202cc0010ded0156000818880a7000430c405180020a4a027c0010d7501360008df6809700045954047800216d2022c00107fd010e00085d6801b003476b84e50d8209fa010c00105b2053c04e8cb3004100fe44b80fd10be39bc3e0403d816a08fc240858d017e262a007cd75001d00b62b280148047))) (q (ReplayFast.packedGroup 6 0x59c00f401b803a003418580250ca207e4014801b003e02a405180131c4a0f4c1ab83e91a62022400486c5074a369c003401d801a009432881f90052006c0098e2507a60d5c1b08d31003a001a014c01100ce021c245841900e5009601280d7000e003c27d81ad003d009605c80251c4a004a012c00f09f60214055401f801e13ec00f80b9014a0154008806300da11440438074803f006c009801f000e00c40798d42803f0034185800f09f6006c0098025005219440fc8037003e238c2c28133039614ec7308051188613b201bc2d305ce042404f85050376004401b80a30b0a06440cb83bd02da02241958bd70f7a0fa201bc26301a500a6031801500da141427f847307ce0fb423681a101a2135c08783cd079e1364228869901d618ec0b68e310115009605b80bd002a0094014802d00123b4406980ba80532ce4338807701750096003803101e61c6200dc00f00b2005c00d802500ca39d400c808700d1009600d8059002e0034169803705cd006e0078059002e003416982e7021202d4002806500c6059c065400f80b2003c62c8096801f003c01281b90035009600780130036017401280070082004400680b917b2042401480cd001200cc338402983b232ea012c6110381006e006800f04c6004c08e80af018a2f64328803b03f2006c01480070b0a36540048e41005a0094698402980360474006865103f22f64057801300b2033c019852b1c4a00dc04884e101c9006e08e800d0ca22f6401d800f0026006c6a1800501a9006e0fc80c5015e098c00385851b2a00242c68e411a62006c012c24b07a2141c10180ef00f1003e009800d0512003c08e80a1004a034c003400f801a004c014803d01762f64002810900ba0f4c00780dd168207540b6818f01120fa201ec02900ba1844009800d048e2f5c74c8c91168a15e405680b707aa0c8464a846503fa066a014c05d002602e41e9800d0616036c3088c92804b047431580a08047016402b80aa803700b42d3400d81260a24053800d012a016462c8083011e03f400d80c1054e2544736858b003200a4003802500c6008a014c0c11c760324013c2d11b55009608d800f002616dc305401b801a023c02c8083051203040138950801b003404a841100b2004c041801b001239042c68671048a16ac01982a5000e0834583851104f5006e02c8013018200f407e80831da2001c01480c70bee006c1b08022803714641f68531011207e41418261054a006c012821d009216aa014c0131da2001c28c8b75003200a401f83ed1a8614c404480f303f201f430a8512807f0d5c1b0807100c100a60148e24807b0164041805d07a634c40048ed11ab6001a01bc10900f5009e2c580870c15008e0028060803b381c004400b80b207fc01140059aea009c709837d06ee00143b080f6800b001408f8027000a0e0c661400588aa2e5c08b802708aa002c00280428017009c0058109003a1f3c278401d803a2dcc00c8037007e02ac040811c806f009c66280371d5e04541ce870c806f11540138cc506ee358c09a80f9179a1722013c4d31aea32dc22a8007022e047c01b8c4f002600f4278835706d61a446a18047004d00f601b80e3196e2dcc058801d08aa01646278019000e04240098519008a0024013803d0aee00fc06d40458446047c142804f00961bfc035403781c62dcc00c8cb7003a02c4003810908aa01147098357060606cc62c8059009a002401b803f97b200fa022c219003a32dc08f8b7308aa03b4278840906e2123c02282ef033903b602c844481c7384c00e80e3003a0d5c0098007189e1d8404d40e380b216243e1407580ea0f9a02bc529002e015c15380e3020216b2071c0e10172005c02b82a701c604742d680f3002629bc0fc8e6d01cb081400c40e380ba344c00940e180ae0c2c62c80228187015c185818d0045021608e80a5010e00e4034c067195501560528ae300da11b2008c4cf09a617e402c801100aa029404f809100ca031c042806880ab030c07080e319ba004a008c0c3099e134c2ff801101c2039407e806100aa13fa072c01901da032c072811c81db027c73b809081cb006406584e101f9038e26785ff0022135405c8095016e02bc02c80b5010a135426780b700b202d405785f90176031c67340e189ae17e430440cb8032344401c80aa80c701b403140058ba60012064c2a7006616b2058c02100fe003402c858900b5024e62c802080ff0034213406999ce028a02ac06f00290086006814e803f00540548630801f114c0074011801a016c0a7400f8152028a006c013196205b40648cd5048a0034007858b0c16135c00e801e801b335412a8253048a0b640b9800d0b0e027426a8055004201a43448001002202c2031c0151b0d00a61ab8d1f00c5007e5bb8a810179004600680070026004478d860a8023152c284823a801f003400388b5002500362c2800d001e083466a860b048a00446ca80088023162c5978012801f2c1c00780770052135c009801107a634c466e80648023004c014812b016a1634070400f8b0a016c1c1836f07361a4a006c00d02560324061800f01c6039418e831b04a6175416885d3019603b40498ef1032a0b8c008400f81860324078807f001e17441a8801e81c304ac0148585016a3b4410680091c820914070827d0a0e0a9401685a8803f) (q (ReplayFast.packedGroup 4 0x140008003002a168c00680e10126029a000c001001a135402940038002184c0c0800a8003003403f80150002029c060800b001e000c17f878d0256001c004803309ce2a1a001c061011e0a9c05383e519ce119400881f9016636540d380028023067c174826d04e6043c14880d1011a0c9c3418638801f029c2c385830026023c00380b30f8a002401382e48003016400085870b06004c00b8007001618ac051806f0031000600a801100b2003c05580a5002e016c08e8039013a006c0fc868709ca0b1c15282450226046419881bb047605b418a82d1000230240f6802a803704ac0038a870012006c17f8378803702945718034802f008c0618006801f194402f800b002a004402d8017003601bc050863109fe003c74385aa80372f640848465037606440b680f4802f016c02f81f9002a026405f81ff000e069c6ca889b001200b4074401580b2003400b807f0106017c02c80170ca2016400b800b001a07e406c800705fe069c0e38097002a2f64084850509fe06ec26b816101ce1fbc2264019805e026a00ac097002a0192005cc590032002c01084e101f5002e05480a3001a04ac003800d004201845ec8651021207e400581850145003614480050019003e28281bb06560b02006c01b001e13ec012800d05a60b9c08480df0032) (ReplayFast.packedGroup 0 0x30be60002001c3010003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23308 : (runProg 6 (evenMask 217) (s23308,get4 s23308 0) p23308).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H4 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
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
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h58 h61 h64 h69 h78 h84 h90 h91 h94 h95 h104 h107 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u140 := (R Z3433 u208 208)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s23308 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5340 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z884,Z6378,Z884,Z884⟩,Z1975,(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5563,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z6846 u28 28) u116 116),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R Z2188 u108 108),Z3550⟩,⟨⟨(R u65 Z428 65),Z5690,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u91 (R u84 Z1429 84) 91),Z7572,(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4506⟩,⟨⟨Z644,(R Z5848 u117 117),Z644,Z644⟩,Z1757,(R u126 Z2813 126),Z4862⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5361 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z950 84),(R Z6526 u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u71 Z2022 71),Z3318⟩,⟨⟨(R u7 Z302 7),Z5595,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1171 71),Z6889,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2259,Z3823⟩,⟨⟨(R Z490 u90 90),Z5730,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1555,(R Z7801 u116 116),Z1555,Z1555⟩,(R u121 Z2542 121),(R Z4659 u117 117)⟩,⟨⟨(R u7 Z714 7),(R Z5990 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u107 Z1796 107),(R Z2874 u117 117),Z4891⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5398 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z6638 u108 108),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,(R u104 Z2075 104),Z3384⟩,⟨⟨(R u71 Z328 71),(R Z5634 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R (R Z6997 u28 28) u108 108),Z1222,Z1222⟩,(R Z2347 u125 125),Z4214⟩,⟨⟨Z551,Z5768,Z551,Z551⟩,(R u1 Z1672 1),Z2618,Z4782⟩,⟨⟨(R Z779 u14 14),(R Z6094 u116 116),(R Z779 u14 14),(R Z779 u14 14)⟩,Z1838,(R u57 Z2941 57),Z5233⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5521,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1075 u69 69) u117 117),Z6753,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u121 (R u107 Z2125 107) 121),Z3489⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z5664,(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨(R u121 Z1280 121),(R (R Z7253 u28 28) u108 108),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2431,Z4422⟩,⟨⟨Z593,Z5820,Z593,Z593⟩,Z1729,Z2669,Z4830⟩,⟨⟨(R u1 Z817 1),(R Z6218 u108 108),(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1922 u69 69) u117 117),Z3071,(R Z5273 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z5346 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z897,Z6422,Z897,Z897⟩,(R u7 Z1993 7),(R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127)⟩,⟨⟨Z247,(R Z5568 u117 117),Z247,Z247⟩,⟨(R u7 Z1135 7),(R Z6861 u116 116),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u107 Z2233 107),Z3611⟩,⟨⟨Z440,Z5695,Z440,Z440⟩,⟨Z1439,(R (R Z7628 u108 108) u116 116),Z1439,Z1439⟩,(R u104 Z2488 104),Z4570⟩,⟨⟨(R u78 Z687 78),(R Z5857 u117 117),(R u78 Z687 78),(R u78 Z687 78)⟩,Z1761,(R Z2821 u117 117),Z4866⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5374 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z997 84),(R (R Z6554 u28 28) u108 108),(R u84 Z997 84),(R u84 Z997 84)⟩,(R u104 Z2059 104),Z3326⟩,⟨⟨(R u7 Z308 7),Z5603,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1203 u20 20),Z6893,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2295,Z3895⟩,⟨⟨(R (R Z517 u27 27) u43 43),Z5738,(R (R Z517 u27 27) u43 43),(R (R Z517 u27 27) u43 43)⟩,⟨Z1606,(R Z7821 u116 116),Z1606,Z1606⟩,Z2560,Z4682⟩,⟨⟨(R u7 Z722 7),Z6006,(R u7 Z722 7),(R u7 Z722 7)⟩,(R u107 Z1808 107),(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z4899 u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5403 u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,(R Z6666 u116 116),Z1038,Z1038⟩,(R u104 Z2079 104),Z3412⟩,⟨⟨(R u71 Z332 71),Z5641,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1226 84),Z7021,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R u126 (R u78 Z2384 78) 126),(R Z4263 u90 90)⟩,⟨⟨Z559,Z5772,Z559,Z559⟩,(R u65 Z1695 65),Z2632,(R Z4791 u90 90)⟩,⟨⟨(R u78 Z785 78),Z6114,(R u78 Z785 78),(R u78 Z785 78)⟩,(R u104 Z1857 104),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z5248⟩⟩,⟨⟨⟨Z141,Z5526,Z141,Z141⟩,⟨Z1082,(R Z6762 u116 116),Z1082,Z1082⟩,Z2145,Z3500⟩,⟨⟨(R u71 Z368 71),(R Z5668 u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7276 u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R u127 Z2435 127),Z4446⟩,⟨⟨(R Z597 u108 108),Z5826,(R Z597 u108 108),(R Z597 u108 108)⟩,Z1741,Z2677,Z4836⟩,⟨⟨(R u65 Z845 65),Z6306,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z5289⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z5350 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z909,Z6450,Z909,Z909⟩,(R u104 (R u71 Z2007 71) 104),(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u78 Z284 78),Z5575,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u7 Z1143 7),(R Z6870 u108 108),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R (R u107 Z2240 107) u108 108) u123 123),Z3645⟩,⟨⟨(R Z462 u14 14),Z5700,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z7716 u116 116),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,(R u104 Z2500 104),Z4583⟩,⟨⟨(R (R u78 Z701 78) u94 94),Z5866,(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,Z1765,Z2829,Z4881⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5379 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1002 84),(R (R Z6586 u95 95) u108 108),(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u104 Z2067 104),Z3353⟩,⟨⟨(R u7 Z315 7),Z5611,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1210,Z6898,Z1210,Z1210⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4018⟩,⟨⟨(R u107 Z526 107),Z5745,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7832 u116 116),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4698⟩,⟨⟨(R u71 Z736 71),Z6030,(R u71 Z736 71),(R u71 Z736 71)⟩,Z1821,(R u104 Z2912 104),(R Z5200 u90 90)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5408 u90 90) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1049,(R Z6710 u116 116),Z1049,Z1049⟩,Z2083,Z3425⟩,⟨⟨(R u7 Z336 7),Z5653,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1235,(R Z7154 u108 108),Z1235,Z1235⟩,(R u126 Z2391 126),(R (R Z4298 u90 90) u117 117)⟩,⟨⟨Z574,(R Z5779 u117 117),Z574,Z574⟩,(R u65 Z1703 65),Z2658,(R (R Z4795 u90 90) u117 117)⟩,⟨⟨(R u78 Z795 78),Z6138,(R u78 Z795 78),(R u78 Z795 78)⟩,Z1877,(R u121 Z2961 121),Z5256⟩⟩,⟨⟨⟨(R Z165 u20 20),Z5530,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z6799,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3506⟩,⟨⟨(R u1 Z389 1),Z5681,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z7337,(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,(R u107 Z2440 107),Z4462⟩,⟨⟨Z625,Z5835,Z625,Z625⟩,Z1749,(R Z2689 u20 20),Z4844⟩,⟨⟨(R u65 Z853 65),(R Z6334 u108 108),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u104 Z1954 104),(R (R Z3120 u108 108) u123 123),Z5296⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5357 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z942 u20 20) u27 27),Z6502,(R (R Z942 u20 20) u27 27),(R (R Z942 u20 20) u27 27)⟩,(R u71 Z2016 71),(R u126 Z3303 126)⟩,⟨⟨(R u78 Z291 78),Z5588,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R u71 Z1158 71),Z6885,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2255,Z3752⟩,⟨⟨(R u78 Z477 78),Z5710,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R Z7778 u95 95) u108 108),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,(R u57 Z2512 57),Z4642⟩,⟨⟨Z705,Z5962,Z705,Z705⟩,(R Z1790 u43 43),(R u127 Z2859 127),Z4886⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5392 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),Z6618,(R u84 Z1013 84),(R u84 Z1013 84)⟩,(R u104 Z2071 104),Z3372⟩,⟨⟨(R u71 Z320 71),Z5615,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1217,Z6920,Z1217,Z1217⟩,(R Z2342 u125 125),Z4030⟩,⟨⟨Z546,Z5762,Z546,Z546⟩,(R (R Z1656 u94 94) u95 95),(R Z2610 u116 116),Z4772⟩,⟨⟨(R u71 Z749 71),(R Z6062 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1828,(R u104 Z2924 104),(R Z5205 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5413 u90 90) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1070 u69 69),(R Z6727 u108 108),(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u121 Z2117 121),Z3443⟩,⟨⟨(R u7 Z342 7),Z5658,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z7198 u108 108),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R (R Z2427 u43 43) u63 63),Z4371⟩,⟨⟨Z583,(R Z5784 u117 117),Z583,Z583⟩,Z1720,(R (R Z2664 u116 116) u123 123),Z4819⟩,⟨⟨(R u78 Z799 78),Z6166,(R u78 Z799 78),(R u78 Z799 78)⟩,Z1902,(R u126 (R u121 Z2992 121) 126),Z5266⟩⟩,⟨⟨⟨(R u84 Z184 84),Z5544,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1121,(R Z6835 u108 108),Z1121,Z1121⟩,(R Z2183 u108 108),Z3545⟩,⟨⟨(R u65 Z421 65),Z5685,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R Z7449 u28 28) u108 108),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,(R u127 (R u107 Z2446 107) 127),Z4474⟩,⟨⟨(R u78 Z632 78),Z5841,(R u78 Z632 78),(R u78 Z632 78)⟩,Z1753,(R (R (R Z2743 u54 54) u61 61) u181 181),Z4852⟩,⟨⟨Z864,(R Z6362 u28 28),Z864,Z864⟩,(R u104 Z1963 104),(R u126 Z3202 126),Z5310⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5342 u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z887 u20 20),(R Z6386 u108 108),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1977,(R u127 Z3245 127)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z5564,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u94 94),(R Z6849 u95 95),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R u107 Z2226 107),Z3606⟩,⟨⟨(R u65 Z430 65),Z5691,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u91 Z1430 91),Z7605,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R Z4539 u117 117)⟩,⟨⟨(R Z651 u69 69),Z5850,(R Z651 u69 69),(R Z651 u69 69)⟩,Z1758,(R u126 Z2815 126),Z4863⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z5363 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 (R u84 Z952 84) 91),(R Z6538 u28 28),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,(R u71 Z2023 71),Z3319⟩,⟨⟨(R u7 Z304 7),Z5596,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1174 71),Z6890,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2260,Z3854⟩,⟨⟨Z493,Z5733,Z493,Z493⟩,⟨Z1556,Z7802,Z1556,Z1556⟩,(R u121 Z2547 121),Z4665⟩,⟨⟨(R u7 Z716 7),(R Z5994 u95 95),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1797,Z2878,Z4892⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5399 u90 90) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z6646 u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,(R u104 Z2076 104),Z3385⟩,⟨⟨(R u71 Z329 71),Z5636,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1223,Z7009,Z1223,Z1223⟩,(R u126 Z2377 126),(R Z4239 u117 117)⟩,⟨⟨Z553,Z5769,Z553,Z553⟩,(R u65 Z1689 65),Z2619,(R Z4787 u90 90)⟩,⟨⟨(R Z780 u14 14),Z6098,(R Z780 u14 14),(R Z780 u14 14)⟩,(R u104 Z1845 104),(R u57 Z2945 57),Z5235⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5522,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1076,(R Z6754 u28 28),Z1076,Z1076⟩,(R u121 Z2128 121),Z3491⟩,⟨⟨(R u71 Z365 71),Z5665,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),Z7265,(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,(R u107 Z2432 107),Z4430⟩,⟨⟨(R Z594 u108 108),Z5821,(R Z594 u108 108),(R Z594 u108 108)⟩,Z1734,Z2671,Z4832⟩,⟨⟨(R u1 Z823 1),(R Z6226 u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R Z1923 u69 69) u117 117),Z3079,Z5274⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z5347 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z902 84),(R Z6434 u108 108),(R u84 Z902 84),(R u84 Z902 84)⟩,(R u7 Z1995 7),(R u127 (R (R (R Z3263 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R Z268 u14 14),Z5569,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u7 Z1137 7),(R Z6865 u108 108),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R (R u107 Z2236 107) u108 108) u123 123),Z3613⟩,⟨⟨Z450,Z5696,Z450,Z450⟩,⟨Z1447,(R (R Z7650 u28 28) u116 116),Z1447,Z1447⟩,(R u104 Z2489 104),(R Z4575 u117 117)⟩,⟨⟨(R u78 Z689 78),(R Z5858 u117 117),(R u78 Z689 78),(R u78 Z689 78)⟩,Z1762,Z2825,Z4876⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z5375 u90 90),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u84 Z998 84),(R (R Z6562 u28 28) u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u104 Z2061 104),Z3327⟩,⟨⟨(R u7 Z309 7),Z5606,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1205 u20 20),Z6894,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2310,Z4002⟩,⟨⟨(R (R Z518 u27 27) u43 43),Z5740,(R (R Z518 u27 27) u43 43),(R (R Z518 u27 27) u43 43)⟩,⟨Z1614,(R Z7827 u108 108),Z1614,Z1614⟩,Z2576,Z4686⟩,⟨⟨(R u7 Z723 7),(R Z6014 u108 108),(R u7 Z723 7),(R u7 Z723 7)⟩,Z1814,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z4901⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5404 u90 90) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1041,Z6670,Z1041,Z1041⟩,(R u104 Z2080 104),Z3413⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z5645,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R u84 Z1227 84),(R Z7049 u108 108),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u126 Z2386 126),(R Z4274 u90 90)⟩,⟨⟨Z561,Z5774,Z561,Z561⟩,(R u65 Z1698 65),(R Z2634 u179 179),(R Z4792 u90 90)⟩,⟨⟨(R u78 Z787 78),Z6118,(R u78 Z787 78),(R u78 Z787 78)⟩,(R (R Z1868 u108 108) u116 116),(R u121 Z2951 121),Z5250⟩⟩,⟨⟨⟨(R Z162 u20 20),Z5527,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1088,Z6772,Z1088,Z1088⟩,Z2151,Z3501⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z5669,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u91 Z1370 91),(R (R Z7288 u108 108) u116 116),(R u91 Z1370 91),(R u91 Z1370 91)⟩,(R u127 Z2437 127),Z4447⟩,⟨⟨(R Z598 u108 108),Z5829,(R Z598 u108 108),(R Z598 u108 108)⟩,Z1743,Z2678,Z4839⟩,⟨⟨(R u65 Z847 65),Z6318,(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z5290⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z5353 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R Z6478 u108 108),(R Z915 u90 90),(R Z915 u90 90)⟩,(R u104 (R u71 Z2010 71) 104),(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u78 Z287 78),Z5579,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u7 Z1146 7),(R (R Z6879 u108 108) u116 116),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R (R u107 Z2241 107) u123 123),Z3647⟩,⟨⟨(R u78 Z467 78),(R Z5702 u117 117),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z7750 u28 28) u108 108),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R Z2503 u108 108),Z4622⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5869 u117 117),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,(R Z1787 u43 43),(R u127 Z2856 127),Z4883⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5380 u90 90),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1004 84),(R (R Z6594 u95 95) u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u104 Z2068 104),Z3355⟩,⟨⟨(R u7 Z316 7),Z5612,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,(R Z6899 u116 116),Z1212,Z1212⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4022⟩,⟨⟨(R u107 (R u91 Z529 91) 107),(R Z5748 u117 117),(R u107 (R u91 Z529 91) 107),(R u107 (R u91 Z529 91) 107)⟩,⟨Z1651,(R (R Z7849 u108 108) u116 116),Z1651,Z1651⟩,Z2596,Z4702⟩,⟨⟨(R u71 Z740 71),Z6046,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1822,Z2913,(R Z5201 u90 90)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5409 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1051,Z6713,Z1051,Z1051⟩,(R u57 Z2089 57),Z3427⟩,⟨⟨(R u7 Z337 7),Z5655,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R Z7156 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u126 (R u78 Z2393 78) 126),(R Z4305 u90 90)⟩,⟨⟨Z575,Z5780,Z575,Z575⟩,(R u65 Z1704 65),(R (R Z2660 u116 116) u123 123),(R Z4796 u90 90)⟩,⟨⟨(R u78 Z796 78),Z6142,(R u78 Z796 78),(R u78 Z796 78)⟩,Z1879,(R u121 Z2962 121),Z5258⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5535,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z6802 u108 108),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3517⟩,⟨⟨(R u1 Z398 1),Z5682,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R Z7341 u116 116),(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,(R u127 Z2441 127),Z4463⟩,⟨⟨(R u78 Z628 78),Z5838,(R u78 Z628 78),(R u78 Z628 78)⟩,Z1750,Z2735,Z4846⟩,⟨⟨(R u65 Z854 65),(R Z6342 u116 116),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1957,(R (R (R Z3121 u108 108) u116 116) u123 123),Z5301⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5358 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 (R u84 Z945 84) 91),Z6506,(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,(R u71 Z2018 71),(R u126 Z3304 126)⟩,⟨⟨Z292,Z5591,Z292,Z292⟩,⟨(R u71 Z1161 71),Z6886,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2256,Z3754⟩,⟨⟨(R u78 Z479 78),Z5714,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R Z7780 u95 95) u116 116),(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,(R u57 Z2518 57),Z4643⟩,⟨⟨(R u7 Z707 7),Z5970,(R u7 Z707 7),(R u7 Z707 7)⟩,(R Z1791 u43 43),(R u127 Z2860 127),Z4887⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5394 u90 90),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z6622 u116 116),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R u104 Z2072 104),Z3373⟩,⟨⟨(R u71 Z321 71),Z5626,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1219 84),Z6926,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R Z2344 u125 125),Z4038⟩,⟨⟨Z547,Z5763,Z547,Z547⟩,Z1659,Z2611,Z4774⟩,⟨⟨Z758,Z6074,Z758,Z758⟩,Z1832,(R Z2926 u116 116),(R Z5206 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5415 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1072 u69 69) u117 117),Z6741,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R u121 Z2119 121),Z3469⟩,⟨⟨(R u71 Z361 71),(R Z5659 u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z7220,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R u107 Z2428 107),Z4391⟩,⟨⟨Z584,Z5786,Z584,Z584⟩,Z1723,(R Z2665 u123 123),Z4824⟩,⟨⟨(R u78 Z800 78),Z6174,(R u78 Z800 78),(R u78 Z800 78)⟩,(R Z1919 u69 69),(R u126 (R u121 Z2996 121) 126),Z5269⟩⟩,⟨⟨⟨(R u84 Z186 84),Z5549,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1123 u94 94),(R Z6840 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R Z2185 u108 108),Z3546⟩,⟨⟨(R u65 Z422 65),Z5687,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R Z7470 u108 108),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,Z2454,Z4486⟩,⟨⟨(R u78 Z635 78),Z5844,(R u78 Z635 78),(R u78 Z635 78)⟩,Z1754,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4857⟩,⟨⟨Z873,(R Z6366 u95 95),Z873,Z873⟩,(R u104 Z1965 104),(R u126 Z3204 126),(R Z5328 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5344 u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z891 84),(R Z6394 u116 116),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u7 Z1990 7),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z5566,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z6856,Z1129,Z1129⟩,(R u107 Z2228 107),Z3609⟩,⟨⟨(R u65 Z431 65),Z5693,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1437 84),(R Z7614 u108 108),(R u84 Z1437 84),(R u84 Z1437 84)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z4545⟩,⟨⟨(R u78 Z679 78),Z5854,(R u78 Z679 78),(R u78 Z679 78)⟩,Z1759,(R u126 Z2816 126),(R Z4864 u117 117)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5366 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z958 91),(R Z6542 u28 28),(R u91 Z958 91),(R u91 Z958 91)⟩,(R u104 Z2057 104),Z3322⟩,⟨⟨(R u7 Z305 7),Z5598,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1182,(R Z6891 u28 28),Z1182,Z1182⟩,Z2261,Z3866⟩,⟨⟨(R Z514 u27 27),Z5735,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R Z1578 u27 27) u63 63),(R Z7812 u108 108),(R (R Z1578 u27 27) u63 63),(R (R Z1578 u27 27) u63 63)⟩,(R u121 Z2548 121),Z4666⟩,⟨⟨(R u7 Z719 7),Z5998,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u107 Z1799 107),Z2885,Z4895⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5400 u90 90),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1023,Z6650,Z1023,Z1023⟩,(R u104 Z2077 104),Z3386⟩,⟨⟨(R u71 Z330 71),Z5638,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1224,Z7016,Z1224,Z1224⟩,(R u126 Z2380 126),Z4246⟩,⟨⟨Z555,(R Z5770 u117 117),Z555,Z555⟩,(R u65 Z1692 65),Z2620,(R Z4788 u90 90)⟩,⟨⟨(R Z782 u14 14),Z6102,(R Z782 u14 14),(R Z782 u14 14)⟩,Z1848,(R u57 Z2946 57),Z5237⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5524,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1077,Z6757,Z1077,Z1077⟩,Z2136,Z3495⟩,⟨⟨(R u71 Z366 71),Z5666,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z7274 u108 108),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R u127 (R u107 Z2433 107) 127),Z4431⟩,⟨⟨(R Z595 u108 108),Z5823,(R Z595 u108 108),(R Z595 u108 108)⟩,Z1739,Z2672,Z4833⟩,⟨⟨(R u65 Z840 65),(R Z6286 u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,Z1924,(R (R (R Z3092 u58 58) u64 64) u188 188),Z5275⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5348 u90 90) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z903 84),(R Z6442 u116 116),(R u84 Z903 84),(R u84 Z903 84)⟩,(R u7 Z1996 7),(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨(R Z269 u14 14),Z5570,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R u7 Z1139 7),Z6866,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R (R u107 Z2238 107) u108 108) u123 123),Z3633⟩,⟨⟨Z456,(R Z5698 u117 117),Z456,Z456⟩,⟨Z1461,(R Z7676 u116 116),Z1461,Z1461⟩,Z2490,Z4578⟩,⟨⟨(R u78 Z693 78),Z5860,(R u78 Z693 78),(R u78 Z693 78)⟩,Z1763,Z2826,(R Z4879 u117 117)⟩⟩,⟨⟨⟨Z35,(R Z5377 u90 90),Z35,Z35⟩,⟨(R u84 Z999 84),(R Z6566 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u104 Z2062 104),Z3351⟩,⟨⟨(R u7 Z310 7),Z5609,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1207 u20 20),Z6895,(R Z1207 u20 20),(R Z1207 u20 20)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4006⟩,⟨⟨(R (R Z519 u27 27) u43 43),Z5741,(R (R Z519 u27 27) u43 43),(R (R Z519 u27 27) u43 43)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z7828 u108 108) u116 116),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4687⟩,⟨⟨(R u7 Z725 7),(R Z6022 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1818,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R Z5196 u90 90)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5405 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1044,(R (R Z6694 u108 108) u116 116),Z1044,Z1044⟩,(R u104 Z2081 104),Z3422⟩,⟨⟨Z334,(R Z5648 u117 117),Z334,Z334⟩,⟨Z1228,(R Z7078 u108 108),Z1228,Z1228⟩,(R u126 Z2388 126),(R Z4283 u90 90)⟩,⟨⟨Z564,Z5776,Z564,Z564⟩,(R u65 Z1700 65),Z2651,(R Z4793 u90 90)⟩,⟨⟨(R u78 Z788 78),Z6126,(R u78 Z788 78),(R u78 Z788 78)⟩,Z1871,(R u121 Z2952 121),Z5251⟩⟩,⟨⟨⟨Z163,(R Z5528 u117 117),Z163,Z163⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),(R Z6783 u28 28),(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3503⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z5670,(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u91 Z1375 91),Z7314,(R u91 Z1375 91),(R u91 Z1375 91)⟩,(R u107 Z2438 107),Z4450⟩,⟨⟨Z599,Z5830,Z599,Z599⟩,Z1744,Z2680,Z4842⟩,⟨⟨(R u65 Z849 65),Z6322,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R Z3118 u108 108) u116 116) u123 123),Z5293⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5355 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z938 u20 20) u27 27),(R Z6486 u116 116),(R (R Z938 u20 20) u27 27),(R (R Z938 u20 20) u27 27)⟩,(R u104 (R u71 Z2012 71) 104),(R u126 Z3301 126)⟩,⟨⟨(R u78 Z288 78),(R Z5582 u117 117),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨(R u7 Z1148 7),(R Z6880 u108 108),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2253,Z3649⟩,⟨⟨Z470,(R Z5703 u117 117),Z470,Z470⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z7752 u28 28) u116 116),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2507,Z4631⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5954,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,Z1788,Z2857,Z4884⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5390 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1007 84),Z6602,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u104 Z2069 104),Z3357⟩,⟨⟨(R u7 Z317 7),(R Z5613 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),Z6900,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R (R Z2321 u61 61) u173 173),Z4026⟩,⟨⟨(R u107 (R u91 Z535 91) 107),Z5750,(R u107 (R u91 Z535 91) 107),(R u107 (R u91 Z535 91) 107)⟩,⟨(R (R Z1654 u94 94) u95 95),(R (R Z7851 u108 108) u116 116),(R (R Z1654 u94 94) u95 95),(R (R Z1654 u94 94) u95 95)⟩,(R Z2607 u116 116),Z4722⟩,⟨⟨(R u71 Z742 71),Z6054,(R u71 Z742 71),(R u71 Z742 71)⟩,Z1826,(R u104 Z2914 104),(R Z5203 u90 90)⟩⟩,⟨⟨⟨Z87,(R Z5410 u90 90),Z87,Z87⟩,⟨Z1054,(R Z6721 u28 28),Z1054,Z1054⟩,(R u121 (R u107 Z2112 107) 121),Z3428⟩,⟨⟨(R u7 Z339 7),Z5656,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u57 Z1253 57),(R (R Z7168 u108 108) u116 116),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R u126 (R u78 Z2394 78) 126),(R Z4306 u90 90)⟩,⟨⟨Z578,Z5781,Z578,Z578⟩,Z1706,(R (R Z2661 u116 116) u123 123),(R Z4797 u90 90)⟩,⟨⟨(R u78 Z797 78),(R Z6154 u108 108),(R u78 Z797 78),(R u78 Z797 78)⟩,Z1885,(R u121 Z2963 121),Z5260⟩⟩,⟨⟨⟨(R u84 Z181 84),Z5540,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1108,(R Z6814 u108 108),Z1108,Z1108⟩,Z2171,Z3519⟩,⟨⟨(R u65 Z415 65),(R Z5683 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R u91 Z1391 91) u123 123),Z7377,(R (R u91 Z1391 91) u123 123),(R (R u91 Z1391 91) u123 123)⟩,(R u127 Z2443 127),Z4469⟩,⟨⟨(R u78 Z629 78),(R Z5839 u117 117),(R u78 Z629 78),(R u78 Z629 78)⟩,Z1751,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4847⟩,⟨⟨(R u65 Z856 65),Z6354,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u104 Z1961 104),(R u126 Z3200 126),Z5305⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5359 u90 90) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),Z6510,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u71 Z2019 71),(R u126 Z3305 126)⟩,⟨⟨(R u78 Z293 78),Z5592,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R u71 Z1165 71),Z6887,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2257,Z3756⟩,⟨⟨Z481,Z5715,Z481,Z481⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),Z7797,(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,(R u121 Z2535 121),Z4651⟩,⟨⟨(R u7 Z710 7),Z5974,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u107 Z1793 107),(R u127 Z2868 127),Z4889⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5395 u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1019 84) u116 116),Z6626,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u104 Z2073 104),Z3375⟩,⟨⟨(R u71 Z322 71),Z5630,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1220 84),Z6964,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R Z2345 u125 125),Z4042⟩,⟨⟨Z548,Z5765,Z548,Z548⟩,(R u1 Z1663 1),(R Z2612 u116 116),Z4776⟩,⟨⟨Z777,Z6078,Z777,Z777⟩,Z1833,(R u57 Z2939 57),Z5223⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5509,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z6744 u108 108),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,(R u121 (R u107 Z2121 107) 121),Z3471⟩,⟨⟨(R u71 Z362 71),Z5660,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z7232,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,Z2429,Z4414⟩,⟨⟨Z586,Z5817,Z586,Z586⟩,Z1724,Z2667,Z4826⟩,⟨⟨Z809,Z6202,Z809,Z809⟩,(R (R Z1920 u69 69) u117 117),(R u126 (R u121 Z2997 121) 126),Z5270⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5560,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1124 u94 94),(R Z6841 u28 28),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R Z2186 u108 108),Z3547⟩,⟨⟨(R u65 Z424 65),Z5688,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u91 Z1426 91),(R Z7472 u116 116),(R u91 Z1426 91),(R u91 Z1426 91)⟩,Z2461,Z4494⟩,⟨⟨Z637,Z5845,Z637,Z637⟩,Z1755,(R u126 Z2809 126),Z4860⟩,⟨⟨Z881,Z6370,Z881,Z881⟩,(R u104 Z1966 104),(R u126 Z3205 126),(R Z5333 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5345 u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 Z894 84),Z6398,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u7 Z1992 7),(R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5567,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),(R Z6859 u108 108),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u107 Z2230 107),Z3610⟩,⟨⟨Z436,(R Z5694 u117 117),Z436,Z436⟩,⟨(R u84 Z1438 84),(R Z7616 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R u104 Z2482 104),Z4562⟩,⟨⟨(R u78 Z680 78),Z5855,(R u78 Z680 78),(R u78 Z680 78)⟩,Z1760,(R u126 Z2818 126),Z4865⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5371 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z961 91),(R Z6546 u28 28),(R u91 Z961 91),(R u91 Z961 91)⟩,(R u104 Z2058 104),Z3325⟩,⟨⟨(R u7 Z306 7),Z5601,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1197,(R Z6892 u95 95),Z1197,Z1197⟩,Z2262,Z3868⟩,⟨⟨(R Z515 u43 43),Z5736,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R (R Z1579 u27 27) u63 63),(R (R Z7813 u108 108) u116 116),(R (R Z1579 u27 27) u63 63),(R (R Z1579 u27 27) u63 63)⟩,(R Z2556 u117 117),Z4674⟩,⟨⟨(R u7 Z720 7),Z6002,(R u7 Z720 7),(R u7 Z720 7)⟩,(R u107 Z1805 107),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z4896⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5401 u90 90),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1032,(R Z6658 u108 108),Z1032,Z1032⟩,(R u104 Z2078 104),Z3388⟩,⟨⟨(R u71 Z331 71),Z5640,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1225 84),(R Z7020 u116 116),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u126 Z2382 126),Z4247⟩,⟨⟨Z557,Z5771,Z557,Z557⟩,(R u65 Z1694 65),Z2623,(R Z4789 u90 90)⟩,⟨⟨Z783,Z6110,Z783,Z783⟩,(R u104 Z1851 104),(R u57 Z2947 57),Z5245⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5525,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1079,(R Z6760 u108 108),Z1079,Z1079⟩,Z2140,Z3498⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z5667,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z7275,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u107 Z2434 107),Z4443⟩,⟨⟨(R Z596 u108 108),Z5825,(R Z596 u108 108),(R Z596 u108 108)⟩,Z1740,Z2674,Z4835⟩,⟨⟨(R u65 Z843 65),Z6294,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z5286⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5349 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z906 84),Z6446,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u7 Z1997 7),(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨Z270,Z5572,Z270,Z270⟩,⟨(R u7 Z1141 7),(R Z6867 u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R (R u107 Z2239 107) u108 108) u123 123),Z3642⟩,⟨⟨Z460,Z5699,Z460,Z460⟩,⟨Z1464,(R Z7714 u108 108),Z1464,Z1464⟩,(R u104 Z2495 104),Z4582⟩,⟨⟨(R (R u78 Z699 78) u94 94),(R Z5864 u117 117),(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,Z1764,Z2828,Z4880⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5378 u90 90) u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1001 84),(R Z6574 u95 95),(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u104 Z2064 104),Z3352⟩,⟨⟨(R u7 Z314 7),Z5610,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u84 Z1209 84),(R Z6897 u108 108),(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4010⟩,⟨⟨(R u91 Z522 91),Z5744,(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7830 u116 116),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4695 u117 117)⟩,⟨⟨(R u71 Z733 71),Z6026,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1820,Z2908,(R Z5198 u90 90)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5406 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1046,(R Z6698 u108 108),Z1046,Z1046⟩,(R u104 Z2082 104),Z3424⟩,⟨⟨(R u7 Z335 7),Z5650,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1232,(R (R Z7133 u28 28) u108 108),Z1232,Z1232⟩,(R u126 (R u78 Z2390 78) 126),(R Z4286 u90 90)⟩,⟨⟨(R (R Z569 u28 28) u140 140),Z5777,(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,(R u65 Z1701 65),Z2655,(R Z4794 u90 90)⟩,⟨⟨Z790,(R Z6130 u28 28),Z790,Z790⟩,Z1874,(R u121 Z2953 121),Z5253⟩⟩,⟨⟨⟨(R Z164 u20 20),Z5529,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z6789 u108 108),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3505⟩,⟨⟨Z387,Z5680,Z387,Z387⟩,⟨(R u91 Z1381 91),Z7326,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u127 (R u107 Z2439 107) 127),Z4458⟩,⟨⟨(R Z620 u14 14),(R Z5833 u117 117),(R Z620 u14 14),(R Z620 u14 14)⟩,Z1746,Z2683,Z4843⟩,⟨⟨(R u65 Z851 65),Z6326,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u104 Z1951 104),(R (R Z3119 u116 116) u123 123),(R Z5294 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z5356 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),(R Z6494 u28 28),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u104 (R u71 Z2013 71) 104),(R u126 Z3302 126)⟩,⟨⟨(R u78 Z290 78),Z5584,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R u7 Z1149 7),Z6884,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2254,Z3651⟩,⟨⟨(R u78 Z473 78),Z5705,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1490,(R (R (R Z7764 u28 28) u108 108) u116 116),Z1490,Z1490⟩,(R u57 Z2509 57),Z4641⟩,⟨⟨(R (R u78 Z704 78) u94 94),Z5958,(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,(R Z1789 u43 43),Z2858,(R Z4885 u117 117)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5391 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1010 84),(R Z6614 u108 108),(R u84 Z1010 84),(R u84 Z1010 84)⟩,(R u104 Z2070 104),Z3359⟩,⟨⟨(R u71 Z319 71),Z5614,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u84 Z1215 84),Z6910,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2336,Z4027⟩,⟨⟨(R u107 (R u91 Z538 91) 107),Z5761,(R u107 (R u91 Z538 91) 107),(R u107 (R u91 Z538 91) 107)⟩,(R (R Z1655 u94 94) u95 95),(R Z2608 u116 116),Z4723⟩,⟨⟨(R u71 Z746 71),Z6058,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1827,(R u104 Z2920 104),(R (R Z5204 u90 90) u117 117)⟩⟩,⟨⟨⟨Z88,(R (R Z5412 u90 90) u117 117),Z88,Z88⟩,⟨Z1060,Z6724,Z1060,Z1060⟩,(R u121 Z2115 121),Z3430⟩,⟨⟨(R u7 Z340 7),Z5657,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1254 57),Z7182,(R u57 Z1254 57),(R u57 Z1254 57)⟩,Z2401,(R Z4307 u90 90)⟩,⟨⟨Z580,(R Z5783 u117 117),Z580,Z580⟩,Z1712,(R (R Z2663 u116 116) u123 123),Z4816⟩,⟨⟨(R u78 Z798 78),(R Z6162 u116 116),(R u78 Z798 78),(R u78 Z798 78)⟩,Z1899,(R (R (R u121 Z2964 121) u123 123) u125 125),Z5261⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5543,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1114,Z6832,Z1114,Z1114⟩,Z2180,Z3521⟩,⟨⟨(R u65 Z418 65),Z5684,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z7419 u108 108),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,(R u127 (R u107 Z2444 107) 127),Z4471⟩,⟨⟨(R u78 Z631 78),Z5840,(R u78 Z631 78),(R u78 Z631 78)⟩,Z1752,(R (R (R Z2741 u54 54) u61 61) u181 181),Z4849⟩,⟨⟨Z859,Z6358,Z859,Z859⟩,(R u104 Z1962 104),(R u126 Z3201 126),(R Z5308 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5360 u90 90),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 (R u84 Z948 84) 91),(R Z6518 u108 108),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,(R u71 Z2021 71),(R u126 Z3306 126)⟩,⟨⟨(R Z296 u69 69),(R Z5594 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u71 Z1167 71),Z6888,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2258,Z3800⟩,⟨⟨(R u78 Z484 78),Z5729,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z7799 u108 108),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u121 Z2541 121),Z4654⟩,⟨⟨(R u7 Z713 7),Z5986,(R u7 Z713 7),(R u7 Z713 7)⟩,Z1794,(R u127 Z2869 127),(R Z4890 u117 117)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5397 u90 90),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1020 84) u116 116),Z6630,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u104 Z2074 104),Z3382⟩,⟨⟨(R u71 Z327 71),Z5632,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1221 84),Z6985,(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2346 u125 125),Z4203⟩,⟨⟨Z550,Z5766,Z550,Z550⟩,(R u1 Z1666 1),Z2613,Z4777⟩,⟨⟨Z778,(R Z6086 u108 108),Z778,Z778⟩,Z1834,(R u57 Z2940 57),Z5227⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5519,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z6746 u116 116),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u121 (R u107 Z2123 107) 121),Z3472⟩,⟨⟨(R u71 Z363 71),Z5661,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1279 121),(R Z7244 u108 108),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u127 Z2430 127),Z4415⟩,⟨⟨Z589,Z5818,Z589,Z589⟩,Z1726,Z2668,Z4828⟩,⟨⟨(R u1 Z814 1),Z6206,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1921 u69 69) u117 117),(R u57 Z3020 57),Z5272⟩⟩,⟨⟨⟨Z189,Z5561,Z189,Z189⟩,⟨(R Z1126 u94 94),(R (R Z6844 u28 28) u108 108),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2187,Z3548⟩,⟨⟨(R u65 Z427 65),(R Z5689 u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u91 (R u84 Z1428 84) 91),(R (R Z7484 u108 108) u116 116),(R u91 (R u84 Z1428 84) 91),(R u91 (R u84 Z1428 84) 91)⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4502⟩,⟨⟨Z641,(R Z5847 u117 117),Z641,Z641⟩,Z1756,(R u126 Z2812 126),Z4861⟩,⟨⟨Z882,Z6374,Z882,Z882⟩,Z1969,(R u126 Z3207 126),(R Z5338 u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23308 ok23308)
