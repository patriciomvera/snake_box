import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s35696 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3219847) (lf 90117) (lf 90117)) (node (lf 774711505958748292) (lf 11275157544) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 58829979623499) (lf 136347495776314) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856913457) (lf 1130514568150859812) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 81000834017453136398098442) (lf 131950724382778) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 95119232770189) (lf 8855301941074556616748) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916691) (lf 123159664394326) (lf 14295916691) (lf 14295916691)) (node (lf 8121147497) (lf 5534689831825006821388) (lf 8121147497) (lf 8121147497))) (node (node (lf 10537312403) (lf 774704904525938716) (lf 10537312403) (lf 10537312403)) (node (lf 134152566636692) (lf 112162266251316) (lf 134152566636692) (lf 134152566636692)) (node (lf 15101305045) (lf 1035945568885309526) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 8560081973902582349860) (lf 3162395) (lf 3162395))) (node (node (lf 33537319477269) (lf 8855446047466539712540) (lf 33537319477269) (lf 33537319477269)) (node (lf 12819284126) (lf 136351656640566) (lf 12819284126) (lf 12819284126)) (node (lf 15638257891) (lf 1130496974353940492) (lf 15638257891) (lf 15638257891)) (lf 3178833))) (node (node (node (lf 1597579) (lf 810733704162213916) (lf 1597579) (lf 1597579)) (node (lf 57727649128485) (lf 8855401018067335692328) (lf 57727649128485) (lf 57727649128485)) (node (lf 1495239061920104516) (lf 7896161332227578953792) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1085497268139327664) (lf 1130534359763107882) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 647179) (lf 819211) (lf 647179) (lf 647179)) (node (lf 35737416605737) (lf 9150539918246993887276) (lf 35737416605737) (lf 35737416605737)) (node (lf 1761367) (lf 136354475212896) (lf 1761367) (lf 1761367)) (node (lf 7986864223) (lf 6051225687487578062860) (lf 7986864223) (lf 7986864223))) (node (node (lf 1237015) (lf 8855247889082935050268) (lf 1237015) (lf 1237015)) (node (lf 3691421737) (lf 9150503893848021368884) (lf 3691421737) (lf 3691421737)) (node (lf 105784551419033653416149022) (lf 1080987063388242016) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3162411) (lf 8781587024572645507120) (lf 3162411) (lf 3162411))) (node (node (lf 2080595991) (lf 774711500924616744) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1008911876090232890) (lf 4765294659) (lf 4765294659)) (node (lf 66527500754985) (lf 1130507970007253012) (lf 66527500754985) (lf 66527500754985)) (lf 3473755))) (node (node (node (lf 10000343173) (lf 92368305602600) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289445) (lf 1116985074618548264) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465223) (lf 1080969471202115648) (lf 5436465223) (lf 5436465223)) (node (lf 2056419) (lf 1130531062570352702) (lf 2056419) (lf 2056419))) (node (node (lf 3288604689) (lf 9329000538) (lf 3288604689) (lf 3288604689)) (node (lf 106114751733905) (lf 1080958476085968940) (lf 106114751733905) (lf 106114751733905)) (node (lf 118211661586583) (lf 1117004865827799116) (lf 118211661586583) (lf 118211661586583)) (node (lf 3318163) (lf 6051225691885624573972) (lf 3318163) (lf 3318163))) (node (node (lf 10134659209) (lf 1080949679992553500) (lf 10134659209) (lf 10134659209)) (node (lf 34638576115755) (lf 1008905279289163828) (lf 34638576115755) (lf 34638576115755)) (node (lf 123710025212121) (lf 137999716098084) (lf 123710025212121) (lf 123710025212121)) (node (lf 3473719) (lf 8560262135479863541828) (lf 3473719) (lf 3473719))) (node (node (lf 10625756950164884652048) (lf 100066832859176) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 15235375299) (lf 963882476215304250) (lf 15235375299) (lf 15235375299)) (node (lf 136355549880488) (lf 1103509462121775126) (lf 136355549880488) (lf 136355549880488)) (lf 3408231))) (node (node (node (lf 11342520453) (lf 1116987274916986924) (lf 11342520453) (lf 11342520453)) (node (lf 94569476931722) (lf 864785690750566444) (lf 94569476931722) (lf 94569476931722)) (node (lf 132506252353741) (lf 13690945612) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147495) (lf 1130534361910591562) (lf 8121147495) (lf 8121147495))) (node (node (lf 12013707411) (lf 7822176177757792567324) (lf 12013707411) (lf 12013707411)) (node (lf 12148170915) (lf 98962757861428) (lf 12148170915) (lf 12148170915)) (node (lf 136903762043093) (lf 1080980466318475348) (lf 136903762043093) (lf 136903762043093)) (node (lf 3293453) (lf 8781695096670051434518) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 10469851164) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094074909) (lf 100062672142390) (lf 4094074909) (lf 4094074909)) (node (lf 15504007363) (lf 1130511267736879112) (lf 15504007363) (lf 15504007363)) (lf 3178821)) (node (node (lf 55528894275619) (lf 105564391079976) (lf 55528894275619) (lf 55528894275619)) (node (lf 1630279) (lf 123151745499194) (lf 1630279) (lf 1630279)) (node (lf 62129856929839) (lf 137999715434528) (lf 62129856929839) (lf 62129856929839)) (lf 3441009)))) (node (node (node (node (lf 155659) (lf 3441021) (lf 155659) (lf 155659)) (node (lf 12282306723) (lf 8855355982071061905448) (lf 12282306723) (lf 12282306723)) (node (lf 99740291179273090748661770) (lf 117660629778496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1657386792662138928) (lf 1130531060825522212) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 95118293049477) (lf 918839882200645643) (lf 95118293049477) (lf 95118293049477)) (node (lf 792728653582860428) (lf 117659287601196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 48933972254741) (lf 131955757547606) (lf 48933972254741) (lf 48933972254741)) (node (lf 136905708437736) (lf 6272559594774731063308) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 117110136283283) (lf 6715425576528734748700) (lf 117110136283283) (lf 117110136283283)) (node (lf 7986405399) (lf 123157382692916) (lf 7986405399) (lf 7986405399)) (node (lf 14832803997) (lf 9150621006130030886998) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 8560226089090658467876) (lf 3375389) (lf 3375389))) (node (node (lf 10478020867438799912972) (lf 1116978477548732444) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 4362592289) (lf 9150548930943806783542) (lf 4362592289) (lf 4362592289)) (node (lf 16040911075) (lf 1130514566540247052) (lf 16040911075) (lf 16040911075)) (lf 3342673))) (node (node (node (lf 873787397950750852) (lf 1008892087766876188) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 3288670217) (lf 1080956277062582312) (lf 3288670217) (lf 3288670217)) (node (lf 114912724082829) (lf 954868681233039424) (lf 114912724082829) (lf 114912724082829)) (node (lf 811091) (lf 1130514568956166192) (lf 811091) (lf 811091))) (node (node (lf 1187979) (lf 16107266160) (lf 1187979) (lf 1187979)) (node (lf 62126769446953) (lf 9150548925446248644652) (lf 62126769446953) (lf 62126769446953)) (node (lf 52232641470535) (lf 16643981412) (lf 52232641470535) (lf 52232641470535)) (node (lf 210014640652382) (lf 1044912086343483404) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1252047979033059346) (lf 100066027552796) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 8120623145) (lf 8486457135990288580660) (lf 8120623145) (lf 8120623145)) (node (lf 15034212510) (lf 1117015860944126048) (lf 15034212510) (lf 15034212510)) (node (lf 3457325) (lf 8560172060188781084734) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 810740295796162600) (lf 6375596055) (lf 6375596055)) (node (lf 5570617411) (lf 1080969471201902650) (lf 5570617411) (lf 5570617411)) (node (lf 66528037642281) (lf 1130534358286712852) (lf 66528037642281) (lf 66528037642281)) (lf 3318163))) (node (node (node (lf 11074117765) (lf 1080956278874701864) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 98967589650476) (lf 1400875) (lf 1400875)) (node (lf 6375989323) (lf 8855446067257749012544) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 1130522266879852612) (lf 1859763) (lf 1859763))) (node (node (lf 11879456909) (lf 131950724382820) (lf 11879456909) (lf 11879456909)) (node (lf 864788446778294416) (lf 7084369478396991160372) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9076798002144061571270) (lf 9150666036628746534988) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3514795) (lf 1044916484389994516) (lf 3514795) (lf 3514795))) (node (node (lf 10067542152) (lf 7896071240443822080028) (lf 10067542152) (lf 10067542152)) (node (lf 11584834534455804051498) (lf 9150593965840568942644) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123709958095064) (lf 138002266234954) (lf 123709958095064) (lf 123709958095064)) (node (lf 3227961) (lf 8191291228506517274698) (lf 3227961) (lf 3227961))) (node (node (lf 1335331) (lf 864783491727310888) (lf 1335331) (lf 1335331)) (node (lf 55531042021443) (lf 1117004865827602490) (lf 55531042021443) (lf 55531042021443)) (node (lf 58830516477995) (lf 1130493676758532122) (lf 58830516477995) (lf 58830516477995)) (lf 3309929))) (node (node (node (lf 221195) (lf 954862086377865268) (lf 221195) (lf 221195)) (node (lf 33538393350187) (lf 94564040261676) (lf 33538393350187) (lf 33538393350187)) (node (lf 131956429430988) (lf 13691076684) (lf 131956429430988) (lf 131956429430988)) (node (lf 974935) (lf 1103509466550960216) (lf 974935) (lf 974935))) (node (node (lf 14161207443) (lf 8486258964412544385052) (lf 14161207443) (lf 14161207443)) (node (lf 1482805) (lf 1116991671687921716) (lf 1482805) (lf 1482805)) (node (lf 16711885015) (lf 9150621005030519259220) (lf 16711885015) (lf 16711885015)) (node (lf 3260687) (lf 7231979445490303877146) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 9150503880653881835548) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592315) (lf 864791190724673590) (lf 4362592315) (lf 4362592315)) (node (lf 57731139018789) (lf 1130522262853320712) (lf 57731139018789) (lf 57731139018789)) (lf 3211591)) (node (node (lf 55528894341157) (lf 8265006128515753967656) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468229559387799623) (lf 123152013983802) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 7449960551) (lf 138001863180320) (lf 7449960551) (lf 7449960551)) (lf 3391859)))) (node (node (node (node (lf 548899) (lf 3359103) (lf 548899) (lf 548899)) (node (lf 12215189666) (lf 954855486690852904) (lf 12215189666) (lf 12215189666)) (node (lf 13691871370) (lf 126456722931776) (lf 13691871370) (lf 13691871370)) (node (lf 132507192074417) (lf 1130507971483648042) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 6346382602072256233604) (lf 1116998270033264704) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1062946280693858444) (lf 126455380754476) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308436063486509076) (lf 15435874394) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 958525) (lf 7305577262904345001996) (lf 958525) (lf 958525))) (node (node (lf 12147925125) (lf 7527082315773431414812) (lf 12147925125) (lf 12147925125)) (node (lf 12819292339) (lf 131953475846196) (lf 12819292339) (lf 12819292339)) (node (lf 6510338139) (lf 1117015860944044122) (lf 6510338139) (lf 6510338139)) (node (lf 3211553) (lf 8781695104366632828964) (lf 3211553) (lf 3211553))) (node (node (lf 120956816408716) (lf 1116978477548781596) (lf 120956816408716) (lf 120956816408716)) (node (lf 4362477601) (lf 9150620988537844842550) (lf 4362477601) (lf 4362477601)) (node (lf 16577781959) (lf 1130531059214909452) (lf 16577781959) (lf 16577781959)) (lf 3490133))) (node (node (node (lf 2483101701) (lf 774711504212951080) (lf 2483101701) (lf 2483101701)) (node (lf 10920940892388331913224) (lf 1008898682622050344) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 130305886822541) (lf 8265105220901695832128) (lf 130305886822541) (lf 130305886822541)) (node (lf 2023669) (lf 1130531061630828592) (lf 2023669) (lf 2023669))) (node (node (lf 1187857) (lf 1117004867103031372) (lf 1187857) (lf 1187857)) (node (lf 91882494649641645491159056) (lf 1116987273641672748) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 103367511432038939215151126) (lf 16107044970) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3187075) (lf 8560054939110678544396) (lf 3187075) (lf 3187075))) (node (node (lf 14429642899) (lf 10469457948) (lf 14429642899) (lf 14429642899)) (node (lf 8120705065) (lf 8265105214304626065460) (lf 8120705065) (lf 8120705065)) (node (lf 53332690018385) (lf 136347495776356) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 8781587032269226901566) (lf 3244337) (lf 3244337))) (node (node (lf 14966579355) (lf 7822230227550390878248) (lf 14966579355) (lf 14966579355)) (node (lf 13356277955) (lf 14362001466) (lf 13356277955) (lf 13356277955)) (node (lf 136905372803303) (lf 1130496975025029142) (lf 136905372803303) (lf 136905372803303)) (lf 3514795))) (node (node (node (lf 13221798021) (lf 819749699509993516) (lf 13221798021) (lf 13221798021)) (node (lf 32438747488291) (lf 8264952087519248678956) (lf 32438747488291) (lf 32438747488291)) (node (lf 7449862223) (lf 1035933474525855808) (lf 7449862223) (lf 7449862223)) (node (lf 958565) (lf 1130514570432561222) (lf 958565) (lf 958565))) (node (node (lf 14027202705) (lf 136348770959466) (lf 14027202705) (lf 14027202705)) (node (lf 1080969475564830864) (lf 9150404814656219037748) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 9076798002144061472918) (lf 1008922871206723668) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3211529) (lf 8560226080294565445652) (lf 3211529) (lf 3211529))) (node (node (lf 14496743560) (lf 864776897476165660) (lf 14496743560) (lf 14496743560)) (node (lf 4362575931) (lf 9150620987438333214772) (lf 4362575931) (lf 4362575931)) (node (lf 1859683) (lf 1130484879457419272) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 8560289168072744091736) (lf 3391803) (lf 3391803))) (node (node (lf 1351843) (lf 963862685005856808) (lf 1351843) (lf 1351843)) (node (lf 11953940561512599404548) (lf 1080980466318344250) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16175177933) (lf 1130511268944838682) (lf 16175177933) (lf 16175177933)) (lf 3457387))) (node (node (node (lf 1269899) (lf 1116991672963498036) (lf 1269899) (lf 1269899)) (node (lf 33538393350181) (lf 1116987273641410604) (lf 33538393350181) (lf 33538393350181)) (node (lf 1728595) (lf 14227816532) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 1130534363923857512) (lf 7986667575) (lf 7986667575))) (node (node (lf 1220629) (lf 6641602571436743295004) (lf 1220629) (lf 1220629)) (node (lf 4094074901) (lf 7896071253637961613364) (lf 4094074901) (lf 4094074901)) (node (lf 16711950553) (lf 117654455795798) (lf 16711950553) (lf 16711950553)) (node (lf 3195157) (lf 1071964470836232224) (lf 3195157) (lf 3195157))) (node (node (lf 85772310036618) (lf 9150539909450900865052) (lf 85772310036618) (lf 85772310036618)) (node (lf 4228341807) (lf 116560447045686) (lf 4228341807) (lf 4228341807)) (node (lf 13134604255219358924836) (lf 1130534357481406472) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3342663)) (node (node (lf 95119098552483) (lf 9150449844055423057960) (lf 95119098552483) (lf 95119098552483)) (node (lf 15436669122) (lf 1117015860944044090) (lf 15436669122) (lf 15436669122)) (node (lf 16108085478) (lf 138003608223776) (lf 16108085478) (lf 16108085478)) (lf 3252619)))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 1335429) (lf 1335429)) (node (lf 15436529826) (lf 963862685274521640) (lf 15436529826) (lf 15436529826)) (node (lf 44535388921925) (lf 7896125303430559924288) (lf 44535388921925) (lf 44535388921925)) (node (lf 1085498367919587536) (lf 1130517867088445482) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 7527046286980775231620) (lf 14362435670) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 4228243499) (lf 9150503889449974857772) (lf 4228243499) (lf 4228243499)) (node (lf 9003002018649834406036) (lf 15033204832) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2007277) (lf 8191020978444014092300) (lf 2007277) (lf 2007277))) (node (node (lf 117108525670533) (lf 8264952078723155656732) (lf 117108525670533) (lf 117108525670533)) (node (lf 16577454263) (lf 8265060178308352278580) (lf 16577454263) (lf 16577454263)) (node (lf 6510338079) (lf 131948912394330) (lf 6510338079) (lf 6510338079)) (node (lf 3326241) (lf 8781695107665167712298) (lf 3326241) (lf 3326241))) (node (node (lf 2214846491) (lf 7084324435803647606824) (lf 2214846491) (lf 2214846491)) (node (lf 1581246) (lf 918839882200645690) (lf 1581246) (lf 1581246)) (node (lf 66527500755045) (lf 137998641659924) (lf 66527500755045) (lf 66527500755045)) (lf 3424599))) (node (node (node (lf 2483200005) (lf 864783496760524840) (lf 2483200005) (lf 2483200005)) (node (lf 11879653513) (lf 1080956277062664232) (lf 11879653513) (lf 11879653513)) (node (lf 8707854109071898132620) (lf 8855401031261475225664) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056439) (lf 1130514569895690302) (lf 2056439) (lf 2056439))) (node (node (lf 5435957261) (lf 1008923973604081750) (lf 5435957261) (lf 5435957261)) (node (lf 132503030833321) (lf 94565114347564) (lf 132503030833321) (lf 132503030833321)) (node (lf 122610110881943) (lf 1117004865827717196) (lf 122610110881943) (lf 122610110881943)) (node (lf 3252619) (lf 8560262104693537964044) (lf 3252619) (lf 3252619))) (node (node (lf 100615985488019) (lf 85767947239452) (lf 100615985488019) (lf 100615985488019)) (node (lf 1405189058732654632) (lf 8855401024664405458996) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 1585320401457315920) (lf 1117024657037197418) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3375413) (lf 8781695118660283990078) (lf 3375413) (lf 3375413))) (node (node (lf 999903581552459926) (lf 810740299017388072) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 13624729795) (lf 15435874362) (lf 13624729795) (lf 13624729795)) (node (lf 136355549880550) (lf 1130512368188047382) (lf 136355549880550) (lf 136355549880550)) (lf 3457381))) (node (node (node (lf 145136608681988) (lf 963864887586111532) (lf 145136608681988) (lf 145136608681988)) (node (lf 90068884532267570048622602) (lf 7084369473998944649260) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 62128917192721) (lf 1116998268758081600) (lf 62128917192721) (lf 62128917192721)) (node (lf 2007253) (lf 1130534361642156102) (lf 2007253) (lf 2007253))) (node (node (lf 1812111379) (lf 756690503197851676) (lf 1812111379) (lf 1812111379)) (node (lf 3959873587) (lf 954862082686664756) (lf 3959873587) (lf 3959873587)) (node (lf 66526426882133) (lf 8486511196778003169364) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326217) (lf 8560081966206000955414) (lf 3326217) (lf 3326217))) (node (node (lf 32437539397651) (lf 10469720092) (lf 32437539397651) (lf 32437539397651)) (node (lf 4362575925) (lf 864791188308705334) (lf 4362575925) (lf 4362575925)) (node (lf 6778806307) (lf 1130493675550572552) (lf 6778806307) (lf 6778806307)) (lf 3277119)) (node (node (lf 1859747) (lf 1035920280117526568) (lf 1859747) (lf 1859747)) (node (lf 954875284410613892) (lf 117654455763002) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1957999) (lf 1130522264061280282) (lf 1957999) (lf 1957999)) (lf 3309935))) (node (node (node (lf 42334217805837) (lf 9328869434) (lf 42334217805837) (lf 42334217805837)) (node (lf 11068316684945203691532) (lf 864785692495446060) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 5839151171) (lf 14227947604) (lf 5839151171) (lf 5839151171)) (node (lf 16577781975) (lf 8191147077034557440008) (lf 16577781975) (lf 16577781975))) (node (node (lf 46731190509573) (lf 7822194192156302082076) (lf 46731190509573) (lf 46731190509573)) (node (lf 99517816152213) (lf 8486367063997741006900) (lf 99517816152213) (lf 99517816152213)) (node (lf 50033349713947) (lf 1008923970986836054) (lf 50033349713947) (lf 50033349713947)) (node (lf 3227927) (lf 1071984262045827104) (lf 3227927) (lf 3227927))) (node (node (lf 18143888236557) (lf 9150548916650155622428) (lf 18143888236557) (lf 18143888236557)) (node (lf 105565935550622) (lf 12214632502) (lf 105565935550622) (lf 105565935550622)) (node (lf 61029808365639) (lf 1130485979237498892) (lf 61029808365639) (lf 61029808365639)) (lf 3375437)) (node (node (lf 95119098552453) (lf 11275026472) (lf 95119098552453) (lf 95119098552453)) (node (lf 1663051) (lf 126450951569466) (lf 1663051) (lf 1663051)) (node (lf 16108085478) (lf 1130496975964553252) (lf 16108085478) (lf 16108085478)) (lf 3449251))))) (node (node (node (node (node (lf 155653) (lf 3375485) (lf 155653) (lf 155653)) (node (lf 810740302977712260) (lf 131952670539816) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 58829979639883) (lf 1117024657037197370) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129856716849) (lf 1130517866685792292) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 95118293082253) (lf 136348770959418) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390243469) (lf 9150449846254446313516) (lf 97318390243469) (lf 97318390243469)) (node (lf 14430134467) (lf 14362116182) (lf 14430134467) (lf 14430134467)) (node (lf 8121147481) (lf 5682263784414951669772) (lf 8121147481) (lf 8121147481))) (node (node (lf 12147925139) (lf 8486276978811053899804) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 116560312827956) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 1080981565830103126) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 8781505953182282924068) (lf 3195163) (lf 3195163))) (node (node (lf 10478020867438799962132) (lf 9150593952646429409308) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1581121) (lf 954863183272247350) (lf 1581121) (lf 1581121)) (node (lf 131407277777095) (lf 1130500272888872972) (lf 131407277777095) (lf 131407277777095)) (lf 3244369))) (node (node (node (lf 1335443) (lf 10470121500) (lf 1335443) (lf 1335443)) (node (lf 2751766537) (lf 9150548923247225389096) (lf 2751766537) (lf 2751766537)) (node (lf 1495239061920104460) (lf 8265096213702441074752) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974947) (lf 1130507971886301232) (lf 974947) (lf 974947))) (node (node (lf 385055) (lf 1138788) (lf 385055) (lf 385055)) (node (lf 62125695672361) (lf 963864884297777196) (lf 62125695672361) (lf 62125695672361)) (node (lf 52232775721031) (lf 15435874404) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986864191) (lf 6272586616372495335436) (lf 7986864191) (lf 7986864191))) (node (node (lf 47832447049751) (lf 9150395794262824747036) (lf 47832447049751) (lf 47832447049751)) (node (lf 8120623157) (lf 7896161325630509187124) (lf 8120623157) (lf 8120623157)) (node (lf 123710025162911) (lf 1117015860944076896) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195179) (lf 8560262124484747264048) (lf 3195179) (lf 3195179))) (node (node (lf 4228112411) (lf 8264916056523206393896) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 105559827677242) (lf 5033730115) (lf 5033730115)) (node (lf 66528037642341) (lf 1130512368053829652) (lf 66528037642341) (lf 66528037642341)) (lf 3490139))) (node (node (node (lf 11074084997) (lf 92368305684520) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 9150666016837537234984) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376005711) (lf 1116998268757950528) (lf 6376005711) (lf 6376005711)) (node (lf 2056403) (lf 1130534361105285182) (lf 2056403) (lf 2056403))) (node (node (lf 5436088337) (lf 131950724382810) (lf 5436088337) (lf 5436088337)) (node (lf 132504104607913) (lf 1116987273641803820) (lf 132504104607913) (lf 132504104607913)) (node (lf 135804653068487) (lf 8855473095452583051340) (lf 135804653068487) (lf 135804653068487)) (node (lf 3350935) (lf 6272586620770541846548) (lf 3350935) (lf 3350935))) (node (node (lf 14563860629) (lf 1116978477548388380) (lf 14563860629) (lf 14563860629)) (node (lf 34638576115739) (lf 8486511179185817124916) (lf 34638576115739) (lf 34638576115739)) (node (lf 123710025179345) (lf 138000118751274) (lf 123710025179345) (lf 123710025179345)) (node (lf 3522871) (lf 8781650085962545086532) (lf 3522871) (lf 3522871))) (node (node (lf 10625756967207516225564) (lf 819747497198403624) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 8338874188302428700867) (lf 112156226453562) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61030076801099) (lf 1130531059885998102) (lf 61030076801099) (lf 61030076801099)) (lf 3424615))) (node (node (node (lf 11342585993) (lf 98965375107124) (lf 11342585993) (lf 11342585993)) (node (lf 11476942986) (lf 11543199788) (lf 11476942986) (lf 11476942986)) (node (lf 123709085556881) (lf 123158993305676) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147479) (lf 1130525566220091472) (lf 8121147479) (lf 8121147479))) (node (node (lf 14161191059) (lf 7895963154052764991516) (lf 14161191059) (lf 14161191059)) (node (lf 12148170899) (lf 1035926877187293236) (lf 12148170899) (lf 12148170899)) (node (lf 14564384981) (lf 1117009263874310228) (lf 14564384981) (lf 14564384981)) (node (lf 3162383) (lf 738675003700281370) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 131951865233436) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094009373) (lf 1116992771199549494) (lf 4094009373) (lf 4094009373)) (node (lf 15504007331) (lf 1130512367248523272) (lf 15504007331) (lf 15504007331)) (lf 3227973)) (node (node (lf 29140078370853) (lf 7527136365566029725736) (lf 29140078370853) (lf 29140078370853)) (node (lf 1468220762757849154) (lf 7114276922) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 7584211047) (lf 138000118136864) (lf 7584211047) (lf 7584211047)) (lf 3457393)))) (node (node (node (node (lf 548875) (lf 3473789) (lf 548875) (lf 548875)) (node (lf 15503532195) (lf 9150503887250951602216) (lf 15503532195) (lf 15503532195)) (node (lf 99740291233317385855918090) (lf 12885639232) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1657386792259289136) (lf 1130534359360454692) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 112710479093893) (lf 1008911876090232843) (lf 112710479093893) (lf 112710479093893)) (node (lf 1062946280693907620) (lf 11543461932) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12544308436063486623812) (lf 136353804124246) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905708437720) (lf 6493920523659648335884) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10537312389) (lf 810733698726395932) (lf 10537312389) (lf 10537312389)) (node (lf 34638307680279) (lf 12080414772) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832738461) (lf 1117010363385987158) (lf 14832738461) (lf 14832738461)) (node (lf 3490077) (lf 8781587017975575740452) (lf 3490077) (lf 3490077))) (node (node (lf 86322065875085) (lf 1035913683316555804) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 100062672404534) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007367) (lf 1130517865075179532) (lf 15504007367) (lf 15504007367)) (lf 3375445))) (node (node (node (lf 1089541) (lf 85771235917852) (lf 1089541) (lf 1089541)) (node (lf 7046832169) (lf 1116985074618417192) (lf 7046832169) (lf 7046832169)) (node (lf 112713566560397) (lf 8855392024062220468288) (lf 112713566560397) (lf 112713566560397)) (node (lf 811059) (lf 1130517867491098672) (lf 811059) (lf 811059))) (node (node (lf 1302673) (lf 16644137080) (lf 1302673) (lf 1302673)) (node (lf 91880723694654925561987088) (lf 1008900880974168108) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 47834326425623) (lf 15435907174) (lf 47834326425623) (lf 47834326425623)) (node (lf 210014640652350) (lf 1071933684510359564) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1252047979033116695) (lf 8264961085922410414108) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 4362510377) (lf 8855392017465150701620) (lf 4362510377) (lf 4362510377)) (node (lf 123160269340830) (lf 9150666047623862812768) (lf 123160269340830) (lf 123160269340830)) (node (lf 3522861) (lf 8781532989073698357310) (lf 3522861) (lf 3522861))) (node (node (lf 6375858207) (lf 7084360464600666636328) (lf 6375858207) (lf 6375858207)) (node (lf 6644359235) (lf 1116998268757737530) (lf 6644359235) (lf 6644359235)) (node (lf 13282160193960349040680) (lf 1130488178931875862) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3408225))) (node (node (node (lf 13221601413) (lf 1116985074618007563) (lf 13221601413) (lf 13221601413)) (node (lf 32438747504683) (lf 7822230229749414133804) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731147) (lf 9150593972437638709312) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 1130525565414785092) (lf 1728691) (lf 1728691))) (node (node (lf 14026940557) (lf 136348770959460) (lf 14026940557) (lf 14026940557)) (node (lf 1080969475564863656) (lf 100067638165556) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 8191327264458147414166) (lf 963886874530332756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3547567) (lf 8560027921910960783380) (lf 3547567) (lf 3547567))) (node (node (lf 118757323341960) (lf 864776896402423836) (lf 118757323341960) (lf 118757323341960)) (node (lf 11584834534455804051482) (lf 98963160858676) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 123709958095056) (lf 138003608412254) (lf 123709958095056) (lf 123709958095056)) (node (lf 3277113) (lf 8560262138778398425162) (lf 3277113) (lf 3277113))) (node (node (lf 2885984291) (lf 11274764328) (lf 2885984291) (lf 2885984291)) (node (lf 55531042086981) (lf 963886874261880890) (lf 55531042086981) (lf 55531042086981)) (node (lf 1630363545429098570) (lf 1130496975293464602) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359083))) (node (node (node (lf 352267) (lf 963869285632622644) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 1008900880973905964) (lf 26941055131661) (lf 26941055131661)) (node (lf 123159329734800) (lf 131955086458956) (lf 123159329734800) (lf 123159329734800)) (node (lf 974903) (lf 1130531064717836382) (lf 974903) (lf 974903))) (node (node (lf 12013756563) (lf 756690506419077148) (lf 12013756563) (lf 12013756563)) (node (lf 3557187621) (lf 105565196386356) (lf 3557187621) (lf 3557187621)) (node (lf 136904298930389) (lf 1080980466318524500) (lf 136904298930389) (lf 136904298930389)) (node (lf 3293455) (lf 1044925280483049504) (lf 3293455) (lf 3293455))) (node (node (lf 87421711769747) (lf 8265096193911231774748) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592311) (lf 864791191127326774) (lf 4362592311) (lf 4362592311)) (node (lf 13134604255219359170628) (lf 1130525561388253192) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3227975)) (node (node (lf 55528894275589) (lf 864783494143279144) (lf 55528894275589) (lf 55528894275589)) (node (lf 12027736550504854511682) (lf 1035951066443415610) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7449960527) (lf 138001997414432) (lf 7449960527) (lf 7449960527)) (lf 3424627)))) (node (node (node (node (lf 9518817198302440800260) (lf 3383707) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 15436415138) (lf 954855487093506088) (lf 15436415138) (lf 15436415138)) (node (lf 112163810721930) (lf 12885770304) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507191877809) (lf 1130511270018580522) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 7526974222789667537028) (lf 13691347020) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 11543593004) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530437) (lf 868442) (lf 119311307530437) (lf 119311307530437)) (node (lf 25502318652) (lf 7453151215494289850380) (lf 25502318652) (lf 25502318652))) (node (node (lf 14295408773) (lf 7822230220953321111580) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841239) (lf 136351522422836) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510338135) (lf 7114358874) (lf 6510338135) (lf 6510338135)) (node (lf 3244321) (lf 8560081977201117233194) (lf 3244321) (lf 3244321))) (node (node (lf 990878240020267148) (lf 9150666010240467468316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11806208975238779502624) (lf 1080963973644107830) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 9076870068535266394310) (lf 1130534357749841932) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3539285))) (node (node (node (lf 4630585349) (lf 810740301231980584) (lf 4630585349) (lf 4630585349)) (node (lf 11879653541) (lf 8855446054063609479208) (lf 11879653541) (lf 11879653541)) (node (lf 8707854109071898132676) (lf 963875880085143616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056437) (lf 1130534360165761072) (lf 2056437) (lf 2056437))) (node (node (lf 1140957193) (lf 963886877818667092) (lf 1140957193) (lf 1140957193)) (node (lf 91882494649641645356941328) (lf 1008900881242652716) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 103367511405016791359471638) (lf 16643981418) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3195139) (lf 8560081960708442816524) (lf 3195139) (lf 3195139))) (node (node (lf 12282224791) (lf 918820090991296540) (lf 12282224791) (lf 12282224791)) (node (lf 1405158271735988264) (lf 963869283015376948) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 53332690018337) (lf 1117024657037197412) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260721) (lf 8191327250706466537534) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 810740297943646248) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 737338) (lf 13624713411) (lf 13624713411)) (node (lf 132506789404841) (lf 1130500273559961622) (lf 132506789404841) (lf 132506789404841)) (lf 3375461))) (node (node (node (lf 7231862348606289805445) (lf 94567328596012) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831894059) (lf 810742497637990444) (lf 58827831894059) (lf 58827831894059)) (node (lf 1712209) (lf 8855473088855513284672) (lf 1712209) (lf 1712209)) (node (lf 958549) (lf 1130517868967493702) (lf 958549) (lf 958549))) (node (node (lf 936845489248239752) (lf 1117024658312331376) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 1466419) (lf 864790088797077556) (lf 1466419) (lf 1466419)) (node (lf 9076798001593970114710) (lf 1035944469373599828) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3227913) (lf 8560289130689348747284) (lf 3227913) (lf 3227913))) (node (node (lf 14496727176) (lf 9150449837458353291292) (lf 14496727176) (lf 14496727176)) (node (lf 4094124085) (lf 1080962874132480052) (lf 4094124085) (lf 4094124085)) (node (lf 6913040483) (lf 1130485978969063432) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 8781695132953935151192) (lf 3440955) (lf 3440955))) (node (node (lf 11476967587) (lf 92365017006120) (lf 11476967587) (lf 11476967587)) (node (lf 117111747289283) (lf 1117009263874179130) (lf 117111747289283) (lf 117111747289283)) (node (lf 16175177901) (lf 1130512368456482842) (lf 16175177901) (lf 16175177901)) (lf 3539307))) (node (node (node (lf 1400971) (lf 12214951990) (lf 1400971) (lf 1400971)) (node (lf 26941055082509) (lf 105564659515436) (lf 26941055082509) (lf 26941055082509)) (node (lf 5839167571) (lf 123159530176596) (lf 5839167571) (lf 5839167571)) (node (lf 16712130791) (lf 5460866824533992112136) (lf 16712130791) (lf 16712130791))) (node (node (lf 29139004465171) (lf 774704901707366428) (lf 29139004465171) (lf 29139004465171)) (node (lf 3557072917) (lf 864790090541957172) (lf 3557072917) (lf 3557072917)) (node (lf 1117015867454570708) (lf 1035945568885227606) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 3227925) (lf 1044946171204288544) (lf 3227925) (lf 3227925))) (node (node (lf 86871821664394) (lf 963856088875843612) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228341791) (lf 117659958689846) (lf 4228341791) (lf 4228341791)) (node (lf 1892455) (lf 666609718516678668) (lf 1892455) (lf 1892455)) (lf 3162443)) (node (node (lf 99517145063587) (lf 112161460944936) (lf 99517145063587) (lf 99517145063587)) (node (lf 126458200121538) (lf 7114358842) (lf 126458200121538) (lf 126458200121538)) (node (lf 16108085478) (lf 134705744511008) (lf 16108085478) (lf 16108085478)) (lf 3375481)))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 1597573) (lf 1597573)) (node (lf 1384489) (lf 8265105207707556298792) (lf 1384489) (lf 1384489)) (node (lf 44535388921869) (lf 8486421113790339317824) (lf 44535388921869) (lf 44535388921869)) (node (lf 1085498367919587504) (lf 1130525563669954602) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 253969) (lf 1138778) (lf 253969) (lf 253969)) (node (lf 7449468971) (lf 954857685714108460) (lf 7449468971) (lf 7449468971)) (node (lf 9002984002601856041108) (lf 126458870415456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007261) (lf 8559955859918876213260) (lf 2007261) (lf 2007261))) (node (node (lf 117110136348821) (lf 810733701544968220) (lf 117110136348821) (lf 117110136348821)) (node (lf 16577388695) (lf 918833286741590068) (lf 16577388695) (lf 16577388695)) (node (lf 6376087639) (lf 136347495776346) (lf 6376087639) (lf 6376087639)) (node (lf 3178789) (lf 8560172052492199690288) (lf 3178789) (lf 3178789))) (node (node (lf 2214846487) (lf 94569274638376) (lf 2214846487) (lf 2214846487)) (node (lf 12953567408) (lf 954868679756480570) (lf 12953567408) (lf 12953567408)) (node (lf 57731273498665) (lf 1130493676355878932) (lf 57731273498665) (lf 57731273498665)) (lf 3490135))) (node (node (node (lf 4630683653) (lf 11274616843) (lf 4630683653) (lf 4630683653)) (node (lf 15637815465) (lf 1116985074618499112) (lf 15637815465) (lf 15637815465)) (node (lf 8707854107422429315212) (lf 9150548936441364922432) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2023651) (lf 1130517868430622782) (lf 2023651) (lf 2023651))) (node (node (lf 2214731785) (lf 117657073123414) (lf 2214731785) (lf 2214731785)) (node (lf 106114751766673) (lf 1116987273641754668) (lf 106114751766673) (lf 106114751766673)) (node (lf 135804250415303) (lf 9150593979034708475980) (lf 135804250415303) (lf 135804250415303)) (node (lf 3260675) (lf 8560289126291302236172) (lf 3260675) (lf 3260675))) (node (node (lf 118209782145171) (lf 1008892084880883740) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638710399019) (lf 9150548929844295155764) (lf 34638710399019) (lf 34638710399019)) (node (lf 1585320401457315872) (lf 137997837049864) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3424565) (lf 7969930296323065118788) (lf 3424565) (lf 3424565))) (node (node (lf 53328528793629) (lf 8855247895680004816936) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161600707) (lf 868410) (lf 14161600707) (lf 14161600707)) (node (lf 1117024664621465768) (lf 1130514567211335702) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3506533))) (node (node (node (lf 1188972292932182020) (lf 94567328858156) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 90068884532267569981440010) (lf 100067101294636) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12396644407632502292496) (lf 9150666030031676768320) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 2007221) (lf 1130517869235929162) (lf 2007221) (lf 2007221))) (node (node (lf 1812127763) (lf 7084306414808068325404) (lf 1812127763) (lf 1812127763)) (node (lf 3959840803) (lf 963869282075623476) (lf 3959840803) (lf 3959840803)) (node (lf 66526963769431) (lf 8855446078252865290324) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178765) (lf 8781505945485701529622) (lf 3178765) (lf 3178765))) (node (node (lf 50029725442067) (lf 123155772080156) (lf 50029725442067) (lf 50029725442067)) (node (lf 4362575917) (lf 12214288438) (lf 4362575917) (lf 4362575917)) (node (lf 7181492323) (lf 1130496974085505032) (lf 7181492323) (lf 7181492323)) (lf 3350935)) (node (node (lf 12013887651) (lf 92366090747944) (lf 12013887651) (lf 12013887651)) (node (lf 112163408068740) (lf 117654858416186) (lf 112163408068740) (lf 112163408068740)) (node (lf 62129856929895) (lf 1130525562596212762) (lf 62129856929895) (lf 62129856929895)) (lf 3342703))) (node (node (node (lf 80999653353768227677749252) (lf 123154631229498) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11068316686594672459788) (lf 8265006130714777223212) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 5839151123) (lf 131955623329876) (lf 5839151123) (lf 5839151123)) (node (lf 16577781943) (lf 8781505937789120135176) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 7895981168451274506268) (lf 46732801187861) (lf 46732801187861)) (node (lf 134152566751396) (lf 864790091615698996) (lf 134152566751396) (lf 134152566751396)) (node (lf 1558297154224275530) (lf 8486511197877514797142) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277079) (lf 7453250307880231714852) (lf 3277079) (lf 3277079))) (node (node (lf 33537319477275) (lf 85769021243420) (lf 33537319477275) (lf 33537319477275)) (node (lf 12886466742) (lf 126456051843126) (lf 12886466742) (lf 12886466742)) (node (lf 108203214782563847118798918) (lf 1130488178260787212) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391821)) (node (node (lf 99517145063557) (lf 123156577386536) (lf 99517145063557) (lf 99517145063557)) (node (lf 50033081294923) (lf 1080990361923141690) (lf 50033081294923) (lf 50033081294923)) (node (lf 1958118) (lf 1130500274499485732) (lf 1958118) (lf 1958118)) (lf 3473785))))) (node (node (node (node (node (lf 286725) (lf 3391869) (lf 286725) (lf 286725)) (node (lf 810742502000967812) (lf 136350717116456) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 58829979607107) (lf 112163071557696) (lf 58829979607107) (lf 58829979607107)) (node (lf 62129454063665) (lf 1130525563267301412) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 112710479126669) (lf 12885426187) (lf 112710479126669) (lf 112710479126669)) (node (lf 130304007577765) (lf 112161729380396) (lf 130304007577765) (lf 130304007577765)) (node (lf 14430134419) (lf 126458199326806) (lf 14430134419) (lf 14430134419)) (node (lf 8121032793) (lf 666609712812425228) (lf 8121032793) (lf 8121032793))) (node (node (lf 14295408787) (lf 774704904928591900) (lf 14295408787) (lf 14295408787)) (node (lf 3691405335) (lf 117659824472116) (lf 3691405335) (lf 3691405335)) (node (lf 15101304989) (lf 1117010363385938006) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 8560172045895129923620) (lf 3244315) (lf 3244315))) (node (node (lf 10478020867438799962124) (lf 1035913683048103964) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 4362592317) (lf 954863183674900534) (lf 4362592317) (lf 4362592317)) (node (lf 16040927463) (lf 1130507969470382092) (lf 16040927463) (lf 16040927463)) (lf 3260753))) (node (node (node (lf 1597587) (lf 954848888546885643) (lf 1597587) (lf 1597587)) (node (lf 7046766629) (lf 92365688356904) (lf 7046766629) (lf 7046766629)) (node (lf 1495237412451287052) (lf 954868680830386240) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974931) (lf 1130511270421233712) (lf 974931) (lf 974931))) (node (node (lf 647215) (lf 15436177510) (lf 647215) (lf 647215)) (node (lf 35737416605713) (lf 8265105209906579554348) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775720983) (lf 868452) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986733119) (lf 738667307118886924) (lf 7986733119) (lf 7986733119))) (node (node (lf 1252030385236402194) (lf 819740897981153308) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 4362526761) (lf 8265096207105371308084) (lf 4362526761) (lf 4362526761)) (node (lf 15034212566) (lf 8855473106447699329120) (lf 15034212566) (lf 15034212566)) (node (lf 3244331) (lf 8781650074967428808752) (lf 3244331) (lf 3244331))) (node (node (lf 6375596059) (lf 9150359772062875484200) (lf 6375596059) (lf 6375596059)) (node (lf 6644342851) (lf 1035933474257109050) (lf 6644342851) (lf 6644342851)) (node (lf 62129454227497) (lf 1130514567077117972) (lf 62129454227497) (lf 62129454227497)) (lf 3539291))) (node (node (node (lf 13221568645) (lf 92368305733672) (lf 13221568645) (lf 13221568645)) (node (lf 128104984289417) (lf 810742494819418156) (lf 128104984289417) (lf 128104984289417)) (node (lf 7449747535) (lf 1008911876358930496) (lf 7449747535) (lf 7449747535)) (node (lf 2056371) (lf 1130512371275055172) (lf 2056371) (lf 2056371))) (node (node (lf 5436219409) (lf 136348770959450) (lf 5436219409) (lf 5436219409)) (node (lf 132503030800529) (lf 9150666019036560490540) (lf 132503030800529) (lf 132503030800529)) (node (lf 122609976533143) (lf 9150621000632472748108) (lf 122609976533143) (lf 122609976533143)) (node (lf 3416479) (lf 738671705165398036) (lf 3416479) (lf 3416479))) (node (node (lf 14563860617) (lf 105563585773596) (lf 14563860617) (lf 14563860617)) (node (lf 34638576050203) (lf 1008905279691817012) (lf 34638576050203) (lf 34638576050203)) (node (lf 123709890961617) (lf 138000521404464) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178809) (lf 8781695121958818873412) (lf 3178809) (lf 3178809))) (node (node (lf 10625756967207516225552) (lf 819747498272145448) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 1613893) (lf 112157300195386) (lf 1613893) (lf 1613893)) (node (lf 61030076801067) (lf 1130534358420930582) (lf 61030076801067) (lf 61030076801067)) (lf 3457383))) (node (node (node (lf 92368641532036) (lf 864790093830291508) (lf 92368641532036) (lf 92368641532036)) (node (lf 1417261) (lf 954857684640153644) (lf 1417261) (lf 1417261)) (node (lf 132505178579089) (lf 13691027532) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147447) (lf 1130531063778312272) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403111059) (lf 8264898035527627112476) (lf 10403111059) (lf 10403111059)) (node (lf 12282388643) (lf 98963160514612) (lf 12282388643) (lf 12282388643)) (node (lf 136904298930391) (lf 1035944469642133588) (lf 136904298930391) (lf 136904298930391)) (node (lf 3211535) (lf 765696601867157530) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 136349911810076) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 126459072495778) (lf 1130514566271811592) (lf 126459072495778) (lf 126459072495778)) (lf 3260741)) (node (node (lf 55528357437477) (lf 7822284270745919422504) (lf 55528357437477) (lf 55528357437477)) (node (lf 1468229558850871362) (lf 131948912263226) (lf 1468229558850871362) (lf 1468229558850871362)) (node (lf 7584211023) (lf 138000520839200) (lf 7584211023) (lf 7584211023)) (lf 3482023)))) (node (node (node (node (lf 286739) (lf 3506557) (lf 286739) (lf 286739)) (node (lf 15503646889) (lf 7896161319033439420456) (lf 15503646889) (lf 15503646889)) (node (lf 99740291233317385788735498) (lf 123158187999296) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192107217) (lf 1130500274902138922) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 112711552835717) (lf 105562445217856) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693907596) (lf 123156845821996) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 12544308436063486623764) (lf 15033172058) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1121531563521933528) (lf 7010429357724455305228) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 12147990677) (lf 7084360458003596869660) (lf 12147990677) (lf 12147990677)) (node (lf 65425170161687) (lf 126455917625396) (lf 65425170161687) (lf 65425170161687)) (node (lf 1826911) (lf 1035951066443415642) (lf 1826911) (lf 1826911)) (node (lf 3522845) (lf 8560262117887677497380) (lf 3522845) (lf 3522845))) (node (node (lf 86321998758028) (lf 8855473069064303984668) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362575921) (lf 1008906379203444790) (lf 4362575921) (lf 4362575921)) (node (lf 16577847527) (lf 1130522263121756172) (lf 16577847527) (lf 16577847527)) (lf 3391829))) (node (node (node (lf 872488965) (lf 1080949681804935196) (lf 872488965) (lf 872488965)) (node (lf 57727649128457) (lf 1008898682219397160) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323589) (lf 9150539929242110165056) (lf 130306155323589) (lf 130306155323589)) (node (lf 679987) (lf 1130525564072607792) (lf 679987) (lf 679987))) (node (node (lf 1302667) (lf 112159514902604) (lf 1302667) (lf 1302667)) (node (lf 91882494582086001678942224) (lf 1035922479141044268) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 52232641372183) (lf 131956831289446) (lf 52232641372183) (lf 52232641372183)) (node (lf 210014640521278) (lf 7674584201973245181964) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 10256777044239291965458) (lf 8486322014807327686684) (lf 10256777044239291965458) (lf 10256777044239291965458)) (node (lf 8120705077) (lf 9150539922645040398388) (lf 8120705077) (lf 8120705077)) (node (lf 14967029918) (lf 1080990361923141732) (lf 14967029918) (lf 14967029918)) (node (lf 3178801) (lf 8781541996272953114686) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 98967321215016) (lf 10671579287) (lf 10671579287)) (node (lf 5570650179) (lf 13690830906) (lf 5570650179) (lf 5570650179)) (node (lf 13282196226605860044840) (lf 137998775877654) (lf 13282196226605860044840) (lf 13282196226605860044840)) (lf 3440993))) (node (node (node (lf 11074183301) (lf 1116985075893731368) (lf 11074183301) (lf 11074183301)) (node (lf 58827026571307) (lf 7896017206044386557996) (lf 58827026571307) (lf 58827026571307)) (node (lf 6375989319) (lf 105560230625344) (lf 6375989319) (lf 6375989319)) (node (lf 9224480056518695862450) (lf 1103509465208782916) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11879456905) (lf 1117019160754192486) (lf 11879456905) (lf 11879456905)) (node (lf 1080961228892078224) (lf 8486322028001467220020) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 9076798002144061571222) (lf 8265105231896812109908) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3383707) (lf 8560081965106489327636) (lf 3383707) (lf 3383707))) (node (node (lf 14496743572) (lf 864776897073512476) (lf 14496743572) (lf 14496743572)) (node (lf 11584834534455803985946) (lf 1080962874132430900) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 123709958062288) (lf 138004682154094) (lf 123709958062288) (lf 123709958062288)) (node (lf 3309881) (lf 8560289163674697580624) (lf 3309881) (lf 3309881))) (node (node (lf 3422904355) (lf 918826688061063208) (lf 3422904355) (lf 3422904355)) (node (lf 55531042021381) (lf 116554944118842) (lf 55531042021381) (lf 55531042021381)) (node (lf 1630363545429098538) (lf 1130500273828397082) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3391851))) (node (node (node (lf 614411) (lf 1008905281906409524) (lf 614411) (lf 614411)) (node (lf 33538124898341) (lf 94564711350316) (lf 33538124898341) (lf 33538124898341)) (node (lf 131955422757008) (lf 136353133035596) (lf 131955422757008) (lf 131955422757008)) (node (lf 7986798679) (lf 1130534363252768862) (lf 7986798679) (lf 7986798679))) (node (node (lf 14161240211) (lf 8855193845887406506012) (lf 14161240211) (lf 14161240211)) (node (lf 3557187605) (lf 7527136372163099492404) (lf 3557187605) (lf 3557187605)) (node (lf 15101272277) (lf 1117009263874359380) (lf 15101272277) (lf 15101272277)) (node (lf 3326223) (lf 1071946878649925664) (lf 3326223) (lf 3326223))) (node (node (lf 711654513434574986) (lf 8486457122796149047324) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592287) (lf 9150449851752004452406) (lf 4362592287) (lf 4362592287)) (node (lf 13134604255219359170596) (lf 1103509461182251016) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3260743)) (node (node (lf 88253503491431971867082756) (lf 864783494545932328) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 123152416636986) (lf 127008023044291) (lf 127008023044291)) (node (lf 7449960495) (lf 138002265882656) (lf 7449960495) (lf 7449960495)) (lf 3473779)))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1138821) (lf 1138821)) (node (lf 126456052383906) (lf 8855392010868080934952) (lf 126456052383906) (lf 126456052383906)) (node (lf 13624688778) (lf 131954281152576) (lf 13624688778) (lf 13624688778)) (node (lf 132507057660081) (lf 1130512369530224682) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7527046280383705464964) (lf 14227767307) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259887) (lf 131952938975276) (lf 4228259887) (lf 4228259887)) (node (lf 119311307415701) (lf 16107044954) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056429) (lf 7674512144379207122956) (lf 2056429) (lf 2056429))) (node (node (lf 14295670933) (lf 7896017197248293535772) (lf 14295670933) (lf 14295670933)) (node (lf 12282388631) (lf 7822338320538517733428) (lf 12282388631) (lf 12282388631)) (node (lf 53332690001951) (lf 136347495727194) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277089) (lf 8781505956480817807402) (lf 3277089) (lf 3277089))) (node (node (lf 120956816359564) (lf 6641602578033813061672) (lf 120956816359564) (lf 120956816359564)) (node (lf 12953567408) (lf 1116992771199942710) (lf 12953567408) (lf 12953567408)) (node (lf 1908841) (lf 1130485979774369812) (lf 1908841) (lf 1908841)) (lf 3359063))) (node (node (node (lf 1409392645) (lf 92368305340456) (lf 1409392645) (lf 1409392645)) (node (lf 11342749833) (lf 9150593959243499175976) (lf 11342749833) (lf 11342749833)) (node (lf 8117504253868195217548) (lf 8486466149786613104704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007267) (lf 1130511271360757822) (lf 2007267) (lf 2007267))) (node (node (lf 2214731789) (lf 1008922874092453972) (lf 2214731789) (lf 2214731789)) (node (lf 106114751766697) (lf 1008900881645305900) (lf 106114751766697) (lf 106114751766697)) (node (lf 119311441748167) (lf 136355548954736) (lf 119311441748167) (lf 119311441748167)) (node (lf 3219847) (lf 8560199054298754662412) (lf 3219847) (lf 3219847))) (node (node (lf 14429708439) (lf 954848888547131420) (lf 14429708439) (lf 14429708439)) (node (lf 1405189058732671028) (lf 8486466143189543338036) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 53332689952801) (lf 1117019159479009382) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309873) (lf 8560262132181328658494) (lf 3309873) (lf 3309873))) (node (node (lf 14966579351) (lf 8264952085320225423400) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 15033172026) (lf 14161584323) (lf 14161584323)) (node (lf 136904835915945) (lf 1130507970141470742) (lf 136904835915945) (lf 136904835915945)) (lf 3391845))) (node (node (node (lf 1122313) (lf 864785695783780396) (lf 1122313) (lf 1122313)) (node (lf 90067113590792198824411146) (lf 9150395803058917769260) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 62128917192783) (lf 9150620994035402981440) (lf 62128917192783) (lf 62128917192783)) (node (lf 958517) (lf 1130525565549002822) (lf 958517) (lf 958517))) (node (node (lf 1204243) (lf 6346436651858344083484) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 12080070708) (lf 3691421747) (lf 3691421747)) (node (lf 1777753) (lf 1117009263874228308) (lf 1777753) (lf 1777753)) (node (lf 3260681) (lf 8781695095570539806740) (lf 3260681) (lf 3260681))) (node (node (lf 1269787) (lf 116558702215196) (lf 1269787) (lf 1269787)) (node (lf 4094124077) (lf 1116991671688314932) (lf 4094124077) (lf 4094124077)) (node (lf 7181475939) (lf 1130488177992351752) (lf 7181475939) (lf 7181475939)) (node (lf 3522875) (lf 8781695136252470034526) (lf 3522875) (lf 3522875))) (node (node (lf 1400995) (lf 1008898681950650408) (lf 1400995) (lf 1400995)) (node (lf 117111747289221) (lf 117653784674362) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906480301) (lf 1130514567479771162) (lf 15906480301) (lf 15906480301)) (lf 3211631))) (node (node (node (lf 1663115) (lf 100064887078966) (lf 1663115) (lf 1663115)) (node (lf 11068316686594672508964) (lf 7822284272944942678060) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 6107603027) (lf 14227898452) (lf 6107603027) (lf 6107603027)) (node (lf 16712130775) (lf 8191093033839028895752) (lf 16712130775) (lf 16712130775))) (node (node (lf 46731190509587) (lf 7084324429206577840156) (lf 46731190509587) (lf 46731190509587)) (node (lf 33538661720085) (lf 8265006135112823734324) (lf 33538661720085) (lf 33538661720085)) (node (lf 52232909905995) (lf 117654858448982) (lf 52232909905995) (lf 52232909905995)) (node (lf 3162391) (lf 1044949469739221024) (lf 3162391) (lf 3162391))) (node (node (lf 1286173) (lf 8486466129995403804700) (lf 1286173) (lf 1286173)) (node (lf 96111964126363120197550110) (lf 12214550582) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57731273482311) (lf 1103463281961631756) (lf 57731273482311) (lf 57731273482311)) (lf 3195211)) (node (node (lf 99517413499043) (lf 116559507521576) (lf 99517413499043) (lf 99517413499043)) (node (lf 15436792007) (lf 131948912345146) (lf 15436792007) (lf 15436792007)) (node (lf 16108085478) (lf 138004279394336) (lf 16108085478) (lf 16108085478)) (lf 3408249)))) (node (node (node (node (lf 1204363) (lf 3539327) (lf 1204363) (lf 1204363)) (node (lf 3288670245) (lf 963862685945610280) (lf 3288670245) (lf 3288670245)) (node (lf 42336231399437) (lf 8855355995265201438784) (lf 42336231399437) (lf 42336231399437)) (node (lf 1085498367919390896) (lf 1130531061228175402) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 385041) (lf 15033171979) (lf 385041) (lf 385041)) (node (lf 7449600047) (lf 8486457131592242069548) (lf 7449600047) (lf 7449600047)) (node (lf 9003002017000365523092) (lf 15033253984) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1941725) (lf 8781316788803793485836) (lf 1941725) (lf 1941725))) (node (node (lf 117110136283269) (lf 8486313007608072929308) (lf 117110136283269) (lf 117110136283269)) (node (lf 1107989974220161174) (lf 8486421107193269551156) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6376054863) (lf 1117024657037197402) (lf 6376054863) (lf 6376054863)) (node (lf 3195173) (lf 7674755358550294872112) (lf 3195173) (lf 3195173))) (node (node (lf 4228128799) (lf 7822194198753371848744) (lf 4228128799) (lf 4228128799)) (node (lf 1581232) (lf 963875879145439290) (lf 1581232) (lf 1581232)) (node (lf 66528037642343) (lf 1130496974890811412) (lf 66528037642343) (lf 66528037642343)) (lf 3359067))) (node (node (node (lf 4630814725) (lf 11275427880) (lf 4630814725) (lf 4630814725)) (node (lf 15637749897) (lf 8855473075661373751336) (lf 15637749897) (lf 15637749897)) (node (lf 8707854109071898083468) (lf 1008911876090445888) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023635) (lf 1130522266477199422) (lf 2023635) (lf 2023635))) (node (node (lf 3288473609) (lf 1117010364661170262) (lf 3288473609) (lf 3288473609)) (node (lf 132504104607917) (lf 1035922479409578028) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311441649815) (lf 1035940071327170636) (lf 119311441649815) (lf 119311441649815)) (node (lf 3285391) (lf 8781695091172493295628) (lf 3285391) (lf 3285391))) (node (node (lf 118209782210711) (lf 85768618328092) (lf 118209782210711) (lf 118209782210711)) (node (lf 34638710399003) (lf 1008905279020679220) (lf 34638710399003) (lf 34638710399003)) (node (lf 1585320401457250336) (lf 137998105485324) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3473717) (lf 8560226106682844512324) (lf 3473717) (lf 3473717))) (node (node (lf 53330676293661) (lf 9150395800859894513704) (lf 53330676293661) (lf 53330676293661)) (node (lf 15235342531) (lf 16107044922) (lf 15235342531) (lf 15235342531)) (node (lf 131957033582760) (lf 1130517865746268182) (lf 131957033582760) (lf 131957033582760)) (lf 3539301))) (node (node (node (lf 145138219294724) (lf 94567328989228) (lf 145138219294724) (lf 145138219294724)) (node (lf 94569476931722) (lf 819749697295401004) (lf 94569476931722) (lf 94569476931722)) (node (lf 12396716465226540220432) (lf 116561923440716) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023543) (lf 1130525565817438282) (lf 2023543) (lf 2023543))) (node (node (lf 10134659219) (lf 92369446043676) (lf 10134659219) (lf 10134659219)) (node (lf 3959840787) (lf 98962086772788) (lf 3959840787) (lf 3959840787)) (node (lf 66526963769429) (lf 9150593983432754987092) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 8560172038198548529174) (lf 3195149) (lf 3195149))) (node (node (lf 50031738724379) (lf 10469802012) (lf 50031738724379) (lf 50031738724379)) (node (lf 4362575901) (lf 100061598400566) (lf 4362575901) (lf 4362575901)) (node (lf 6913024067) (lf 1130500272620437512) (lf 6913024067) (lf 6913024067)) (lf 3408193)) (node (node (lf 15235113123) (lf 1080956277062320168) (lf 15235113123) (lf 15235113123)) (node (lf 116561454579844) (lf 1080981565829988410) (lf 116561454579844) (lf 116561454579844)) (node (lf 7584211051) (lf 1130531060154433562) (lf 7584211051) (lf 7584211051)) (lf 3375473))) (node (node (node (lf 81000833945388945089052676) (lf 9328951354) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292645) (lf 864785693166534700) (lf 97318390292645) (lf 97318390292645)) (node (lf 14430150867) (lf 136353669906516) (lf 14430150867) (lf 14430150867)) (node (lf 16577650871) (lf 8560262102494514708488) (lf 16577650871) (lf 16577650871))) (node (node (lf 46732801122309) (lf 774704903854850076) (lf 46732801122309) (lf 46732801122309)) (node (lf 134152566751380) (lf 8855301945472603127860) (lf 134152566751380) (lf 134152566751380)) (node (lf 1558297154224275482) (lf 1008923971389489238) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293463) (lf 8560054952304818077732) (lf 3293463) (lf 3293463))) (node (node (lf 15944730714125) (lf 1008892085149630492) (lf 15944730714125) (lf 15944730714125)) (node (lf 12886466718) (lf 12214681654) (lf 12886466718) (lf 12886466718)) (node (lf 13208400242012188368994) (lf 137998104789004) (lf 13208400242012188368994) (lf 13208400242012188368994)) (lf 3457357)) (node (node (lf 99517413499013) (lf 11275108392) (lf 99517413499013) (lf 99517413499013)) (node (lf 58829174317131) (lf 1117019159478976570) (lf 58829174317131) (lf 58829174317131)) (node (lf 1974385) (lf 1130507971080994852) (lf 1974385) (lf 1974385)) (lf 3506553))))) (node (node (node (node (node (lf 548869) (lf 3416479) (lf 548869) (lf 548869)) (node (lf 810742502202318980) (lf 8265060171711282511912) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99739700883462732043010058) (lf 116561118134336) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1657386792662138960) (lf 1103509463061299236) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 112711552868493) (lf 12886040640) (lf 112711552868493) (lf 112711552868493)) (node (lf 130304007577741) (lf 116559775957036) (lf 130304007577741) (lf 130304007577741)) (node (lf 46734814781461) (lf 14362165334) (lf 46734814781461) (lf 46734814781461)) (node (lf 13872496543863466164312) (lf 6051198665889813790732) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 99516339626131) (lf 9150359765465805717532) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228309015) (lf 12080332852) (lf 4228309015) (lf 4228309015)) (node (lf 14832804045) (lf 8855473100950141190230) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 8560199067492894195748) (lf 3277083) (lf 3277083))) (node (node (lf 10478020865789331144716) (lf 1080949679992897564) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592305) (lf 963870382929657910) (lf 4362592305) (lf 4362592305)) (node (lf 15638257863) (lf 1130512367516958732) (lf 15638257863) (lf 15638257863)) (lf 3293521))) (node (node (node (lf 1597603) (lf 85771235835932) (lf 1597603) (lf 1597603)) (node (lf 57727112224777) (lf 92366091010088) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912724082885) (lf 8486457142587358347328) (lf 114912724082885) (lf 114912724082885)) (node (lf 974899) (lf 1130512369932877872) (lf 974899) (lf 974899))) (node (node (lf 9961593105864873607178) (lf 1138794) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 62126769446957) (lf 963864885371519020) (lf 62126769446957) (lf 62126769446957)) (node (lf 48934106488855) (lf 16107044964) (lf 48934106488855) (lf 48934106488855)) (node (lf 7449862207) (lf 765688905285763084) (lf 7449862207) (lf 7449862207))) (node (node (lf 1252047977422446610) (lf 7084369465202851627036) (lf 1252047977422446610) (lf 1252047977422446610)) (node (lf 8120705079) (lf 954862083760619572) (lf 8120705079) (lf 8120705079)) (node (lf 123160269340830) (lf 9150621011627589025888) (lf 123160269340830) (lf 123160269340830)) (node (lf 3309867) (lf 8781695110963702595632) (lf 3309867) (lf 3309867))) (node (node (lf 4228112407) (lf 6715425583125804515368) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 105560230330426) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738601) (lf 1130525562193559572) (lf 66527500738601) (lf 66527500738601)) (lf 3277151))) (node (node (node (lf 10000375941) (lf 1080956277062172683) (lf 10000375941) (lf 10000375941)) (node (lf 1044931881915941000) (lf 7084360466799689891884) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 5302214727) (lf 1008911876761583680) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 1130517868833275972) (lf 1859795) (lf 1859795))) (node (node (lf 9731940489) (lf 1117015862219309152) (lf 9731940489) (lf 9731940489)) (node (lf 132504104607889) (lf 819754092120686644) (lf 132504104607889) (lf 132504104607889)) (node (lf 135804116066455) (lf 1117004865827848268) (lf 135804116066455) (lf 135804116066455)) (node (lf 3482023) (lf 765693303332274196) (lf 3482023) (lf 3482023))) (node (node (lf 14563844233) (lf 7822284264148849655836) (lf 14563844233) (lf 14563844233)) (node (lf 32439015923739) (lf 8855446060660679245876) (lf 32439015923739) (lf 32439015923739)) (node (lf 1013431976714764496) (lf 138001460928574) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3211577) (lf 8560262136579375169606) (lf 3211577) (lf 3211577))) (node (node (lf 10625756967207516209168) (lf 9150404808059149271080) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 46734412128323) (lf 1080976068271767610) (lf 46734412128323) (lf 46734412128323)) (node (lf 61030076604459) (lf 137999044313114) (lf 61030076604459) (lf 61030076604459)) (lf 3228009))) (node (node (node (lf 106507) (lf 12080734260) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 963864884029112364) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353681) (lf 126457528238156) (lf 132506252353681) (lf 132506252353681)) (node (lf 974951) (lf 1130534362313244752) (lf 974951) (lf 974951))) (node (node (lf 12013723795) (lf 756690506016423964) (lf 12013723795) (lf 12013723795)) (node (lf 12282388627) (lf 1080962874132086836) (lf 12282388627) (lf 12282388627)) (node (lf 15101272279) (lf 8855473099850629562452) (lf 15101272279) (lf 15101272279)) (node (lf 3244303) (lf 6272631660065350516762) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897477251082) (lf 918820093004709916) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 35738356244535) (lf 864791190053584950) (lf 35738356244535) (lf 35738356244535)) (node (lf 57731139264581) (lf 1130517864806744072) (lf 57731139264581) (lf 57731139264581)) (lf 3162439)) (node (node (lf 55528894308389) (lf 7896071247040891846696) (lf 55528894308389) (lf 55528894308389)) (node (lf 1468229559387742274) (lf 136347495645242) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 7584210991) (lf 138001460477984) (lf 7584210991) (lf 7584210991)) (lf 3359091)))) (node (node (node (node (lf 548883) (lf 3539325) (lf 548883) (lf 548883)) (node (lf 15503646883) (lf 8265096200508301541416) (lf 15503646883) (lf 15503646883)) (node (lf 112163810721930) (lf 12885721152) (lf 112163810721930) (lf 112163810721930)) (node (lf 132507192074449) (lf 855777395541000234) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 112711552966797) (lf 105562445267008) (lf 112711552966797) (lf 112711552966797)) (node (lf 1062944631225090188) (lf 11543543852) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 12544308434414017740820) (lf 819290) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905574121688) (lf 7231790286609372577804) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 14295474325) (lf 98966515908636) (lf 14295474325) (lf 14295474325)) (node (lf 11437512784544503578646) (lf 12080463924) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690034775) (lf 123152416637018) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178785) (lf 8560289139485441769508) (lf 3178785) (lf 3178785))) (node (node (lf 120956816408724) (lf 9150620974244193681436) (lf 120956816408724) (lf 120956816408724)) (node (lf 4362575905) (lf 100062672486454) (lf 4362575905) (lf 4362575905)) (node (lf 16040911047) (lf 1130525561656688652) (lf 16040911047) (lf 16040911047)) (lf 3424597))) (node (node (node (lf 1409359877) (lf 1116978478823964700) (lf 1409359877) (lf 1409359877)) (node (lf 7046766601) (lf 8486511172588747358248) (lf 7046766601) (lf 7046766601)) (node (lf 114912724033677) (lf 963875879414054976) (lf 114912724033677) (lf 114912724033677)) (node (lf 13651122103079349665842) (lf 1103509463866605616) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 10604380298) (lf 112156897542155) (lf 10604380298) (lf 10604380298)) (node (lf 91882494649641645491191824) (lf 94565114265644) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 103367511432038939215151174) (lf 136354877866086) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162371) (lf 8560027917512914272268) (lf 3162371) (lf 3162371))) (node (node (lf 12282159251) (lf 864776894657544220) (lf 12282159251) (lf 12282159251)) (node (lf 8120606761) (lf 963869282344288308) (lf 8120606761) (lf 8120606761)) (node (lf 1843297) (lf 1117019159478976612) (lf 1843297) (lf 1843297)) (node (lf 3211569) (lf 8560226103384309628990) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 7527082322370501181480) (lf 12819095707) (lf 12819095707)) (node (lf 6644392003) (lf 14227767354) (lf 6644392003) (lf 6644392003)) (node (lf 13282196226605860028456) (lf 1130493676490096662) (lf 13282196226605860028456) (lf 13282196226605860028456)) (lf 3490145))) (node (node (node (lf 13221666949) (lf 810742500255236140) (lf 13221666949) (lf 13221666949)) (node (lf 58827831877675) (lf 810742496966901804) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1116998268758032448) (lf 7449731143) (lf 7449731143)) (node (lf 991349) (lf 1130534361507938372) (lf 991349) (lf 991349))) (node (node (lf 14026940553) (lf 131950724382826) (lf 14026940553) (lf 14026940553)) (node (lf 1080969475564863632) (lf 819754095341912116) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 9076770979996205891734) (lf 9150548947436481200212) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178761) (lf 7674755343157132083220) (lf 3178761) (lf 3178761))) (node (node (lf 118757323341960) (lf 8486367050803601473564) (lf 118757323341960) (lf 118757323341960)) (node (lf 11584825526706189451290) (lf 1035926877456089140) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123709823844560) (lf 1130480481410842632) (lf 123709823844560) (lf 123709823844560)) (node (lf 3359035) (lf 8781695128555888640080) (lf 3359035) (lf 3359035))) (node (node (lf 6644129827) (lf 954855485616898088) (lf 6644129827) (lf 6644129827)) (node (lf 11953868503918561476612) (lf 1035944469373550650) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1630361895557480490) (lf 1130507970409906202) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3441003))) (node (node (node (lf 1155211) (lf 98965375451188) (lf 1155211) (lf 1155211)) (node (lf 24741897609229) (lf 94565114003500) (lf 24741897609229) (lf 24741897609229)) (node (lf 131956429430928) (lf 117661971955796) (lf 131956429430928) (lf 131956429430928)) (node (lf 7986798647) (lf 1071984262515638376) (lf 7986798647) (lf 7986798647))) (node (node (lf 7748434236364146507923) (lf 9150341751067296202780) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094074917) (lf 7822284277342989189172) (lf 4094074917) (lf 4094074917)) (node (lf 16711885013) (lf 9150666041026793046100) (lf 16711885013) (lf 16711885013)) (node (lf 3178773) (lf 1044931877552914464) (lf 3178773) (lf 3178773))) (node (node (lf 86871888846986) (lf 8855392004271011168284) (lf 86871888846986) (lf 86871888846986)) (node (lf 4228341815) (lf 112162400469046) (lf 4228341815) (lf 4228341815)) (node (lf 13134604253569890156580) (lf 1130531058946473992) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3293511)) (node (node (lf 88255274378863047984037892) (lf 8855301938875533361192) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14362927298) (lf 1080987063388209210) (lf 14362927298) (lf 14362927298)) (node (lf 110620845065368920025317422) (lf 138002668584992) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3539315)))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 1204357) (lf 1204357)) (node (lf 15436529832) (lf 9150539916047970631720) (lf 15436529832) (lf 15436529832)) (node (lf 1679437) (lf 136352327729216) (lf 1679437) (lf 1679437)) (node (lf 132506789224625) (lf 1130514568553513002) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 7527046286980976582794) (lf 14228217940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 136350985551916) (lf 7449485359) (lf 7449485359)) (node (lf 9003002018649834406084) (lf 16643981402) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056413) (lf 7969660049559096819724) (lf 2056413) (lf 2056413))) (node (node (lf 99516339626117) (lf 810733700873879580) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819292311) (lf 7896125296833490157620) (lf 12819292311) (lf 12819292311)) (node (lf 6510338127) (lf 1080990361923141722) (lf 6510338127) (lf 6510338127)) (node (lf 3293473) (lf 8560226092389193351210) (lf 3293473) (lf 3293473))) (node (node (lf 1302559) (lf 774711498777133096) (lf 1302559) (lf 1302559)) (node (lf 12953567408) (lf 12885426234) (lf 12953567408) (lf 12953567408)) (node (lf 62129454243941) (lf 1130488178797658132) (lf 62129454243941) (lf 62129454243941)) (lf 3408215))) (node (node (node (lf 2483134469) (lf 864783491727163403) (lf 2483134469) (lf 2483134469)) (node (lf 15637749925) (lf 1035920280117870632) (lf 15637749925) (lf 15637749925)) (node (lf 8707800064226900869260) (lf 963875880487796800) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007219) (lf 1130512370872401982) (lf 2007219) (lf 2007219))) (node (node (lf 3288473613) (lf 1008923970718318603) (lf 3288473613) (lf 3288473613)) (node (lf 97318390276241) (lf 9150593961442522431532) (lf 97318390276241) (lf 97318390276241)) (node (lf 122610110881991) (lf 9150548943038434689100) (lf 122610110881991) (lf 122610110881991)) (node (lf 3227907) (lf 8560226075896518934540) (lf 3227907) (lf 3227907))) (node (node (lf 14429905047) (lf 963856087936090140) (lf 14429905047) (lf 14429905047)) (node (lf 1405189058732671016) (lf 963869283418030132) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 53332287299617) (lf 9150666050922397696102) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326257) (lf 8781650082664010203198) (lf 3326257) (lf 3326257))) (node (node (lf 14966841503) (lf 8486313014205142695976) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 819258) (lf 15235326147) (lf 15235326147)) (node (lf 136905372803241) (lf 1130511268676403222) (lf 136905372803241) (lf 136905372803241)) (lf 3424613))) (node (node (node (lf 1188972292932182020) (lf 11543863340) (lf 1188972292932182020) (lf 1188972292932182020)) (node (lf 90068884478223274941366282) (lf 819749694074175532) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62128917192781) (lf 1080969471202246720) (lf 62128917192781) (lf 62128917192781)) (node (lf 2040053) (lf 1130531063107223622) (lf 2040053) (lf 2040053))) (node (node (lf 1543675923) (lf 6641584557038233780252) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 918833285130829876) (lf 3959857203) (lf 3959857203)) (node (lf 53332287348821) (lf 1008922871475208276) (lf 53332287348821) (lf 53332287348821)) (node (lf 3293449) (lf 8560027923010472411158) (lf 3293449) (lf 3293449))) (node (node (lf 32437673631771) (lf 117658213859356) (lf 32437673631771) (lf 32437673631771)) (node (lf 4094124061) (lf 9150666023434607001652) (lf 4094124061) (lf 4094124061)) (node (lf 6778806339) (lf 137997836353544) (lf 6778806339) (lf 6778806339)) (lf 3162431)) (node (node (lf 1466531) (lf 92365688094760) (lf 1466531) (lf 1466531)) (node (lf 116561924366530) (lf 1008923970718318650) (lf 116561924366530) (lf 116561924366530)) (node (lf 131957301805228) (lf 1130517866014703642) (lf 131957301805228) (lf 131957301805228)) (lf 3285391))) (node (node (node (lf 1155085) (lf 1138746) (lf 1155085) (lf 1155085)) (node (lf 11068316686594672508940) (lf 7896071249239915102252) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 6107619411) (lf 126458065109076) (lf 6107619411) (lf 6107619411)) (node (lf 16712130743) (lf 8560027915313891016712) (lf 16712130743) (lf 16712130743))) (node (node (lf 46732801122323) (lf 94568469331996) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025196665124454420) (lf 864790091213045812) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232909840411) (lf 1117010363385856086) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211543) (lf 1044953867785797664) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236565) (lf 8855401011470265925660) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691372703) (lf 123157516910646) (lf 106115691372703) (lf 106115691372703)) (node (lf 61029942616135) (lf 1130484879725854732) (lf 61029942616135) (lf 61029942616135)) (lf 3260747)) (node (node (lf 99517413531813) (lf 117659019165736) (lf 99517413531813) (lf 99517413531813)) (node (lf 126458200121538) (lf 136347495727162) (lf 126458200121538) (lf 126458200121538)) (node (lf 1966319) (lf 138004682096672) (lf 1966319) (lf 1966319)) (lf 3424633)))) (node (node (node (node (lf 1335435) (lf 774704907143184412) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 963862686348263464) (lf 26940786647049) (lf 26940786647049)) (node (lf 44535388872717) (lf 9150503900445091135552) (lf 44535388872717) (lf 44535388872717)) (node (lf 1085498367650955440) (lf 1071950177655177258) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 647185) (lf 15033524320) (lf 647185) (lf 647185)) (node (lf 1450033) (lf 8855392013067104190508) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834291348) (lf 131956428636256) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 137455329968348) (lf 8559964867118130970636) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 7822230220957683957892) (lf 810733701947621404) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4362526773) (lf 8855355988668131672116) (lf 4362526773) (lf 4362526773)) (node (lf 6376054815) (lf 1035951066443448416) (lf 6376054815) (lf 6376054815)) (node (lf 3408169) (lf 8560226095687728234544) (lf 3408169) (lf 3408169))) (node (node (lf 6375612447) (lf 7895981175048344272936) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 105559156588602) (lf 1597507) (lf 1597507)) (node (lf 62129454243881) (lf 1130500273425743892) (lf 62129454243881) (lf 62129454243881)) (lf 3391835))) (node (node (node (lf 9463472261) (lf 963862688562855976) (lf 9463472261) (lf 9463472261)) (node (lf 97318121808009) (lf 1080956277062713384) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465227) (lf 105560230543424) (lf 5436465227) (lf 5436465227)) (node (lf 2023603) (lf 1130525565012131902) (lf 2023603) (lf 2023603))) (node (node (lf 5435957257) (lf 123154631229530) (lf 5435957257) (lf 5435957257)) (node (lf 132503030833297) (lf 9150620983040286703660) (lf 132503030833297) (lf 132503030833297)) (node (lf 122609976631495) (lf 1080976068271964236) (lf 122609976631495) (lf 122609976631495)) (node (lf 3293443) (lf 8559964871516177481748) (lf 3293443) (lf 3293443))) (node (node (lf 963870386419851410) (lf 85769020981276) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 33539064422427) (lf 98963160776756) (lf 33539064422427) (lf 33539064422427)) (node (lf 1585320401054597152) (lf 137999045009434) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522869) (lf 8781587035567761784900) (lf 3522869) (lf 3522869))) (node (node (lf 10625612834976808796176) (lf 7084369471799921393704) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 14161633475) (lf 16643981370) (lf 14161633475) (lf 14161633475)) (node (lf 136355080093864) (lf 1130525562327777302) (lf 136355080093864) (lf 136355080093864)) (lf 3359079))) (node (node (node (lf 145138219352073) (lf 1080958477897957420) (lf 145138219352073) (lf 145138219352073)) (node (lf 11544125578) (lf 8855256905078282829868) (lf 11544125578) (lf 11544125578)) (node (lf 12396716473473078771728) (lf 117661435084876) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 991351) (lf 1130531063375659082) (lf 991351) (lf 991351))) (node (node (lf 10403094675) (lf 7527028272577902870556) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 1008905279020417076) (lf 12282405043) (lf 12282405043)) (node (lf 123709622509781) (lf 116555346903124) (lf 123709622509781) (lf 123709622509781)) (node (lf 3244301) (lf 8560226081394077073430) (lf 3244301) (lf 3244301))) (node (node (lf 50031738740763) (lf 126454307012636) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094074925) (lf 100062269489206) (lf 4094074925) (lf 4094074925)) (node (lf 6913024035) (lf 1130507969201946632) (lf 6913024035) (lf 6913024035)) (lf 3547567)) (node (node (lf 1351717) (lf 1116985074618155048) (lf 1351717) (lf 1351717)) (node (lf 116561924366468) (lf 1117010363385823290) (lf 116561924366468) (lf 116561924366468)) (node (lf 62129856929871) (lf 1130534358689366042) (lf 62129856929871) (lf 62129856929871)) (lf 3408241))) (node (node (node (lf 81000834017446539126980612) (lf 9329000506) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 97318390292621) (lf 864785693569187884) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 14362034262) (lf 14295916739) (lf 14295916739)) (node (lf 2039929) (lf 8781695088973470040072) (lf 2039929) (lf 2039929))) (node (node (lf 10182836931262867980292) (lf 8264916049926136627228) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1098977826827436180) (lf 9150449850652492824628) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1558295504352788506) (lf 9150593984532266614870) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326231) (lf 8191147092427720228900) (lf 3326231) (lf 3326231))) (node (node (lf 18143888187405) (lf 1008892085552283676) (lf 18143888187405) (lf 18143888187405)) (node (lf 105565935550622) (lf 131953610063926) (lf 105565935550622) (lf 105565935550622)) (node (lf 13208400238713586335814) (lf 1130493675819008012) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3490125)) (node (node (lf 810742502202319010) (lf 126455112319016) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 50032947060803) (lf 131948912394298) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856913489) (lf 1130512369127571492) (lf 62129856913489) (lf 62129856913489)) (lf 3187075))))))
set_option maxRecDepth 524288 in
private def p35696 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x8d4032503787220aaa380c27d040e0a0c7f3427d84fa02b481b427d9b26081c81a8df7016a019c34a827d051e1c0481b81b7036606bc7368dc51bbe05e406d90050466084418181250dea1bdc35886b50e1e1c0c0e0851102c940de1038df71b2609941c0837d06060e0c81b817502f2409c6ef5037816a401403381bf0e1e1c4435886b50dea1b7403d8003006a00b40928da91ae205046e24701840e09f434a81d1051d09f66c98207206a37dc05a900500ce099413e82631c16008c01380372042377c0bc807b0db61ac4380903706fa06dc0d984151cda371473080db09ee059281bd0211c16081c13283831b2600dc6fb80b5200a019c6ef817900f61b7435a8711037d40d634a9023851a0a440399022a0670a44811c1d304c53e3610380ab06fa0aec1ce442b882e330421584291cb2393c733844107421ddc73685290a5a14bc2508f8c9fc31ffc3b347778882069405386e30dce1ac435c87810ed6116c28783e28e0f20043724207840e4044710806b1bee40147f080ab015a06dc0d981af1cda37146ef8ff51ff2036c81180b50176030c6c98d711cce00fc04a8417085210bc7308e4f09ee0e8c0b284070e0e1f5c3bb502381b601ac81180a7049609340b18be30e021444358870f0381408e06d9022a06301ac1498391205f03048164fe187020c5c7f0502d837e029c7fd870ea05305040c74fe187020c0c6fb90051b8a0df41c1839d1fc2049437a86b10e1e40a40df80b1016a02ec6c98d71047240ae01f8064a05305d48138ddf1ff205e40648d92a04f01c40b74ff99ff205e40378d92a04b036c05390238dc61b9437386b10d6a1ae438787030df207040b2850f024d40860d78fdca03f1bd43ff86cea00306fc07f87110d7b20043784207840e1af410d8a8f200207fc70581e7044608744278d711c66407606680aea0031af410d8fdb8c8a18cc17d82fd1547013440fc1d10401081e80082068d7b3f6c103881f06f9081e42d8207202238843218639015606dc0d981af1cda37146ef80db0d7a39846608aa2a03702c40574aa39cb2134c2568aa2a033204c3f3501781823ffa808c07304bd3f6e8089001103f3f6c1ce82c1103e02ba80ac0c31ccd207e6fb869700de01c46c981911bbe05e440f501388521042808d00106f93f8606a80db1fc1403e03a8414a01b05cc0128414a0031a5c3218639015602b40db81b3035e39b46ef8df70a36144427b8ff91cc2330420884d311f62a940c884290a953f6e3218639134240047ed81b7035e39b46ef851b09ee267c7308cc109a53f6e7ed837ca01320543e6c8070f993f6e7ed88310c8a18cc1ce900902e6005c01180df040236a417e8e0b05e62652804c697201606427edc831132e268446a816f1fb540064cb883113421a5c0d990011bbe057446a819120120e740d9900b819202ba804c1b306f9401e1c88e32840f40146fb41ff83fe00641035005832e06640cd8ddf1b8a400e038900181ca05ca7ffc2ab1ffb029c3968ffb8ffe1b8a47ec0c505561cb435886e3014e10fc2208ff28d7b377c6fb8ff91fea01a434b84f7155e29a412988fd02ca06440c787030e0e011c04a86b50d7a105c3728777080e029c1d180c31c9e10bc7334ff982ea05dc0bc8da91b263fde02380909feb11342248ff39cb233047304ff181560e027f7c1d104213fb60e882128fc71824363c6c70fc53fae0328fe9815603347f3c39d06f93f9602280649ecf197c3558f670d0d3f8e0228f7e9fc33f746ef4fdf818e01927eec07102e53f6e0ae8dde8e8719f409b82e506391b2e36587429fb31964270868a9faf075c0ec864c9fab13bc7d546c98d921ff27e9c6590d3d3f46161839c9f9f018c0a8418382ba060a7e6c65f0d593f2e343864f0d8a1fd27e4c10d1f87196c7e14fc78d9a3f164018692900b201429c4fc385be0bf27e0c1b706f93efe33b8faa9f7b14ec402c7ab0d8b1b1440286929f6b3ed429d4fbb89d21a2a7dcc04904013ede33586ac9f6b1e3440387aa9f67043c0c74fb18cb211f42718509021e12627d7c47509193eb633a84e91f57195c34547eb8fd618ba3c7c7f90f1d3ea617e804d04013e9e32b85b10ce61a223cec8130f391e5640987948e771fe439d42c7858e02ba2b2c023004a15921e7c3cf00261d843ff86ae9f4b1aa4303881110261f72661c5390f5b1fdc3fc87ac84bb01cc0e9825c998301d41dc8414997f196c17d4cbd997a32fc2cb85a3198932fe6648599198532f66608cbf0b3a32f23abc7ff0ead3e8e3b68fa18fae1bea7cfc6510ae23e7634987b70ff220227cdc50308713e6631d864709993e5e339868c9f2b140c21e4f938baa1a7a347c6570d1d3e46066823f00c93e3e12180649f1b0f8c22d8f8b8ece3e263ff878089a3040c0fa8028881f01d420744cb89a218f42654f8788de3e1605585289f07359427b8d6a9efb01d41d98f7c9f030ec41f84f7f819e01927bec427081d3dee285869e9ef313ec349879d1eef204c4014f758fea1ed640387b49ee709d47b8c6930e521f944054f6f8baa3db6281869e9ed7192c31e81ad035e0c727b4c58f1eb93d9e3f98f65902620422f0c47f090200a22efc5df0bc2029a7b1c2a70c153d8616c83671ebf0d441a44f5d83aa08627adc50f08ee13ea7accc0909b630327abcb7309b62dda343c64f0d0d) (ReplayFast.packedGroup 6 0x10a420b802d00f942ae0928db0a15309cc1358df8a14f1c4c852c7f10da504b605390530259428e2ee82b0a143204c3a7442980ea33042088d870852394a84fc0c1017a355a629cc510bc6314a84ec19b0342371a84dc2671afd426640086dca12f3ff41564f778c5e1a4c7bb87e6a12b424435650938c9e3f34848c6931eee2042847cf650f6540662b6862f20321eca846cf9d0ad920264048692a11701240485089a052420a843c19902f2029c03e90858dc61ffc36d508380de00fc04850818bba2fe2814c697205141fe34b803f0082064a83ec44b089e3942361c771014e1b0c37646b98dce029a358c0a70dc61b9c35886b90d9e1dac803d00700b541ee05383e50dce41e63f8876aa0ef0e9c1f2507589ee324a809c06f202541ce1d384ad07d541c6262852ca0df00b402b506b8896113c7148cc11c4d28fe2e383a709ee1032140ccc11ca909f613e9035202207b41408a3f1b01401606a80db2042372a51fce0d016e019c14b839d1bc60dec1be8317032e06dc0d78db11c3628fc6e5428183da09f481a869700d60a6c802839d06f60df41818317032e06dc0d7819120d609ac8388451016e09ac1408dad1b560e4483750719be2376c82c906f82f223d2140c29b00d6029c37386b90df2049414080db1bb50a06092812b001a036c256828120db374c6608dd4a0d735f46bc8d8f1af60304228905ea0d302f411480a70dc61b9c35886b90d9e1be402b9067800604927c7c0431f1d413682680a6a0cb010c03250638dba2004397500583da09f48028d82a0bf036c82b504f8df20492824c075015d401614d806b073a37941bd837d016a0c5c0cb81b7035e36cc7168dcd147f11440bc902484fb09f4024806f061207b434a82071fce065c0db81b3035e0e741bd8303209228fc11a8237041a186c8278dad1b66370c1c89004a09f413c228839d1f1a417c6f28dcd1c1a357406d829b0176415a830d053014d417e7c6806f052e417c1c8905b18a6099430080911c3a05d4818505f9b8e355c06d80bd20af415c053505d8fe21be2827c39d1c5a39ac82c90058c02314e62b85e918a528fe824806f06123e340e880490c8618e4109904f052e28fc2c384d304020994802905d1be23954227905aa0bb114414b8f8d20b637ac25689f6a0b703041c88ffea00b36b46df80c1072211448025059872237c251fc39d0d2a190431c861b0b2633044f783911bc637d46f686010b8e28fa4f7c9ed0bba27ba829c6f90fe21b9a824c39d00de0c240e880490436084c82790530b0e0194321863909a641241148d571aaa358c6ad8d6b0722113c2568b9d185e057481850578dd241567d08124a0a7086c0329051845208ac6b7504f9f1a37946e68e0d1b6638b414d80db08a2049437c86b90dce029c05d80651ab9413637582af0d831b0439a504b84523552824c2291aa541168228ddb035236aa822c1a1034a36fa803c00707c9401614b8ffe9ff7171c6dd4f8d80d201ac6e5427d84fa3f9a727c2f30d9b0ccc09287450d6b1ffc37a427d8d2a01bc184828b03da02ac0cb81b7036606bc35a806b0536393c366821b205609f2727cdfb1b5e37246f08e05018211448128d1380de05d40bb8091008e366a366c1ed00de0c2435a829b00d606bc0d981b7032e02ac34a828b0d9a37946e68db31c5a11445148d5d007e02540488175204a030c7158429085e38a471285c709ee289c689823d0ad238c2514c0310176270e02b80a713673fec36746cd83da01bc18486b5039606bc0d981b7032e1a54145826713660e741bd83030d9926ce03780c1018a0a046f790131bd91b3614d806b0d9a371c6d68df101b6114414080a71bda1b9c66086b91bd61be438dc4ad02591b3614d806b0d9a1cb435886e30e42095c2f580a68d9b0a6c81b46b5835e06cc0db81971c1a372c6d88e1b1bc60a5c03480db08a2030405386e70d721be41ce903d06f50a0614d806b0896171c55782570e461ad437280a70182371c27b8df084fb08741118d5c840f02ac7f341ed8d2a081c13e806f050207b4145830983aa098a0f6c28104fa01bc10386450c7218cc1b2829f05f63e340f6837b07020ad415e81b7036606bc1088e6d1b8a377c01384151cc213dc4e189b314520c2419186ab1456204434486cd0b2a1f7430441ed9f1a37dc80282811c160c0c18b8dc5200e049437a86b10d9e07b411c8d7100621bde05d805683db081c132827d0502382c13f8e2103963e3418183171b8a37dc8029007024a1bd4358871b03da1bdc35a86b300d601bc8228e67208e393c0188f7f1ae1393e009839f082639841d183db1c9d07b6015804703da0bcc6d45047839601ac21784291c9e398401e83a30025411618183171b8a37dc8029007024a1be435c86e71f1a081c13e827f1c4201ac34b8453018641141c1837d036e39b42a58ff50a6a029c518825313a941166fb9005062e37141819007024a1bd4358870f0186071429785351cda410e0db8528a08315cc1f5500781aa036c8108dde9f1b0a04705827d1f1a086c111902b1ae11c061c1830306f50a06380819704fa081c1408e2100d60a0c7198293036e39b47fa81b31b8a37dc06080a70dce1ae437c86e30d621cb40d78ddf01b609940e89007055640fe10d8211207b0c0c09250079bee09f41038283200d40ee0d08124a073)) (q (ReplayFast.packedGroup 6 0xb5c3664a5d944e1a5c52e8a411f9a1434518c5110a3628c450f8aa789ce152252ec6330c721a2c27484f1143e1bc4518434d84960d344e2c39913d9200e1a982d706950d366e790030496276c322863906a20d34865831d13890d3651386330c8a18e43aa875f103a0c744e28fb7064e146c5208fbb143d092e125874f069a200c52e9003154e388c6da8de703362b0c0d88e3f15720c247084ab9818201ac1498ab91c8617dc2fd85fd212e11342c78e369573114455c4ac3a0062a9c6da8de70336388c401869702e605bc011802501be06541318e11156a390c55c844b157b105471c4ab9852601ac82d4ab58d2a02bc2fb85fb019616cc3104aa7a0062ad455386450c720c7255ac6450c720c74557c38316a6436a553c39710b929fe537836914fd29761a6874f0496373c401830914ba08345538a6f06d20e5c53f4aa79b9a373c31986390d2a0a2c11b83970d1237741c38c4d1696314252ecdcd1b9e0e5c1c3885d96a62e9a401c69500e601bc146885c869b1d3c1a690c11b991d3e125874f10062d3c0d7837d056a0b0c1068ac10be6433455e480384961d3c401837b07020ad40d981b7155e376c28d8511154e2ad411c84e702a1200e12586330c72200c15a82c3158208ec10686891bba2af42ce8ac29007092c3a7837d036e376c0cb80ad1b8e08cc11c90bd061237246aa81ed1b963e34228829b14511d3e401874f1b9e0da4401874f1b9e297415a8b53057208342f98c531bbd29763a78dcf10060da41b78a7f14ba0b0c560823b041a377455e859715712d4e1b7836916d51d3e80183990c8a18e418e874f057229745a98a7e8e9f191431c831d100618cc3a78b6b18ae0dbc11d86891c8231642d18c4c8e9f200c1b486450c720c74401863316a61d3c12086891c822e3c5ca85a317251d3e5c58d4706a218cc322863905f637f456782f305d60cb41a58b950e9e1a2c277881309aa2e143c58fae96a718cc3228639063e0c9c119823b05f642c2401ca6f056a437c5d3424b8496200c5a98d3f169e06bc1be82c3041a2ffc5fc85f3219934fe401824b0c6619141198dc905f634fc5724b539006092c5a990d6a1b70dac5b050d79b9e18cc32290df174e435c6e482fb21b62b9286fc6330c8a18e4119823b05f61a24572832d18012d4e31986450c72400c18e8b6107322e9c18f832715ca300417d82370d11200e12590bf16a6200a69fc1e917e52d4e80186450c720e5c18e8ba716c20dac5a98e229007092c85f8dcf1b9a0e5c1c38ba68ddf1a54230861c8be317f42f8434d835e3f9a125c24b069a06bc1be839d00e206bc1be82c1015d0d361a6874f1026200c1aa86ee8de319a428986ac8ddf34fc349424b84961bbc6e790030c8a18e418e86f11c460e5c5b58b538722379a378c6330c8a08cc6fe82fb159e07a45c7424b8dde092c5a986f0a1bb38e42258e42a1a701c412f46f1a0060c0c5a78db500e20994319863921ba37f411a81d1046e08cc6af82610d12388c8688e11017a09ac02b8d850da2433c4008da10de2035c869831f0646316286ed00306062d3c038826504be3844133826f1c46361411c90cf029142c63448b5496a70c0c1cc8b4f835e0e02125c6ef04ca40446e58f8d0496373c18183811b8e06dc6ed819706f60e741618233047217dc6e48d5503da114451446ef86de1bbc1b28b4e869b0d541a683650dde0d3c16c8b4f96a609948088dca8ddf0d94858836f06d21bbc319863904660e5c5b58c4d041a08dc62886891bba2d2e2cc8c588ddf18cc32286391b92099c6e682fb0dde083411d86891bba436c5a58b4f0b322d5286dc1e90732313286bc36504660e5a858c36f06ca2d4e1b490030c8a18e418e86ef87322daa1a6c35506960d3416e82d905ae092c85886ef16a6435c6aa50d984ce372286bcdc721ae065c0d98dab024a1bd43ff874506660e4411c8dcca1af0df486ac23907391bbe1328dcf1abe43546c290031b6a379c0cd90cf1b42049437a87ff0dde434c01c82351bf94356137826b1bfa08fc71150b1a162373c6f380bb21a9400e0d69002a1ab434413280570da2200437890d31b0a09bc1358dfd0466388a869c071219e368407f817502de05c405580170121433e03890cea1a301c4016802f1b0a3684867c0df031605c2858c06b16a6433c1be8197036606dc6d58ddb1b8e02ec09286f50df61ffc3eb86cf0dd2029c2268449088642c46ea50cf87060e746e380bb06661d343d486d700ae00c41198dc896a706bc1be81af216618cc322839d05860e0417e820d16a617cc5a790cd8bc607b2865c2d906de0d2a863c7550ebe1e9427e50c586963f1e7e3874ea0b3183c2fb4811902620447e6499f853e267c13e4f839b96171c6ea499f853e267c7f349a19f0635524cfd0c1053e18e432181b3036e17ec1ce858f0b0a134c8629059218e268428d899ea193036c09650c784560e446fa50c5933229e453b851b045639aa861c00500b5430614f90bf84fa0e7485ec37b217708342fd50b7a1720a4c84b90b700be35aa85cc05f1ab542de22684491ac642c472850b5818e420a859c0df20413fde05580ad1fed42a685490b31aee05dc6bd50b382fe05e46cb50a99b32371c0be8d7ca13b42746d581991b591c863ff8720a13742a484d8d80a16341bc21450af9c2e330470a50ad8822) (q (ReplayFast.packedGroup 6 0x9ac0ba8b8e938b2fe451881af20821d9c3b5876d0ffe1fc43eb86db0d9e1b9c37d89c5006243ac6f38e111bb202ec14d80571c86089c8608e40a1db0a7471050eb860e28c285bc5c7100637da4e2ca31035e27141838dfc938b06bc5188bf921be41043b687d70df61dac3f886e70ece1ffc36786db060605545a581b1032e015434a81d10422086410d8233046e2714866806d0b8e438c2fb858f0bfa188422983071bce376471180bb049a42da874cbf90d2a17f430d858f1c2a389c6f58e37053202f4873c38b0561271632086391982164c4e285f6a19b0c1c71c49c58d2a18844e280ad0d2e10548098025051a05c4102810d032941061818a31035e43341839040a1cb02b47008cc1082a37fc1cf84ad07c541060568e391982105471b8027073e12b48208218a19b2fe45188155169606bc86685c721bf0c1c70850cd860628c40d790cd21be43842b9907321c6163c1838e36a1c70c1c72150e1843217ec0e88e0aa1bf01b45fc8a31035e065c87085fb00da2fe42b990730b1e38dc6f590df1c2943867218df71c42437e14c8a28a19b086c108821703a215cc8398faf1cb2382c2c382271ce13ebe2c790c11bfe089c72b4a31a00606c46df8faf035e36d45fc8db1053236b405d819700d6029c37387f10ed61b8c3ff86cf219a401c51850db8ae6084a803c5fb0b1e15cc8038db8a19b400c0d88dbf035e36d486d8db3045a433286dd003036236fc7d781af1b6a2fe46d882991b5a02ec0cb806b014e1b8c3ff87810d4e37142fb85fd0c2636f486bc53508bd43366e18a31218316142fd50bd8176427c6f250b188a23fd25aec36916b942b66f68cc11bd5422e3538e20a10b1f5c3ac504b8c2e0b327c4c197015a04940df80d51f113eee13282c89f5f11242268dbb198236e27c4c17502e137660d78de7017606c471f81971bb2368406b8127095a38dc6608e3900da11240534dd9835e379c05d81b11c7e065c05690cf01be36140b8806702ea029c2248443089a42b471c4d9f955e2e9a383c013014e1c1c35947278f521c9a6cbcd971bbd366e3b583e29b2f0d147104d3f882a38a23b1c7f10ec533f637683e90ee31d6c3b8427f80de09fc12f4c4da10a029a623c0a708be3e243714c379c1a0d147114bf980e60c225f6c34502c52e3e0598b8e972b00b40178d9b1aee2b0c6cf4b9381560b225c7c07b00b22e3685286de9717036c0924b87868a09525c2c4770a1e13f25b5c06b04a905be0388697059202ac064816f16c33f7406f8194938b01c434b8017009a01244e24b538d2a098c1474b4b85f6092c567c0552006191431c814921660c723a8c8070ea11a2e05d819b037e0494252d05d0e25092e2528dcd0d16365c17d824b1b8e2d2c5a98d55028e05041ce8dab04560e446ee8acf186d2d4e12584a5045237325a5cdcd209604dc32286390c86051c18e84cf04fa2d162c785fa894b1a2c6cb824b043612944bfc041019a0192252c2fb0606092c10d86390c863554252838312fe0ddc6e38223045e02ec6e48ddd03a20c5c1098dab213a15cc2c385851ba6377c2278b451bb6134c256812b19ea1bd43ff870f0a2207125a2c52d094204ac59fc6fb0fae1db41f44ab9894214946ed497f87321296252897f05f60c0c125821b1b8e0df459f80bb032e06cc0db8dab1bb6016436787ff0dea1dcc0958125095a00240078dd319823754224851b081925fe3458d9705f6191431c8143063912964bf8dd90d2e18e43218dc706fa06cc0db8dab1bb613342a484a492ff2ae46ee8dd91b9e2d2c125821b167e25fc5a280589697376434b80d11bae371c2a7853717da0da46234b458da61fc43c1824b04360b442fe86170c22375c6ef844508be14dc6e3497f816202fc4bf82d0967f00b40188d7b1b922cde064828305912b3e6ec84a1094e374c2c383f4957308bc125497f8c2e375a345c0f104961a5c55c832b065e1a2c0c7897f073a31644a884ef01f630a24bfc69701e2092c55c832f0d16063c1798dc9159e13a427885251bb62b0c854897b0a2225fa561c06f15852b3e34b818f11a226448548ac381920a0c845468b81e21a5c31986390c8612643458ced01f6063c4c84ab981e2191431982fd161d2976319864505f91afe39380130f521afa518c6a71b8926ce05389b300b1289e00b803f138b06540b844a5894a14cc67e42fb85f62abc42e88eb86ca0e62401c6130bed1b26364879085f70bec4018b6085f7200c125821b0c6619144758acf1fde0bea475c80304960d4c16b834b0eaa1d7c40e832f172a18cc31c868b09d213c45c386f11719200e401824b04363fba401c6330c8a0bec12586330c720ca41908b3f16aa1a2c27484f1166e2d1423b851b0de21fde27e88150f3f201c3cf46cd8ff21fda1a6c6eb014d0b766e790031b69092e12589db05ba0d941b489c485bb092c4ed86330c8a0d3416e8dc72166297417e88151372201c1a982d70ea20d2a16ec34d04961b3416e89db0c66191452e8381102a201c3a8879f11d603c417e8803137123ae1258a2711d604dc50f84770a3613f2475cdab216636523cdc79b0f62206a3c6c8070f190b761a682dd07060df4366c24b144e1a5c0d781b71462376a16ec19b0496276c319864514ba2054403875105ba0d5c1a988eb1372043417e42dd8496276c865834b05ba) (ReplayFast.packedGroup 6 0x37e436790f08e5f0abc2fb827d07362fe4050872f072231045d48c57049e38846e58e110d4e05840ae836f1c3606d43458db08e5f2fe415785f704fa442c1cd80a1032e0e447c6904d1752315c2f58d971c850abe0508bf91f1a065c34a85fd1fea0abc13e861d0c360e6c885872f04ca0a2c14681d1046e404c10982110b0e0c0c82880a7209a1b9c1c587f11b9e43dc7d45051a0fa39642238e609f5338fc0da8db48e5f17f40508bf91f1a065c828872f1f5200b4861826b220a373c0bc8b8ea20b0e2c8038a7f209a17ac6ef50c3814206d45fc81971b9638446d881790716036c85b836f0d154146018821f00ae1b4c3f88731055a439c1338e109f532fe4050819701561cbc0da8fa91b5e37f46e48d7f1a2637e41a290b69f53191431c81d1046e0c74108472f9c0a08dc7d442af9fea02845fc8f8d032e1a548608621055e1cbc149826b20a206dc8828d8f00be404c3678e5d0ffe410485ec6e3014d4146860805520a2017c157872f04d60a4c34a90c10c4217ec2fe80a117f23e340cb86cf0da61ffc3f886e30e62029c87490e7088e361485cd0131c711cbe8608ff50bfa2fe402a8e1b1c3a06dc116910b1c22439c85e90b8855f1a5486086210bf6163c7fa85fd01422fe47c68197221a0a3480982af1c36387470a8e17036e08b4223910b212d0abe34a90c10c422fe4886828d202617ec2c78ff50bfa02847c6819705261cbc0db9109055e0e2c6e98dd5088e4132397c5fb0b1e43040508bf91f1a065c8828e551cba111c84b42af85261a54860862117f2443414690130bfa02847c68197073644241c58345209a0abc5cf8ba70e621cbc20187f11002397c3698723045a430c12a510da18217ec2fe8bf90142267c1cd910b22120e2c530836f14b208344cc822d1bba401c70e5109a182390411682ad20db1cd402f87a90dad401e1c5834514c13fd65fc80a10d2e1a54803844308a21124226906d1fea42bc2fd90c10b1e1884728901308520644146817904d623da803c5fd01422fe47c68197200e09f4885822922113ea6319864503a23ea40ff500781422fe47c68197218244148039109221743d414a8e10a17f029c84b86e30ffe1cb48738e1104ce37f2803c6430bf6163c31c850d0366134c860910517f242fc1ce837b0606401c1498db11c2a12b41c889e6a00f02845fc8f8d032e029c37186e70ffe1fc4367876b20d2401a884c0a70dc61ffc883c72d07220ac2882c05520a141b6224844d20d9440e05e80bf1bca184c6f746a1868a2f82140c2811cb90eb627b8e28868f1a9c708433f867e0d1c35083ac875f0ebc6f351018b8e2f8a1d7cded068a171c27b8be2875b0eb41d78f76a15b112c22790aca1ff171c70850fd836e379a3f4c8070fd218ba87dc26504a943e63f890f78df22e2a5aec36b16b92d9e5b3836f173d43ce1328ff6a1e300c402b50ef868a0dd2875c21f00620aac02b90bda14a1cc285bc0db00d2413c0b150738142373c06d80690176065c05680590d9e1ffc35786f50026049c1cf84a1082a38e41d383ef1c6d413e38287030fe2200437c87110383049c0e08f89894214bc2924d998062088c02b4a318ae617ea45bc5fb1c65028651881b1035e400c34a8bf921d622dc050844908a2110c2268ff5215e17ec2fb858f1bd638dc7298e510c2610a4809839b051a389c1c5826b14e522de34b86390c8601ac033806d1bc6360470b90af1982404c25684d30a96386429a88b6814343ac5fc80a1146206c40d79003032e41cc7088de301763e2405386e71b321fc4001904e9f132fe46f186970c72190c14e82951c4238342fd85f70c26163c2a58e1909a6385429a84ad06e22f5a6ccca3117f2378c05d81af1c2243ac0508197015602b437186e70ffe1fc436d86cf0e1e1be402b81251f12086c06a8383071605c4706817505923664132807aa0e742dc0508a31035e065c839800321a2049414c9060a0e742dc87580a1146206bc0cb80ad217a05c4011802501aa105409286f50df61ffc3eb86cf0dd21db402b80a704360a6414d82131c72390c2b9858f20e638da85bc0550176427c05990b71bc942f602a90f1217a06bc87890f502ea43ac0508a31032e029c37186e71b321ffc3f890ef0e1e1be4135812b21e6379287ac2990526388a878c17521d628c40aa8b4b036206bc80181970d2e18e432190f1216e366405382990536094c6f38e430bf617dc309858f0a9638ec2698e370a6a12b45eb4d99814228c40cb86e30dce1ffc3f8870f0df2049409580d71b3243ce28981c09b3335f48678d98a16f05545a580bb017e37bc6be9013216e37b2878c17502aa2d2c0d78197016643bc132824d014e1b8c3ff86cf00ae086c1cc816ea1df02cc87580a1146206bc0cb807b0dbe1b743f888010df21b9409580a7094212b414c829b1c6e390c2c783f4a1d72fe40508a31036206bc0cb8e3f1be2386c05d806b053243ac05386e30dce1ffc3f8870f0df20e247c450eb97f206c470d806b015a410472e8cc1082a395401283b30882113c0b88e4b1cc639b40ba8033202617dc6c78613171e09ac71640a1946206c40d780a1060e38fa820c447089639545a28e6c9bb3171c72e49c580660162050c0ad17f22714050844908a2110c2268ff5215e17ec2fb858f1ca2394c20a84290c2600940168e2702e2)))) (q (q (ReplayFast.packedGroup 6 0x2e5645b885d01422fe47c681972062029c5ca8d12a0fb02845fc8f8d04aa09640e58e0b1c0a171c8725073a0e638826e8c233063a3fba689c8b710ba028405690f1082a391c1d98dd0972b02845fc8f8d116e065c42e9031014e1b9c3f886f90dc61ffc3878b951a26388483e8de29a272e540508bf91f1a22dc0cb885d2062029c37288010e461c0c1a28d1302c5442620b8410a1e7378c0bb8d9c972b2e540508bf91f1a22dc0cb885d2062029c37288010e461c0c879834502d2344e007800d04aa099468950f382ea02845fc8f8d116e065c42e9031014e1b8c3ff86cf055e378c0bc8d811aff2b0c6cc8df8972b05d40508bf91f1a22dc0cb885d2062029c37288010e460abc14f815d22124434888800500622e546fc8d7f21e60952888c0a117f23e3445b819710ba40c44d9510f9b6235e46d78ff721f7072c87d510d82f2378c6f081cb04de0952884c3650c8a18e40e88233042204cc18e4d1381422fe47c688b7032e217481880a70dd21f5c3ac86e70fe21dac37288010e061b8c3ff86cf055e02ac1f28573220a086c119805b000600b401881631bc2344c6bf5105842e0b24181838306e943de0e781cd1eed43c65fc80a121db2d2c86dcf831bbd10362e3840ca1871a9c730507da0e60d9e0508bf91b96065c0da8db1171642dc1b381bea0e71a9c70d5031853243b2723c6e70fe21dac37187ff0d9e0e7c013803300b60f9410d90da9beb27146e848b790ba0f845fc80a1032e113c226844120a2377c71081ed1cda399c8098e43036a364c1a28df71b8a05e485b485d855e2fe40508197015a1a5c34a85f72182184c42e844d088e11047318e191bae399472d81b7036a104420a8def1c7636f41d983451c8e10f485b8bb702ea15a45618e0290bb0abc2fb86130bfa17ec2b990c101422fe47c68197015a22dc42e8e1d1cca0a640538d450dce11743f884170ed610441f283a71cbd217645b85fb0ae602845fc80ad10ba37d41f2839f074e10546f64df59f1a065c3b587f10dce029c6e1c2991bc52176056819717f202847c685fb0ae622dc6a285f70bfa370c6fa845f0a5e21743b5876d0fe21f5c37386fb014e0a646e58e1b036a14946d88ff5894238c606d812690bb0fa41f284a1074e149442e4df59b8622dc15785f70c2617ec2b980a117f23e340cb8e631c32375c0da8345053236f43588227216e380c0ba81791586362a6e1c0ad032e2fe40508f8d0bf615cc45b8d45055e17dc30985fd21ae386414c822f0d6135163c187890fe21d6c3b586ed07ca029c1cf83a70532105470b4c479f1a372c6eb8299167f14d462348b7855e17dc30985fb0ae643041f080a117f23e340cb86970c72190c45b8b4b1b9e372c6ee8dd7036606dc6e3854b09a636ac6ed822f0a6a12b4358825317ad22de2fd85732182065c45b8e41036606dc6e18b3f1cd522de45b8d3f1bce065c0d98dad045e036c256805f203e049a69fd0fd1be122de15785f70c2617f42fd8573032e22dc28681b71f5238ec06d8d3f07ca1d9c3b687ff0fae1e0437d845f1f12049a69fc007002241ca45bc5fb0ae622dc117805f0d9e1ffc3b383e5074e217245bc2af0bee184c2fe85fb0ae6065c69f81b3116e2cfe06d8b3e9a7f02b471d853508be1e0c3f8876b07ca0e7c1d38abc916f0abc2fb86130bfa36f429a822f08be017c8528782855f02840cb82af1b9a22dc71181b3036e09f46d98e2d0bf62d1406d85731c4e33f62268b3f895a2cfc09348b797f20abc70680a11b9a1a5c34a8345116e41ac71985f721822d143108e27088e38a48098de50322360c629c179126122de5fc82af1c1a0a640508dcd068a35147c68197014e1b9440087030e4622dc7138cc11c522d1471985c717c6096c12c86a309f200340e781cd02c60d8c7bb440585320d14007801102d2101412d48b781422fe47c682af1c1a0a640cb80a70dce1fc43b580ad18a638c445b83e5073e0e9c69f48b78ae615dc45b4c538dce1fc437c80a1055e37340cb90c11c661a9c71681b51b66036c47ec30702490c3611686b0855f23f414a830d0bee1a5486086210bf6163c2b982af01422fe47c681971b8e378c6fa8deb068a08b435884471bda404c1468d7d04d6298a47ec30d0bf6163c2b982af01422fe47c6819721fa378c6f38deb1be20a4c0d9844d1b5a029c2568cfc861b0abc13e8de711fa2fe413e910b055e02847c681971bee42b405386e71b8e378c1cd87f1068a2e9c3b585c7061927be13382aa91fb0abc13e83871bcd0c3685680ad0bd237b46608415061a37aa42ec0ad1cba330420a8e55061b0e7c1f2430b861a0c2c7bb472f998239722efcbf91c2202847c680ad0062072c0098257073e171c55e42af87220abc2fb827d07361cbc2ef8bf9221602847c681970d2a27bc42e8ddf1c42365c8038b9f174e0a341148fff11fa100c73390131cc121760508bf91f1a065c42e49ef81422fe47c681971c8621762f282291ffd177e2fb8bf9054e0a8c2ef8e431c2218044f782671c8208dc6fe45df85460a9c2fb8bf90142177c5d389ed10ba365c1068c528bbf0a8c15382650bee2fe405081970156177c5cf89c90bba377c7108ff904ce09ac7058d93046e39c43028e672062404c2018e608bbf0a8c15385f701422fe47c681971b2e093c2ef860113de1b8c70e82370ffe) (ReplayFast.packedGroup 6 0x56c15781792222049c2508db7081a362456191131c0136de1cf83ee9b4305d40ac82af01422fe47c681971bd605e46c38ac3222637fa6cac17501422fe47c681971bc605e46c08ac3222637e26a5c6e510021dd439187031f1a065c6ca816702ca003c6a583451c6e390c660840d1c7136560cb80ab015a05d46a58d791b2a38dc6f38cc102ee05e471c8da11b0a171c023840b082e024a6cac3451b462f8c66086a71bb135e66fb8e431ff20d141328169001a09526a5d0731c2128fe37680a68e4b0d142e384f709f2096412d8d4b0d460d8c87b41c19b7e13dc6dd415b82b2065c51f81b7036a056c55781c117da05ec6608b4521ba0d146a690b70e4935366e2844b1b7505ee0da81b702b202845fc8f8d032e37ac6dc817b01b6413a5f6cbf91c2a2d143694aaf955e0a6414d8e37168a390a557cbf91c2238545a290308383056c51f81b5036e05640508bf91f1a065c05386e510021c0c391817b19822d141b381c102c6003406d825b1ff637120e0ca3f02b60d9c37387f10df21b8c3ff870f036e14340cb8161068a07021b3c6e70fe21be437187ff0e1e06dc5fc8e1106ce378a0bdcdb91c2a38dc06d8bec82b728fc0da815d02f602942e2815b0e4b42b46fb415b97f2056436980a502b605740ba82af01423e340cb80ab02ee05e45578445089610a46dd8da51b1239445618ff71c02099401881cb04aa1c943f886b70df2004c5cac127073e12841f74aaf82f202940ad815d1fe63fe46c9843f08060fec13282831cce2f1412c8e0b208e1c943f886b68da742bc2258e208b8b05d40ac82af01422fe47c685fb168a37ac70a81791b46361c3928ac30fe23ebc369417b947e06dc5fc8b9502f60c2e818910c82f728fc0db81b5172a05740ba8159055e02845fc8f8d032e02ac05680a70dc61b9437387ff10021fc4367870f0e061c8c3ba86f91a26368c660817b1bee43f46f684050b8e102412c841700f2099404b8d7c82f7056c0ae8175036a06dc0ac82af01422fe47c6819702f605dc0bc8d79024e2e2c25084770a4a14bc0e28aaf1a9a17142e38e391a920c2a6a6c0a117f23e3412d800500b12abe1818d4d1c863fcc55785c9061535e66ca8d791586443a6d1c1751bd605dc0bc8da31b0e2b0c7fb90fb1bfd344e0508bf91f1a065c05386e70fe21be46d890df17152e560ba8159055e02845fc8f8d032e17ec5a28deb1c2a38dc0bc82991b0e2b0c7d78a291bfd28fe0ac82af01422fe47c681970bbe1cbc51f81b9116e07b414d80a70dc61b9c3ff87f10e1e1be45ca8d131b7e1c046f84d13972a2fe40ac85df014228fc0dc88b703da0a6c157872f1f1a065c27b8d13198237b48128dba9a2705640508bf91f1a065c6f590251b712e560508bf91f1a0abc0ac872f032e177c51f81b9116e07b414d80a70dca2004391817502ba2e546898e54972b05740ba80a117f23e3415781590e5e065c2ef8a3f037222dc0f6829b014e1b9c3f886f90ed61b94400872309ee2e546608ded1b7605dc0bc8da51b122b0c7fb826520f92e560ad81971b72146c09348b7855e056439790c1168a22dc72b8783045e1fc4369c6d300bd28fe15781590e5e2fe42ef80a11f1a065c0d9885d068a0a640538b950dc61b943ff88010f021c0c39188b702c6003412d8a3f1caa39b46608dd8947f056451f472f9b4e42c472a90410e5d369e2fb8b450c2639542218e52972b05d45fc81590bbe06cc42e8299068a02847c68197014e1b8c37287ff10021e0439188b7172a39547368d139be233040bb81791cba369c6c785c71fee099412c4b9590ba28fe27b86a71fe522de0ac82af0bee2d142fe86131caa37ac86b8e5290bb38dc71f8cc109ee38e22efd0af09ee386a0acc0a117f23e340cb885d116e05646ef8dcb1a260a6c053415982b22ecc0ac8a3f172a065c2ef8db7036e43f485b8db49b6f28fc45b885d01422fe47c68197037207b46db80a705363ea406d8db09b6f177c72380db1b6d177e51f88b710ba056c2ef81b71f5244520acc159147e2e5445b885d01422fe47c68197223a4484053911b07c218e432184d30372445c0f6512181422fe47c681970dc61b943ff88010d9e1c0c0b2911f8006016288ec159147e2e5445b885d01422fe47c6819702c2391c0538fa9223706dc886ce110536390a7d4cbf90142065c05681b903da0a6c6d88e1b095a13dc0938e170df610543eb839f0eda0f8a723cb95032e1b8c37387ff0fe21c3c37c8e470a1a06dc0e0d0fd03823ea2723c6e70fe21be437187ff0e1e28fc5ca80a1032e06e48868db70e0306fc3808b8a9b6f28fc45b80ad1b7e13dc6dd84151c8e0ecc6db4a3f972a22dc42e80a117f23e340cb812103663ea47088e430536029c37288010eea446c51f8e38a23702845fc8f8d116e065c5ca885d1c86384414d80a7015a446620a8e47076638d20acc15d02b2177c0db885d0bbe07b40d983e117f218e432184d3222a445e14d8db11c3612b42f68cf4a22b177c0d982af02ea2e5445b80a117f23e340cb80a70dc61b9c3ff87f10d9e1be488681792222049c2568d8f15863814889c223145144466bc8ac31b3236ba886c1971a7e36b4872c4ad024d177e0ba8b95116e217415780a117f23e340cb8e111c86379c14d817702f2029c6d08d850dca2b0c7fb88011bfa099435987230bbd)) (q (ReplayFast.packedGroup 6 0x14441f1845b073e105c20945df8746330404390b1034a01a405086390c8635e46ca8bf90bbe38441c0837d1a260c0c18b83831b62134c6f180db095a1a2c096815d0bda2f6a6cac1ed1c8535e60438d4d97f2422a689c07519fb028480d4735805a01fa1d1c08709ee39845fc8e17053642c40d280690746029c375c0bb1bd90e8e04384f7034a028437387f10df2430c71c838106060e8a043c0a1010e1bac03a8cc10822105472a8417073e1cd469f8e628e6b110405f85f70bf617f42b9845d1f160f92375c6eb010e397403480a10bee184c3078e2d03a639ac70d86fb052617ec2b98735156b02f4223830c8dd7021c7318bf91c361bec2fd8573010e39740508ab51c7e0e043758735172b10fc83b4ab58bf615cc21f80bf00d20a6405386e50dce20043f887030e461dac20283e50e6b2d1472a46fb833237c2375c3030eda1f5c37d83a3862e2e2c0e04207814e1b8c3ff815b8f021172043c4f7034a01a4050815b010e17dc2fe86130c1e074c1d18e391c2e38a472f837d017a0a4c116838305621cd43d486eb014e11341034087810e1a5c2a5851117691dde05085f70c26074c3bb80af1c521a5455a415b89ee021c050869502b617dc30981d30746385c7148777015e2ad60378d89051a09ac42947779c52385c1b28695019637b41cd87019b120a34128c26b200d074e34a807304be098c05781d30eed056e05086970d2a056c14c825100ea104420a80af0bee17ec1d9843d01921b762c2862084a313dc0d280691cb602fc22180a70dc61b9c3ff87f10f021dac2fb85fb0bfa15cc0b08207968a39420b0c443017e117c28783e882b713dc0ac872f02b642ba043c15d02c2081c0438dbf0142094471f838106fa0c0c1c1868b1be1021e04380a10bee1b741d1c0751a261042043c6950dba01d42088697082a0ecc21e839f0036009c20b872f19820e8c27b820702c2057c05085fb015e15cc04380c9010a2ad41008b951a9a1c047018e3b19fa38aa6a6c85d1bfe389c67ec267133d2e568578cfd1b611b761d184f7040e05840ae80a1038238e41c0837d06060e0c3458dec840f028410382511a9638fa128c34517f2386a103c0a10746081c6a5885c840f0e8c27b816102ba057c03480a1089a2e5410384531a960eb471c80b3005a01d42088415082e0e7c03e86df0dba1fc440086b70dca004c12880a6840f13dc1d18b950d2a13dc6a6807508221a5c20a83b3087a0e7c20b80a1015e03240428701040e38ea380c15d0e02094c4b04d4d814238e46a5c31707012e560508b9517f2385c69fc075082217dc689c465015d2e5605086970d2a056403a84110e5e105470883b3087a02bc064820687470d141d18bf90bbd1dde06582908e5f01cc131802708290e8e1a2815b889a13dc034815b08a62fe470b8de3074601d420880bb005a105c8438295055e17da0adc4f701421a5c34a815900ea104420a8417004e0e7c1d9843d00ee056c380826307451c0603480bf0eed056e14a80af04c60324706415997f2385a050c0a102b202f405980bf02b637346bd8dd72026200c87846bf8942049a2e2c5f7168a389c3098e52885f39b42568dc487ff363c8098e62875f364c8098e66875b38fc71d8d8509ee42e21d1ce1b1b02386427b90131c2d0d9e3098d831c5a404c1d642af9c1a184c70c415b82b202fc05980bb17f2378c6be8def202637b40ad8df70b8e0abc1b290751a7d0abe0ac80bb016635f405f8def202637b45fc8de302b637dc2e38de7055e0d141d18be31bd20ffc2178bc4855f056405d80b31afa02fc6f790131bda2fe46f1815b1bee171c05e8de5013a02847c686450c72379c1d783451be206d46d680db055e37446f042af8062072c35f825a82b7056405d91030bed0566050815902b6374c6608b4521e105ee1a2816882b7056c0ac80a117f23e340cb8701036e06d455785c5055e05ec66083670e5e1c0c40086e5014e353486e834517c642dc2f58df68e5f05940b380db068a36d21b3c159036e2abc0508bf91f1a065c3698367014d0abe2e28701036a06dc0ad815901422fe47c681970e5e0abc3b98cc11a9a437406d834517c605a42f587050fe21be48718b8a8ee739646f59051088a05e421442af8e5e17140ac8701036e2abc0da815b055e02845fc8f8d032e02ac05386e30dca1ffc40086cf0e061c8c3ba8d790ee6330445b80db02d20d1471c840d000e016245bcdb51b76101420647739c6e0d146d1472f8b8a056438081b7155e06d45fc86d31a2517160ac8701036e2abc5fc8b451c2a05ec71b83450b891c060ad815901422fe47c68197116e2e5455781b303da0a6c6f18db1200a1cbc0b287050e061fc440086f90e221c02397cbf9172a22dc0ac8aaf03da0a6c6f182af215e1cbc0ad80a11f1a02ac056817521e605e46c08ac3008e37e404980310446105c02b86cf0ffe1dcc2f6840a972b22dc15781590e5e056c0508bf91f1a065c05386e510021c0c3ba8d4b036607b45ca8165001e036c6dc8db1198236da5cac0a117f23e340cb80a70dca20043ba815b055e36546d08cc1172a003c06d8db7881a36ea5cacda119820abc6ca80a117f23e340cb80a70dce1fc437c86e510021dd40ad8db71b5a37b45ca840c9b6f33040ba80a117f23e340cb80a70dce1fc437c86e510021dd437187ff0d9e) (q (ReplayFast.packedGroup 6 0x150c71384cf1a96388c87a8e41156a38e2376c39f074e403c72d415f98a6021c05085290a5e14b4250816300d211045fc8bfb1b2a09f47088e230536180c22f87830f121fc43ad876b0dda0fa4053815f0e49314e1f08087014214a4296816300d218e432181cf18a635046ca90511ba20a6c71380a71b3638e46a48e5a9c4f05540cc909d1a96379a6cdc3a709421b9c3f88d9a9ba32fe4294852d0c72190c70c8e111a93150c1c08317099d350634b85f70c2633f6273854e98a702840438529039e2fe4297852d0942058c034844117f636546298e391c2e0e0414d8ded06060c5c0cc90c91b75314e0b18087014214b425085290a5e2fec6ca844100d20e9c1f187670ed61ffc3f887810dce117c22d84010bce029c0af8bba97f711042fb85fb0bfa2f162b983e91f16117a382c5fd0bc642045fd43fb816202ec0598d7d00de02ba0b1c163075f02ec0598d7d00de33f20e6c7030e461dd40e64163810e02846e8834502c60fe403a8cc1082214a41fd83af039e1b746a48e430bd63fca36ec69508a611142158ff2875f0fec04380a102c614a46e8834505321a542278441075e073c69f842b8dba17da1d7c0750142104403481550d2e10ac1d78df70322314a1fdc0870142058c294852f0a5a128403a841507660e7c20884171982374414c81a300d2029c37186e70ffe1fc436d87810ed60f8c7228033039e389c22d842904d601fa0e7c075082a0ecc20886951b4602bc0648f9482c737441a281a3010e01a405081cf0a5a14a4250852f1a820fec72890711b76036c09386f50df21ffc3f8870f0e0a058c6f681c502f20e2c6c48e2900de38121fdc0871ba2073c6a080a10a520d14225843f07f6100c5e2887f1a92399c231c463015d35262e2829f1a91390e1b28e271bd60e6c1c58ba69a931a542fb85fb08c2394c2c186209a830d141f08447088241443bb8e5a9a7b017c85381c4839f374414c81a3010e01a405080a70dca1b9c40087f10e061c8c3ba86f9039e34f40e68e5120e2391c6dd4d3d839e374414c80690346029c37387f10df21b8c3ff87810e5a0d94043825b08130284294852f168a17dc2fd83a91c4e161472b822d21d1096e050852d094238c412d43a9853e17142fb85fd08bd096e72c90711b89073e6e8829900d2068c05386e70fe21dac37288010eea1c8c3818345010e14340508e43039a352429684a107c61c8c3818069001e00441d4816304aa0d8c7bc41cd868a0a640d1806909f210142e3840904b621fc12c8417001a072c0e781cd04ca1a8c0b1817506c601e47bb8d3d1a82012404c46dd8dba17ea721cdd1053201a40d180a70dc61ffc3c08345010e02847218e610bee1ddc29485fd1cb6397e297845e9c87374414c80690346029c37387f10ed61b9440087230e06021c2028e429ba3068c04380691ba201d420a80271cbe098c7d7c0a107f242bc22784411c4234fc70c4e5f80ea10540138263014214a42978075082a0e7c208841707f242bc72187670ed61ffc3f887810dce116c0538e191a7e40c26e8c0870df6374472f86d3889e2fe43694e5f9ba20a740d1808700d2028405386e70fe21dac37c8bf91c2e397c7d4ce1520e2391c6d84e5f874e390a725c45f1f120f8a721c0a11c85391e7fa852c9c8714b425083e29c5700c410f80569c0b1a5c2968529015e12dc068854e9bb30fac250852c9ba3021c37d8db797f2388237dc1a300d20284294852f17f22d142fb8e150b8617f41ff87670ed61ffc3f887810dce117c0538295055d170e0ac8bf91c290566223815883a71a542fb85fb0b06074c31043ff814214b4250815907470e9c1f141c1896e153a043c087074607046608e550b860ffc2098e3f0df62f6e736829b089e01a405080a70dce1fc437c838106060c5c2efcb8b1b7d104e1ff806903460d1420943ff816602fc1ff44139cda0a6c6608e55089e01d405386e30ffe1b6c2098e2d0bbe1c9473190130e6a363a392c69508a6180c30e85e917fd177e05386e70fe21dac37288010e461ac41f2821b043e00441d08e0504aa392c0e8805104ca0802209ccc11cda3954227829b014e1b8c3ff86e70fe21dac37288010e461e040508da31cc6104c1f285730aee39ac11d8213039217a412d4413853601d41cf80110826096c20b85dd08b9170e1d181c10e5e386a0e0c3a3038202ec6f841c1810e0e8c7368e5d089601a40aa80a10b8638fc5fc8e1b05360e041818317208a417c0e045c3810e0e8c736844b00d2068c14e80a70dca2004381872317f2386c2e383450e4a096c0068162875b170c7bb43a3810e02841d185df1bb22f6c05d80b3017e0eb46e8827c97b7177c04383a31bb2365414d80752162069403480a70dc61b9c3ff87f10db61e043b58db704fa388c42e8bdb0e6a0eb26dbc087216201a40d285df074637646ca829b014e1b9c3f886f90ed61b8c3ff87810e1e02846d18db71c760e0418183171bff2e2c6de4dd9834a01a46ec82991bfe1a9c8588299014e1b9c3f8876b0dc61ffc3c086db198239647198bdb00ea0ebc39ac26b22121cd26ffc6a70142368c85880a70dce1fc43b586e30ffe1e046608e5917b6399a6ecc0b3017e1a9c1d74dd19b4637ba6dbccc1014214445ed8e3706fa0e0c0e28dea9b4701d46bc4da18766032421e4d7981a202ba5edc0750a36) (ReplayFast.packedGroup 6 0x18740438bf904b505ee0af83fb04fa114c0af869507f6187404380a117f2096c1ff81a3034a365429685290c0605ec250852f17890ffe1fd8bf90616021c0af84530d2a187412d8069014e1b8c37287ff10021e043ba83ff1b2a38443018d7f118611748848e3887ff0fec5fc830b00d2029c37288010e461c0c37187ff0f021b3c043815f08a61a5430e825b01420ffc1a2805a87ff3884301845f0d4e14bc2948e1a82f7180c0bd43fb88a60d1e0af833f8d2a10aa157c06902be43d405386e510021c0c37187ff0d9e09240438c3707f50a0671c85c71a31016e043806902d22f94001800d00b60a8c12a425b986e38cc5f181cf8bba2f920bdcd190bd2345a0b1c0311385057e04380a1053e2fe40af816303822fb42e290b1039e3654225817b01a202bc2f588c0839f42c404380a107520d143b988791c0907060b183e1088e11340bd8da3100641420bdce631cb6073c29441638882111421f82811fe614a45a281cf1ca1057e0508dc302be2fe414f808700d20554050869702c605ec1be838107060c0c18b85c503da070414d80a70dce1fc437c8dff01a2368c057806f118206442e388271bda05e46c441c1814238646f18db101a2036c057868b00de05e46c0417b82c6057c5fc829f010e01a405085c5155e029c37387f10df2070412d833f02f5070671d8d9501a2368c723417b868e38820b1c15f17f2021c03480a107c2058c1b2838106060c5c0e081ed055e036c0bd8e570a5a3744250829b02590706050837d0bee200c30882c705860704732417b87c218e4321850d09a605ea157c16301420e0418b815f17f2021c0348dbd1b62368c14d8dbb014e35fc6a486e482f701a406d84ad19ea17b4096416382be2fe4043806901420abc18580a70dca20043ba816302f601a45fc815f055e021c0508d4d067f0d1443c86a7015e034473342af853e17dc2fd8803055e15cc71d86ed053241ea0b1ce111c7636546d18d7f1c71057e0508dc308a62fe403480a10d2e057c1b2838106060c5c0b1833f07fe07b4204852d0a5212846dc440980d2386c2ef829b20c10ffe0508b451caa14b47228528867f058c0af80a107020c5c181837d07060d942298bf9010e1a5c2868b8b0a9636545a285f71bd60b1c29a88be82c7057c050808700d21bd40b1833f03da2f6c14d8529014e14bc37187ff1b36324a19fc0a106fa17dc5ea8611058e0b0c73581c1845e21020b1c15f0dea0f840508381062e0c0c1be838306ca114c5fc80870d2e18e4321850d1716152c2698d95067e17dc16382bd1182093c42d415f810e01a40508163155e029c37186e70ffe1fc439687810df2057c0e0825b1b2a38fc71b8cc11c0a256471c425b97f2021c05083a90a5a14a412d81cf07fe0d145f188790b8e381472843ff894238542628e311b610ea672a8e1b1cda33041a291011cb907065a284091ca9057e0348163155e029c37288010eea1b8c3ff878117f2021c1d4815f1a8e38446ca8e371982070471c43a9968a0ea429a8dea82c72fe4043806901422cfc0b1830b014e1b94400877502f638446ca8e3f1afe14a40e78e3882f71b9c3f8876b0dca20043ba870317f2021c03480a1082614b429484a1039e0f8c1ff800f02f5104e04380691cda386c2098d7f1cb9058e5fc8bd502c638fa5eac0a10a5a14a4250852f17f5058e04381631c352cfe5fc808700d22cfc18580a70dca20043ba815f1c2236546bf8e3900ea44620afc50d0d4e057a59fcbf9010e01a42fb85fd17aa2cfc6f348ad883622b259fc50d06e22cfa5eac5fb0ae617dc2fe8bf90a1a114c04380690d2e152c5ea81631bc52f5629a90d7117e35125c5c0691f160a6c05386e30dce1ffc3f8870f0df22e2c5ea4f8b9f1636c487c87129c4f12940e24d7f874e103237ac0a107020c5c181837d07060d947138bf91bc636c406d8b8b0d161bd40ba81790ffe36043678d7e9caf2f6c70d4bd59cae36b219fcbe10a262f520e0c5c703820cfc5f14dc38346389a1ffc6e70fe21dac1ff41a58346069471f437188a61a5c29a854b06e1343e6e18de686e32f84687825306e238427c5cde31caf14d40e24e479c7202bc4acc07321fe23023b9c08702aa1a5c8288e53202606443b989589b3717746cd4d4990021dd2350c073015d101e03a841087f7447c0b44281888610fc140427f857e02ba0e0c40d080e384420d827f1b09058e1a28bb282bf114c34b854b010e39b46fb8db70a6a1a82043c0a107f602840438fe7010e2fe40af81631c6e388c6608b45221643746a440879cae057c04380a10a5214b402a8e4707020c5c0e0854302a1070634b81c11ca5391e14f815f1cae171405080870a52073c0b190dd1c8d3de60508fe69caf058c04380a10a5a14a40af8e451b2a11145fc8453094201a434b8e5707020c0c18b8e271b73153c25b8e151b720a6c8644e5782c6021c050852d0a52057c7228d95088a391e5578d489c8b028431c8643168a38dc1c0831709ce133a6cdc78108bd35260af8087014214b4250816300d238dc8388db518a7036c0d08725814e414c093415f810e028429684a102c601a4629815f0e4a365413e844f1c46379c14b8199014e1b8c37387ff0fe21b3c3b58d4180b2001c1f1472587c2021c05085290a5a058c03486390d2a190c2fb85fb1ba215cc2c286211a7e))))) (q (q (q (ReplayFast.packedGroup 6 0x214a0b0c02f01420df40b0839d02bf02840af4161805e02841c0831706062fe402d8dd505023e346d581611b9a41a42238b451ba50586050802f07020c0c1be838300b6200c6e38dd7087e029c37186e70ffe1fc438786f9038a04ac29785351571021e05d805b1b8d00be02d80a1005e373c0388173004a2af402d802f05ba373c03880a102e603540118087068e43445a5806d17f2384412a85c71b2a05940b0817b82f6029a0b2c447168a38da0b0c19b1bcd00be043805b014200bc5fc825501b205840ce83a92006371a0b0ccc100ea016c05082af00ea02840b0900d02c90c36301845c82cb016c0508dcd1b563e346ef80bd089e029c37387f10ed6403c1cf83e3094212b42968dda82c3016c8018dcd1f1a377c05e844f014e1b8c3ff86cf201e0ecc6fa40d99a7e0cfa017c05b16960c345fc8281200605841868bf9050201c4050817301be03540118087068e400c818816500aa03647288dbb1b4a385c017806b02f6029c85883f31cb905ee37186e70ffe1fc436786f902f503661868bf9050201c4050817301be03540128023010e0d1c801805b16960ebc818816500aa01b406c80a720a211242258e6d07e714b425b814a81b3016c5a58bf901b21b8c37387ff0fe21b3c37c83f30b8e3674855802f0606015c10d821087e71b9c3f886f90dc61ffc3678da91cb200bc02b8127045a1284738858707e50596186808700b62d2c5fc828120060d1c0b0828100e202840b980df20620f8482883fd07fe059470b43ff80e202840b980d5200640c402d8b4b00da036405386e70fe21be435f852c87fb0a0403880a102e6035480183e120a2016c5a583fd00da029c37387f10df203641ff85c7085e049a1ffd0e51c35036606c8dc487fb385c6dd8e5d00d612b439243af9c5238342e38e32861b021c02d80a1061a0cfc5a28dd300e2409c0b980af01be1a5c1d743fb89ea3dda186c08701421a5c1868071204e05cc06f833f015e0ebe06581948753069c0ce8dac868f02ec05e8de4861b021c02d8dcd1baa0a5403685fb0ae616146ee8ab5033a371a15fc40113f1095687a910b1c19021e04380a10d2e1a545fc815f04aa0a042298075082210546d080ae855f10546e9802502e5057e34b815e8503016c876425b9b621a2c6f1425580b62d2c0508dd71bbe368c7c141659b4a01ac01789b282c3069c6e28dbb01b3171c6d8408780b6028434b81651006016c050869702c2021c401805b04aa03642fb805b01422d1405782c71ba60b1415f816e81b317dc40181cf08822f5406c42558d2e1a54038806f00ea35ec21c88ad1ba9036602d80d917f217f40e780a1015e0b1c16282bf02de376c6238dc683a7191431c831d0431021e02d80a10d2e021c0b2c15f1b9d021e401805b01421a5c043816182be375a043c05b01421a5c0438b4502be374a043c803039e17dc2fe85fb0ae6059414c806b00b611045ea80d9014e021c37186e70ffe1fc43c0876b02c211746ed8e5d082e01c420841cf817602fc6f7417ba07e015a0b2c05b01421a5c5fc8dcb02bf01c4813817301be02bc064819482b70f8c0accfe10d9d021e02d8b4b0802021a06cc1a7035636fc8018dda810f01b404380a70ae61b8c2f987ff0bfa056a043c06d0d862e5202dc3af02be3de406c815f010e05640bd816500b60d145f185eb073637dc1c58b9e80b703640bd805b21ba3654660844f0ee505ee0ac80d901420d1c5a28d3f02f638dc2238e3882f717dc0508d3f010e0d143bb8be310f20ff405784651785059e5ae8b6682b303640ac86d31b6d05968358e3282b303640af80a102ca38440ac90af07f2112437d8e1a82b33ebc0ac41658e5e074c2e140d982be3de40bd805b02be021c03480a104b62fe488580a70dca200438187230eea0abc18683fb01b238ec6ca8e37198238e44ac85c7081a102c0078011082e059412b817504ca09ac6c280cb012d0366885825b00d20d145f1887902d2059c0e7800d01b2036c0ba825504ca09ac1338429050222dc35385c7075241c472843fb861a0abc02d825b00d205ec0af8bf92216029c37288010eea1b8c3ff86db010e0fec71d8d951afe38e403a90130e6a36121fdc30d055e016c12d806902f6057c5fc910b014e1b9c3f8876b0dca20043ba87230e06021c050834517c621e40b48167001e003406c817504aa09941358267039e0a0435385e91bb2104a140cda91b26382c0268280839f2f8c34a861d039e399a186c2af04b601a40bd815f17f2442c05386e30ffe1cb40438e211c22442c1cb83870452428c61f42af84b601a40bd815f17f2442c05386e510021c8c38182af07f617ec5a285730b0a38dc1868e4087f7057c043806901420d1443c8169001a0954135833f1a7e17ec05787770ae616140658d91168a2ad46c342af97f217ec5a285730b0a38541868e1c8503032c048425b834606646f3417b82f6057c7bc417b82be388c0d18bf9055e383202dc15f00b6110421f86dc80b7057c1fd827d08a6057c34a83fb0c3a05ec04380690142096c5fc830b0502068c05386e70fe21be402d86030d4e2f941d483451f51016e1fd8bf9061601a4043817b08a6057c34a861d04b60a040d180a70dca200439187030dc61ffc367815500b50a066ca8e371c22180c660828080b738846cb805a84b7114c0af869507f6) (ReplayFast.packedGroup 6 0x3e34128807700de02bc0dc813302ce13dc1b38df120820e2c060904d04ca422202dc005067d00365fc802f1ab635746ab83450759001601786410c720694002800d1abe08e402d800d1c722fe470880051b2a171c0178d5f019a08e46f3902b0681003600281a5005e190431c800d1aca08e4043805b86e2016c30b8593042600647bf4087801a00bc6b280cd047200147308bf91c2e068c1858f8d0d2a016c72d80a10c3211140538087019a08e437286e910021f5c3918759170e09347dd408797f2385c0178d650392072c1098e0100860ff2006c005034a2fe47c686410c72003411c80cd010e0cec04f837100b6185c12c41cd899e149204fc345013e033411c8bf90616016c2fe84150b8e2f8c0e688010faa17bc214c57304a5105680a8df68677033411c8bf91bc602d48158d80810f2fe47c681a5000a003411c808706e2033411c833b080b185c02d4371819a1a5c34a8065002a006c01f80451c0a0fbc21d852308d50cee320863904b3164c129c33d0425021e5fc8f8d034a001400680cd03460c2c34a808700b618641298259039e161c00d83f084b341440534253868a033411c86e50dd220043eb87230eb20934164826504b22e1c0e481cb04260ff402185c71c1509361a280cd0472068c1c182bd21de441418183fd03a70064108408784722fe418586951c42386422580871c2a016c30c824d02d3161c1094087874e029c37186e70ffe1fc43c0876b00b617f4725405b819a08e41cc82d0801b068c5fc830b005e35c46ad844b0b8e0d1443f8be3039a200437287690faa029c02d8d79036a354c0068d63010e17f430b85ef1ade15cc0e98f8103a235846ac856917e5021e0178bf91ab60d142e38bff0e0a161c6b78087041a0e64140408797fe276c2d28bf2801b112c01783a7001a17f430b85ef0aee35ba006c02f17fe178c1f584a71f0e150c6b44005805e200c5a285f70bf617f42b980051abe38e40b28e3b010e38dc11c80cd074e0f943b387ff0f02117420c833a800b06942fd85730bee17f45a2880317f23e340d180051c2e396c0508e510532110405386e30dce1ffc3f887810ed6117c7c483e8800b068c2fd85730bee17f45a2880317f23e340f68239019a094c1cc82c904ca101414c8005001a37bc6f580b9074e35f41f28b370ed2378440081cb0e462e1a006c803019a08e48158370800b0d1414c826504a6068c2fe80a70dc61b943ff88010f021c0c3918259170e003400281cb02d21004125845d1c060a0c6c5440584a62fe46f18e191c2a030c1d383e50ece1ffc3c0845d08323f947094371818602d46c54253888e10fc72941ed805e356c02d8d671ac60a6421f83a720f506965fc8f8d005e06941298d5f1c7238446f38e3f0472033422484f706e2365418585c703da38dc6bf877510021b9405380b5205636121b8ce3f089200bc6af8de717f2200c5a28e3b010e38dc1b88535014e1ba43eb87a70a4212b42518db5028a38f2129cbf904a6397470b8345218600bc6b28e5d1bda1a5c31c864310062d142a58e5b0a6a2f8428d8bd709920514269425397f2094c1cc84051be2386c1a283890819101684583450d4e10341c48df684a706945fc8f8d0c6618e44018253019a2d1420a842904720e6416482d104ca17f43088689085610140618de31be20d1427b8be7173e0cc44e9442b9bde398c70c84f7068a0e245cf4405814e1b9c3f8876b0dca200439187030dc61ffc3c086330c721a242158df11c3639ac72a8345080a0e245d583e50b422722215c4f70856435c6f1442b868a2e1c006816888530a646878e1b1c3213dc1b84415888e369a129c02f1ab60d141294281868a0a02209ce191b160d14135838714c1104613980b71ffd0ebe1d78c371b3d10365cf8ba709ee171c736440b8a5e0712204c179129624bc0e0895084bf01cc34a903304bd0ffe3028e7087fb16cc03243fb973e1a5c72e851b0a222e745538ba087e7385c71486950e010eb61c58b9687531ba405342518d2e1a54146819107520d141d683f309ee37c41288d8e87e72e7c534838b04d635f21d6cde51b0638b40bc84f712710ea67068d811bc6386c0bc838b09ee252a1a3c52919fa14b21a1c6970a9638346f18e1b1c320e2c27b853518790d0671d8e390d2e1a546c284390322106c0bc8966867b0064032433b9fca38d2157c6950c32399c6c98e71083632f2140c5c71b3d036627b86a701b1096e2a7852484a71a5c2a5802f134235ac6b38d570a6a2f82126c0cd0032073a125cc4d00fd07b60178d5f07c221740328041007e41fc854897a839f091403241c186860cf427c86a307590586352833b06820fea06cce6d0d2e152c06c8e6682bf436c12540d9868a1a9c5f085351bed028672d80c31bd9021e71d80c31bcd016e0178d570186359a017c02f01420df41ce815f005e02841c08317213a00bc050808700b6036413e405b82be0284043802f1a260e0418b830306fa2fe4660807500b6374c7c68dcb1b5607040b080a70536377c16385f682c31b8c37387ff0fe21b3c37c906700b1021e017805b169602845fc837d07020e0c181831702c2073c375808700e2409c0b9834702ea0354401825b0b8e07b20b0cbf902c20934050802f159e0e02126c02f01420df402d8b4b0502372c1498253049a37342fb82c7057a)) (q (ReplayFast.packedGroup 6 0x1abc00941a3868a068c14c83748687036c81d43418a123eca19dc6751fb10c2e32b8f968613033c237409980de026204ac06f01290bfe32d82fe84c301cc13043018cb21262049c06f012502460378090812f01bc04b42fd8cb2127a17dc65909350b7632c8496855f196424e42818cb60bf2131c65b0601097e32b868884b7195c346416d80e205b20b8c07102e10966039826284ab0ee41f74251819e3e3a017c02f1ac109360178d5c849700bc6ad41ed805e355a0e6c02f1aa506960178d4e82e700bc6aa416f805e357a0b3c02f1add059629b8d3c82c31f9439440d98baa0a2a053c29501820e2c155409f894a06fa043c2bb015d001601786450c721a540028155200603641cb831d05f6021c6b28e391c5236ec866838716b22fe470b824f013e0a34145803f018e40e204fca5906d2295a043c06d000a0554322863920060c7417d80d902c2027c10d808705ba379c711819b17f208d412a8e111bfa171c1338d9502ca416a043c09f0436001406c816100da0554322863920060c7417d83970d2a059c201840117f208d412a828b02de021c0538de11bc60e1c183826714b1029e0d3825502aa191431c9003063a0bec1cb81a5219e029a043cde51c1a0c1c04340a7834e0c1c053416f80da05ba053c0c107163ffc0538b590dce093c3f88d9d0df2057a04fc00501b20584002809f02e602ac0324173800a027c0388697204e05cc06f8fdf03290696128825f034a0e2c84d8ffe834b360c6fd8e0d04de00dc125416fa00636b46d98daf033a03041c58fff04ca099c8698db082c301c40178d5f1aba0a541cd830900da400c0178d5d213e354c6ab81a7071605846a880d702de06c46b58449014e1b8c37387ff0fe21c3c37c81c5024a049c181850f02cd05be01790031aa601b48138175037e1c4c38a87f10fae1be43748127014e1284224852d1ad505860178d5b1aba34ec34a90cf01be353c1468fdd04d629fc53c81b114c217240b08d6a82bf035c09240d9800a0554017815f04361d3c11c80d91abd057e002802f02be357c066809f00c9057e5fc80052006055432286390d2a0e6418e816f05f63fbc108828f01b20064064806481b32fe40178d651ab603642e38d7081b300bc6ab819d00da2fe45a28803146207b2050c0d71c9d027e02080710d2e289a043c38916b2093c52c405b80863e42002cbf9000a37540af8b451ba6111c1d380871b9a373c5fc8dcb053200bc6aa8f8d1b8e0674060838b00b6086c11a90d91ffd016e5fc8f8d1b9e371c0ce8b451ba6372c14c8dcd0182029c37387f10ed60e2c1cd809f03a2016c109409f9b9a2fe46e586951b920a2c13389990bf608842c28ddc810f00146ea8bf902be2d146e983a7088e373c6e582991f1a200c6eb8dc7033a030c043400d821a2972002cbf91f1a00bc34a8005001a357c71c8e231c22027c6ca85c70142033c06c80650082010c01f907f0516426c854890481b336545fc8e111c4600bc6af8695047a08d430d8e411bfa0a2c3008267158102860068e3917f238447c68005013e36542e38de71c460e6c34a861d1c76180c1c88c56813f388c6f380c103322fe412a8b4502ca38dc1d38087814e1b9c3f8876b0bf6016e2b983e4801b00141cd8bf9005e1a540068d651c5237b470b83f307160d1401f80c7174e0fec02d8e610bba17a45d48ba507fa186a02dc03f17f21a545a2833f0bee07347bf823505150036002839b17f2191431c8695001a016c04380cf013e0d1405081a500ca08f411a861b051611b406c908320520c741d782811bee093470540d997f21a5c34a80d908760a040e0c20d1f0106960028bf904aa0e6c006805b010e027c1a280a120a206940678695038208d414590830c8218e411e85930c8a40a418e83af050243846fb824d84ce401a0e0c00d068a02847bf41a5868a068c5fc8f8d0c8218e47bf821b047a08d42c981c101b31a541468e331bee426c803409f819e068c1cd8bf904aa3e347068e211bc6112c060838b013e00fc032821b047a08d470e8601217d027e6f18d430d2e06442048d80810f016c002839b001a068c5fc82550d2a021c04f83450142036411e82350516096412d81a5018e093212dc43f0896399a126c6970d2a01bc04a90830866063c1d8810f07b9069634a8bf9000a0e6c00680d9046a0a2c3198639047a1a2410d805b013e0d140d182551f1a09340d2820d075e0a041ff841284b318cc34a828b0c721a2410d8f8d0c8241442c9824d018e420c34b818f0c72190c8148147099e096a126c6950d2e10e415781c18e0a069206cc005073600345fc805b013e0d14050808700ca1a5c0558346813f1a5430e8e0d1c42350c6f18e190716180c62b8c4103822ea2043c34301b20d147168df10716103202dc005073600340d18bf904aa3e3434a8b4500b6033c2fb85fb0bfa183c043809f068a02847bf821b041a08d40b3828b049a07340d2c1a504a2379405b8d7c84a3030405a8d82849b111c2018e42839b033c34b86390c8601bc8418095031e40a423081470399069605386e30ffe1b6c0d28de51bf6360c0bc803704de01ea0d2d09b212d028634b8695008200fc83f8045215210ec49c893f080224ca04fce0d1bc6170c70e80c1014e1b8c3ff872d21ce086c11090651bf1021e2fb85fd019e068c1cd8bf904aa) (q (ReplayFast.packedGroup 6 0x43c2e982d517361a7c2398505173e2e84287887909ae1e2c7b28795075a1aa42bc84ae924b208407886770cea24940878399070206dc4038bb5175e23045d849259042230c48bc36112612426278868e920715242a6850308d9230e39a882115a922b62f1890290431cd437486770cea1a4432e835706a622b4461810f09de208448a890906de0b643eb89190de2205448b84770fd2154c48d490388ae3e923ebc5010fad23fe379854e91871ba439a88ad06aa0d4c1ab80f10cee19d446188f1122a2424489836f101624642788399073a0aec15a83810366054447dc04100c9230e3748735115a03c433b8399073a0e040db88070cea0d4c1aa836511862944526880b1495230e33b8673056a085a456c35506a60d5c1a880f10cee19d432e86310c72291c564890d15e20dbc0878aef10162bd427885050d3e15242a785d30a1a114c57e8af71083178c406c5971f491cd637486770cea197431f87f1022a32fc0ef873510820d441ab8355128e249c4a488f505b211cc0fb88db129a166c4064841908224bc492835b11e607dc19288d890830d745cb47f9926a0d745cd47358c7e32fc08a86e901e219d432e87f906c60d5c39a8841115a299c460c8eb101522b632e86750dd2045431f8cbf0ff20d8c1ab87351082077c0fb839d01e20a7c15e88eb101627445ec859b115a22de2a9856c915b1eec3da85210fbe21e45ee887f8bc6182243cc47309ae1232420c1df179629940fb8513139e2f342cd85530ada1ecc7b286f10d520d942f18397057a2f4239ac6770c7e32fc3fc835706c61cd40fb867303ea085239aca6b09e21a3c1cc839d070202ac0db87350a991fe631f8cbf03be04543f886e901e219dc33a865d07320e741b28381036e06cc3fc884106aa21e443f896b125623fc23982d903ee0af4472897d1302167c406487f86aa0d9440588f903ee3fba43cc1df11f607dc15e88e312e625dc2cf885d8aa6178c2b6857d10b7125c3d94841926e24d4405893a8ff313c434787f90a99202e239880a904f11cc26b85131f6a1232406c6911003154c80c46e98cee19d4339865d0c7e20041a8835706aa20343f88115197e24b4481894f12ea25b416c84730dd1204e26b85130de214ec407c5c310351ba64c281f711d21a441ce829f057a26342d2898b0bba15543748608901b0d4c1ab835101e22be459a891d159a043c1b78399165211cc1c081b7100e2d0c405c4d70de212343c78816900f13c4401c5050a9120063398bb88fff0e641ce82bb056a0e040d781b3031a052404480648ff309440a847f1821a0a023bac5090ee91fbe31f87ea8fdb169c34347eb822a0a023f3c63f05011f9628082dc8fb7177435547d987720fc23ebc54f0a920e7437983988f9f18cc3e743df8ca61f2c24843d787ae006c1ef47d587f61f46363860a8197032c04a47cb8a420ff23e4c6751f551f1e3c687b50ad618a424547c588e61e3424547c3826e1efe33e84d28f730b7c3d147b78cfa0c723d8c47d05f51ebe7b882788f5311f418047a785be0bfa3d1c67d026e0c723ccc65b0d3d1e4633e813709c613323c4c78f09191dfe0fb870a8efb137424680f103291dee233854a8eef046c17f4775821e0c023b9c2bd07391c261a790a10e11108e036806708451d9e036806b0ecd1dae08d82628847115c211476988ce02ba3b3c5550b9d1d7e08d8300875f15f424f83ae8eb7101c80783b31f291d661d383e50eab056402b46db806a02d403d815f82be1ad436d407b82fe01ea3a7c50503291d3601983e50e97056402c4093807e024a3a4c5d508751cfe2ff85770bdd1cd6120904a8e5f033402281ce8e5704fc25c81528e5307fc10082e105011c8e2838fd28e3b142434f43bb877a0eec32647158a0610ca386c50903211c2e16f8cbe8e0b00b420f8059171a01f2381c01500c9185630a869e8e0302cc01680588df7141c34f46f9850e1a7a37ac5d3051d1bce0db8d788ddb06dc05746eb81ba04fa374c6c7075d03fe01c82f301fd1b9e1da83dc86933f1c1a446e587620fba371c02707b5195e32b869e8dbb0e841f246d39f3a15ba1bcc38306f10ede1d883dc876b0edc1da864c8d87015c80f83428d7f424435446bb8b8614e227bc4f707f9104603384108d6f066c51444d182221342359c06b170d1abe14a90e68d4b019c5c7415f8336057a351c19b024d1a4e22083e48adf19442b7407f80ce01fa12bc06b04ad01ee033807a80fb019c03e408180ce0202210c45708410bde32a82f68923194c248448f8ca6123a246c6530919122e329848a8ae319442b8456b8ca215aa2b6c6510ad91a363fc87ea8d171fe43e146898ff21e62319c7f90f6d18be403877a86e31fc41b846178fe21f1a308c7f10e91183e3f886f28bdb1ffc85e43478ffe0d1a2f5c75f0ea9177e3af873e8b931d7c39545c58ebe1c322e1c7b10f5d16ce3d887a28a431ec43c844f78f621dfa27ac7b10e1512963f287d0893f1f943e2449d8fca1df224dc7e50f710eb640983ac8933204c3e5449790261efa232c75b0fb510be3ad878888571ea43ec44158f521f22209c7a90e9910363eb874a88131f5c38a436790020d9a201c8010e390ffe407869287fb203434943fb90161a4a1f9c7ef0c5d0ebe3f6862e875b1f9c31740138d76004a1b8c6b700250d9e3598012868f) (ReplayFast.packedGroup 6 0x2c2c63a80fb12b9359e65485a913f924b61e589f282f3165c2d18cae81b732a44968ca2813f036c0bc80b5013d024e06380929acb158c0144d6389ba3f2a6b0c58307e1357e0768fdc9abb00f42b483d0813f066c1c4809f11f935162828d448c8f01d418d83151fae19341e080288c83074410c46358c7618d4320864704763f5c1094d5b809602426acc01b07dd355e28581949aab141c1574d5388ea122a5b5c5450d3d25465b5872712a135467d183ea9a9f05fc05a807c9a9b093c7b04d498bc615ea6a3c5e306d624e2364c6c90d0d256633e89589a8b174c34f4d438eda41e47d086b90012049a6a0c6470c76133a69fc5070f5134f600583ea9a77197c3544d198baa023c21e4d1786d23f32689c1e90ae1343e2a9856a99fb19a484a4cf58cea097a65ec47309151d361d0874c98af1ab435dc6bb1035313633b825e988f1b543b68d40988303ac070818e987f06741c4902c987b3f5c1084c37870e08ac1584bff83520d325fdc1a701ae23f25f9c65b1f252fb60c8874f01be3f725f3c4e70a8d2f961fd84a50b952f8e1fc85ca97c3084c00f80ae97bb19843434bdb88fa19f43264bd988fe0f6a5ebc5550ad51a46282854a89ef144427b86290c4a172c80486a889ef144434884f697ab197c3434bc58c52121c2b744f78a2213ea210c4f708412f0e2ed855b0b952e9e2ea808f05192e961cb8b9f853e18225ccc5e90af92e3e31987e0971b3e7445b4b8b80de01cc15a81f705112e1e037807103192d9e1b186c496bb1e542584af780ea01bc010801515ed2b4e32982d915a52d66078848c9697154c3288f76968b19cc12f4b3f88ae201257bc3dd08692bce2788faa89cb13943e44a798a0629e256ecf650d552b4e1b781dc959f0f2c2b54acd83be3e7a563c52109152b0628584388e1b01bc038870c957b17643554ab982ba274e4e983fe94f3174453c473d89361cf255ac06f00e60af452c4aaf8a02137c3d44aa79d8a05e47434a7f87fe17140c34a7980ea01bc230843894d315542b64a3180e628c4534817902fa3b1a534ca3100de01cc74481771d4d299e2d2856c94c311d424647938bbe1e4a52ec3fb0d8e181a52cc5d30519295e3f183fa949b0fec24d856a948b079445b4a3180de01cc0388ea31dca05fc7614759888e1d62514d0910d5507761aa81dc944f02b41c083989093169c2d1884893b707dc14749d38bd6432a4e8c2631393016c1ce49c382ba43124d9c46f0871268628884fc931b0c8c439498b8d3a06424c2c06f00e214140c849818d9212324bdc68d102d1e263c488088f971f2c2454977878a3e7a4bac1d5042525ce0e882330425259e025809492b304dc23e82dd1f02133a1a4c5e90d8a205449c41dd849e0d220edc1db03ba19324a8c06b05260d324a6c1d1046e084a224c06d089217b24a5c11104c524e633386aa925f168c656492d8b3a1664653481190221fca3afc50509be11f43af492b8aaa15ba492c41b08323a3a47fc6c70ff51d2e3a583e28eab11043aa83e8901b163c10c4037806e2032479c0d701b63a0a461c051005121062b0867b0c99095e14981cb04ce095a410c44f0aee0f92406c41b04e601fc83182ac8fff180c15847a1835a039409f4735896e0fd2374c19b20c204aa348c5b310361e8425285dd0b96188c35446318a16023c0ca45798c7e19dc2bc82810dd20d5c1a983550c621a4440689190ffe2942348c35306ae0d4431f82810cee19d433986910cba18f457c8af1121a2b2457a850506de0b642788549060214345778fb708e62bec40a855b0fd118c633b85790c7e0a04374835106ae0d4c1aa86750ce61974318863910822be4578890d1592291c289836f0de2205440d878d0f3e170c39a869f0ba6175457e8aed10422bda39ac5090a162bbc576873515e521061aa835306ae230c42088f091870d5c1a987ff121d2036278814d073206cc1c0478b91fe0e72374c6e90af219dc3c5836106be2034479884187320e0405581af0366063c0c681490a1600fc04a480d8f160d8437485790cee1ffc498478b8af218fc1408ad48dd319cc2bc8bb90c7e0a0433b86750cba18c431c86e906b60d741ac8a4512162b6c563836b0f162b7c28986f1102a206c3c6879f0b862034420869e915b0e3c40948418a12142c56c8ad70e6a2b72406c5d30baa2b9c56b882115c11e2e31f857905021ba41ac835d12160d6c522867317721974318863909e21414403869f0a9e14342e9845315ce210457046e98c7e15e41408ad30f161ba45d0478b86be29841b0892f0cea2e743398bb90cba18c431c8513101a1aa440a881b0f1a1e7c2e1878b0d3e174c2ea8ba917322e8c410c597115920362f48ba68f1714242858b9b17322e7c39ac47309ae122c7ad84190a711ba631f857905022b4c1af8a6106c224bc3398bb90c6218e4282869f0ba61cd22bcc6750cba03c43748821124a15e4461836106b224bc5ce8ba9021e178c5cd878b101a2e823c5c8790a261e2c493cf650d5120363748821124a15e446183590e6b2ea42f18361125e19742788505100e153c2868453101a2e8a2bcc7351042249407886770cea18c431c857915b62b1c569836b06b60d74522890b0ba6043c34f8ad90a0a202c56f45799042249437480f10cee19d4348865d0c6218e41b0835f06b224bc5308b59173a)))) (q (q (ReplayFast.packedGroup 6 0x37dc2b84f998a1a3e62294c529099923fe47f860aa097120c326503b8f1e40ea823c3f9078a10ca822c65f06b63ef4820c389212940ee81d848ca07f1e7427e503b81e20a0281cc51319d53ebe22b8c7a9c6f199c6424761854e18221a3c3470ec20f424d0c47513412b267d78aff06b629524d3c9a7064e38da4d3c9a706622b2281bc2a304e92b965848ae51605271e4e3831f064227c24dfc32d065e0c8c4df5033865a0cbc4f249b380de01d405489b29bb711cc3e54935a06624d46ed8c7ca06731cc65084d919013f7e284810f09de3f7c180503188ae2c02816c4db160940ae2ad85db0b9940a6524835b15d5409e3328fca965f144c2888b2e95a32b4457f502593560d6c4ca501980e201bc0c949c7938e0cac5b65015a01e10ea809c5dd1a7513de20084f6a01b13bc3474fd38a123f4a804c59516891aee28984db0d7634ea803c10f0329401633b84ef04b53fee2f1859d0c0d3fe613386089feb055427f4fd389de3f4a7f9c5b506153f9e0f4835f1f3d37c62a98da70f66126c7b284970ff633ac62384a31be13f7e31e8fd4924f3f1433385e30a26249a7ecccb10b4632927e9c10f05f9195e2e886569f8f136c6434fbb80ca05427dac1e903ce268a7d9c73b0c560bda7d7c35906be2a0a2b1c67b0ac6193267fc51b0a2233fa480c36106be24027d4c509021e0aba3ebc4ed0fad39162f48e45201224e2661ccc317a93e9615c82909f472f5c563cac70f753e5e23a8a4788e633da486c1e903ce2662478ca4711e20d6c48648f586b20d841af88f498d30f2c63445678ace3dda7c9c65f1ac53e461e587ca9f1b03c417b4f8b87962c027c4c5e90cce1aa27c3c4750f953e0e1e587c69d470d7c7514f7985da3dda772c8090c660bb45e28f769d8f030c61f4ec380ee09241474ea78646296a751c1e90399151e28185469cdb12b474c4e6b882a1dba71cce390f7538ee26c8e3a9ccf144c3544e6585aa19bc1d64e6385860e5a730c4dd12b51f2e32987ca9cbb0d9484a4e5b8cfa04dc2664e5988c2152a163c2c70739395e33b8e4a9cab0d8c524454788c2151a729c4610c31390e33d8e429ca3012404c4e4f8c7e097a725c5b704bd391e33d85929c8b156c2f485ca9c8716c412f4e3f81a20b2255ec595157a1862523c36306ba291a6c0c6331b011ebe03c87ae93d30cbc4f44e21865a388271ec32d161d0e4e14f83929c7715ac7ba8bd49c7314842484e37865226aa4f6c32d13d938d61958a0a93c70cbc4f149af866226ba719c365072d38c626c8c869c5b11cc3c44e29879632f2711c5131f7938861958a3495a326f41928ad09c3b11d4678c47319e12f9619588ee83db144484a41cd8aaa42320b9c55517c9027e0b9816f03da069404f81cc9c37187415c85be9c330d5c4874e1782ba257270ac5a31621384e319892a9c2319a428d90949483290462c47ad8a761eb43434e0d8b4632ca705ce0b15aa0d445754e0b86b20d4c5cb4e05981e0c9c5bc4ba986a62ea2701c35906a62eaa700c331136137fe00d82029bfb120c0144dfb8922122c1798bc49bf303c43184dbd8cd60dac355477d8a161fd43c6877c923f36f448f4be78a0611845f34df78a421eea57cc91d06ba2be26fac4dd193937c62ce8bdc9bdf137464f4ded8bc616747b34deb86c20d644a94de78b4618226f2c92306ba2bfa6f1c1bd031137862a98597149933ae33385e30d51299e2aa8a6699cb33946754ddf8ce6164a672c5e319c937762ee85e91959339e2ee85e919cd332e28885131995376e26d8c6e9bb312143264dd7862e052267dc51b19f5375602883dc9a37346c6944dd3865a32a268dc5111a3537460de8fbc94830cac1968a409b9f137424846eb8dd605425f5cbef1b4e2faa6e6c36917ed372e29087fd17a935be6b78cb09b9304842584dc78bba3d9a6e2c65501f61e226e1c99301f633ba6dfc5e3127124ee1a98361127536f61a98361127d2486490835715cd1f3e3e7856c9b77168c4b14db989ba32a24f6c32f13d936de3fa86869b6b03ec4c84db389ae30226d8c4d7160936be15e8396926b137426b8c8a8e130d4c1b08934830f0b5c38481869b5b2b841ab891a92170d741a8890a95cb1374589491f95ca0d5c48f4d4995960c9c5894bed8a0a2fb2395c1b50e55059605f816490bb165c42e4c478cce352261bc0bf188d2f6e14a8c368fff03143ff4755817e1d524acc4e312b12bde06090368e7f113c39f44b38cc612ca0c1c357030513de2ee84f6925f140c57b48fd8cb22f6a03dc599125d00d601a807a8e0b069c47e40b981721c12359c2990d651abe06086ae8d4b00b43524dab836214a26d4c1b102d9353e01a8d4e9a33142c68c4d4b8366352a6d3c597116d36961b58fb69b4306dc1bf41cf819a073a6cfc171004a409c80781af000918d60d88d5e8b03160431a4d9d807e3f7a6cdc05107b5365e02482049b27115c29c4d9183d209e2533c1e714cd363e14f839c9b1716d45a24a458b3629126c4c023002e080a6c3c3dd1a7e0f6a6c2c2331fdd1bae37581529b07099c0534947809a047a3fcc7f906a20d5c4a3494986a20d5c4a44d81879624aa259c4d908e612ca6bfc36106c629526bec501060135ee068854c9ae319f433d83f69adf178c2ee8caa8b3f167c2ce85a913fd167e502859f195d35ae06682d09ad3) (ReplayFast.packedGroup 6 0xbf28c1c5b70d1d434632986c49a5b43444304a37819e0fbc01080ae8b3f167c69691831472167451b51838b32168c51e4d2d8b42169c2d48d2c8b3f167c65a48cb919621840f48870a2fb171c453516f891231da116c22d00bd3df62048732885b10b48be849522de0542216d17d0a0212542a78f7d0a0212542a7865908593df67be8d4b000918562c2821283b7076c130442d873a1a7c216861501a211b28c0c32114b545f68b7917ca2ff19943318b72a2fb13b40a9517b85b20d2a8bcc8eb212545de18b83949ffb0a5c7fe87fea2eb03341ce4e278336389c0924fff80d60a4c1338ffea2e70a4c1585171836e14b28b7c50109da153c1ce82391fc545b60ea8210a2d70ee41fb516983fe459e40f916585be0134140516381a2458611c8064a2bf114422285388aff16642bf515d8bca145c354515b826e054222ec43f08b945660288204a2af438401481030501455623984d91b97372c24651538b4645463288fcb0c4642328a7c11b1f8545360ef870a92f725ec35642758cb609d25d2c5e3116e423c3da83650fbe2e925c7c607171e15aa8a5c11504c545266f587daa28f106430351458bc6369c5c78de69be316746f85143888606ac845514186ee0e5289fc49f103137ae1b28deaa11f36fc8478da6a27b03142218ffe8b9b155424d84a50b9a15b289dc5dd0cbe0e641b287db2273206436390ac85eb1ed43c686c50ae20bd4247430d818a0c3289bcfd7042944d62c38f80a26708d47f74d4f819e1bb21d1c44707451c6e0d4871a82bf057c6a75131857208125c2c15d170944be2868810a0cf0b5c1d6498193021a1a2e6c5cd03be09241454deb853e0e5a6f2c1db04b130de2c7821297b73f0c10148f59bd6379242ec66710b91ffe14b87fe8e93023c3a448f18a12419a05ac8f511e100d605a80348e9719dc57944378ca23ef221ac4370d3a10d2351c295069a1b045ed4003986e3e84351800f00061d2a629c06918a544b632886c4a25707dc65f512989da35f2893c3570d8944962768548a24706f429d51218bf618626facdf518f120464088bd4a23f14447db443b80de01d421d413b82760fc42674dd999ee3762063c0c7012944761b49094a2372bac1918b648c77192431d831c9a13197c68451198b1a193288bc4811fb944561be81af032133fe2078004999733fc6658d10a09719f4825511384b20a3a876c513100938d671a833121d938d6575832f13c1278e71a8b209083278c576427585be2102126c24f04e9092e60384d918110696126824b0349444631386aca21b01d4886510f86d20d2a5b0cb610321267e055846a849740444cf826b049544361d98028a2172ed426e8baea2130d7c1a98a6aa20b049c00485eca207197c7e55101804e008c81090ffa01e001287ec64b050143ee055852ca1f3099c5394d098cd234220b5c16b031d42ae2568c52948f42ac5238cd4a1ef2dc45bb84dd170143d62358620a1e704cc0dc50f1a1c20a025b6c67b19ee1932568cad116d943be1b48b5aa1db0cb44d650e98e560522819ca23065630ea4f3c32f13cd38068198e0115dd439e074864ca1c702ac1be4dd98cfa3762083c1070051438617082e3005133de1728cf6a1bf06d40a84cf785ce00a25b6cbab06de2db2665c51319ed2d8e6658b6293d330042f48bfc938f27a44e350dd8cfa1214173864c9b6336c458150db95ca0cb47104e5b826e396c265848307e12b060478ac0a1b3043413150d795ca38847afc32d063e2e02710cc17180e13746064c4b86d23d7a5b1cccd0a363342596ca1706562cb2568c36b06d22d8a070c0e101c619323a4c50b0e911a9673e86a51d7127a671089e91895271e5a489b506622bd24dfc3691b7d269e4d389c715a1269e4df89a6a1a729cc1968a489f370cb45884e3d9c7a304a3adc75b1f35434654384d9151138c67188c78a19f31c426c8c7ea19b16543474b5584922d52684c6671a112d561fc85ce86ff02ac1bf4a4194822d52864c1e903ce2692862c63f1f55430e1d883f6a18315542e550bf8b4e168c5014abd8cbe1fd440a8abd0d0d42f68438cbea1730f2c63645d78bae1a7a85bc0bb088e1d32858d03f1f8942be334879b0d512d663c68b58971319a43358b88a15b363c304509186d642446df4c6187963182855c47508ee333a0e6c5970bb60732854c511208909b61368bd4a14f181484b4d658cf219342b08d64a147158c014509f87a60aba84ec05107b6009c100479b8f3612c284dc4db151118b631684fca11303c48444719885e1c62138c5dd04e10e3e1c7853aa1170a540628ffe96bb2d743f95089878a0bf2843c1f303f600a2841c483108109c62d181cc84db3e0c3fa41cd8ca209b43628fc5039a1f7c24c860904ce1732136c2710fbe1ed43e68a6904da17324a8c29312a142060628603052e425a6c0c6511b0141fe3438f7514d141f63ca87f2a0f70f2c63550778796318a56ecadd0fb91fde33484770a361fdc35650758a3636926abc08b1aad41ce2ee85a50d5241c68478a688caf142c32b506b86be29ca3e7c23704bd09c62aa860904d209c43e785cca0d30f142b7505f8ca2417a833c10f09de0c022e6c5550b9941861ac8db2a0bf3e745eb5053960a07a45444d819b0220226edc3cb1bb53a8e3288ea2a0a30eec1fb504f8ca207326a9c3cb1aa6)) (q (ReplayFast.packedGroup 6 0x41e41d184a1018601b42f6870f0be23a1c7c78b5d0156366e29785268be31854036843f018617b439683a720f20f942b98391043a3ff415885f11d39185614982971d123a740ea823d0c29357e3878b5d872207124d1c3a312a312b42518e81067b051474b40c59d16087c062829716d2180c4ba82ad04ce3a22008c01108bd07660e88e87067a075e6ba8d77004e07640eb895103aa077c06780cd1d160a240ea8e8904ce3a5c74a8e850a6e009c6bb8d7507de0fc425f85870a9a3a6c11089a292a312ec1f748219d023a242158065016203347428e8b0722066c10e8ffe8ef31bb4736476783a208d4109442b889a10ac74c473f817e015a28ac1d117b5081e062860508bd00462278693172a0fa40088e930a2a081c74c47278aee40244108e6b0b5517be11c81d383a601922e7cb5d1d1916b618183771d0a357c0cd88f3024912e625c852a893b1a847444465a0b23a6a215c44708823a4c74a80751a9d10962e8861a87570964744436d84ca098474442078c060314220820707ca41e43c1845f0a5e36ac741826983323a12103c39f201d00461d08e8f00160e7c14b8603018a110451f834d040e11943938417002217bc2b98d9b1d0e095c744901112ea099410d908080230e9c1d083ab0022002c06284411ae610943bc849d09320fec2e78269209a0d444a8430d861a0db411587fe86db08ac1868577052e180c06284411ae60ab41ad8dcd07ca1dbc83c841508561e0c2d585ad0e7e117c8968fc5102a12643b386b906da14647e64dcd8c060a5c062830d055a0d6c2bb8441001637341f4876f20f210543c186b90b5a117c1b68519212537360058603052e031418682ad06b611046b98dcd0f061ae422f85150cd20db484a4dcd87423a3c0038603052e031418682ad04ca429402b8e73008a3b3c6e68e869d9f08d440f430d88821cc439b9079085e2084186839f074e105c2078e9296d33a2c14b8603043603147678e9b1dce1b045b44ee78ede1b5c410800700ad3b3e14b80c50436180c11b8e870062015c36b86c1055a38de1328dcd84ce30b68088e8896d30ac45afc3911d092d763538e988107020c0ca4a5986b20d4c5cd49db9b9a313a261c4c316d20dbc5d144c386d60da45af44bb897612d432644bf897e130c7eb498d931a085a2bfc5530afd26363208246921b30b44a980fb15fd133609e867d099923ee1ac906a9193142c21948bb91763b3c20e8e949177107c20c8e92914f2d745ea48a5844a27f244dc8fb0299223e220853708bd223609b84f288bb106422e488188a21ada43ec3b307b921d63928d43001e0f8a437c36b21dd215e4d5890d13d521261ae83511261210e3348e36906b0d6c1ae88f6906713c427485249057009c1ee46818662223a2d4c32d1065060e0de818289f3210c42b889b110220ac42185a70c9e01d400a8073003e01c42d482e903d20d7c1028849108a155441a82d7049e3bec77384f90d023dda424c5a911022124106898c8b5321bc8dd85a91fa2221a2d4c86f110220ac2d388390b5220ca437c8a51102210c327884910ae21dc1aa88a71f8a093c8508f61041a21ca421c8811056169c8dd8843119220f44ed886690c7046c52c4843a3762ad4443482b908620ac4378881109208348dc4843905621bc440832f108520ae440882b108616a4198888c8b53005400f85a9236a289a415d1bb1fa2226c440888d10c621f416f8fc910560574446887d015a0df43d183690fee22ea431c32710e9214e429886306aa213a7c3c6851f0d2e2e07d848e94b3142480c48b9821a406245ac32d10cd212642488a28deb1bd45c58a58916722cc26c84dd117122ce45984db116946ee44088a90b46228a8dcc32310e928c622b853e90bf11cc26c848c905b01bc038818d105a217c51851b79f86289a8dac2010e15276e03780730ba6276a898c06f00e6276a429c35306be214a37ac06f00e61bd25c5c015003e44c410148c9865a2202452c8811146169c41e48499102166445245a991022ad45c58849108616a446448499092220267ec36919f905ce32881729ef717547bd4ee386d228a252cc06f00e62962762c66b03d93b0633b825a954f2a9c7604ea59d4a3b8c0be8ec48fcf1f9c12f50099d0e15a474748cf828e0a02381c0a90e0522064408595189a22aa440c881003e0862440d0091155217e42f88cf049e2202834c4710c5241a48c551b383ee43628d8c10f0c613dc67b8827aa35f0f2c5eb50338a6a067c0e24f759eea369a4f3d033065a279a7dac9b51682079452841e39f6a2acc0f18a2c971b0bc41798b8c80fb426403e4a4d8aa629328d6c0bf138946ae34d85230a9146a61968b04a34f0c8c5724db9993236e463a43b78cb20eda8d2c35f152d468e63a85a318f5451e6ce81529ffb03147fe434f85ae093c1a75071a0e21f6a5e1c66f0af9176e2ed91471785173614f85cc8e3b196438e51a1987a0c44326519f9fde08440eb8cbea33b0794534519b877e403a070c0e1005109361aa824ca3331f1c6db46e380321b8a8cbc047013137666ec8028a32b11f43cdc67d026e133a063c6690f361ab201fc03f018d464e02480caa32343fc1d980048f2311f43c8518f955e140426f804f05b9463609b814ea3171424157471588c21c528c4c24f175a10045d95187833a030c51f51858a0e) (q (ReplayFast.packedGroup 6 0x44cc10b916d1d0e16147448e9b06160d14112868513bd0a7625683e882f7086c14e817b1d090a7610d8e8d053a1de411e82391d0a3a6c745838b0c02030418382b10e6241741a18e830d4e22020bdc1af036e3a0c74c8069114a39cc372817b07ee215a452c451047a08e474d8e8b052e1804060839117fe1b04158417b836e3a6422881af1d0601a447981971ce602ec37290ab02f63a42374c197053a113c37484ad1d3206c474188f300d2415a374cd430dd201ac0058e8907d615cc4ba488183623a6242bc1d11d0d208630082b08ef304840a446e5853a3a340d9814882f701a4629817b094200cc3728e8e87ef06dc74288811d31034e0ea8e8903a23a1c00f80d30b1e003c3bc8e9081a7075474481d11d0e1284013801f07ee3a4425684a71d323a5c37681b7000639ac069478583aa3a240e88e870942009c00f829b1d3a1e143768e99095a3a442c783f68f0b0a6c74e82931d16003c00147598dda3a623abc1b3027d1c9e066823900ca3a6c022804320123a1c11c88a48b5b088c74340bf817e40ca2c0ce8f07421c9a215c239047a3a2c1868e9a86eb0924746857302420dd47458239042625d400c882086eb110421585731d0a030c0cd83911ffe0dd4744878500e625d4376823d1d323a6c29a8206885715cc74280c30336033474583911ffe3a2403189748633033c742819b0e063f8c0328d4f1d1e006474c83a1042612b42b9831884ff0924746821b044a087474d8e8b019a17bc0328019042615cc13f43199aa204aa13fc581063235dc6ba83110c9a1cbc74783a1060610ac0668e850e06066c1f2876d1f4204ac09285ad095a23cc6b582c91d3206c413f42499d0a066c18381871d2a1104368821b044a087474d8e8b0e5e03340328e8f00320e8410985730b0a0f9474e876d0ee20a747d08249230d1b46742819b0882030c183838906ea1b4482e8ee703451b46742819b02560494256800911e63a641d4807103620a54202d01d1d150dd674280c3033635cc7d08409081a0d0c0df833306c229fa124c0090249061e7428365080a3a3c7f1821b04723a2c1ca86d101820a54183838903be066c1328289014e0924398872d0e664174308875708120d0c1998375037e0bbc0c346d1871243e46164405819e0c1c742838906ca077c0cd86d10f4e1d6411e84051d160e5414a8e8b043a26ac41b81df10ae27ac0f4828920b625d422785851d391d66742838906ca3a6c112856913fa303c39bc23907291b462f7839516c916ae1838e80884f3a6c27c80ae882b1a9c74e440b8512099c4cd440388de3a520f7c19b033a072e74083171d19003e035858f1d22161474d80b1015602a40078e73019e407474a8e851d161104302829304ce088484b82ad0e6e10bc2f8888f1d2d003e0e581df0b1e3a442c28e9b0ae602c4018822700ae1d6436786d10dae3a4c00784030d823a2c149826703de0ab4804860507663a54213840e801f034474a800f0882111474880a38b1e3a72007ce8501a23a5405880ab0d6a3f84018857300d635dc6ba84151d221d54349873f0942003c36a84090b56028c14c829b1d1a3a742c4858d0d6e3a0425681251d320c0c6d0852b0706102a35bc317027e039c87345ab8d6e17b47408199033a3a0c6e68e8c882b3a140688e95016200c4035858f1d3a0a6c35b85ed0e7e3a040cf8f770ae6077c36b84150b1e161c74e8e9b044e17fc2d586e5201136660688e95087e11042218e931d223a641dc84c507dd000e0668e7300623a140688e950162066c001843f088212fc7498e91042608648b5821b0606128402b901f0255000e05880cd1ce63a140cd803100d635dc6ba80031d224134109821904360c0c02b86b70d9e0a6435a8e8d02560c4418c84a120a1000e74280cd1ce6066c03580d11d2a02c40558003095a36642508e990d9e1b642f6842f05363a742fc85fd1cbe14aa826c02707e112fe6bb8d75087e11042218e931d223a6425f916a86f30a4c133837921d540667b48f5d1d2215cc1f44f77898a3a627b0c7830f0241748824efb8b0e0fc25cac0a900c9145602a814912a204dc0688e9501623bec3728e91172a1dc436c805f1b32016410d8e870056145277dc0d11d2a3a1405880ab1d1e24944e286d9085e116c29785350a4e3a6261fc19d052a17b20acc22f07ca056402f416d862e3a344a8812f02660c0c03a80af01623a140b681a397f23a220b6c389033a01ac14c83a9187e42140ba81a302da3a0a773c06b05321ae24d1c5850be925464a88153026e3b9c4d18e949dcf04dc0998e6d1d2211347358e989cdb35dc6ba83f507de19ec18a83ba92a305144a84e6b8a8614aa4a8ce6b12a23a52735c1371347110421f8e9104aa3a4a4a8c951019e054a4a8c153026e04cc51b8e91088e412474948c39b523a0a1dac3b5118517de6bb8d751c56015c743802b03a200cc01483b51d1d17c60cd845d828a3a021d1c0c3087e01b422e8e8b0c2a0e8c3c186b903363a042f8888f067917c62fe86030bee3a7222ec5f11d321cbc4928e8f019a091406183a7087e25441f290790f06116c22e852f0bfa0b44821839892a3033412284288be31cbc49280c3087e14d422d878320f2268a1d1d079074617c44a88e988be341e41d184a10be206740cd81991d1a3a047418dcd862e1e822f8c615087e) (ReplayFast.packedGroup 6 0x3a0406a84a1025100060728e81001e035400e805d015e40740588e731d0a066c09290571f42000436a8058845f3a742c7836c834703942d54159803a017480d40e5825e0392074c44f043610ac7398b6904761ac42bb8e9a81cb03a407380231aee35d410c80e51d2204e62c585910c9903966ba8d7701d2039c0118219068a3a74108801d00ba02bc0728e730856033c74a40e5803a017405780b11aea35dc07480e7004608641a28e9d089e084410d857301ca3a0c034800f04d21ac2076c2371d0d029615b8260813b007409c400f801e3a7414d81a2801f029404e8025002e0074011805d1aee35d405782591d120a4c14c8e8b1d1a4074739836d0ae616142c4858f001e3a6c7488e871b0a0c0c5b6831702b208bc0768e81000e1b0c741436d8bea0b1410943458b1244620b2c44508963a546d18e92817f00c410d812700aa017411d8e9b09f2015c05786d5058210241f38e85024e01741a28e8d033a0e2405f8165038a3a6474b852f09710d1618b837e868725d474442539d0a3a5c29b84530a1a1534129858f0fb1094e2298e930b1e0fc41d88435124a318a0e7c05d203a005427c81cf1d3502ee05d805884a3017412287032039065e74283a31d2601d402e84050ae6065c124c94d03a7087474341979d0a17c42b98197129a3a1a0cbc6150bfa15cc2208127032e3a2411e8974839301d40dac05d015d065e0358267212d04ae067805d084e033c02e812b1d16091438180ae82f7350c1f1412b853e094474380cf00ba0874350823d08163a22090c05d0256048474d81b102f6065c0a641b18036073c74586151d0a03041dc8e9300da0ec474780251d2a22ec21f81b11d2e14dc22d87810bda30fc0cc8e8d20423a0a0d8c5870e69048609583b91d2601b41d88e8f073e0084742805d02423a5421a88bb087e06c42f8901d1d2a049c745860504561a8c4f98e8d00c61bb20d8ce95024e16547428e970a6e318c22d87830ec63574743805b1d16181463580a70a9d048602e81211d02065e2628a3682430174090817b896e39aa095ce8507e20fbc25084b7098a3a5c740858f0b0e3a7474d84f9032e04ac0bd8e9482571114095419780ba0a5c202417b9d3613e402e8139819e02ba095c19b024e14dc2ff8f6108bd049e0618e84824304840a640bd89ce11ba053c69d0c4101760958197014e3a2c11c8e73017a0fdc02e8e8d1d321b5485284091d0a02ec1c481c50ef202fc2978e811d2a06b47418069024e184c74e86e508a21ae2093c0ab08dd029e05380d381823a1205ec1c90d6a04e40958197036606bc1a18e8111e63a440bd81271d3a034c40640a796be072435a812b032e029c3988733214a102402e8e73046a3a1474381c5036202f474841b186863a340d881d31d3106c60da81b11d0223cc38241d39d0a14cc74b824908b902f60958139017a163c74e817b0b9d02f68268218814f0a7c09c812b04a6029c0e98e91017a3a1c12385871eba3a2414989ee817b074411b880d1d3602f474e41d3814e39cc02e90a503921ad409c812b032e0d0c746829503a608dc3208e9b0ae60fdc74c844d0d72002c0ac41d39ce6061c74340a783921ad409c812b04a608f411a8e851d363a1c05e8e9d03a63a240ea8f691d220d0c74680a704ca09821a1c197036606bc0db8e8111e6439474c41c9827204ac12981970d9e1c3c396805d1ce608e411a8e851d163a1c1c880c1038a14bc0e48f5d1d12074e149826715ed0726129812b047a3a6c11c8e8b1d0a0e44060820b03920acc8b9836c839302ac2fe8605080502f614b882080bb04ac02e8e9b047608dc7458e87017a38aa02ec12b04a6072474582331d0e00c402e41c9817a08b20c3c0bd070e0a5471b90ea827304cc740812b02f642ec74e412b825604e4739813303a504e609c812b1d0a02ec0da8e99035a3a0c0d98e8d04a6065c05580570d9e1b5c85287210d82061c108916d039207447448e871b063b9c3598e8b08a2110c13282cd1d3a184c74a4187826604aa09cc12b015a35dc6ba803100663a1c74781d10426084433d831502720ed2095c3e7030e3a6c0e983031d0a0d0c74e8e8104a6065c3938e8b01820a5c3008345072204ac15886c10df9061e0e983431d3a3a0405584131d2210a40c3441383b205a21a1c253068602ac00c806507cd0d160e981210942094c05583191d2212b474c81b71d1a18ec1248e8703a21d9c7c783431c8d0c660558d5900c9074e05581d284a7086c1298e81036606d47468e99082605141a2841484a70c6412984128633086c108801901560194209425384a615cc10d86a70b0a161c74e8e91030f113c0558fe51d1e0c0c74286bb1d2a09447438319030e3a3235dc44f0742030c37483e51d1a1db40d781b71f4223cc38d8e988d4f3a6c39385ad84563a2a129c21b0156094a209ce7308263a6c353894d0b591a9e2098e9b0b0a3a743bc85cf9d0206cc0da85ce882708bc73943438426161461b8e910bb20d0a1fbc1b507cf1de474043439d360844181819702663a041f384ad1d3206dc0d88e8d1d063a141a187790dfa417439386c108261c4c74580c107221abc19b8b5d0c0a1aea1f3c21102663a0418182130ae6065c09586ff1f421dc436a83f71ce6017400383e687ef08443938e851d1645041c889e0868b3a5c0d68e830266)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a6c0668e8b019e3a5430280a31d221104058800f0ae63a14000819b0256081c3c187870f0241e436083e502b20fa4357800b074e3a3c74685ed1d2601143c2910c8257003c0678e95019a3a2c058857301463a440048e9b1d0a14bc29a8e9902560a548218e8c8257066c220812b1fc217b400583e482571814883400f801e3a1410b897504261d9c0f78e8900323a1c032806b01463a440048e9b016203340678e8b1d2a0a4c13382210882429a051c00f014a028c0958e8703ae084a095c76701470484051412784ce0ab2090c17b02423a440048e9b061a3a2c06685ff001e016c7f28e87044a1602090c0091d3604840e785ac8243002474d84f900ba101400781d91d0a049c74c81211d1a06741c5812b1d2a11140048e9b0c020a7c2ec800f1d2a187c4238ffc8243002474d8601053e176400784f91d0a353c1088e950c3e07bc2228120824f002474d8601053e13e42ec800f1d0a0174228819f015e033c74a861f0243211c05fc3911ff9003e00781cf1d1502960048e9b00d313e40da400f82f6034c10d80091d3613e4742839100d23a040cd800f1d221b440528e8d0a6a018c3ac400f80123a6c30280d31d0a003c0e287170d8245cc1598e8904ca4042007ce850a6a003a052c441038a1c64103406982c63a141c882351d0e002474d860501a6086c0a28e970d0a01a4748888f0f061e1c30886170d820ce42d781e9056501a62298e8502423a642a68443033e094c44e8ffd1d39003e0908e98801308f40958e95024e3a140078e8103360594745861500123a740348e910b0635843ec81b11d263a6422485351abd01a60078e810002017405284a1095a3a6405f80691d0636a43a78526817f05947458615001e3a04742819b02563a5409384410bda1c3c05284ad1d32128402e8d9b16b90296742800f1d0204ac74a812702ca3a2c30a8441033621d40b28e8b0c2a003c740812b1d2a1104742819b024e350c0528e9700123a7400583eb0ae6065c2fa40a58882066c253812d001621d2004c1651d1618540958e95024e3a140078e810336111430180091d22029474b888f094e3d82052ce910256029474a400982563a5422281651d1618540938e85001e3a040cd839102423a6429a80bf0e1e17b403580091d12389c181916c801f003c0bdc12b1d2902fe0698b5c801f3a14000805d017e066400740bf817e094474541658e06017480e40bf82c61854742812708a602fc7488391028a04840e28e990a9a1c3c221816504aa112474941659d0a0e440e2870f0c2a0a7c09b85ed00d2222c7418b4f0729058e7428537067902fe0a28e85074602fc749412d8336129c0bd40bf9d0a0e4414f823d00ea00046bb8d75017e087474381d1008600a41df91330c8e053205fc39d13c1029674283a31d260f840a28e81017e41e40968e8b02c63a3c0ac8573049202920b1c001008a44340e881d30149056622086dc825b110439780cd00b617bc7478e8706060e8413f837507c902fe74283a31d2601d402e84050e263a140a28e81033611040938001052e0e445ae86b9037e14d4034817511863a62052ce91061a3a6c74283a31d2601d430182970882049c02e842b014a1b040a28e8103360e441a68847058e20da052ce8500bf0e443ff40559d16082411480d300aa3a3414a826104ca41b457b405580aa375a02bc94d1d35000e4b98e8701a23a5400180bf042d000e4b98e8700623a140688e95016207bc02f82231d36015c11d90a5042625d425f8e891dce000c0e5405f81a23a5474281ef12e63a1c058822700be42940528e81062e3a344a880bf1dce0d0a052c9731d0e000c744897503aa0292094c3791d1102ee01880bb1d0903a601880d300ae1b3c390805d04ae1272072c58517c10276236850308dd01667ae86411d123a1c035829902c5003e7ee8e828003017400e802500023a4402c8e83001e113422384411d323a4c74a840f08c636aa007c09d02b203a40728e81001e0354742819b0e4903a625080e91d32007402e90fb015d049610d805e81df15cc69e40e981ca3a040d480011d2212b400780d502b21c9404ec02300d60eaa02cc01d00ba406c03480e51d020684007815500b202741d48fa101aa008c81e8218813b000474880e5003a008c02e844d1d32086405782e701de121487d405982aa000474880e5003a008c02e815900b2084418182e701de1214092844d015e43ec74c405980b23a540728e81003a017404e80ae80b3083410d81291d1601640ac857301ca3a040d0806900023a44007844101d20d3451f8e9d0d821dc42c28e9b0c0a0a741588e9907063682094c02302523a5409682111b0a08e474380bf1ce504b603480e51d020684007815900023a440948e95088203541819056824b0394740806903420354007905680b33a340008e9101ca3a0400e805d00b211040578e95013b033c3bc405981ca056474081a100d2003c06a83a91f42068c0924001800201640d18e8c80b30004181805d0701000602e80591d2a000404e8e728253007402e8d7880b304b474c81211ce6000602c80011d15016601283ef00b23e8436a8128825b049c01283f107de121425080e51d02003c06a8d771aea06a4221812d00d23a0c07581388253034c4e2822d1d1e44d474d4001803a008c02e8001015e0594117405981ca) (ReplayFast.packedGroup 6 0xa76333829c83a716dc0e944498cd2399a223c6610afd0db6280836c824f19e40934443819a17ba21fc0431d9d10be283909e834b40d40d2442b80de402a214c2391ad5109e2e88714883b139c8d5441b89c6465220ac47d231d104e2e99112806f02dc01b440f86a2443a172c2e50ac5102e63f8513191910163ec8255096a04e2201c5030a9d0fde2a985991c750fce1e584dd23310fae08a80a487d3284c2d38cde87cf14e427d845307f223221f2c4730ef90ee614f84530c150eae2898c568753174c38e43a7901e448a1a3c5530abe0d1a1d1d0a122f50e86160839c86ff05744d043798a260dbc84a40d188e2372406843758ca61e221b6c4eb06010d3e282878b07310d360878152869713b43ba434382ba42c219ec3870fc50ce61c38dbe86370b644e143158ce63eaa187c50122490c362818e5885cf07a445b42b78ada1cf413742b3948227b44dc833115f50ac61588d370bd234e2158c5dd0bc634d2156c12d22ad0a762ad8b98833b067c0ce881085370d8c03c8f7084cf19443298c7484af2b7430340c58bc60312129c50705b909261298a4904ae296c12480f1063e29cc7d6900d0d1e2a2454384f111822a32124c2671336094c524825714b60b5412485950b6e16d454a8a8f1522154c337829b0e821b2c24f881d1f5a2a242f18c470d5212a41f9429b84ae296c133899b0b6a2a4454785b7152a16541298a490536154c16a831f14e6178c337830f0afa0d9434583970fc22e7a14dc25714b6099c4cd85b5152219bc54785530b6e2a542ca83070533178c6df827fa27e15f2133c2531492460412bc25304ae099c539426f85ae0d4c17b42679f7e292413384e109d62a3453183531512144c334824904d339741cc426781e22a1c3a58fad151a230454442578cee3eac3a58a8d01e213bc2748a871512202c1b48a6284a73eb408a8a87151211cc078824904a2135453190d911ee0d5c3c44251a18a32fa124c651151d08be01f8148845b060429d422785b21fa2112c53119d508867f6870a843f3f0c3858111103d081e1b486f083df14240ca41d99d963bac7578ed71e0e3c2420d815e83af41ec63d41d588e6198c4c041d38572186a0e7c5530cda0fca0e5cfcd039320543a8879f0c5a0d2a0dac3bb07dd06c620f856918c9068e20f841d1e3906865858b0107962c0a0ccc19913f9013e02786e6833324b44fa41978b6a31320c6d00f0869056e39f844102b5011e0c88047031d061e127902a81c7038c6fe417d8a020454180864b08fe120484382fe82f70b7c13a90a282f327fc2cb89fc82db305c5c0831f16250596013826082c7115c30341598ba23db20a2c5d303f23e9209fc3d51aa904b68b2870a82570b7c08882fe825304dc273820d041e1c2c094848307da133a094c1250241049e2b083ed0b2504960268043029d0486014810317b503be3278a5681db175414840e98a02153a072c4530a99036e5628ab708ae2a62008c0111d663abc1338eb081a733cc2898d0c81a318f4325831c818b165c2a98b8e81770b5c1b081e9069e093c6c8817d05ed029627187a880f70d8c3d7406989b238a202ec35515bd016631f87f080af0d6c8964055805217841e9918a80571754560401180223c4c1378f00802309cc1358efc801306bc0c6400781b601ec0bc8cb48003000474080090ef1000e0e883b48003004409b802b0022001c0048e73000619e40008fe1000e00ac00884a1001239cc6bb8d75000636142b98e870062015461e84c11d2236641f44055800e0024739802b000615cc0688e950022128410d875500a900060088007001239cc01580030cf21b3c05880a9000235dc6ba80bb138a3a1c7478d8503a20c541da402b8022002401580559d2212f40a9402b802204dc745800701620024739802b0d9e38ac74381d1024a0842015cfe1002204dc74584a100563a642268055052e0a4c74e90191d1101560048e731d1608a400380b100ba015474680570ae626344a68f5d02523a1a02bc44d1fc20fa202ac44d1fc2001c05880091ce606ac2f680ef00b100ae00480010e55004600380b101520024739800100ba35dc6ba813f060625440088e9100563a2c18b831b062a3a3414a8387045217dc36a86d7081a1b0419b82b100aa3a1c0e883b51d1e1d342b9859d00ad015600481871ce500ae00380091ce6000402e813f000615cc28a816d1d250046000805d1cda04fa007c4db09ba3082003c069001239cc02e90491d2608a40038e9500ba1a840578e8909f2119474e85c709f23a6c03480091ce603a4076883c800f01742138069053e0024739800f1d2201542b985851d3a2da414b8603002208a406980091ce61cfc015800700621a4c743876f03a21b04100826505590046301844101a61b3c36c8fe1085e004202ac05d17c2003c7488069053e253474380091ce6087c018873f0dae1b040628e9d01a6268c2fe80a51d1201547ae40a58526049a02ac069053e002473980551d09003e2c3800e80d33a2c02e849d03923a4c0348e9b00ba08ec07280af22fa3a72051d1691b09003e02e800b815e00841f84009814a002474d80cd1d1608ac00781211d3a16342c480091d36033474580cf1d2a18140518e91088215cc742805d1aee35d40058e8102c6081c3c1878720f21b041f486af09421adc746400b8012)) (q (ReplayFast.packedGroup 6 0x17c014842f0262298c036893106c61a147cf4131822a098c02f87eb0c96014410081df085e298c036893106c6454c070cfd1177901b608a8fc30a123ec40c781950f4208ba02fc2e10fd5011628482fc8033172c30340018b1616442c78587042200041f784c1008a033c00c804100ca458c106820b098e017c07086990c3500662c383ef0982084400c8239041a01b402fc06f00bd01b6000858f07de006411c8045019e161c2e38135029a139c212846a803300041f78045019e019400a8019026a02ba00cc00107de0114067858f0b0e0534273846b0ba20064221861a803300041f78045019e0534273846b0ba2019400a8d9d0b0e163c10880af0c3600640af8413059101162c785870c3e110c066823900ca00540578041041e367410880450b1602f4036813107320b22098c5d30c3102864d6833115d501b6188837709762d4c164406783c63ed201bc037154d011634c861880030fbc05080610416000403780290472018c2c585910b1e01140988485098e02bc660806d00ce04e40c6846f09ce05320c6c18d03361a74620419b842223245fc828b007d06361088093216a05ae2ea810197f20a2a033c6990d3610740b5806680db01bc07081010d321a6c20e806781260c24219400199822fe42c8858b0142018410885870b1e08e410683ef0982017c105802900ce018c05784c704360004036817f820a14542d1817786462dfa082cb0b017f0c8c5bc406d8422161c1f784c10142018411c820d0416017c0148067073a05b201acfd91a62383469c40018052019c09880d50002051c070844d073a107486b8e68800300440a684e7096e0c240008035020a3b52033c10321e1017e03984f9051200444288861064e289c42a40379d4a05fc0bb8ea0800300040088035806a3acc7548eb71d3e3af475a8ebb0722066c14b806d227900d601a8eef1df23bac77a8ef30c020a5c01b403582fe00d436f86e10c1e1b0407f8f111e02017c784400180023b4476a8ebf1d923b34033819b017d02862e780a1019a10a41668065002a06320d1cb2f0bda2cf20c6c08702bf0ddc1cc40bd826e0532050c58f031a09f42e78311041e162c2c882110b0e02f417f80a0817b01040a386a100ca0c2c32c869b073a033c225854f1cd237cc71783911c4102862e7818d062e367402285870422053405080cf017a0fba050c317029a163c13e8311060606c40ec80a104e638bc7778ecd1db23c6c20281a302bd0766703840503b109ce10e844504e6370476f8ee11dba101420f8603086a2822222c21d1d923be430082f3137509ce139821d00ce0e440cd86db1da23b542228ffc81433acc0008ea91d5e3a7c1c8819b043a02820d8cc4d089506361f782110b0e01142c785910b16173c1cb820f1b3a04dc26087b70f72131c31b86a1029a138c27384b70612119422582890022266c0c682b3138e17bc2ee81b08d4301045ca80e08b9f173c221839c8b9f161c1f784c1233e269a263c27d21fd1306274830a849b1724126445186a62992225c44b217e359c653444b996a359c2d28a04876f173c54b41c19a5637bc66d414184fa0012082c44508a2112c7a44045876201140e08141020a08341078065015208d60978028820b110c0e08105028301141db90c3098e13040a08137043220ac7eb8697014907061d883f10382110c082c0450b0e08441d883dd0b22163c1db83ef08fa138c1858d87022a041411a8fd7005201cc03784f90512004442788610646214211ac27d2321070602282350382019211ac3b11ae201140548cf71fd20c72108c1d1046a08443b386a30d422724021806521c618b2351c04303a208d410146a1846a010c0e8821102822f6a349ca2511ce28744eb864d82ba1fda323c0ad06f9180630086031de9133e33e84cf1a82190c325863a85530a841548ac48c8319443298ce2855f1784157463ba0963762316c67b0c2f0b7c18e43bf80ea0ab41df82748c2b278c60f460589b2137450d42a79486269415389f08bff19dc7ea45f786ae0d4c49145f588ce18722f8c1f704c517be54083250662297c6268ac48b0f08f477d8587004e084a0e5c51b039517b628d8b308b9710642e545cf89ba2a322e3c063015d038602080e08b5f010c394426b9e2e3adc1358f1e852706cc1cc8b9280d701ac14986b88b5b140c2308621087203242c645ab8c9611fc24090870eed16761e58e39159d163621c8d5b086516265f289528b071944893458188ae182a2bfc47d014a138c20d844d07620b722bbc511038908ae3d285b30bd6206c11544cd8a4613322b4c06f0511158e7f1915a8a9b009400d811e8a6f169c60741cb82ba11d4863917a838b05740e540c181820aac7be81c4816702cc837453588fa1f92115d111081d06c61eb8537033208ac0d88f21043a3c2a0d8c5351d563be40d88eec84573d541158f248a6f3d0c77885351e7d145670a8b1289f7178c0b144eb90820cb44d744e19a4e3e2469444c588c218821d3c3a71b4912fe5fc8288897b1e4c17b44b9981e374c585445f8c7e18dc22f44b59b76261a256c92109530d4c1b08940894f168c5db835712b912761b0835715b5039e073875688cb18fc22fc6450c96379222ec93b123224ec1ab8ade81d703ac0b8445b86a61b12227c66308ee143c343907d095d113608281130051) (q (ReplayFast.packedGroup 6 0x10fc5c086dd182d10fe32d87210e5a3dec5b886a316fd063672084c70e0a10fc7bd83d708d21adc7948f2f06a2063483b41c18e2e099c38787330eaa13543ac866b0382325c84a851108861d3465041c189aa468c26e810d0e9a07042d18c988eb3173c5bc47558e1e1ccc307873d0e831b4439785ce8e7b099c63e8ca91702325c16c866b0e6311d420e470f8e2e099c39e84d50e1e110c3a690f70e821cc23a6c505031e400c0a647418e5a43da39ec1cb0e2e0dec13387410e7a3cd23a0c443046e098a39ec70f088617c4273872117021cc664b8ec519411c86396872116e91cb61938665180e358c606472196ca2ddc8548a5a8e1f46cc263443f975e0d4460343a396e22dfc1368b6e83971c5c1d185c1089610fc360870f0dc2072c12583310e7a27020e5c1cb17011c3e1d185c108961c3c21fc71706f610fc79a8935021a052a21fc10d0e610e8e38b8267087e1b04396860f0e421b843a0815d1f8a0e8c39f4741a19e325a396c74d0e5a10fc360871706f61d0479a474d887e1b0438b85950e821c3a0e5cc7d177e325c0e58c8a8e83099c39f873d192e3844645473f96ea38445b946e18dc2255239ec32704951c3e36087170e1d1cb621f84d50d821c5c38787218c1e1b442e785cb05b20c9c396470f84ce1c847e286c51eca1fd43878c97182e41d464547358a062fca390cb8116ea2dcc28d8810887f1c5c1bd8267021a46cc86c86d1087e149449a84f31e661c840a98ccb04860c9c2e58f34887f43648d9810d0a0a063c801843f02911cce307870506a2172a38bc86f0e2e2d920a5c5050e9e063c6ce900302951cc627985050e9e1c960c78d9d0e491cbe19385ca8e432e045b28b770e42411452d472d84ce31f46548f970cd6107238bc86f06de2e5a34cc7170d322b52395c32b16151c9e0878195031e00fc392d003029116862d08ca288430c8c588405f865227f408a805e880319441fe85b3022a302c5c28c091a7e1ec460283c508421004609472196e6143c5ba471b822a1e9a38cc1151f851b0642486c1172d1b6e4a29127172d05b636d816c8e2b1c544d646ff8a120c0417e847f0dfd1c5e1a9835f14c50a26168828887730ee468c471583d2266a36dc6db22351c4e54881e916191c3e8bf86868e0b2edc1a88c0e8e0740b458446ff87b6012e02581948dd31ba458946fd9936136c64244c7898e2e5c1ad8a628c1f183c5df46e983d22a5a31ac5090696043c27685490c6a063a372c5a70b3227fa370c96509b2255a36fc3611ca91b761928a048db70cb46a446d986b2242a36bc35916110afe15f8a008da3381465446cf906a25141b18a728d97305c1ac8b128d873e6c60a46c186a20d5c4a243f787960fda35dc327182909b62d1826c8d47168c404863322a63f2c0ef86230c4a2b3c3c486a316dd1ade6028c171c42172c1f98c0c8b0f161c60246b38c522b3a358c39114611abe32d82df03690fce1e583f30c461894563856a8bdb17b45cb46a79f0636da351c0f10f4d1a8645b89fe8d3713c42a7440388c2100a27fc44f16b5064e047874903260fe47fa442788ea3f143e5879d078a13fc1fc8426896f12dc607469986aa0d4c524461f86a63862126c24d14d1183e5db85a31779181e52d8acb03d2344c8a9848904dd180e1968b028c031754047828e8b9b1b1c2e686088bdf453482745ed864e2d6a2e7cb7f0b462e022e5cc150b46305a2e3c32d1619093612687bc8b230c8c581458b9f5e31ca2c3c32d1601159e15a839c898f0d541a88a72897731f485c8ca8896f0cb458544b5959e37dc71444658796301a227c32315a911161e98252820f045c08344438886305c5b28323021a2baa221c443021a3522221c2e9065a05b2220c597174910ce239835706e9071e08d87770c960c020e1c3570685026e0e3809b038510a63d988b6884b166c68743e388820f8a076c08f01d910762b387ca8827046c87e918a880b0d741f7c6531c590de60de8812868f0c542de42fb8ba61e620f1c55d068d07662a985970ad504c63288de080db240452983631235017e3f5826303c60b8c84381d909c613b402f826303be1fac32585f11f8610bc03681311fa20bec32783790b4625746328a8f1b1e0a6a1bcc4b506ae193c5bf8c9f19120c46338837885f73f0c0ec84ef0fd6192c21785f100da017c17d83ef0ca2076427184ef1702322c338831087df07642778ca88263076427184ef1f8604c45c48ca903b213bc2718fc31702322c328805f0be2076427787eb0c9610bc03682fb0623076427784ed00be0c261bc8ca085f70d541ab8906826307642718fc322fe17c43f5864b085e01b40ec84d500be04c47e542c9940a32bc2cd8ca884e70144394422f85623ce2105c11504c61fac0ec82e3073a016c7e184e302921d5c1cc41e3822a46da0ecc11504c606c64e481528337319422b8ca682630d541ab88f681c332940ee8a8e80bf21dc3eb87eb0c7e3f545df811504c6066c3f58131176a21dc02f81b1176e168c07041b1822a2ecc0fd82e30c960bec27184d5176200a433186870fea1e7c324864b089e3d6c1f083f90785066e08a87eb0c7e3f547e18139177d06365d68457177904c63f5863f1faa2efc08a8fc3026217c409cc9cb06522d6a098cbb70fd618fc7ea8bbf022a098c02888770fd60f140ef82e30c96) (ReplayFast.packedGroup 6 0x414023800909aa43dc0e091a68013014408280cb06460ca47e889ad0ee60e6408687f104c60e040a5800881970144082865f16f22d6c7e889c10ee61fb452d817f0fe9011e28283990ee60e040db81af0d220c340c88047019507067e8810d04c61dcc2d7815282ff0d54896414b85c23ee2082c16d0fe20b4c38b864f020a0c9c1948b9713c246cc53981dd182504160b687f105a61c5c3278b5b16ca0cc44e091b314b607745be40e18a0a1d3c6a28159232600fc874854a80bf102c288851b190101460288ca917022efc328805f12ca0d5c55c8c9680bf01445c08bbf06de22ac070850900be052c082844b01c201445df805f195219445c0866b115605b422185ab1f6244a41848c8a820b03840288bbf00be14245c0836f115604140a5c10f1f621f5c645818f19421bc40aa88150ea2432a082c16d01c2046c0288bbf00be32a42098263078a2b3202fc35106a6305c1058b1280a3017c0bf81cb00be014432780e1038213fc0828323121e2ae4583410589fe04143278b7f1252052c1b2831b16ee160c40a8b750a22404c5be431b96fe1404276854f072a114c14f87d482972b2c19782d716fe197c49483830c9e440c0a580f106362ddc2c1909507fe1f7c40a85170a3214cc29885c50bbe182c355818905ee0a5c208431b90e61f5a0e5c05f02fe038402f81c109fe0c6c1b7832310ce3ec43eb8b0516121c0c0e5431b91d621cc7d887d716e62ddc7ab81cb8a2620420e0c16d00bf038410581cb087e038410581cb00be070402880e106361b4435d811509aa0d0c1938945080230321a1c6590a0235f417e863d0c86192c240832706520bfc44389e103e60ed218dc1cb0cca017c34387f50c9e0c9c36d41cb80be070402880e104161c5c08a814b9252193c5ba81c50a221cfc5578b7680bf038402f814b03960c9c10585ca8397052c070811b0a12014481384d50602011437f81ef0c8610c43cc414b81c2014402f85cf2206218c08d850909aa0c043d485ab02963d5a02fcb7900be1b420e0c0e1041617b2028c0510382187c48b8ad483830144360820b01c101460e080e100a21a640e5835316162c4428a831b09aa043c0e3431b86de0d0a0e5c051089e07020e3c6ff011e07ba028c0e10a12070408d886303960c6c1a883a309aa071c02286ff060207bc02885ab011e1ca21d1c3a3041630521d1c36f0b462f544088dc70fe63d94649911f0a3632743af8c86863703840e0860f0746135418d8bb28747218c08d8509060216ac09c431b8636082c38b431b97aa1fcc7b28811223e146c5da875f1761072e02f8704838303845ad835106a62d941058aca81c303840e58cb5177e2c4c1a98b8104ce0702138c2d90cd632a463e82670745072e070831b0396099c07083b7020a107421080e1076e072c138810504ce107432f86b6883b2dfc56585cf065e0ffc1fd89c10bbe126c0b685670c0d0c6e2c88b7084e30384138841d06360c8c28a431b81c20edc138910306460c6c0b64271883a03841db85cf220609c40b6441d81c204121dbc0e11c16072c30f835316162c44565851506de0c6c1a1cdc7161d0c6e26a822715c9072e07084fe83830dbc3358fc51eca1a8a0d8c5dd0b9906361db8a8681c303840c68b81177e25941b7835703950636070818d04ce06c40e0860f0eb2468c32f82d90636168c64a8475094e10720e0c1b101c20634133910303820d0c2538c7115722552253c36f0cbe135435b8c9512c637bc25381c48d6f0dbc7e28f6521421f6c8bd8c9302ba258218dc31b13a50d0e0c680e10362440c0e084d504ce2dc487b8b75125211d41a184a7873a14346bd890283831354133910b177a2d6c3628399102a0e741b28fb701cb0a7c28680e50fa906c607081b10c1e129c1ab8962836303840c681b106ae258c89d896083632ef489d8bba83272d6c1ab892881c306340c9844b0c1e1d641b781b101c231f465a8c970e7a11d41aa8a970d6e17c45ac881481c319ac1b782d904ce468c0e080e10b461cc464a40e1a36603820e0c3550382168c8d98a94838346cc547419384ce064c0e08c7d19522e045df8c970cd60b641d1c4751f8a0eb41a7c555196507060c9818d0362440a0c9c18d0362070465a8b81177e325c1b78355152e1adc0c988148363135408681b121b1089e4c2822684e3135487b8873044f0d3c40141c184ce0e8c33283290d0e1fd43f98f65038209c41aa8227133627d47c1810d0c6227ca1d1cb7917aa0e8c3fa46b78cd61a8e3ed8cb2832731f423a8ca90f1a1e7c3e38a61078a12ec078819284e31e7c3c68baf177a2ecc3e38f8308ea29841e28bad01e2064c53182711775064e2858192844f0d541138c7115161f1c15a81f701da3182113c2270ace2a1a113c78d08ea298411380f10aaa17c454943a38f3e1e345b88b5b16ea0e8c3e3835508ea298428583c514b603c40c941c1994e2edc5bc865f06de1f6c652418d8e2e063436081cb0e82070221fc72f0da10c6e70b8c8e8383063438b86c10396099c0e086d10d0610fc1938b9718160c6c4a2443f8e2e2dfc21f88150fb62df221fcb5b0b0624a20e0c717031a1b040e081cb84ce2e045df8c97063625920e0c6c1220506360e0818d09aa110c0a58e2121ee0c9c36e418d8e2e0dec0e0844b0b8239040e5865b04ce3cd4273818d0da2)))) (q (q (ReplayFast.packedGroup 6 0xf1c17f8013176e077c1d68d1705b601ec14d851f0a3a0dc4152806a8133107404c84319f9210c204cc33f083a303c1a1814b055a13e421884270d0a1dfc547895d18ca01e416f865b06ba04dc09587b909ce02641b282091b1a424c7cc863a88630cfc25b442d80021074651442789ce100a20ec34302960cfc00085950b32304420e8c85084e0cb4216442798ee1364239895f06ba3e442108c66883b00042cc8427083a10b67e48b0c884f00042cc8c77067e30441a1814b12be0d74273840318ce0f2c7c38c90884317ec1db441d80020cfc2cc832d1821105653e8355174510462ec8be288170d846e243b58aca4372063c4730a26031c40580f10ef1052e1da8c99076a0cfc5db8c0f06d20cb45858fc912ba052c6474401865a2cd21f4c3890a750ed6000859919362ee42cc8001067e30441b4832d161a3f244af814b19210d1632f8a28867f0ab47e883428633197c327830d80be425217dcb41065e28b2156c00104ab1b942d089fc836b0ddc163417b829a05440208f7e80030d0c000817b06ee06d208ec11d06be0d4c4cb40e989da03a20dac4f9058d05ee1cc800082833f1c64e411d93520d544ca410986ba24da050c7c51029027e50684db141d00be1a88ad880070d6c5354001841a00040508fc908020cc44e589fb11ba27e41b4814a8003028416f865b0cf613e40008501022a13b489487a705fa190c0014001805e0284000820d013e150438590fb0a5a419486f409f82120004050802f0686083420a850d0bb210047e48d3b102a0cc416f84f90282150c08e8d9f067e0a0487d870b028e050c3768b37013d047628685d91a76205420083310cb6165417d834508e2466c08e85d10b5904763c6864f033204720a0c78d0cb6193c20183d7033239241a28471023b1b1424587f8821300bc1a180a105be196c000867b09f21654156859304aa06d40a08695000a1bcc30c402f81420b7c32d867b068613e40178501022a13b489487a705fa100c32184810dc60ed2053c11d021100be10683430cbe028416f865b0002100433d84f9082a029c7e4802f0bb20c3434e86970a061514140870b0222040c0a181df02f60c7423883650d562af419888170f6a0664349903b12560fa2186c343041a0c342a5833107ae18343098199063237a41c88e248633196c5b5402f81420004053834305be196c10684010cf616541db840b07ae10741568593082200ba156c20f09f21584156402f836a0c6401740a78686028427c8595014e02bc099830182a2084438542dd8a0e108418082dd07a61132210c50708fe178422683d505f9107627c877b015d105609385a7027b320c26c8c74824f27dc26c89f48003000409380a105be410c3d1412789f20284093820f0b1e1f0c24182ac824f165409380a109f2083c15640a1841a100419680a08003139c000813d068613e42ca85230ed2153c34e8621203a456a09ec13d06850006273800088230cc40cc440b8d3a151430c43b78ba2394a000c3430002148c1db43a3882a0e8a09ec4f90b2a029c057813d0b1e132a053cd7b08ce029c2a444018a6e27821dbc4f90b2a1da430c869d0a9d00062ca8137024e132c000915a87470f6c29a434f86ba374206fc0df02e106a623b851b03850426084802880071204001401388e619842ba855f0aba12cc2578013035241521a1c67f0896083433f80068637077c078826e861311cc07d84bd091904ae0fd812a85c70b7c7e184d1197d0b6616c8b650652278216cc32706622702169c6d9128a0d84575427191f640a20e5c35d21a1072619190f6838b257c1b18a908383162c62e41b792be0d8458640518bba058a023c00917022efc075804712ca01446508c9703270d5c1b7911f0a2205740e44139a09e32ca028c965177e32a40288c9706de057409c87f7191504e626f842d0a6901464b28c7d192e0d5c16c86510cd6057423a90cb0ea60d3c346404780a203ac0048b81177e011c6508ca902722c4c1908fd1140904e664b813918fa32cc2aa811b05b219441b7866b223e14440ee881512f62a5c3da85d30e3a41a432281df0eed04e616c836f0272325a0b6ccb315a62a5a09cc6510cd6144423a834f12f5011e075804700a103ae00480eb1942305c6548651177e2e041a8836f0cd607b464b40eb82da002460b8bbf06a22e044558325140a05f41388c9681c30b8c07040cb9fa227f2004c0510196002407582d907320d94194864f1fa21dcc4cd81dd140103ae7e881388013032c00480eb16ee24a45ad8b7511d6052a075c0091252064c5ad8b7900a2032c075830f0a1a45e2075c64f16e203ac26a87731fa2296c1ce840313820a7c5b781e5053503ae5ba864f08ea05747c8842716dd032e0048717019603ac1938b97128a30340a58c0a81d7032c004871716b624a45bb814b16e9032e00486c101d60c9c5cb864f0196274a075c16d10e62d9419889c101d605f6276817c81d700244948b5b0da205b4360871706f601445b881b709aa1a145ba815d038a14342a383d716de0f2c7cf8ee903be05c4075810305fd06de5b88b7508ea071428d8f910a1a2dcc5f38b6e835f1744262417f89be14d20a5c3570aed04167308954819725140ae8c0a80130144082800901960c8c1948fd1041626b2065c009020a01447e8820b13820cbc565400980a2) (ReplayFast.packedGroup 6 0x43401a40a790c6046c05342198a2627ea0eaccb518da115c65041b38a12142c1eb40e7806a04340734035841600d2059c0a90599028e6ee8d6e806b00d405980a303661c2c65f863f04be011a0d9c03501ce3f440d940e781ce0e620d9c0350ee62a8a059c9c904c601047e885ac814700d47e880a30e1602cc02340a3873a028c01a40b3806a196c2d880b30e1632fc32586450c7e44da059c0b322d23fba059c773006b00d4027c5a7073900d6059858b009e0e6407380f10ace090401a83bf090a0d1a059c04f048215ec0ea80b30e1632fc13182e101e2086423389911a1633b42198c00816709042bd81d509e6013c0d98035008e07dc20e821b07060ba41818333081a1b540598091158645dc7e741d58366090421e41b3809e08ec1ce404f83aa013c17c870b03650d1e8818d0b19da11cc2c142f983aa013c0d99167009f0754027870b0841013e02781d5068e090401a85c105f20efe7188cb285f317cc6b78f52809f07541a381f5084215cc0ea8241006a17040a982f902ce196c33d83bf0d5e013c2038e31073a2b0c2d744079cfa3bdc7a38f4b216e3d021a3c3470d1d075626a8241080e03e41cc80e701e2321c0ea8c78887b097c31f828101e20e641b28576880f09046598c8718f213c464e84d511822eec06380f106de3f0c5be4317887a101a120c241062e272465f870b04c60b84088917500ca119c10c45a79392098c088917522c10c5e120831705271c2c00441b383660a4c1ca43178b4e05441cc83170841169e12084d501f2077c32f913b20fe329a120c5a70482171e119839c816739f40598eb8848327241204575996a31f46578ca90aea31b22cec973073909061ce82410b3a2b0c6c285af88960e0c1748303066a103436a85af0732171c6a581508b8f059c09681df09aa207c39a8c7d1952325c6a98c6c8b5f24d42798eb90e0239f2120c2410b4f1c2c2ce8046848309042d345ada2ea01922d3c59d0b810a4e0a882930dd516762d389c90b39169e2d685a7073232fc31f865b0c92192c32291a08b5b16b41cc4193993e064c4b145ad873a169c07381110b5a0aec40f45ad81ce162c1b280f10b5602bc1bb8fee8b57225c44f880b1131039e14080e70291169e2d3825f0c7e32fc0f98c4d1b1608622d3cd8b048232fc38582e104310906120839c8b4306941cb459d84a2051c13142578bba095a1e9c3a10121029e1e980a6878719241e1459396f6165c5bc4591979a093c54d458f849e2a822c5c39d0e9613c4128805b0841064e5de8b7f032632522c1c20b06ea33b22bdcc8718f2135c64e4577990e31e44058c9c8aeb165c2a9859c8ab7156c2f48f89094615ea2b2cc2509b230ca2b0c7b50f9a2f5c82390c08697043c1a5455f8cc2198c61a454b8cc6152a2aec4bd0d0d152e26d8fca8a8f0e1c304454589b23f2a2a1c4571ec512f636684bc8a8315ac314848e85eb1acc17a419f88ae058c5188d930c16457c14b819f205d14de26c86a68a2b01cc037828e87d7141c1f544a7878a145208bc55b0bd22f0a001c4a709ba045c1a880028a6b2c1426c8b028a6719fc370441188222c8c26d8b248a630604518434b8a0a06540448631069613b45ec80448a2b077c1dc4117822e29ea27fcc191f063082053c0a7050100ae68c910d005509ce3b5811b04e6104a1dcc3b901d9029e32580a681c33f2407043f38caa419a1a6c4ed06990b2626e83f284ab095416440a3857a028a268c5050d35074e2e981d28627193c32040e78626039a217c47f085d0bd632a82f4898b19545c641298cf204a2090c121040512f63288808839f19440e740a38482028a259c6551cc912be3008b550e911216242836306aa24fa242ca6f06ae2412084c94902121212253c4a714ea0d545cd44a786b60d44532448592922e72241c2590c01022e04580528903413c7184467841a0022228c11521fa44a2053c2e1014e04fc870444f8bba1f7c40a91490c1110b6870842c888740941af8359133110fe21f8a4b06aa2b6221fc35f08a110c62188ba915f910c61a8835915cd10b68ab8023217910861cc81b38dd606cc0a8441d83f6252a20ac0fb10bd104626e84d916610f1e51984db14410eb667084d91a0506b657c836106b2253a06ec15301ba05420c5c1ad031605220a2c089028905f60be841486e32f345c18cdf1536353461240d381a6144467d42a5854a236c1ad88d483df01144b381ee822f0d545d04107822e07ec0f98106822f32fc131811721c1052e0a58ae106aa294a083d0e1020e0a021a1ca9506c6258a19fc5d50e450296271847d0a0e111422680a486130c8c4e042db89ce089a156c6df11ee0d7c48742a586c60d744cc41cb86c20c220bec35106b629b2070c65b0fe2043486c864501c1052e1a9835f14d904ee1978b0a81f30004004c67f001100fe01f819480930124026819480f7121403d40998bc2026207ac9b706a6276204fc605013d02662269128801f003c61884d9184501ee33e813a80270edc2e884110b590006000801302960ab419f84f902fa12da000c001067e0ab40a580130b3213e40be806b8b8e3042009c41d086210742168c750132320c26c84731142000432f833f181e052c1568343060619fc327859512ba0d7425c82df0efe2a3c2108c6503960dd43e58fc50f2e205407880f901ea)) (q (ReplayFast.packedGroup 6 0x29c1f58035023600140008165014e109c08380030cfe36e42f78df4825b45341704107800a3f2400280350d9e00047e180f10259029e0028719025d02462818091014e0b140834091812203240834165800a1c640028fc9000a04bc0c38e51025707cc32d87b9026e08cc10881a502920ed4095412f800a3f2401a80050002061c0ef86cf03660592095c67d05be00d432d812b0f7204dc3238fc10c76038c01483bd09a504b632783fd1f9613d429086250cc204b208dc0050e32119c002812b0be6060c26a82df006a196c08d867d0f7204dc097864721c60b3c10484cf005209f41dd411b806a001400081831f92046c367818703be12020becc7b09b2322208dc6cf0c9e15941d686c50fbe20540be811b09b234020d9c481027904be16f8103025e0bfa0c9cfc30009053e33f8934825f04bc108814e830f1c2c0024183800a3f240b2417d937e178c3b08a6c82db154c2be4165806a1b3c002815b8002440a096c48d12da334c6138bcf0306336208dc11b0ec229944df8a9c821b114c2b041078bf617d2075c33315060ccc0ad40e198b2073454140df92a630ec06cc1a91885029e2308f9510fa1632051c4ef2305016686f86ea80632fdc1278aba800b00c400280e100b20014018810d09e21d3202cc4330be600d4004837b15a2064a002c031006a00140838015037222e434e80092262142c386801f07b205b402c8d8b0e2e028a002c0350062001402c80ea800b06e401880050866101c01a837b0012064c72787f0800b0014018802701b20594219803506f6101c09680a701bd05ce676858f17a504b60188413080e001401380d902ca10cc01a837b01bf061c096817d01bd04b601a8407000a00c401380d908661654263817303be04b20b9d0d90061046e6738ce481b307dc2414005886600141d88031082600d401381b9080e46cc051c26101450016018803506f6092400280d90cb6046a06cc249006203643f8411b83660f5c08d85f10bad036632583c281470dec0c38469014605cc2638f311e563c5406c80df18d210648c48a8482e71c5c1338172849300c48d981b907820d0c12480310766104c1fc8027006a0dec1308407030e05ce1bd84c70146036406f817318d23caa124c5b51bbd08be1fd83df0f96126c5e2405980b2392a0dcc031068604343f3834300621fc431f8e4b0b6a17e20c3c6510991056e1ae890681bf328c6538b792122303a06cc26718ee31ec603909116e100c60c381f7068609440c3912b0c7e0d0c72580310be607dc1178035087900c60c380310baa17c489581f70686037c01a837b1fe6117c0a1883301b20a3c0dc842a8063061c0fb834304a200d40c381f7229617c4078912b0c7e0d0c725822f083a362c38b837b0436135427481470286056c01885ab073e10b20adc4e907e900c62f9846901461b047818e7b1e623cb476d80310382056c2558374845f13c412841938b72001c11741878326061c1a184f12305076e4048e130745061e0c98451006a076c12484f104a21a3c0ef825d0b2a1b3c1bd83470986132436783fb094a328c6528bb7151e061c65343478e2e04b6827812c849300d400486cf06260922186cbf71a66313c4df8d2e84b7413c7cf8c6918f109261588ad11f8a3d9449c83d283b7076c7f9834283b700d40c984f101d5064e01a86cf06f60d1c1a181930b6e460c7258cf509aa18fc32e8281197e03c412e81db0986132440483ff0f1e17ac1b8837514c233c20edc6cf0ca21c5c1864193868e00d41a186cf090a3fcc1a48343006a12147f985f30d9e0dec32883fb0d8e1c5c051819303be04b4866904e8327365432d8263197e0924781864b0c7e076c12d81931e2a16547fc43498986099c6518349194913263298e0f0b22337a242c343006a362c2f9843d89d20dec292871700be028c79b44339b160d0a203c0350e2d0f4e00482b118aa36f45c843a399da331c6ed8d0a8703168c164416d970231f40b68bbe868f0454140863f1faa0d0e01a80ea86670d8c1ad8952862f19440ee42f98aa60b86328908c84d702ac167424194d2369c69a423b9f2e0dd209acd39209e34ca027c3cb19dd00d602782e11f9200d2096cca51956423c658409da0ee31ca01ac12d013a00d4273915a825b0e6404e803509ce054409a83808243137c0bf83b10745027601a8fad013a04b43b981211fb504b604e812d01cd082e34b8695000a464418b412d85c202743228281197e01343bf83d304661682090c645050232fc02681f707a60b0c0d28e6281cf170411d409d806a3eb41208773008e1c2c12081f501ce17543bf80350cfa0b7c096865b04161b9c04e81211fd90276037809d1365048616f865b21060482120c047025a1c2c40f80470b8e1c2a04ec0750152027421a40e7806a3eb4170870b01ce090416f80350cfa196c1dd820d07e1039e170870b01ce09067f6803505c20b7c0968fc30e16196c841820b0206074401484f9115621dc411889f112e0d5c7c940e785c23f0c0788035025a1c2c12084690cb61dfc0f98e51041a16e4003820b0f7204dc1b282610466039c26a818d099e09ac454889308ae227a073c0070aea039c3308fcb1bda0d0a170c0471f5a00d215ec4d302861322120c0351f5a0e7416182bd043e011a11dc44b02cd039e0e29102806b00d44e880e6806b) (q (ReplayFast.packedGroup 6 0x7ec63140c18c9e1b143ef83fd09ea3f147b285e31ff604c41da8dbf19d603bc20f80c1031107ee07281c912b602fc546864f03d20a6c14f80092282323413e8bb5035232020e4c19d0032000c1568003160205fc072864f0d8a1f7c0e0c4d500062c4438188670012160409b829f044106763b98003055a067400c81c909b6070416180bf01ca3a9c54481eda28209f20e4c0e5151a070632780e507f6126c1ff85df0032135405f819d058607a468982e1078a18ac17b80f10f620e5c1b28318833b05fc32f80030c9e398c1b281ed160d05fe07280031611006607c83f501ca00641a9836112b63f44499835f17aa1ff42e187f31eca1fec36387f50c5e197c10d838302fe108c8ae8a310b02058c0ce819f852e405a00ccbd50fea000c32783ad1fa22f543fd86c70fea000c00c410583d2454205fc105033e068400080be8343000c585419f820a039433f8db9020a067c1c09102833f04140e480e500062d045a68b1b12362c9c5ea91030342099a082c0f9076203940cf810501ca067c1d8864f07f60ff419185210482126c072819f03820ad41d881fb09aa19fc49a90f7112e04dc110d1411f9e02ba0fdc4dd07962b3c4ad8629171507060cf800301ca070411084dd03f507061d881c90646067c07281c10483317426e8c628383193c07283fb093619fc17a84d508d224d40c690f7026e07a47e7809712aa070412042f58cfe0f2c689818c833f0ec407281c90706440c1a9836112b62f5449987fd0b861fec36387f505ea25bc412819e876307240018e150761072607c83c303920e04072867f039236e41fa41c981ca03e41e183f9039204161b081048393039407c81c9041a442c3b9867f0c9e06341ff83fb03d2177c24d8f9f116e45bc13741c981ca19fc0e443f981ca03e41e183f506a60d844ad8709059224ca1fac0f922050f0e0018b0b07630394001867f15ca09765ea864f0fea0ec412e417f800612b2072c0e500120f0c074830f02fe14b405687d682ff13b42b1817e8787039400480010e160a9c1fa832f07460fe450e83c314210fe607280090e160fd419783a3054e000433f819920be0efc88143f5854e00041ec8ae11666246c593865f06ae15121ecc249054e00041fa43c38cbe1512153c2a7073903960048fd107b20f0c2b3870b055a0004327865f07320d947e584d502fa0e740729092878703a418784ed078605441fbc1330a590fd629a83eb897a2f521efcceb0946311a1ecc4e721aa456a1e9c4e704e6456c03d8061023d0f3e1c08dac858307a403c8eae80c7018c16082468787033c23641cb85ae072a1e0c2ad22050176884805c80f7009403d43bd80063fb21ddc47f08890ed62cc84c4876713ac30a43ab8cd20eaa0fdc1fb12b50a1e34e8287032242cc0ca43b18c9e1fd41d682c908ba12f21b8c371163d0eb6488912715ad0e8e1b0835311b10e7e2e0801087170f1415742f58f6a0bd21c0c36106a624f21baca1f22aa284a00cc7b5161e2f5c2aa87cd00322c421b8cb4705922caa00cc5dd00310bd61e582f480db01b436242d185a243ec6bd41ab975e13645d840c183560302025c10b00950bfe17f83870fb50d8e1698fca86933d641968702868f0d1c19885a8868f21941978838868b14044ac43438cc61984200855e866719fc86d4313801e0cc404f430d8e86084a11cc23902a10bfe2ee80ee8233142408c8194859f142480342a98a121c9a153c13704e6139c4bf81508293054c4468148851314b4187427d88fa138c33e81370a5109e60a3803e84ef3e043cd427389ce02f2136c64f0689017602e8a50839b073413c42678ffa170c3fa878d09ba14c46e74261893a245212ec913224e2b62124c61f15a9090603c8eac847740c458442338a9245c41ca422184420d841af88f88443292c1b1891283f70d8c1b08a5081830a541c580c083ef092c1968534839b087413b411b82360a9a0dcc003044106ce33188a6834b01cc03780a90511064e27187b082370aa462d82a90235061e0818111005104d64ee89cf13ae27541c089cc800b28e40028a08825f000c139412d97de2f1c5fa82c917a104ae47388e511c20b2446f411b85462a0a070cbcb04da2f02053c1e505c1024623d83ce800b285451083f71479000e001820d000900c6053895306ae2eaa001c00303660012001c1b9006a00143bf82df0006061c14087b902563fdc1be4003825e00c401a80050efe1b3c001811b032603c40c381fb0626024449a88091f8a1e3c3ce81cd01c207da048c5d10121038611d81f2806300d4002877f0d9e000c2f982b1202200c40d2818703be20247e286331eca0c340038134806300143bf82df01c2404400182b10be600d436780070b7239c478c88fd0062154409640e1830e077c00182b10be600d4002877f0d9e001c2dc8e6f056203844048633046634247714135848204d2119cbfd17ee369c60141f792e225e443c898283e7333c66a8b8519b907365e98bdf10f22fc208dc11b03733f24002411b800a046c0d9c6770f9e061a08dc003000a1dfc01a812f09760c4c0c381df0d9e046c65441a58ca605cc70f4183840e342a0b2c6510da504be08a8192809f013c6644031806234c208dcf9d020f15bc49585531a69038662d8c4f01c23152053c35d06a2250a001c0030efe0012001c46702ca) (ReplayFast.packedGroup 6 0x69e6148331142505a606b82df197e07d47e1804d0182069c33e87a302d200d432380e31f820af20d3c0d71f923f0c08a82df197e19fc01a893503be0004360915083030df405581331f7503e6530885f14320cc461740d78182035c3b98e3481af030433f85c08073027c3289103051e0bbc22e84ad04c200e407c81a31986198c23981b304ae204422c80d7034e0604800428f813e440c177826122aa03e212ec07100e601bc4c5828e812f077c000809f22a2025c197825c82a3007c00a820282131fe48aa8108818303040a884e7047a456a0a8c56702a20ed415c823702d50ed633f83b1841a16e20a8c00302a2090e000858700060ccc32f86a71f96090c1778b028487000c705915082a305447d880c082a3030400180010032077c121815105a60ccc8a84151826e138c0a840c18ace03040018001076a0d2c0fb8bd507621fd21d6c1f70b0e3e0c1d643b180060ec21dac00100060d245ea87f50763194470586c4875b180c23240838a12043c0414395895a371c48f40c18ace03021c0c01903be0e040e0d1510382247a1c0c01903be1c0c0a0904f08ba0d8426d895686c71fd432882d30d890bd616983ea81830834060419d85a6440a060c67f0b72174c06082f50bf6067218cc08d02260f5402942f580060d241a1800106c5030600180010032077c16980c1065a0b9e8278b0e8183194406042c990da1374434417f88220dc46f6812d82fe2c72070c65f0d0e1fcc7b287f5025a1ed43288fcb08b60bbc07086f117d50b06160832d168e2ce41f28b2a8583312461583e5187104ae3fd86c70fea1ed4613812b185508963e0881507bd07365958b29025722dc2538d0e80d30d0c000800f0d0e1ff42e187f31eca1fec36387f50f1a0dc4034812b0d4e2c5c81c8b1c82570dc458a8aef0d620732077c0030686000400786870fea1e34196821b09fe0894095885f05e203ba112cc27044a30aa14dc2ef04d90a5e71986f0845b2d0c59a8b29123a144c11688788527000434387f50f6a22dc896891d06ae2b8a136c78d0f6a22dc2b6912d0c520d84178848d12d906b645b81ad22a1003e007832d0821099e039856884af1a1c36687ad08ba2022017c02f15dd09064048fb305c104362ee87db04ae043440a423b91fe2f52112cbd50ff6127c32f82218aa6178c2be410b8216355a04fc09f065e10420fdc0271bfd04b6328845b0259067e6c98a310b02108c0b18519033d07361b88581162901a65988b2500d22c620e4cf7517b904860908b4a8383197c5ea8fcb0ff606c425641a18ca207a47b9419d88c2386c1db41898dc645620bfcb4305922ca206ec0dd128d024e8aa8a1080330a4c00c832d01262c2a00cc019181e024e004870b012504ae3318536812700641698293012503be327888915da306460d8c1d0bc637c413686bf14ba03bc0f4851d0a3e422a049c0190126161a090c2eb05c1024e004870b01260024000801902420d2488141218256024c004801906620cb4000812108361e441f0850d135a193c84986c506d21f04106844715c504ae049800900020064881812b069104d657a854b15e104ae0048019025638d420d83e10c9e1b143e08447041a3042095c0190126002400081218666440a049c2930c9e0024049801901ca030419681208127002400c80010c9e202431980930cfe38048d782b28127002410680090032002e000910309aa07dc09b80931f9e192c266800b0f35048656a8b07121e06a458240e58242106a060c945172e30240d48c0a817f304457582e721a5024e09b87a3017a15347e083f10995006604980090e160f3c049801900120394060812b0e160cbc5a68001017d04ae004870b012603043b9832f1636246c52980790c9e2b841ff85c9039a093c58740c1803227f4049c00901260304385832f049103e6489835715b10306004809300320e8c38588d706ae26a204bc12b06ae04d2049c01901ca00243858093012e00041978b11017f0cbc33f864f0b8211a411d87d5043a3c2204bc773001200043858093065e193c4048633149246745874093803227cc00c80e50012024c04b80010592193c362854b0fbe27d45018581053e450413e89f6812f039400c89fa81271dcc004800100321c2c4d6899b1d462802031c00104ca018c049832f0002193c36291031622025c586409384ca000432786c50706024c5014097902a1f7c1128ffa812720543ef89ff1076025a031c64f00c60cbc5a38b430cbe178c404806d8aa61a2c2be4063936a23945038a2f018228ca00cc0f900c600641c081a080c7006463284670cfe018c049806301ca0064001864f00da1f7c64c8ca71946115c7fd40638586039400c80bf0006440c64c84db1616320c19181ed16f1006600c868501ca006405f8063056a05fc26d8189001207b462f4189803205fc26d8063056a067405f80e50012450413e8c8918fe13dc7e3417f80c60ad40bf80e512b60d8432f819d003202fc3278fc51eca327c0049141072a0d9413e87db0281024e2dc82b5048e024c25f417f81ca067400c80030c9e05fc58081c10fbe092436240978bc63fec6df8ceb228603ba031c003055a07240318a8508ce07a417c8c6680c7119c0ce864f101218cc36287df0312072433f85b900c6025c0fd8a9509f62a420fdc1e9058222dc4af418981ca))))) (q (q (q (ReplayFast.packedGroup 6 0x197c06b83d70006000426a824b03560cc41b4819903023ca2031c24b066206647cf4049808611440024043800a00d40028fc3022a3f2438581df01e2000c00080430c8e1ee4084904f0d022112021c00500063f0c08a800101821c2c0fa80390626077c07880f88073040c02682df0cb60ef40718d650422059a005c07300de0a32002c00b018200040028567073a0e641bb8043009200641a58287007101261ce85d50a2a021a021c00b000a159c1cc8377073a00040ef815105061f5c5f682a707b20cbc1d19103209e3e7c509848906e900e61eb850517da36740b3869f1c9a381c6b68223033100962318dd51f2900160058025000a0e641ce825d007100160128005035a002c33f804900c6010c026814880c7083c10140498cb20b3c087834101120a0c5ed91012282445c1724025801600941cc801902d6175428a803986ee021a014c1371136456a012c1ad000a009401481371b12251c0a684d503be00048a8822d049100a601480190baa141c28a806a8053106c1f684e3026e36240a88125041e00a2012c1ad001603043b980010cfe009404f804909e63c341c18001007101260d68025013e002c3b981df012e1754005877300020702012c005035a002c3b9867f009200642ea85070a2a05ac0318025018a02341ea9014818b19ec67b831d041e08d2012c02502e21494879808680c7141c32c869f0c86039c0628fea80931964060800100c61754283804900b6059c34f406380161dcc0008049050a0e02024c00b03be000402484d522a213543b9839700020d941ca4049801606b40608001072e14940248f51220608b40d1404983be002c3b9822100020d940e64005835a002c002804900c609741ce82bb061a0ddc0574063809200140d6800b0032175428a830d06ee021c09540498b3a002a002c049035a002c3b9800101da018c07080f50009018e024867f126a000407681ad00161dcc00c85d50cbe1a1c3fa878d00c60a7c0ce8243039103b633f804909e624d406082650002077c0768175027e016c14186a481db19fc49a8144800b0dc4197800481c3038414f81ad009203b407ac9750c0103b6000865f013e1a1c3fd86c71bce178c04f8001220603d4197812c81c3002c0d68049013e1dcc000839b01da0d94070817e839323b44dd8a21082a28520cec0010cbe027c34387fb0d8e379c2f1865f013e1a1c3fe85c30fea1b340ce413f873a002a024c1ad00923ec420d808107e207ec00c40498cb206b400580c10002012416785091b3a059c37c839c809301240d6800b0ee6000400c813f053e07245018243865e2c42110c703065e0f1a0e4c65f03921a1c3fd86c71bce178c586832f13fd072632f865109aa1c0c37e85e3228a154c6f382eb0fbe1fa43da847103b20f14129413f809206b400c812b8baa018e4ba828a809319640d680c10002077c024828500b60a0c0b382cf0df6018a024c1ad03f6002c8a0812b236214241a0804907b6445c7d4412b835a04ac000800b0cbe072432f86870fe63d943fa87b503be22dc3b9813e8393077c00081c9052608848a8412b835a077c00087030dfa154c11682e080c7197c00587730002018c095822d052504ae38186fd02560cbc1b08df111c508b619783a284430cbc1b088e8839b1a0c838814080f719f403d8dfd0a51051632f8144835b159c005419d8f1a1944404829b0459051600086870fea09b4149413f9a4a0a5c683412b8032077c38186fd0aa612a417040c5808204fa035c20f0afd003e3128fa2801738d41068e35001e01ac09b84e71f9e002c4c280b79cb6148c057400b801e01ac1a282d3001501ae71a80c100d60ae42e980998bf6186a035c00f00d60d0c000834b025501ae71a800f016e1754281809900de01d421d8439078a114c36180c500d5026605b834300020264095c1f717aa1fec24f86c3044201aa04cc09903f2095a04cc00f09da0eec1048098816f00640ef86c310ba01aa007ce35016e003c09580ef811e142c88a80ef0f4504ae00780b71f62090a077c6450c6e3dea05bc0b70002067205bc00f066601a4040c50712b101a600c802b89c608448ad400f80020d0c040801f00e6005400e806f068e02dc38686f5001e01a4343802b174e1fec1608453053e1f4205bc0b70dea020205bc34304c202041a1800106921a1c3fa87b5016e175428389b28103020471a40b7835a0062040c0c10002051414780ef02560ae4047850b082e05d4007821b04ca19fc88a84f31e463ae479a80b7070e0a541559063010104ae0a2800f0182000433f8bd50fea13cc1eb83ad1e8103be1478145001e0d0c00086870fea1fec3da86c700d2023c16080ef0f8e0f1468c83b908a6077c30591531b4e0e3483f8c5081df1fec36387f50f6a04ac19681cc80d303bc034428f828a003c00082f484c3003c00083630d0d05161a1800104c2043c284828f028a0d2434387f50f6a38f45eb820907150a3e1a1800106921a1c3fa87fb0f6a1f343638e3d0aaa29a45eb81df078a12bc03586c30bb6161a130c00106920bd212bc061063106b60ef81ac82d314141ce8399050642cc0c840d78d823f2a060c169018204dc273830101ad030606b803501ae1c2c0ef8fc3022a03c47e480c1000206cc07cc65f20fe1b2407c41b38cfe092c1df855505c20d7429940f981f2) (ReplayFast.packedGroup 6 0x86c1818383066e1d1c35e8fd11fbe3ec40ba85251996012406a820d0b72001c78780ff1da5006600c80050096018c0438595200a000c5648fb11996011402940878b2a4014650404583be043c2ca90050ca20fec8968fc509361eac3ce9069010e011410684d5000e17441f3408783be0f14106810680c7012c00c8595200a00140018ac91f62022c0628ccb00a6083465080c1021e3ec43ba8d5509aa0f1432883fb1f7a126c03181e9020d018e57f8b3b07123842029c595200a325a025c0190b2a401400280031592043c32880530096077c1fd8fc5093641a400280030b2a40147d8820d195e154c5898bbf10860fca029cfb100c5012e00c8595200a00140018ac9009608242f0820d0b2a0184123829f0ca20fec0b0810f0006001c162809500a601dc043827a812b043c24981ee8097043c28487752316165413c81950096025406482468033006405f80c480ab015454140c5800a013454b40bf800a006405f80c5000608246cb81190bc10316001827103be043c4bb8d54817f022c05f80c184121782045c10f00c20f5404540bf841a01340018ac9021e35541e28038809b13bc02640b78a4a332c2dc8f0f010f07a4589407398b2060c6004069956e2a6406d8ac50a7a0e442c040398ca23f9c5268b508033043c7d885090006001432880390032018c2778fd311e23fcc1e28471031e055413886511f8a29343ce8aad01a613f2031ca83159201565588aa91c220da453840398006077c01c8ac905c2154c0314039800606247e94019821e142400180050ca200e426a82fd078a006472b8ac900a900660028fdf1f6214940018ac9199644b400c87df16ae2d2457f8543164100e67d88003000a194401c8e571592332c896881500d22d2457f8b3b1f7a0e2437840698ca2000c72b8ac907f6126c0f488b700c708346574055949a3f9c1068b5080733f7c7d880030a4a2b24665912d0f5600645ab8b491b262c8200cc1e907623c3a002c039015201bc00a8073003e0014000867f00aa0804031870b016e261400c8a79059a0e7a031c0050072005400f805504020004385806310a6440c04382c880c7015401c80ad00de0b3c13e80050072005400f82010e1600040348062816f20c4197884e80d3214c32880bf2205018e41f832f10d5015602a8005007200540018063130a0074000867f016e01a408f8273077e34b429a81ab073a07a414f824c816f005400f8003040a261400c8a79003a0004034811f125e20b4229839d053e08ea034c015003e000c1028985003201a4106808080d302b4144405580c6001401c8015003e000c10280a900ea01bc010801d00e6000433f8055016e13544598069023e00648c6818d07ba10d423782c3047a0042034c0030592214c000867f170e03c403440b78072001405b4055807200140018853002a007c10280ad00de000432882cf0032141c13e80b709aa02fc435805510b102fe26d887b117e06a441440b78006214c0ad40638072000c45a888680b71944400405583d23f9c844806a807300e401a80630072015405782a700b502be074830f008613b404fc3f702f5016e02d8535065e049a02ac03900aa018c04f805b09aa025c281839d003208fc05740978a92153c04b915b1a9e1cda057c0dd02a5027e187804309da140404bc2330a5a04cc11c4087865e021c179904f1f3e1224509408d83d201aa031c67f00c6016c572805b09aa001402a8063029e02f407882ad000219fc034c06b03d20632031c0050086015402d865100d2018c3814069a136256c5558a6b03522a92031c0011d46050202dc00500aa00041e040558072000402a839d044e0e6426a836506ee35e4031405580b60014000867f00aa1354034809f026e05340788ae5010f0cbc08e806b00ce07a426e899c80d719441204069821e451c167405b80720e641bb805a80c744bc348405b874202ba02ac00500021a648814049821e042c10480548073001401c803f8006087a01cce35007204dc024803900860ccc0028001007d01262738fcf041a02da021c0430102083c05240439f6201a201cc0390086197c7e4805b0496000c00280010d0e1fd402489e5054a434202dc0390006010c02d8331024d016e002803900063f2419882a502b5012653981e500b5010e38c8039808638d401c804909da013610482dc80930d240028049016a00040268063020a000409a406394ee152c53d404d8692001405a80011f96198c8d440499c6a18d40028001041a01241a483430d0e1fd43da80be809318d41a483430d0e1fd402b90d280730014000803900923f24001801903be013402dc6cf22a101363678062809300e4021c001000a07dc01fc271220500e6002803909da140401f80030e36045484e82fc807f00e4002803f0032140427681890fca0bf423f81d1089900fe280810f007e0d3201cc71900720d0c1a48005000209c42ae4039841a38d2002c005006a001401c804308a2191c3dc865f1f921c2c0ef80010366035a01cc043000a1c2c32d80c1000201340248035007101260ac81af00b6059a01cc005000203047e1870b03ea00e432f8043009a000c281804903be03c403586c920fe069c5308c9280d719fc2ea8683049605f41df81b1021a20641c282fe809b001401a8001018200147e1870b03ea00e47e48049009a)) (q (ReplayFast.packedGroup 6 0x834657866701b6154c0018005162619441fd849b0ade0bac5a58475192d03760178e57041a036c00180050ca232bc2a98b13152e199c0f483ff0bbe01e43288ee481b70044002802f1cae31f2039c02f1cae01ca064c651012900be01780c18006382a017c0c11f5a00ba022ca95007b07a4170402f841a00bc02280110006032401e80c5016e035e64d8c81161211cc3368090818b194406283fb1f8a165c06986c71eca0204604403d882e31dc6378895007a2c0a064c6510192004463d40d59b4e034c82940c59822031464240d38ca2249a064cc89193e3054062c4d701290306106809c8123154c090403d8b2e154c33682e1007a07841758b4b08f2024205fc4731ef20fba04ec0050ca232d40038c17195e021e33385e307f60cf451440838bc62972039c011000a194449a8c1719420254645402f80e63eb404e801100e6000c0418197005e021c2a9859703b21eec3da8521017e03041128cbc818330c41ac8b30817f07643dd8521000602fc8308db0817f32f424882f11609021e0018086813b01cc7d68073013a065c05f80c10262326a060c65102620ff429080c108e63212060c48b09ae321205fc01100e6065c019404d8a260fa4378402b800604c405f804d09aa1c4c01540bf82621c4c7cf40b78b2e326a04ec011013a02dc63d40818bc6020205bc13118ed02d62cb8c76813b065c03940958cd2144c8208e2280e7001403980030d9501ce0028073041a04c46574073800a32d2022c011000601cc02281d7032e382c00c85970ca202741fd8fc50d8e3d9443f809507960ce4602409589f63172045c65118ba31bc2898b3e808b01cc0018045032e020c7d680870b2e07643d987b51eca1f7c04586d71819022e43f838d20723022043cc1106b22c32017ca59005d020e0018430808b01cc00881971f5a00cc0228f9f009a13540154045800619441fd88090262126c3c78045009a135463b8dfb1619011632888090f1e0fec24d81310ad618a40418c77091e0bcc02240838ad618a42458c768067000c32883fb1012126c3c78cad1a1e013426a80328103151c6df40738022001425d83d708d2075410685b9000e3cf2029c65107f6202424d878f00e60764029407396ae37ec677405399d237ec5a8404d8b2a3b0400340459b622d0a01cc4bb126a075479d403398f637ec588402b8ca20fec24d822f0ade154c63b40239f3e0be400ccc67079631da008c0110a0213b404b801109da006420180050022083407284ed0c6a14043a5800311ea19442a4850d1a121afc84a89e906d2037a00cc00500220064106874b09da000c328834b000e23d401581130066178401187e48067009c01c402b89da140432882fd00470f140114019800a0044106874b00062b240154011800a00640088033058645042ff827d009900ce02980110bfe001410d830307060cdc20686d5008a08342f982b1000e16e410482dd028e125473f8f451df200cc37b40558bee2efa029c005003208342ff8053009900460088e57041a01cc04080190006001402a403984121132008c011041a01cc002803880e70834008801900e60ae42e9808304fa267c2fd861c8107001472b804c80e70014022c20d0bfe011202ac8f50ca2332c6578cb31f8a3d947c4404d8ca2322c4b28c9703522efa01cc04d0be6001c2dc82b11ce20cfa011ca4d195d004600880190006001410680810072395c02a80f1016a19447e28f6510121cec665808300460bdc137862713d21afa02ac0050072395c0088019041a020466585d1000602d43288fc51eca138405a865107fa170c7e28f6507f6058424d842f1996141c039808300aa24ac1e29185202a135403b853b04f60e4460b4083816a19447e280551eca07a401140398022001400c820d0102000c05a803901e217fc328800700963f140ef8f65016e2adc5628aa920722afa01cc0050032004410680810006013429280b50ca2332c00385b900720fec76983c50936461426a8083116e263c693834f18a9020e00381df05e602dc52a407984de2efa034c4ef1fe5018e65b8cbb179225a45c28cb88057001c01540118bfe0042025c65107f6126c45b806b16a1004600c8005000602d4008820d00561654025879112b23e14235869d224100ae0158cae80a711f427182770325012e05a86511f8a3d941fd81611942305c6458b1318da259454b86f100f207a41c3827a805719441fd849b0dd222da008c019000a000c05a865100a6465c10680070b720fec1fe86c70b86018c1048791005609f4286826b00960964008406388d2149466581d51e99014e2348019000a000c05a865100a6077c0c48e510326149466583fb0936083400385b90ae23d3475d88b7083e3312029c019000a000c05a8651041a001c1fd83fd00721b1c2e183c50326332c05b804a8073194401c8a4d157d012e0348a8280472d2457f8b3b040e2ba200cc0190ace00648d880228093043c27781c68047006401181f103f217843ba84d5021e23c40ef80831f62001410680450ba60ae487a8509055e0f140028595020e1ecc3dd8f650b86332c7cf84e1071e305a022c4690b72001c15885f303aa3d3a011cfdf00323ec400285251996083401185d305720402011c5b9000e0ac42f98f548033000c16782a90032365c01180488033043c1548019000a) (q (ReplayFast.packedGroup 6 0x76003801d0a12043c39282ce803b00140078039000e07fc022801c80bf300c4c981c31a39011686485c1011a3f9c07883c5032614946658f0e803b4324328806b1f3e03c41e28193003900de86483371096269447787471fce01ac170803b01e6155c2ac8366805f093c16b835f0ca207746f581a0805714440e1400f8cee3eac0078037006a19dc7e181430c8e185a007c037003e001c0158007001e00dc0a881a50e960114030400f800e00dc00f800f00573e9c109400f806e17fc3a580071f5a20f4015800f113d00ae0568527002a02a40328151016600bc01540378e9619dc01b805f1f563f0c01a80f10e323f2433b84d509d2050c30b836500f230344ad8405190101e63288ccd184625ac668835d1c21017e33b8fab006e3f0c07886770286051c30b836509d2135401a87191f9201e4328808100ea255c02f834e810319445b1834f12a901e660380c7181101d64058389104d01c626b807480df0f2c0294037806e001c03780710ee60202038c6771f5613547d6865100f2020c04580bf00e201d457540718cee097c2ca81e70656382c038408b810601e42ff809c810701bc3b9803680f7079c82740798cee01bc7d584d51f5a17fc01b80070ca21dcc0488007136227945068359019101be7d685ff000e01bc040808b00f6028403c80bd010636ca05ec0bd017f2c141958c08817b194403a8aeb03ce194403a8aeb110a144c3348e0b172e3e7c71180bf100a0fbc35f909506e60f341e480c30ab2115407b85e70e0d0286045809d96060cac603408b800e022c04e84d713ed0276328809193ee01d44f0408b800e27d2037c5ff006e003c64f8c4d0b2a2c243288c81176a19a422d844f1939003e0458091001e2c4464486510131003e7df84d5189a1654328806f160a2b54460804b0c3e03c400786311f1501be62685950ca2079c04c806f06a62ec204cc04b05e22302048cb030ca231bc0258353175d022e00389f50ca227dc460804b05e226b203ac095070a22b202ec5a50cce178c03687e10c12087442e400f8f8e2c3c007844e8097144c3348268806f00fc01b804500c23eb47d3867704be16547d584d5000e017403a865104e2012c195809516090176221805d13f5018600386771f5a01847d54083865636c2030c061010327ec03acc0d06562c22030c4d500c201d403dc5a500f32c441958c1480eb01d41958a4906b644b43d58815009a2c1203ac27100e3413c60940618886017632889e1012a27da025c2f9182100de33b8c4d1f7e165426a8fd5073a0e640af804b06ca00d480e806100ba00da030cfad00c200d47d680c70d3201be8278c8680c300d421f86510d8a20543788c6e809700d4022c0070043008438a4037a09e3272015c05f005500be03381e5043a088c0f38a4f0a2239e2015ceff045239d2010c1e503ce292200ecab1120e29c40d48aa88033188c2aa8d1b0d5900463ef88150101001e00380450182001e00384f900de007400a801f00e2000c002801100321d2c4c2856710e2220c41788cb040a00dc16b80f1023e0adc17b830f118a18a439c850d02ba40fa00cc007002213e4054807500de008400a802b1cae3eb433b8fd508de0f7421a8019056a099c0ef825a802300443a5802a802300ac7d680070056395c0028011115200bc44f80c5112d00be2ff802b800e00144554011832e22aa003c003000a00ac3a580070022159c01c4011800a000c015874b0d96001e0158011005e08340258fd1000d012e00184e7044e0f4a003c011005608343a580050006001c63e8b13191632bc6848473012100be01780790572174c106804b0b2a0262025c079005e00ac3a58011000a018425d804a80c3082415c85d3035e096411b828a809700ac0028011041a012c3a5800300c101e6106802b0e960272039c5e3145101863288a4d16a2014e3288f9f10120bcc319878f0a81012e3a58c7c805f00ac3a58003000a2c4c002802b0e962efc002802b0e96305c54b836919660b5c18b402b805e00ac022c56700061a6201cd1a514aa0d54574402b805e3f44002821b060600bc1c183370e8a3f840088003005612847d68137041208342dc800718fa00e402284d515ca02f4078804b03be07a40c682b52282091c030807a808b19447e28497000e014c1e48caf0106154c1f18c46807300147d68cb4805700bc2b3802a806711cc205402b800a086c181802f07060cdc3a286b50022000c019803900e631347df859509aa035c32880451f8a20247b287950c660354642847307de19a4289802b0de101166568553008a2c42039cca1195e32d40698c8a8073000c63e8c4d0b2a194401c8b29164a2cac4938b22807331cc63b85530072034c6374039807a2a7a019c011005e001410d830307060cdc3a286b50ca2362c49a8c7d1f8a20247b287950f1e328464586f110f211cc289866900572fec258401980e6001401c8d8b005619440eb83cb003241dc4938c5e805700ac0194073800a00e47df84d5000601e40398b0280f3075c0458c7280e7001401c8c4d0b2a362c3288a4d1fce2a7201cc46907ae13cc01c402f800a000c039802f1cae1b2a03bc0a1089101ce017807301b6395c0088003000a194406e85d30572305c5898ca101be12ec077896501f60ffc2e285df1bc601dc14881df00f1037e002802f1cae) (ReplayFast.packedGroup 6 0xd9433b8fd5000e052c7e28f6500163eb4007c04b1905002e6908dbf1a3d001e3298655164d00160028007001e004c00c801f002a13e4441870b03be08047e188d10016231c011889106a2413a011c1df09f2220c0b4882f06ae413a005c005000e003c00980190e16077c27c801f002a080401188d114d21ed43ef87b31eca19ec44182df0016234c55a88910c8e081c18e81371179002e27c85dd00a21824458829f0baa002a011c0070032007c0078005119a004c00a870b0402077c441884d09f201744698ab511220d4482788d08033004c00c80230e1604a41de402380263f2400c800f0cb600140118fc3022a1c2c01a802f005a077c0188651004900b60ac802d158606bc2c286ee805f001c0078013000a00d47e4870b03be00c42258138804b12ec0b281db0aaa0efa011c013000e00bc01181f50425008e01781df004a004c7e48019001e196c003800500720454011402d88c217443ad40238bf600b401181590ba200ec377402381d60954011403b9c7e16fc890402d8b3e16ec08d82cb00590066009802500763f0c38581fd03ea006407182e3026e1ee41de83ed1f821efa00cc0131f8603c40078025000a3f2408a8a470ca200c47e288090f3a1e3c00c8935091900ee01f8012805b17cc01640399f86004a017c70b002500b61588f26804b00d4009401992e207cc5e94013800a003c455800f000a2c4c0228019001e001c00280130ee61f5c1ce839906ee009422585c1005e00b41418bec805f1dcc0f380611485009600c801307320ddc0078005000e01541ce87d70ee6112c2e08063005a07ec5618285004a00ea016ce071c123dbc017401380320e0c297800f000e00140ff90c900260e740af8635058e05d422585c1059a3bac017901d0162021404d84171cee3abc388802d00f9004e00c800f000e001402782a70026432401c404f801e001c2258019000e0a9c0038005001e432400c80398072014c827806a80271654864805300d6155403c8013097615bc02787bc80f3013c3e9406b877e30044c88d0b039633b2029c4ed01d2027c187402f89760f5c7824019801e00145898007001e0064002805314090066002800f0032001c2258773152e2efc0178cb2808b0114029c00f000a01aa027c5eb0bbe17244b28a97196602ec5df4019800a003c00c8b12803b0da4288837f02ba08aa00cc04f0032014c00e406f85de3f12029c007001e0acc2aa80050ca2380c03d89e71f6201e4596805300de413c7e283c50766077c24c84ae80f700140078e03000e271c32886690a2601ec195911d13bd01ee003800f000a380c159807980f627c200ec007001e00644e380050b1223d400e804f0ba61944159904f07fe077c0f382f305d617142f589f113be378c7618c4a809f001c0078019000a013c4de8a5503ca2bfc1508ae9049a2c3a027c019000e003c002804f1d460aca035c32b182d013e4d2832b1505006600e800f000e001400c8773137a29540f2803905cd006600e800f000e00141cc877306ca432401c912d05c2205400c403b89763e7a01bc0fb01190076002801d001e2c4a00ec01d006e00ec002800f000e01e45218c0303ce0d4c7cf806b1bf2013a03cc07906a6003c0028bbe80f30014003800f00c2079c7cf806b01e218c425d40618ca2285c4ef835308b60ffc02987df0bbe0f141e58a0b07720c6c318403b859e0d048d880890076043c0078007000a462c2e086e303aa11a45ed8ed105e63c2201dcf6b222d00de01d8061000e003c00288f5006e018e0f38a0480c300ec0028007001e1624007800511ea19441ff85eb000e01840f3832b00d63e7c5d580f1078a064c06c89e680c3003c003800513e2277c16b840f02ba28aa02fc0fb07dd00ee00780050076001c02a805f1486370c0f3806a80bf003c002803b12ca003c002865100aa0fec24d804503ce299c03580fb19d901160078005000e281201dc01d001e001401d80550ca2413c896806b05c23e7c3cb87df01e2188c31483c51322064c665805f0326332c1fe85b3212a0d9403080450b02018c8c28d5519161354068406197e2070c6884045853e38cc84a403b801e0e0c00380050606079c1778a43066e23bc3a386112132277c32883fd0b660ffc2e286c50fbe079c51a884b03d6099401d87d50c12160422a84590bce1ae403f81bb02ae061201dc1e7053e450451a8a2b04fa2e14511401d801e001400e8b57007605d4007800514aa001c4de803903ca194489683fb1f3e0584040403b801e001400e8007137a29540f289231afe0b9a00ec00f000a001c0ff90c9003a018201bc06b121a2cb419580fb11dd007600e800f000a00dc01c8005001e0e0c00390c906060114896904f02ea194403583fb05c23e7c01d81610aae156403c8d3901031f7c38f82a30c1609ec05c823080f30cdc4258a170e8e03dc1b34045801e001454b4037803a00140078383000e0c0c8648651007201ac01b904f07f605840228dc3206e36d40b94045954203ec483401d801e001400381ff003a2d5c4de8a550546079403c82cb008901e6002800f000e00744de8a5503ca2d5c5a481ff06060e0c19a840d0daa01e47d88509021e0b3c59d818f0a2617046ce8f0f031614aa03cca5503ca0a8c32889231afe2d9c7cf87d50e3e46b411840618596046c022c5c11e01)))) (q (q (ReplayFast.packedGroup 6 0x19ac1d7402b8b2a19540008359063e0cac4e085b5010e2dea00fc00115d62b2c1928327135a2c4c1b58b0b003e00ac2ca85b5161a154c018402b80022b2c1938b1306d62424584802b09de13a40178b0280570c2c58685530b2e00c2014c0010052000c16c8b8116ca27040158b77004a2de4328805d00660c545bd4033800213bc2748b71005f01c4011402d8616130426a8095004500ae000802900060b640168b808053000400182d900520c94502802b13f600b62788af3005e1a3a015c029064a000c01589ff004a351c40b868b0bc619bc4fe817902d900ae001800105b200a41928a050ce63eac00184ef09d227d4011865300e100a6000800305b200944f08c17181e0174608867315e630340128c0f0ca2000c4f0800100ba304401481df0cd6169438b9071182500a6000800305b2305c339866b110e098c65f90d90d822e5c38b81110c9643841889095004614341f682bc804b00040148b7f1622009401a8c14805300a465a800102ed00a6015802d193e3eb401186f1102a329c3288029182a00d4588845b177900b6653802d12c600a460a803500022c445bf82d506c219ac2788fad15e60c5434780230c7a32b42ca85bd0ace2a540f4805b116e11cc3de8c7b0bbe3e341b6402f8ce616f2016c00116fe00b40128c14805b13c4113402b80022dfc1b78bbc805300045bf8025804a0c7c5884025800600d45018c1500020c945bf4023804a008c582402580022dcc18f8c0917620dbc01289f706a600a44218c850caa3f440398c888053008c582802913ee00045b983231b16322a014c023160a0096000832116e5008e000800313ee00d4604832516e5007e32886551615006600c800b8002002a00cc32f00020c2200ac0011595002e5c08a0506422c4a003c001001100161bd871702dd000600080051145000600382df000200540058643050200d43dc820f1f82061c1f687c28017000400382df0cb6005484182e3007d00060038015000a002c00f8e43004a3f2400c80010055006600280070006002c00a801f1c8604547e480f10032008c015401f800e000c0128115001603c40178029000a006400a802d05c61c2c108803305a21704225801f027a32a2019c70b0422000c08a80f1000a1354073827508e2000c2258c751b9632a2017c015000e0094005870b0cf63eac10880050e9604547e484d5028618b41b2802f12ba31d46418379193100be6198c25018e3112016c03f000d00ae4c48d051a2a276c3268bf6803328ec000801880530014014802b0002008a015cd05189e338c03a8d22805327ac50e8a2d00ea2842012cfc3000d008e1988c3322aa309200fcf23045239f200cca1d012628ea00ac1b9000d002e01a8007800a0054003874b0045001e0038015000a3eb40114007802a001400c801f000e00540058005004600147d38fbf09aa057c1cc8365004a3264641819b07550096047850b16c1007e00a8005003200540058005003e008e0128ca8803f31343b985bc800f005400280190076001400a801f0052008c003402985f63eb46914007800a3eb42258db9000a001c1e791031a2a2fdc4c48ce308ea00aa011c01f002a09f427180ab0051007e00a8005004a008c0028015003219dc7df8fd509aa001400f803319f1007e1e7800718ea38744ae840b00962c1200ac01f000a005472b84b8802b007c00a802f09ca00b2017c043000a12dc0218005002a01247d8802f0002086c00582b507360d94653867f1b72193c5ea87f500722d0422d8be8807300e41c1826517aa330c7b387fd0a2e14642f385c30a7e2f543fd86c7008a182c45790168093010c00284b700860014000867f002a002c15a81ed009100be021800b000a013c01784b6809f00140218001002a0824052867f009336e41e79102808b115c32f868719861fd43fd87fd0a2e18bc36385c3033d010e0028ca91f5a005600280151cae007c25c403b8ee6002a018c667053100b600284b8802b0054016800a802b001465380051906001464c820d0a26001400a80390062328c63a84d7001d00ce5a0897d0066335a01cc45718c900c600585ff000a159c25c402d800a00b200ac00500160054016c5670e9612e200ac005194e0014005802d005e12e40028c83000a3264005802d005e01240cb8417000a001c3348c0f161622846518c750bc640e426b847300ea01dc40a80f701fa0bb400a402f811e175415a9022805b001400f84b9003e17fc0028c991906303c63a8d6900e9007e2b3800b800a00bc25b800b005a0a9c002802d005e002c00080af027a007a016c00b005a0b6c104820d00620f4a016c005005e002c016813d0296056a018c5010afd00be005874b004500b628084ed012d009609d89fc8017002c0028c98801700140058b0b0cbe2a3c1af80011ac631d4021854b1905002e0058023800a32a200fc14b220500664fe872b181d00560f187e88027194c32a8b02801f14e44078cea80173eb4002800b0bfe3264002800718ea320c0388c0e801700140058fbf0cee052c7ea80071b163e9c7d684d5189a1654007817507320d940098cd719f234840338a2d156611cc36283ff0f9617240404013800e004a007cfbf0cee00140a58fd5000e3eb426a800f19ae2d044be805f19f1004e36288150de2320a005c00b036a0e62005c0050732) (ReplayFast.packedGroup 6 0x14194821b1f4e002a002c005004e0cc40008b65006a0052002c001002a005c5b88013001e0034494803516ca196c01b800502b22ddc00e8b5a800b00d400086390c8a00144678faa802700540008017001e2dbc0178b711f4e0f2c7d68b7b084a008c2cd85530f6612d47b2849700262df200ac0070029005e3f78fd4800f0ba4003832b00020c845b24007800e005c00c4007800e00640148595001e000456580011f4e00bc5bd801b0ee6296a014c01909e2001c7d68595006e003c0118fa706422c242878b0d00522c3a00cc21b0032086c0008acb0652002a003c21b000e002c5a280398436000410b403780720c8401b8035160d00de01b803980022dd201bc325181500ce2f18760806313c400b402b8aa6166c053401b86be006a00bc68f001e16dc3e48fbf073210841ce80cd002d007e2cb80248037154c01e401985d20062009c6670ab5002600989fb001226b44e583530062008c32a821919fa012c4f040138062004c00d874b09a213c400f880709e21d2c28281911b3a016200fc0310f4205ea004c00f005600d400989cb003e453c019837b0011007e01a89e106a200bc01589f3003e077c01b89f480670ea40974009801233fa015c01b001a004a00fc01300360084012801f001b003432b401f93e6280400d8021004a00d44f0870b003e0afc7228fa713fd00862fe800e8027004c00089c0802700cc46e802b13f600844f08013003608641d3831f09aa09444d64033804600c67d6801a805700844f0801b0e962704015831f135900ae00d84f100260942010c01b004213c4010801b005613a4011402b93f6237401a89ad005627d407d88c080570084277801a804300d44d6801b1f7e270416a866b1f5a0c54347802313fe1654007802f0ee6008401c805a8027003c00980010065004e000801b13ea0cec01180130b6227fc01881ff1b1200bc46e89ad06c2077c4e082d500760c7c17b89e101e200ac3ab8dae8077154c39c84b3007311dc4fc4013806207fc00d89ad04be1dcc33b80128067270401889ad11ba077c1b080fb05aa0bdc2ef801b1f4e3eb44ff802308e6073c01740318002270401a800f11ba27841ae81df005e007c328866b006600c42e889f3006f36045004033806a278400d88dd06ba27d419d80231c2227e2018c03513c219441ae8a290d8a20242ec875d0c6600cc01883930c3500ce00d85950b621a82018c03513c2006c0de890913f5006e00d8035003226b2017c031005e2c2a018c00116f2000c01a89fd064a303a017c00116f2003c18f83210196303a016c59b148a216c08b402b89de053200dc01b140900a67c4913f0539005e3e48065002e01043ab814c804f00045c0401f86d6270200dc00105b1004e4f0831f1381002600780090c72004c2ca825f00162e045028035064a305a009c01b0026011c0b385b1004e0852009cd9d00ca033c7f8820a801f003c008c001008d003e0088035000200940098595001e2b2c00f8673062a13543358fad1faa2bcc0118b03161211cc289802b00521f843ee86891eca12c418386f0805700d40008d8b135a3eb4011867315e62c242898acb0cd62c2c10e9073161d00a630485dd161d007e008800f0026009401a800115962c342ca8b0b0bc600c43ee90ac801f003c7d68022801f00440078d8b062a13c4277801f0072195404c401f80022ddc19089fa801f009400880130caa00b416a802b001e00a40098595004a13c42778c7308e6007c64c402989e2326a007c02d0caa14bc00784ef194600a463b400f870613542ca8037001e13bc63a400f8bc640e440c86c702c6206c2e188170d1220543c680370a2619c416a865508e621e465e802f096214ec00780fd01f60e9409180c307a206fc2048764805700940198011002600b432a8035007600ac63b8fdf036e0c445dc402b8a5e1954015403b802600cc2978011004a00b432a8595006e00ec0158c748077009432a8fdf12ba0d8449340378ce240e42f1806d102d00ce0128013005a19c425080330022004c2ca8001004a16f401b8c9b0bc600ea01bc501061e01641228232806700940088013005a0c8401b89f50ace00ca01bc0250022004c01683210b2a00fc64d89ff0ace089c54881c512be00dc651403f804a004c01686710bc600440098595004a00ee89c88eb0d5500b62ca800116f600ec0168b78807733ac28d8b74805b178c2a9866d04fd004e008825f0cea008c32e868f09aa2d1401a8001004a40344848013005a2b2c5868b031612178c2398513207242bc40a83050fd2154c585403980022dc419089f48067000463a8c77016a2dc4543803103d210a2016c011006a4034009890904be19d40118b45004a00b463a8c7718e61104177804a805b00d480680131212097c33a8023168a00ae0148099193100a6239800101322ddc05b8c9b05aa007e2a9802e80230094014801f006600ac0088c0f19ea008c705803300022d944848c0d0642278433588850caa144c0168c0709ae11cc35f9095086e43b420585e50bce3b1a016c909181a01a40698c108023007c000831f16f2000400f831f006600ac4848b7706b219540168b7b0b2644b4008403380023d7c0008b650646305a015c595003e1954000802b16ca0c844f085b5181e304401887b300de369a018c5e30cd6125c0b6402f8bc6)) (q (ReplayFast.packedGroup 3 0x7c2f48b7c803f004472b831f0cce1aa400f890916ed007e008851319ea008a00ec0170006292402b87ab0fbe205400e8025003e00ca00ec0030022460c7d684f109aa008c0268b08802f001400b80091fa2003a00cc01f0035005e0088a73005e19442a9801704e22bac01583ff1f8a006c0f480090bbe007c0b28e5716ca0b5425982f7090e028c6034017805e29cc0018009098e00aa00ac01100423e9c01240138006002a006c6670bc6165c2a9849f0af9002e0028008800f2c3418f8c10800b003c0038035000a0ca41928c171f4e00e2003c005000e0c945758007000a002c0178773161e29240168b0c8017) (q (ReplayFast.packedGroup 2 0x160008015005e19440018c9b16f60044002800f0012392c7d6857917720c440114003801e004401786510cce002c002800900061dcc0e98e570bb21c5c7058a288017002c0178019003a005c1c1800304e2194400883fb063e296c72b800d00490066017801d002e004402b801b003220542ca831f1cae) (ReplayFast.packedGroup 0 0x4c008800500620054001800700022dea003c003000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35696 : (runProg 6 (evenMask 217) (s35696,get4 s35696 0) p35696).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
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
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h3 h28 h36 h46 h54 h63 h64 h76 h80 h83 h87 h93 h94 h100 h103 h109 h114 h117 h127 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u19 := (R u83 Z917 83)
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u83 (R u71 (R u65 Z126 65) 71) 83)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s35696 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3868,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z913 u114 114),(R (R (R Z5134 u36 36) u100 100) u117 117),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z1879,(R (R Z5582 u93 93) u117 117),Z1879,Z1879⟩,⟨Z2885,Z6380,Z2885,Z2885⟩⟩,⟨⟨Z271,(R Z4412 u93 93),Z271,Z271⟩,⟨Z1108,Z5244,Z1108,Z1108⟩,⟨(R u121 Z2119 121),(R (R Z5673 u36 36) u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u28 Z3080 28),Z6884,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R u76 Z467 76),(R Z4931 u114 114),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5352 u36 36) u100 100),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u126 Z2386 126),(R Z5802 u114 114),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,Z7520,Z3441,Z3441⟩⟩,⟨⟨Z664,Z5039,Z664,Z664⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R Z5452 u36 36) u100 100),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u83 Z2643 83),Z6056,(R u83 Z2643 83),(R u83 Z2643 83)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4060,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z983,Z5162,Z983,Z983⟩,⟨(R (R Z1945 u46 46) u54 54),Z5608,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2930 u128 128),Z6492,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4491 u36 36) u100 100) u114 114),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1193,Z5275,Z1193,Z1193⟩,⟨Z2189,(R (R Z5691 u36 36) u100 100),Z2189,Z2189⟩,⟨(R u63 Z3228 63),Z6918,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z493,Z4949,Z493,Z493⟩,⟨(R u28 Z1396 28),Z5371,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2423,(R Z5840 u114 114),Z2423,Z2423⟩,⟨Z3517,Z7726,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z716 7),(R Z5065 u109 109),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5514 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2675,Z6136,Z2675,Z2675⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4160 u109 109),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1009,(R Z5188 u117 117),Z1009,Z1009⟩,⟨(R u7 Z1984 7),(R Z5629 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2958 121),Z6596,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4636 u109 109) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1225,(R Z5307 u117 117),Z1225,Z1225⟩,⟨Z2230,(R Z5741 u114 114),Z2230,Z2230⟩,⟨Z3326,Z7054,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z574 76),(R Z4976 u93 93),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1458,(R Z5397 u114 114),Z1458,Z1458⟩,⟨Z2481,Z5898,Z2481,Z2481⟩,⟨Z3577,Z7813,Z3577,Z3577⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5090 u36 36) u100 100),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1704 65),(R Z5533 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2718 u100 100) u114 114),Z6226,(R (R Z2718 u100 100) u114 114),(R (R Z2718 u100 100) u114 114)⟩,Z3786⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4248,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z5222 u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2070,(R (R (R Z5655 u36 36) u100 100) u109 109),Z2070,Z2070⟩,⟨(R u57 Z3020 57),Z6672,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z421 65),Z4911,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1270 121),(R (R Z5334 u93 93) u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2271,(R Z5776 u114 114),Z2271,Z2271⟩,⟨Z3378,Z7292,Z3378,Z3378⟩⟩,⟨⟨Z618,(R (R (R Z4998 u36 36) u100 100) u117 117),Z618,Z618⟩,⟨(R u62 Z1519 62),(R (R Z5427 u93 93) u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R u121 Z2547 121),Z6000,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3632⟩,⟨⟨Z873,(R (R Z5115 u36 36) u100 100),Z873,Z873⟩,⟨Z1765,(R (R Z5559 u93 93) u109 109),Z1765,Z1765⟩,⟨Z2829,(R Z6296 u80 80),Z2829,Z2829⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3876,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u83 Z945 83),Z5145,(R u83 Z945 83),(R u83 Z945 83)⟩,⟨Z1894,(R (R Z5589 u36 36) u100 100),Z1894,Z1894⟩,⟨(R (R Z2900 u54 54) u64 64),Z6396,(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z290,Z4427,Z290,Z290⟩,⟨(R Z1123 u94 94),(R (R Z5249 u36 36) u100 100),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2151,(R (R Z5677 u36 36) u100 100),Z2151,Z2151⟩,⟨(R (R Z3119 u92 92) u128 128),Z6889,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨Z476,Z4937,Z476,Z476⟩,⟨(R u28 Z1351 28),(R (R Z5356 u36 36) u100 100),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u126 Z2393 126),Z5809,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3451,Z7559,Z3451,Z3451⟩⟩,⟨⟨(R Z678 u46 46),(R Z5045 u114 114),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨(R u28 Z1612 28),Z5479,(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R u83 Z2652 83),Z6080,(R u83 Z2652 83),(R u83 Z2652 83)⟩,Z3696⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z4096,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u28 Z987 28),(R Z5169 u109 109),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1954,(R Z5613 u117 117),Z1954,Z1954⟩,⟨(R u57 Z2945 57),Z6512,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4504 u36 36) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1200,Z5283,Z1200,Z1200⟩,⟨Z2200,(R (R (R Z5696 u36 36) u100 100) u114 114),Z2200,Z2200⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6944 u80 80),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),(R (R Z4954 u36 36) u100 100),(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u28 Z1403 28),Z5377,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R (R (R Z2451 u103 103) u109 109) u127 127),(R Z5848 u117 117),(R (R (R Z2451 u103 103) u109 109) u127 127),(R (R (R Z2451 u103 103) u109 109) u127 127)⟩,⟨Z3531,Z7774,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),(R Z5074 u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1674 1),(R Z5518 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2684,Z6168,Z2684,Z2684⟩,Z3756⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4180,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1023,(R (R Z5196 u36 36) u100 100),Z1023,Z1023⟩,⟨(R u7 Z1992 7),Z5635,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),Z6616,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4684 u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u87 87),Z5314,(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨Z2236,Z5750,Z2236,Z2236⟩,⟨Z3337,(R Z7080 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4982,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨(R Z1469 u61 61),Z5401,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R (R Z2503 u80 80) u128 128),Z5930,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3583,Z7834,Z3583,Z3583⟩⟩,⟨⟨Z811,(R Z5102 u93 93),Z811,Z811⟩,⟨Z1720,(R Z5540 u93 93),Z1720,Z1720⟩,⟨Z2738,Z6240,Z2738,Z2738⟩,Z3799⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4276,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1078,(R (R Z5227 u93 93) u109 109),Z1078,Z1078⟩,⟨(R (R Z2077 u100 100) u103 103),(R (R (R Z5659 u36 36) u100 100) u117 117),(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6694,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u65 Z428 65),Z4916,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1288,(R Z5338 u93 93),Z1288,Z1288⟩,⟨(R u76 Z2278 76),Z5781,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3386,Z7362,Z3386,Z3386⟩⟩,⟨⟨Z625,Z5010,Z625,Z625⟩,⟨(R u63 Z1557 63),(R Z5437 u114 114),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2576,Z6016,Z2576,Z2576⟩,Z3644⟩,⟨⟨Z882,Z5120,Z882,Z882⟩,⟨(R (R Z1790 u3 3) u36 36),(R (R Z5566 u93 93) u114 114),(R (R Z1790 u3 3) u36 36),(R (R Z1790 u3 3) u36 36)⟩,⟨(R u63 Z2836 63),(R Z6320 u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3880,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R u83 (R Z964 u67 67) 83) u87 87),(R Z5151 u114 114),(R (R u83 (R Z964 u67 67) 83) u87 87),(R (R u83 (R Z964 u67 67) 83) u87 87)⟩,⟨(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R Z5593 u36 36) u100 100),(R (R (R Z1921 u103 103) u109 109) u117 117),(R (R (R Z1921 u103 103) u109 109) u117 117)⟩,⟨Z2911,Z6460,Z2911,Z2911⟩⟩,⟨⟨Z294,Z4464,Z294,Z294⟩,⟨(R Z1128 u94 94),(R (R Z5253 u36 36) u100 100),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R Z2162 u46 46),(R (R (R Z5682 u36 36) u100 100) u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u62 Z3190 62),Z6894,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨(R u76 Z480 76),Z4941,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u83 Z1378 83),(R (R Z5360 u36 36) u100 100),(R u83 Z1378 83),(R u83 Z1378 83)⟩,⟨(R u63 Z2404 63),(R Z5821 u109 109),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3470,Z7566,Z3470,Z3470⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5052 u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨(R u28 Z1623 28),Z5501,(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨(R u83 Z2659 83),Z6096,(R u83 Z2659 83),(R u83 Z2659 83)⟩,Z3713⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4124,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z993 u19 19),(R Z5174 u117 117),(R Z993 u19 19),(R Z993 u19 19)⟩,⟨Z1969,Z5618,Z1969,Z1969⟩,⟨(R u121 Z2949 121),Z6528,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z334,Z4548,Z334,Z334⟩,⟨Z1207,(R Z5290 u109 109),Z1207,Z1207⟩,⟨Z2212,(R (R (R Z5702 u36 36) u100 100) u117 117),Z2212,Z2212⟩,⟨Z3318,Z6980,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z523 76),(R (R (R Z4967 u36 36) u93 93) u100 100),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u28 Z1412 28),Z5383,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2459,(R (R Z5858 u114 114) u117 117),Z2459,Z2459⟩,⟨Z3547,Z7790,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z746 71),Z5078,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1689 65),(R (R (R Z5523 u36 36) u93 93) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2697,Z6188,Z2697,Z2697⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4196,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1034,Z5201,Z1034,Z1034⟩,⟨(R u7 Z1997 7),(R Z5643 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6632,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4716 u117 117),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1233 u87 87),Z5325,(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2240,(R Z5761 u109 109),Z2240,Z2240⟩,⟨Z3352,Z7165,Z3352,Z3352⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),(R Z4987 u117 117),(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R u62 Z1504 62),Z5410,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2507,Z5960,Z2507,Z2507⟩,⟨Z3591,Z7849,Z3591,Z3591⟩⟩,⟨⟨(R u83 (R u65 Z840 65) 83),(R Z5106 u93 93),(R u83 (R u65 Z840 65) 83),(R u83 (R u65 Z840 65) 83)⟩,⟨(R Z1735 u36 36),(R Z5548 u93 93),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u126 Z2812 126),Z6264,(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z3806⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4308,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1087,(R Z5233 u93 93),Z1087,Z1087⟩,⟨Z2083,(R (R (R Z5664 u36 36) u100 100) u109 109),Z2083,Z2083⟩,⟨(R u57 Z3034 57),Z6712,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z440,Z4921,Z440,Z440⟩,⟨(R u28 Z1300 28),Z5343,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u76 Z2287 76),(R (R Z5790 u109 109) u114 114),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3413,(R Z7467 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z5019,(R (R Z650 u93 93) u109 109),(R (R Z650 u93 93) u109 109)⟩,⟨(R u63 Z1568 63),(R (R Z5444 u36 36) u100 100),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2586 u54 54),Z6028,(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3651⟩,⟨⟨Z891,Z5125,Z891,Z891⟩,⟨(R (R (R Z1814 u67 67) u100 100) u103 103),(R Z5570 u93 93),(R (R (R Z1814 u67 67) u100 100) u103 103),(R (R (R Z1814 u67 67) u100 100) u103 103)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R Z6340 u80 80),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R u83 (R Z969 u67 67) 83) u87 87),(R Z5157 u109 109),(R (R u83 (R Z969 u67 67) 83) u87 87),(R (R u83 (R Z969 u67 67) 83) u87 87)⟩,⟨Z1925,Z5599,Z1925,Z1925⟩,⟨(R Z2925 u128 128),Z6476,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z298,(R (R Z4480 u36 36) u100 100),Z298,Z298⟩,⟨(R u7 Z1143 7),Z5266,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2185,(R (R (R Z5687 u36 36) u100 100) u114 114),Z2185,Z2185⟩,⟨(R u126 Z3204 126),Z6898,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z484,Z4945,Z484,Z484⟩,⟨(R u83 Z1385 83),Z5366,(R u83 Z1385 83),(R u83 Z1385 83)⟩,⟨(R u63 Z2411 63),(R (R Z5832 u109 109) u117 117),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3475,Z7687,Z3475,Z3475⟩⟩,⟨⟨(R u7 Z707 7),Z5060,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R Z5510 u93 93),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2668,(R Z6112 u80 80),Z2668,Z2668⟩,Z3719⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4140,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u83 Z1002 83),(R Z5180 u114 114),(R u83 Z1002 83),(R u83 Z1002 83)⟩,⟨Z1974,Z5622,Z1974,Z1974⟩,⟨(R u121 Z2954 121),Z6580,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4596,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1221,(R (R Z5299 u114 114) u117 117),Z1221,Z1221⟩,⟨Z2222,(R Z5730 u109 109),Z2222,Z2222⟩,⟨Z3322,Z7032,Z3322,Z3322⟩⟩,⟨⟨Z531,(R (R Z4971 u93 93) u109 109),Z531,Z531⟩,⟨(R u28 (R Z1420 u12 12) 28),Z5387,(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z5869 u117 117),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3563,Z7796,Z3563,Z3563⟩⟩,⟨⟨(R Z754 u80 80),(R Z5084 u117 117),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨(R u65 Z1698 65),(R (R (R Z5527 u36 36) u93 93) u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2713 u100 100) u114 114),Z6208,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,Z3780⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u12 12) u36 36),Z4220,(R (R (R Z163 u3 3) u12 12) u36 36),(R (R (R Z163 u3 3) u12 12) u36 36)⟩,⟨Z1047,Z5209,Z1047,Z1047⟩,⟨Z2050,(R Z5648 u117 117),Z2050,Z2050⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6652,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4907 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1248 57),(R Z5330 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2245,Z5769,Z2245,Z2245⟩,⟨Z3359,Z7246,Z3359,Z3359⟩⟩,⟨⟨Z605,(R (R (R Z4994 u36 36) u100 100) u109 109),Z605,Z605⟩,⟨(R u62 Z1513 62),(R Z5418 u93 93),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨(R u57 Z2516 57),Z5976,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3610⟩,⟨⟨(R u83 (R u65 Z853 65) 83),(R Z5110 u93 93),(R u83 (R u65 Z853 65) 83),(R u83 (R u65 Z853 65) 83)⟩,⟨(R Z1760 u100 100),(R (R Z5553 u93 93) u114 114),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2825,Z6280,Z2825,Z2825⟩,Z3824⟩⟩,⟨⟨⟨Z267,(R (R Z4392 u93 93) u109 109),Z267,Z267⟩,⟨(R Z1101 u54 54),(R Z5239 u109 109),(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨(R u57 Z2097 57),(R (R (R Z5668 u36 36) u100 100) u117 117),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3058 121),Z6836,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z458,Z4927,Z458,Z458⟩,⟨Z1322,Z5347,Z1322,Z1322⟩,⟨Z2313,(R Z5796 u114 114),Z2313,Z2313⟩,⟨Z3425,(R Z7488 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z654,Z5027,Z654,Z654⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R (R Z5448 u36 36) u100 100) u114 114),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2625,Z6036,Z2625,Z2625⟩,Z3671⟩,⟨⟨Z902,(R (R (R Z5130 u36 36) u100 100) u109 109),Z902,Z902⟩,⟨Z1871,(R (R Z5577 u93 93) u117 117),Z1871,Z1871⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6356,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3873,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z914 u114 114),(R (R Z5135 u36 36) u100 100),(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z1885,(R Z5584 u93 93),Z1885,Z1885⟩,⟨Z2888,Z6384,Z2888,Z2888⟩⟩,⟨⟨Z287,(R Z4416 u93 93),Z287,Z287⟩,⟨Z1114,Z5245,Z1114,Z1114⟩,⟨(R u121 Z2123 121),(R (R (R Z5674 u36 36) u100 100) u114 114),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u28 Z3081 28),Z6885,(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨(R u76 Z469 76),Z4932,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1341,(R (R Z5353 u36 36) u100 100),Z1341,Z1341⟩,⟨(R u126 Z2388 126),(R Z5804 u114 114),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,Z7538,Z3443,Z3443⟩⟩,⟨⟨(R Z675 u46 46),Z5040,(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1606,(R Z5467 u114 114),Z1606,Z1606⟩,⟨Z2645,Z6060,Z2645,Z2645⟩,Z3691⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4076 u36 36) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z984 28),Z5163,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5610,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z6500,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4492 u36 36) u100 100) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1195,(R Z5277 u109 109),Z1195,Z1195⟩,⟨Z2194,(R (R (R Z5693 u36 36) u100 100) u114 114),Z2194,Z2194⟩,⟨(R u63 Z3229 63),Z6920,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z512,Z4950,Z512,Z512⟩,⟨(R u28 Z1398 28),Z5373,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2434,(R Z5841 u114 114),Z2434,Z2434⟩,⟨Z3519,Z7728,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z719 7),Z5066,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R (R Z5515 u93 93) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2677,Z6144,Z2677,Z2677⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4168 u114 114),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1012,Z5190,Z1012,Z1012⟩,⟨(R u7 Z1986 7),(R Z5630 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2959 121),Z6600,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4640 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1226,(R Z5308 u117 117),Z1226,Z1226⟩,⟨Z2232,Z5744,Z2232,Z2232⟩,⟨Z3328,Z7056,Z3328,Z3328⟩⟩,⟨⟨(R u76 Z576 76),(R Z4977 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1459,Z5398,Z1459,Z1459⟩,⟨Z2485,Z5906,Z2485,Z2485⟩,⟨Z3579,Z7816,Z3579,Z3579⟩⟩,⟨⟨(R Z781 u12 12),(R Z5094 u109 109),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1706,(R (R Z5534 u93 93) u109 109),Z1706,Z1706⟩,⟨Z2731,Z6228,Z2731,Z2731⟩,Z3787⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4260 u93 93),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z5223 u36 36) u93 93) u100 100),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2071,(R (R Z5656 u36 36) u100 100),Z2071,Z2071⟩,⟨(R u57 Z3021 57),Z6680,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4912,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1271 121),(R Z5335 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u76 Z2272 76),(R Z5777 u114 114),(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3382,(R Z7293 u80 80),Z3382,Z3382⟩⟩,⟨⟨Z620,(R (R Z4999 u36 36) u100 100),Z620,Z620⟩,⟨(R u62 Z1520 62),(R Z5429 u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u121 Z2548 121),Z6004,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3635⟩,⟨⟨Z875,Z5116,Z875,Z875⟩,⟨(R (R Z1787 u3 3) u36 36),(R (R (R Z5562 u93 93) u109 109) u117 117),(R (R Z1787 u3 3) u36 36),(R (R Z1787 u3 3) u36 36)⟩,⟨(R u63 Z2830 63),(R Z6304 u80 80),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3829⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3877,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u83 Z947 83),Z5146,(R u83 Z947 83),(R u83 Z947 83)⟩,⟨Z1895,(R (R (R Z5590 u36 36) u100 100) u109 109),Z1895,Z1895⟩,⟨(R (R Z2904 u54 54) u64 64),Z6400,(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z291,Z4443,Z291,Z291⟩,⟨(R Z1124 u94 94),(R (R (R Z5250 u36 36) u100 100) u109 109),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2157 u46 46),(R (R Z5678 u36 36) u100 100),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R Z3120 u92 92) u128 128),Z6890,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4938 u93 93),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1353,(R (R (R Z5357 u36 36) u100 100) u114 114),Z1353,Z1353⟩,⟨(R u126 Z2394 126),(R Z5812 u117 117),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3456,Z7560,Z3456,Z3456⟩⟩,⟨⟨Z683,(R Z5047 u117 117),Z683,Z683⟩,⟨Z1614,(R (R Z5484 u109 109) u117 117),Z1614,Z1614⟩,⟨(R u83 Z2655 83),Z6084,(R u83 Z2655 83),(R u83 Z2655 83)⟩,Z3707⟩⟩,⟨⟨⟨Z35,(R Z4100 u114 114),Z35,Z35⟩,⟨(R u28 Z988 28),(R Z5170 u109 109),(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z1957,Z5614,Z1957,Z1957⟩,⟨(R u57 Z2946 57),Z6516,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4508 u36 36) u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1203,(R Z5285 u109 109),Z1203,Z1203⟩,⟨Z2204,(R (R (R Z5698 u36 36) u100 100) u117 117),Z2204,Z2204⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),(R Z6945 u80 80),(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z518 u3 3) u12 12),Z4959,(R (R Z518 u3 3) u12 12),(R (R Z518 u3 3) u12 12)⟩,⟨(R u28 Z1405 28),Z5379,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R (R Z2452 u103 103) u127 127),Z5850,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,⟨Z3534,Z7775,Z3534,Z3534⟩⟩,⟨⟨(R u7 Z725 7),Z5075,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1675 1),(R Z5519 u93 93),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R Z2689 u36 36),Z6172,(R Z2689 u36 36),(R Z2689 u36 36)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4183,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1025,Z5198,Z1025,Z1025⟩,⟨(R u7 Z1993 7),Z5636,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),Z6620,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4688 u114 114),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1230 u87 87),(R (R Z5315 u36 36) u100 100),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨Z2237,(R Z5753 u109 109),Z2237,Z2237⟩,⟨Z3339,Z7093,Z3339,Z3339⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4983 u109 109),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R Z1470 u61 61),(R (R Z5404 u114 114) u117 117),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R (R Z2504 u80 80) u128 128),Z5942,(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3585,Z7838,Z3585,Z3585⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5103 u36 36) u93 93) u100 100),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1729,(R Z5542 u93 93),Z1729,Z1729⟩,⟨(R (R Z2740 u54 54) u61 61),Z6248,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3801⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4280,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5228 u93 93),Z1079,Z1079⟩,⟨(R (R Z2078 u100 100) u103 103),(R (R Z5660 u36 36) u100 100),(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6704,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4917 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1290 28),(R (R Z5340 u36 36) u100 100),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2280,(R Z5783 u117 117),Z2280,Z2280⟩,⟨Z3388,(R Z7409 u80 80),Z3388,Z3388⟩⟩,⟨⟨Z626,Z5014,Z626,Z626⟩,⟨(R u63 Z1560 63),(R Z5439 u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R Z2581 u54 54),Z6020,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3645⟩,⟨⟨Z884,(R Z5121 u114 114),Z884,Z884⟩,⟨(R Z1791 u3 3),(R Z5567 u93 93),(R Z1791 u3 3),(R Z1791 u3 3)⟩,⟨(R u63 Z2839 63),(R Z6324 u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3837⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),Z3881,(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R (R u83 (R Z966 u67 67) 83) u87 87),(R Z5153 u117 117),(R (R u83 (R Z966 u67 67) 83) u87 87),(R (R u83 (R Z966 u67 67) 83) u87 87)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R (R Z5594 u36 36) u100 100) u117 117),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨Z2914,Z6464,Z2914,Z2914⟩⟩,⟨⟨Z295,(R (R Z4472 u36 36) u100 100),Z295,Z295⟩,⟨(R u7 Z1132 7),(R (R (R Z5254 u36 36) u100 100) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2164,(R (R (R (R Z5683 u36 36) u100 100) u109 109) u117 117),Z2164,Z2164⟩,⟨(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),Z6895,(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u46 46) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u76 Z481 76),Z4942,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1379,(R (R Z5361 u36 36) u100 100),Z1379,Z1379⟩,⟨(R u63 Z2407 63),(R (R (R Z5824 u109 109) u114 114) u117 117),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3471,Z7641,Z3471,Z3471⟩⟩,⟨⟨(R Z703 u94 94),Z5054,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R Z1630 u64 64),(R Z5503 u117 117),(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2660,Z6100,Z2660,Z2660⟩,Z3715⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4128,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u83 Z997 83),Z5175,(R u83 Z997 83),(R u83 Z997 83)⟩,⟨Z1971,(R Z5619 u114 114),Z1971,Z1971⟩,⟨(R u121 Z2950 121),Z6532,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4556,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1208,(R Z5292 u114 114),Z1208,Z1208⟩,⟨Z2213,(R (R (R Z5703 u36 36) u100 100) u117 117),Z2213,Z2213⟩,⟨Z3319,Z6990,Z3319,Z3319⟩⟩,⟨⟨(R u76 Z525 76),(R Z4968 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u28 (R Z1415 u12 12) 28),(R Z5384 u114 114),(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨Z2461,(R Z5860 u114 114),Z2461,Z2461⟩,⟨Z3548,Z7791,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),(R Z5080 u109 109),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5524 u36 36) u93 93) u100 100) u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2699,Z6192,Z2699,Z2699⟩,Z3775⟩⟩,⟨⟨⟨Z87,(R Z4200 u93 93),Z87,Z87⟩,⟨Z1038,(R Z5202 u114 114),Z1038,Z1038⟩,⟨Z2030,Z5644,Z2030,Z2030⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6636,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R Z386 u80 80),Z4724,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨Z1235,(R Z5327 u93 93),Z1235,Z1235⟩,⟨Z2241,(R Z5763 u109 109),Z2241,Z2241⟩,⟨Z3353,Z7170,Z3353,Z3353⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z4989,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R u62 Z1507 62),(R Z5412 u117 117),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u57 Z2509 57),Z5964,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,Z7851,Z3593,Z3593⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5107 u93 93) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1743,(R Z5549 u93 93),Z1743,Z1743⟩,⟨(R u126 Z2813 126),Z6268,(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3809⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4324 u36 36) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1088,(R (R Z5235 u36 36) u100 100),Z1088,Z1088⟩,⟨(R u57 Z2086 57),(R (R Z5665 u36 36) u100 100),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3046 121),Z6713,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z446,(R Z4923 u93 93),Z446,Z446⟩,⟨(R u28 Z1302 28),(R Z5344 u109 109),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2289 u100 100),(R Z5791 u109 109),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨Z3415,(R Z7477 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z5023 u114 114),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R u63 Z1569 63),(R (R Z5445 u36 36) u100 100),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨Z2613,Z6029,Z2613,Z2613⟩,Z3661⟩,⟨⟨Z892,(R (R Z5127 u36 36) u100 100),Z892,Z892⟩,⟨(R (R Z1815 u67 67) u100 100),(R (R (R Z5573 u93 93) u114 114) u117 117),(R (R Z1815 u67 67) u100 100),(R (R Z1815 u67 67) u100 100)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),(R Z6342 u80 80),(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z970,Z5158,Z970,Z970⟩,⟨Z1928,Z5603,Z1928,Z1928⟩,⟨(R Z2926 u128 128),Z6484,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4484 u36 36) u100 100) u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1145 7),(R Z5271 u114 114),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2186,(R (R Z5688 u36 36) u100 100),Z2186,Z2186⟩,⟨(R u126 Z3205 126),Z6899,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z485,(R Z4946 u114 114),Z485,Z485⟩,⟨(R u83 Z1387 83),(R Z5367 u114 114),(R u83 Z1387 83),(R u83 Z1387 83)⟩,⟨(R u63 Z2413 63),(R (R Z5833 u109 109) u117 117),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3488,Z7710,Z3488,Z3488⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5061 u36 36) u100 100),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5511 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2670,Z6116,Z2670,Z2670⟩,Z3722⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4143 u36 36) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u83 Z1003 83),(R Z5181 u114 114),(R u83 Z1003 83),(R u83 Z1003 83)⟩,⟨Z1975,Z5623,Z1975,Z1975⟩,⟨(R u121 Z2955 121),Z6584,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4600 u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1222,(R Z5301 u114 114),Z1222,Z1222⟩,⟨Z2223,Z5736,Z2223,Z2223⟩,⟨Z3323,Z7034,Z3323,Z3323⟩⟩,⟨⟨Z535,(R Z4972 u93 93),Z535,Z535⟩,⟨Z1449,Z5388,Z1449,Z1449⟩,⟨(R (R Z2477 u46 46) u64 64),Z5874,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3566,Z7808,Z3566,Z3566⟩⟩,⟨⟨Z762,Z5085,Z762,Z762⟩,⟨(R u65 Z1700 65),(R (R (R (R Z5528 u36 36) u93 93) u100 100) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2714 u114 114),Z6212,(R Z2714 u114 114),(R Z2714 u114 114)⟩,Z3782⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u36 36),(R Z4224 u109 109),(R (R Z164 u3 3) u36 36),(R (R Z164 u3 3) u36 36)⟩,⟨Z1049,(R (R Z5210 u36 36) u100 100),Z1049,Z1049⟩,⟨(R Z2052 u36 36),Z5650,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6656,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4908,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1253 57),(R Z5331 u93 93),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2248,Z5771,Z2248,Z2248⟩,⟨Z3372,Z7264,Z3372,Z3372⟩⟩,⟨⟨Z606,(R (R Z4995 u36 36) u100 100),Z606,Z606⟩,⟨(R u62 Z1515 62),(R (R (R Z5419 u36 36) u93 93) u100 100),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u57 Z2518 57),Z5984,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3613⟩,⟨⟨(R u65 Z854 65),(R (R Z5111 u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1761 u100 100) u114 114),(R (R Z5555 u93 93) u117 117),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2826,Z6284,Z2826,Z2826⟩,Z3825⟩⟩,⟨⟨⟨Z268,(R Z4396 u93 93),Z268,Z268⟩,⟨(R Z1102 u54 54),Z5240,(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨(R u57 Z2099 57),(R (R Z5669 u36 36) u100 100),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3059 121),Z6855,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z459,Z4928,Z459,Z459⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z5348 u117 117),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5797,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3427,Z7506,Z3427,Z3427⟩⟩,⟨⟨Z655,(R (R Z5032 u109 109) u117 117),Z655,Z655⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R Z5449 u36 36) u100 100),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2634,Z6040,Z2634,Z2634⟩,Z3672⟩,⟨⟨Z904,(R (R Z5131 u36 36) u100 100),Z904,Z904⟩,⟨Z1873,(R Z5578 u93 93),Z1873,Z1873⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6360,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3874,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z915 u114 114),(R (R Z5136 u36 36) u100 100),(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z1888,(R (R Z5587 u36 36) u100 100),Z1888,Z1888⟩,⟨Z2897,Z6392,Z2897,Z2897⟩⟩,⟨⟨Z288,(R (R Z4423 u36 36) u100 100),Z288,Z288⟩,⟨Z1115,(R (R Z5247 u36 36) u100 100),Z1115,Z1115⟩,⟨(R u121 Z2125 121),(R (R Z5675 u36 36) u100 100),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u28 Z3091 28),(R Z6886 u80 80),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4933 u117 117),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 Z1344 28),(R (R Z5354 u36 36) u100 100),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u126 Z2390 126),(R Z5805 u114 114),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,Z7544,Z3445,Z3445⟩⟩,⟨⟨(R Z676 u46 46),(R Z5042 u114 114),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R u28 Z1607 28),(R Z5469 u117 117),(R u28 Z1607 28),(R u28 Z1607 28)⟩,⟨(R u83 Z2646 83),Z6068,(R u83 Z2646 83),(R u83 Z2646 83)⟩,Z3692⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4083,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u28 Z985 28),(R (R Z5166 u109 109) u114 114),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5611 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),Z6504,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4496 u36 36) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1196,Z5278,Z1196,Z1196⟩,⟨Z2196,(R (R (R (R Z5694 u36 36) u100 100) u114 114) u117 117),Z2196,Z2196⟩,⟨(R u63 Z3230 63),(R Z6932 u80 80),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨(R (R Z514 u3 3) u12 12),(R Z4952 u93 93),(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R u28 Z1399 28),Z5375,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R (R (R Z2448 u103 103) u109 109) u127 127),Z5844,(R (R (R Z2448 u103 103) u109 109) u127 127),(R (R (R Z2448 u103 103) u109 109) u127 127)⟩,⟨Z3521,Z7731,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z720 7),Z5071,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1669 1),(R Z5516 u93 93),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨Z2679,Z6148,Z2679,Z2679⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4176 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1015,(R Z5194 u93 93),Z1015,Z1015⟩,⟨(R u7 Z1987 7),(R Z5632 u114 114),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2960 121),Z6604,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4644 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1227,Z5310,Z1227,Z1227⟩,⟨Z2233,Z5745,Z2233,Z2233⟩,⟨Z3331,(R Z7068 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u76 Z581 76),(R (R Z4979 u36 36) u100 100),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1461,(R Z5399 u117 117),Z1461,Z1461⟩,⟨Z2491,Z5910,Z2491,Z2491⟩,⟨Z3581,Z7817,Z3581,Z3581⟩⟩,⟨⟨(R Z783 u12 12),(R Z5098 u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1712,(R (R Z5538 u93 93) u117 117),Z1712,Z1712⟩,⟨Z2732,Z6232,Z2732,Z2732⟩,Z3789⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z4264,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨Z1076,(R Z5225 u93 93),Z1076,Z1076⟩,⟨Z2072,(R (R (R Z5657 u36 36) u100 100) u114 114),Z2072,Z2072⟩,⟨(R u57 Z3022 57),Z6684,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4914,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1276 121),(R (R Z5336 u93 93) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2274,(R Z5779 u117 117),Z2274,Z2274⟩,⟨Z3384,(R Z7295 u80 80),Z3384,Z3384⟩⟩,⟨⟨Z621,(R (R Z5000 u36 36) u100 100),Z621,Z621⟩,⟨Z1553,(R (R Z5431 u36 36) u100 100),Z1553,Z1553⟩,⟨(R (R Z2556 u114 114) u117 117),Z6008,(R (R Z2556 u114 114) u117 117),(R (R Z2556 u114 114) u117 117)⟩,Z3637⟩,⟨⟨Z877,Z5117,Z877,Z877⟩,⟨(R (R Z1788 u3 3) u36 36),(R (R Z5563 u93 93) u109 109),(R (R Z1788 u3 3) u36 36),(R (R Z1788 u3 3) u36 36)⟩,⟨(R u63 Z2833 63),(R Z6308 u80 80),(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3878,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u83 Z952 83),Z5148,(R u83 Z952 83),(R u83 Z952 83)⟩,⟨Z1897,(R (R Z5591 u36 36) u100 100),Z1897,Z1897⟩,⟨Z2907,Z6452,Z2907,Z2907⟩⟩,⟨⟨Z292,(R Z4448 u114 114),Z292,Z292⟩,⟨(R Z1126 u94 94),(R (R Z5251 u36 36) u100 100),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2159 u46 46),(R (R (R Z5680 u36 36) u100 100) u109 109),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3121 u92 92),Z6892,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u76 Z478 76),Z4939,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1360,(R (R Z5358 u36 36) u100 100),Z1360,Z1360⟩,⟨Z2401,(R Z5818 u109 109),Z2401,Z2401⟩,⟨Z3458,Z7562,Z3458,Z3458⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),Z5048,(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u28 Z1617 28),(R Z5490 u117 117),(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u83 Z2657 83),Z6088,(R u83 Z2657 83),(R u83 Z2657 83)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4112,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z989,(R Z5172 u114 114),Z989,Z989⟩,⟨Z1962,Z5615,Z1962,Z1962⟩,⟨(R u57 Z2947 57),Z6524,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4524 u109 109),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1205,(R Z5287 u109 109),Z1205,Z1205⟩,⟨Z2207,(R (R Z5699 u36 36) u100 100),Z2207,Z2207⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6954,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z519 u3 3),Z4961,(R Z519 u3 3),(R Z519 u3 3)⟩,⟨(R u28 Z1407 28),Z5380,(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R (R (R Z2453 u103 103) u109 109) u127 127),(R Z5854 u114 114),(R (R (R Z2453 u103 103) u109 109) u127 127),(R (R (R Z2453 u103 103) u109 109) u127 127)⟩,⟨Z3545,Z7781,Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5076 u36 36) u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1677 1),(R (R (R Z5521 u36 36) u93 93) u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2691 u36 36),(R Z6176 u80 80),(R Z2691 u36 36),(R Z2691 u36 36)⟩,Z3760⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4184,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1027,Z5199,Z1027,Z1027⟩,⟨(R u7 Z1995 7),(R (R Z5639 u114 114) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2964 121),Z6622,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4704,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1231 u87 87),Z5322,(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨Z2238,Z5754,Z2238,Z2238⟩,⟨Z3341,Z7126,Z3341,Z3341⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),(R Z4985 u114 114),(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R Z1471 u61 61),(R Z5405 u114 114),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R (R Z2505 u80 80) u128 128),Z5950,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3586,Z7846,Z3586,Z3586⟩⟩,⟨⟨(R u1 Z828 1),(R Z5104 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1732,(R (R Z5545 u93 93) u114 114),Z1732,Z1732⟩,⟨(R (R Z2741 u54 54) u61 61),Z6252,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3803⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4288,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1081,(R (R Z5229 u93 93) u114 114),Z1081,Z1081⟩,⟨(R (R Z2079 u100 100) u103 103),(R (R Z5661 u36 36) u100 100),(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨(R u57 Z3032 57),Z6708,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4918,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1291 28),Z5341,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u76 Z2281 76),(R Z5784 u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3390,(R Z7410 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R Z646 u93 93),Z5016,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u63 Z1563 63),Z5441,(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R Z2582 u54 54),Z6022,(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3647⟩,⟨⟨Z885,(R Z5123 u117 117),Z885,Z885⟩,⟨Z1805,(R (R Z5568 u93 93) u117 117),Z1805,Z1805⟩,⟨(R u63 Z2840 63),(R Z6328 u80 80),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u83 (R Z967 u67 67) 83),Z5154,(R u83 (R Z967 u67 67) 83),(R u83 (R Z967 u67 67) 83)⟩,⟨(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R Z5595 u36 36) u100 100),(R (R (R Z1923 u103 103) u109 109) u117 117),(R (R (R Z1923 u103 103) u109 109) u117 117)⟩,⟨Z2920,Z6468,Z2920,Z2920⟩⟩,⟨⟨Z296,(R (R Z4475 u36 36) u100 100),Z296,Z296⟩,⟨(R u7 Z1137 7),(R (R Z5255 u36 36) u100 100),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2177,(R (R (R Z5684 u36 36) u100 100) u109 109),Z2177,Z2177⟩,⟨(R u126 Z3197 126),Z6896,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u76 Z482 76),Z4943,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u83 Z1381 83),Z5363,(R u83 Z1381 83),(R u83 Z1381 83)⟩,⟨Z2408,(R (R Z5826 u109 109) u114 114),Z2408,Z2408⟩,⟨Z3472,Z7659,Z3472,Z3472⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),Z5057,(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R Z5504 u117 117),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2666,Z6104,Z2666,Z2666⟩,Z3716⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4136 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u83 Z999 83),Z5176,(R u83 Z999 83),(R u83 Z999 83)⟩,⟨Z1972,Z5620,Z1972,Z1972⟩,⟨(R u121 Z2951 121),Z6572,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4564,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1219,(R Z5294 u117 117),Z1219,Z1219⟩,⟨Z2217,(R (R Z5705 u36 36) u100 100),Z2217,Z2217⟩,⟨Z3320,Z7025,Z3320,Z3320⟩⟩,⟨⟨(R u76 Z526 76),(R Z4969 u93 93),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u28 (R Z1417 u12 12) 28),Z5385,(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨Z2463,(R Z5864 u117 117),Z2463,Z2463⟩,⟨Z3550,Z7792,Z3550,Z3550⟩⟩,⟨⟨(R u71 Z749 71),Z5081,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R (R (R Z5525 u36 36) u93 93) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2701,Z6200,Z2701,Z2701⟩,Z3776⟩⟩,⟨⟨⟨Z141,Z4204,Z141,Z141⟩,⟨Z1044,Z5206,Z1044,Z1044⟩,⟨Z2038,Z5645,Z2038,Z2038⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6644,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z387,Z4904,Z387,Z387⟩,⟨(R u57 Z1239 57),(R (R (R Z5328 u36 36) u93 93) u100 100),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2242,(R Z5766 u109 109),Z2242,Z2242⟩,⟨Z3355,Z7172,Z3355,Z3355⟩⟩,⟨⟨Z599,(R (R Z4992 u36 36) u100 100),Z599,Z599⟩,⟨(R u62 Z1509 62),(R Z5413 u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u57 Z2512 57),Z5968,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3596,Z7852,Z3596,Z3596⟩⟩,⟨⟨(R u83 (R u65 Z849 65) 83),(R Z5108 u93 93),(R u83 (R u65 Z849 65) 83),(R u83 (R u65 Z849 65) 83)⟩,⟨Z1756,(R (R Z5551 u93 93) u109 109),Z1756,Z1756⟩,⟨(R u126 Z2818 126),Z6272,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3820⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4348 u114 114),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R Z1098 u54 54),Z5237,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u57 Z2089 57),(R (R (R Z5666 u36 36) u100 100) u114 114),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z3047 121),Z6803,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z447,Z4924,Z447,Z447⟩,⟨Z1305,Z5345,Z1305,Z1305⟩,⟨Z2306,(R (R Z5792 u109 109) u117 117),Z2306,Z2306⟩,⟨Z3422,(R Z7481 u80 80),Z3422,Z3422⟩⟩,⟨⟨Z652,Z5024,Z652,Z652⟩,⟨Z1574,(R (R (R Z5446 u36 36) u100 100) u109 109),Z1574,Z1574⟩,⟨Z2616,Z6030,Z2616,Z2616⟩,Z3663⟩,⟨⟨Z895,(R (R Z5128 u36 36) u100 100),Z895,Z895⟩,⟨(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R Z5574 u93 93) u114 114),(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R (R Z1816 u67 67) u100 100) u103 103)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),(R Z6344 u80 80),(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3886,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u28 Z981 28),(R Z5159 u114 114),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1931,Z5605,Z1931,Z1931⟩,⟨(R Z2928 u128 128),Z6488,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4487 u36 36) u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1149 7),Z5272,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2187,(R (R (R Z5689 u36 36) u100 100) u117 117),Z2187,Z2187⟩,⟨(R u126 Z3207 126),Z6900,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z486,Z4947,Z486,Z486⟩,⟨(R Z1390 u92 92),Z5368,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u63 Z2418 63),(R Z5835 u109 109),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3489,Z7718,Z3489,Z3489⟩⟩,⟨⟨(R u7 Z713 7),Z5063,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5512 u93 93),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2671,Z6124,Z2671,Z2671⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4144 u36 36) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u83 Z1006 83),Z5184,(R u83 Z1006 83),(R u83 Z1006 83)⟩,⟨Z1976,(R Z5625 u109 109),Z1976,Z1976⟩,⟨(R u121 Z2956 121),Z6588,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4616,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1223,(R Z5303 u117 117),Z1223,Z1223⟩,⟨Z2224,(R Z5738 u114 114),Z2224,Z2224⟩,⟨Z3324,Z7036,Z3324,Z3324⟩⟩,⟨⟨Z538,(R (R Z4973 u93 93) u114 114),Z538,Z538⟩,⟨Z1450,(R Z5390 u109 109),Z1450,Z1450⟩,⟨(R (R Z2478 u46 46) u64 64),Z5878,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3568,Z7810,Z3568,Z3568⟩⟩,⟨⟨Z774,Z5086,Z774,Z774⟩,⟨(R u65 Z1701 65),(R (R (R Z5529 u36 36) u93 93) u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2715 u100 100) u114 114),Z6216,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,Z3783⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u36 36),(R Z4240 u117 117),(R (R (R Z165 u3 3) u12 12) u36 36),(R (R (R Z165 u3 3) u12 12) u36 36)⟩,⟨(R (R Z1072 u87 87) u117 117),(R Z5218 u117 117),(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R Z2053 u36 36),(R (R Z5653 u36 36) u100 100),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z3018,Z6664,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4909 u36 36) u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1254 57),(R (R Z5332 u93 93) u109 109),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2254,Z5772,Z2254,Z2254⟩,⟨Z3373,Z7270,Z3373,Z3373⟩⟩,⟨⟨Z609,(R (R (R Z4996 u36 36) u100 100) u114 114),Z609,Z609⟩,⟨(R u62 Z1516 62),(R (R Z5423 u93 93) u109 109),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u57 Z2521 57),Z5988,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3615⟩,⟨⟨(R u65 Z856 65),(R Z5112 u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5556 u93 93),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R u63 Z2827 63),Z6288,(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3826⟩⟩,⟨⟨⟨Z269,(R (R Z4400 u93 93) u114 114),Z269,Z269⟩,⟨Z1103,(R Z5241 u114 114),Z1103,Z1103⟩,⟨(R u121 Z2112 121),(R (R Z5670 u36 36) u100 100),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z3060 121),Z6879,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z460,(R Z4929 u109 109),Z460,Z460⟩,⟨(R (R Z1337 u92 92) u94 94),Z5349,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5798 u117 117),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3428,Z7510,Z3428,Z3428⟩⟩,⟨⟨Z657,(R Z5036 u114 114),Z657,Z657⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z5450 u36 36) u100 100) u117 117),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2635 u19 19),(R Z6044 u80 80),(R Z2635 u19 19),(R Z2635 u19 19)⟩,Z3675⟩,⟨⟨Z907,(R (R (R Z5132 u36 36) u100 100) u114 114),Z907,Z907⟩,⟨Z1874,(R Z5579 u93 93),Z1874,Z1874⟩,⟨Z2878,Z6368,Z2878,Z2878⟩,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3875,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z916 u114 114),Z5141,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z1893,(R (R Z5588 u36 36) u100 100),Z1893,Z1893⟩,⟨(R (R Z2899 u54 54) u64 64),Z6394,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z289,(R (R Z4424 u36 36) u100 100),Z289,Z289⟩,⟨Z1118,(R (R Z5248 u36 36) u100 100),Z1118,Z1118⟩,⟨Z2145,(R (R (R Z5676 u36 36) u100 100) u117 117),Z2145,Z2145⟩,⟨(R Z3092 u64 64),Z6887,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨Z472,Z4935,Z472,Z472⟩,⟨(R u28 Z1347 28),(R (R (R Z5355 u36 36) u100 100) u109 109),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R u126 Z2391 126),Z5808,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,Z7555,Z3446,Z3446⟩⟩,⟨⟨(R Z677 u46 46),(R Z5044 u114 114),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R u28 Z1611 28),(R Z5477 u117 117),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R u83 Z2649 83),Z6076,(R u83 Z2649 83),(R u83 Z2649 83)⟩,Z3694⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4092 u109 109),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z986,(R (R Z5168 u109 109) u117 117),Z986,Z986⟩,⟨Z1951,Z5612,Z1951,Z1951⟩,⟨(R u57 Z2941 57),Z6508,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 (R Z317 u3 3) 7),(R (R (R Z4500 u36 36) u100 100) u117 117),(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1197,(R Z5281 u117 117),Z1197,Z1197⟩,⟨Z2198,(R (R (R Z5695 u36 36) u100 100) u114 114),Z2198,Z2198⟩,⟨(R u63 Z3231 63),(R Z6934 u80 80),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R (R Z515 u3 3) u12 12),Z4953,(R (R Z515 u3 3) u12 12),(R (R Z515 u3 3) u12 12)⟩,⟨(R u28 Z1401 28),(R Z5376 u114 114),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R (R Z2449 u103 103) u109 109),Z5845,(R (R Z2449 u103 103) u109 109),(R (R Z2449 u103 103) u109 109)⟩,⟨Z3524,Z7732,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z722 7),Z5073,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),(R (R Z5517 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2681,Z6160,Z2681,Z2681⟩,Z3754⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4179,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1022 u92 92),Z5195,(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨(R u7 Z1990 7),(R Z5634 u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),Z6612,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4668,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1228,(R Z5313 u93 93),Z1228,Z1228⟩,⟨Z2235,(R Z5748 u117 117),Z2235,Z2235⟩,⟨Z3335,(R Z7070 u80 80),Z3335,Z3335⟩⟩,⟨⟨(R u76 Z587 76),Z4981,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1464,Z5400,Z1464,Z1464⟩,⟨(R Z2501 u128 128),Z5918,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3582,Z7828,Z3582,Z3582⟩⟩,⟨⟨(R Z784 u12 12),Z5100,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1717,(R Z5539 u93 93),Z1717,Z1717⟩,⟨Z2735,(R Z6236 u80 80),Z2735,Z2735⟩,Z3795⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4268 u36 36) u100 100),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R Z5226 u93 93),Z1077,Z1077⟩,⟨Z2076,(R (R Z5658 u36 36) u100 100),Z2076,Z2076⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6688,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4915 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1277 121),(R Z5337 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u76 Z2275 76),Z5780,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3385,Z7308,Z3385,Z3385⟩⟩,⟨⟨Z623,(R Z5008 u117 117),Z623,Z623⟩,⟨Z1554,(R Z5435 u109 109),Z1554,Z1554⟩,⟨Z2563,Z6012,Z2563,Z2563⟩,Z3642⟩,⟨⟨Z879,Z5118,Z879,Z879⟩,⟨(R (R Z1789 u3 3) u36 36),(R (R Z5564 u93 93) u109 109),(R (R Z1789 u3 3) u36 36),(R (R Z1789 u3 3) u36 36)⟩,⟨(R u63 Z2834 63),(R Z6316 u80 80),(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3879,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u83 Z958 83),Z5150,(R u83 Z958 83),(R u83 Z958 83)⟩,⟨(R (R Z1919 u103 103) u109 109),(R (R (R Z5592 u36 36) u100 100) u114 114),(R (R Z1919 u103 103) u109 109),(R (R Z1919 u103 103) u109 109)⟩,⟨Z2910,Z6457,Z2910,Z2910⟩⟩,⟨⟨Z293,(R Z4456 u117 117),Z293,Z293⟩,⟨(R Z1127 u94 94),(R (R (R Z5252 u36 36) u100 100) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R Z2161 u46 46),(R (R (R (R Z5681 u36 36) u100 100) u109 109) u114 114),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R (R Z3123 u92 92) u128 128),Z6893,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z4940 u36 36) u100 100),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1367 u19 19),(R (R (R Z5359 u36 36) u100 100) u117 117),(R Z1367 u19 19),(R Z1367 u19 19)⟩,⟨Z2402,(R (R Z5819 u109 109) u117 117),Z2402,Z2402⟩,⟨Z3469,Z7564,Z3469,Z3469⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),Z5049,(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u28 Z1618 28),(R (R Z5495 u114 114) u117 117),(R u28 Z1618 28),(R u28 Z1618 28)⟩,⟨(R u83 Z2658 83),Z6092,(R u83 Z2658 83),(R u83 Z2658 83)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4116,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u28 Z990 28),Z5173,(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z1963,(R Z5617 u109 109),Z1963,Z1963⟩,⟨(R (R u57 Z2948 57) u61 61),Z6526,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R (R (R u71 (R Z333 u67 67) 71) u87 87) u103 103),(R Z4531 u114 114),(R (R (R u71 (R Z333 u67 67) 71) u87 87) u103 103),(R (R (R u71 (R Z333 u67 67) 71) u87 87) u103 103)⟩,⟨Z1206,(R (R Z5288 u109 109) u117 117),Z1206,Z1206⟩,⟨Z2210,(R (R Z5700 u36 36) u100 100),Z2210,Z2210⟩,⟨Z3317,Z6957,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z522 76),(R Z4966 u93 93),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u28 Z1409 28),(R Z5382 u109 109),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2454,(R Z5855 u114 114),Z2454,Z2454⟩,⟨Z3546,Z7789,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),Z5077,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1678 1),(R (R (R Z5522 u36 36) u93 93) u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2692 u36 36),Z6180,(R Z2692 u36 36),(R Z2692 u36 36)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4192,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1032,(R Z5200 u109 109),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z5641 u114 114),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6628,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4712 u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1232 u87 87),(R Z5323 u117 117),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨Z2239,Z5759,Z2239,Z2239⟩,⟨Z3351,Z7158,Z3351,Z3351⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),Z4986,(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R Z1472 u61 61),(R Z5408 u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R (R Z2506 u80 80) u128 128),Z5956,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3589,Z7848,Z3589,Z3589⟩⟩,⟨⟨(R u1 Z830 1),(R Z5105 u93 93),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R Z1734 u36 36),(R Z5546 u93 93),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6260,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3805⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4292 u114 114),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1082,(R (R Z5231 u93 93) u117 117),Z1082,Z1082⟩,⟨(R (R Z2081 u100 100) u103 103),(R (R Z5663 u36 36) u100 100),(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨(R u57 Z3033 57),Z6709,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z436,Z4919,Z436,Z436⟩,⟨(R u28 Z1299 28),Z5342,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u76 Z2284 76),Z5786,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3412,(R Z7442 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z5018,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R u63 Z1566 63),(R (R Z5443 u36 36) u100 100),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2585 u54 54),Z6024,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3649⟩,⟨⟨Z887,Z5124,Z887,Z887⟩,⟨(R (R (R Z1813 u67 67) u100 100) u103 103),(R Z5569 u93 93),(R (R (R Z1813 u67 67) u100 100) u103 103),(R (R (R Z1813 u67 67) u100 100) u103 103)⟩,⟨Z2848,(R Z6332 u80 80),Z2848,Z2848⟩,Z3841⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R u83 (R Z968 u67 67) 83) u87 87),Z5155,(R (R u83 (R Z968 u67 67) 83) u87 87),(R (R u83 (R Z968 u67 67) 83) u87 87)⟩,⟨Z1924,(R (R Z5596 u36 36) u100 100),Z1924,Z1924⟩,⟨Z2923,Z6472,Z2923,Z2923⟩⟩,⟨⟨Z297,(R (R Z4476 u36 36) u100 100),Z297,Z297⟩,⟨(R u7 Z1139 7),(R (R Z5256 u36 36) u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2183,(R (R (R Z5685 u36 36) u100 100) u109 109),Z2183,Z2183⟩,⟨(R u126 Z3198 126),Z6897,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z483,(R Z4944 u109 109),Z483,Z483⟩,⟨(R u83 Z1384 83),Z5364,(R u83 Z1384 83),(R u83 Z1384 83)⟩,⟨(R u63 Z2409 63),(R Z5829 u109 109),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3473,Z7680,Z3473,Z3473⟩⟩,⟨⟨Z705,(R Z5059 u93 93),Z705,Z705⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z5509 u36 36) u93 93) u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2667,Z6108,Z2667,Z2667⟩,Z3718⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4139,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u83 Z1000 83),(R Z5178 u114 114),(R u83 Z1000 83),(R u83 Z1000 83)⟩,⟨Z1973,(R Z5621 u117 117),Z1973,Z1973⟩,⟨(R u121 Z2953 121),Z6576,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4595,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1220,Z5296,Z1220,Z1220⟩,⟨Z2220,Z5723,Z2220,Z2220⟩,⟨Z3321,Z7029,Z3321,Z3321⟩⟩,⟨⟨(R u76 Z529 76),(R Z4970 u93 93),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R Z5386 u117 117),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2472,Z5866,Z2472,Z2472⟩,⟨Z3551,Z7795,Z3551,Z3551⟩⟩,⟨⟨(R u71 Z751 71),Z5083,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5526 u36 36) u93 93) u100 100) u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2710,Z6204,Z2710,Z2710⟩,Z3778⟩⟩,⟨⟨⟨(R (R Z162 u3 3) u12 12),(R (R Z4208 u36 36) u100 100),(R (R Z162 u3 3) u12 12),(R (R Z162 u3 3) u12 12)⟩,⟨Z1046,(R Z5208 u93 93),Z1046,Z1046⟩,⟨Z2044,(R Z5647 u117 117),Z2044,Z2044⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6648,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4905,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5329 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2243,(R Z5768 u114 114),Z2243,Z2243⟩,⟨Z3357,Z7213,Z3357,Z3357⟩⟩,⟨⟨Z602,(R (R Z4993 u36 36) u100 100),Z602,Z602⟩,⟨(R u62 Z1510 62),Z5415,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u57 Z2515 57),(R Z5972 u80 80),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3606⟩,⟨⟨(R u83 (R u65 Z851 65) 83),(R (R Z5109 u93 93) u114 114),(R u83 (R u65 Z851 65) 83),(R u83 (R u65 Z851 65) 83)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5552 u93 93),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R Z2821 u114 114) u117 117),Z6276,(R (R Z2821 u114 114) u117 117),(R (R Z2821 u114 114) u117 117)⟩,Z3823⟩⟩,⟨⟨⟨Z247,(R (R (R Z4376 u36 36) u93 93) u100 100),Z247,Z247⟩,⟨(R Z1100 u54 54),Z5238,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u57 Z2095 57),(R (R Z5667 u36 36) u100 100),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3048 121),Z6804,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z450,(R (R Z4925 u36 36) u100 100),Z450,Z450⟩,⟨Z1313,(R Z5346 u114 114),Z1313,Z1313⟩,⟨Z2310,(R Z5794 u109 109),Z2310,Z2310⟩,⟨Z3424,(R Z7484 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z653,Z5026,Z653,Z653⟩,⟨Z1585,(R (R Z5447 u36 36) u100 100),Z1585,Z1585⟩,⟨Z2619,Z6032,Z2619,Z2619⟩,Z3666⟩,⟨⟨Z901,(R (R Z5129 u36 36) u100 100),Z901,Z901⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5575 u93 93) u114 114),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R Z6348 u80 80),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4056,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z982,(R Z5161 u117 117),Z982,Z982⟩,⟨Z1937,Z5606,Z1937,Z1937⟩,⟨(R Z2929 u128 128),Z6489,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4488 u36 36) u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1182,Z5274,Z1182,Z1182⟩,⟨Z2188,(R (R Z5690 u36 36) u100 100),Z2188,Z2188⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6915,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨Z491,(R Z4948 u117 117),Z491,Z491⟩,⟨(R u28 Z1395 28),Z5370,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u63 Z2420 63),(R Z5838 u114 114),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3509,Z7725,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z714 7),Z5064,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R (R Z5513 u93 93) u109 109),Z1659,Z1659⟩,⟨Z2673,Z6128,Z2673,Z2673⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4156,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1008,(R Z5187 u117 117),Z1008,Z1008⟩,⟨(R u7 Z1981 7),(R (R Z5628 u109 109) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2957 121),Z6592,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4624 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1224,Z5305,Z1224,Z1224⟩,⟨Z2226,(R Z5740 u114 114),Z2226,Z2226⟩,⟨Z3325,Z7051,Z3325,Z3325⟩⟩,⟨⟨(R Z545 u67 67),(R (R Z4975 u93 93) u117 117),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨Z1455,(R (R Z5393 u109 109) u117 117),Z1455,Z1455⟩,⟨(R (R Z2480 u46 46) u64 64),Z5890,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3570,Z7811,Z3570,Z3570⟩⟩,⟨⟨(R Z779 u12 12),Z5089,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u65 Z1703 65),(R (R (R Z5530 u36 36) u93 93) u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2716 u100 100) u114 114),Z6224,(R (R Z2716 u100 100) u114 114),(R (R Z2716 u100 100) u114 114)⟩,Z3784⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u12 12) u36 36),Z4244,(R (R (R Z166 u3 3) u12 12) u36 36),(R (R (R Z166 u3 3) u12 12) u36 36)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z5219,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R Z2055 u36 36),(R (R Z5654 u36 36) u100 100),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6668,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z418 65),Z4910,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R Z5333 u93 93),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2269,(R (R Z5775 u114 114) u117 117),Z2269,Z2269⟩,⟨Z3375,Z7285,Z3375,Z3375⟩⟩,⟨⟨Z615,(R (R Z4997 u36 36) u100 100),Z615,Z615⟩,⟨(R u62 Z1518 62),(R (R Z5425 u93 93) u114 114),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u57 Z2522 57),Z5996,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3620⟩,⟨⟨Z864,(R Z5113 u93 93),Z864,Z864⟩,⟨(R (R Z1764 u100 100) u114 114),(R Z5557 u93 93),(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2828,Z6292,Z2828,Z2828⟩,Z3827⟩⟩,⟨⟨⟨Z270,(R (R Z4408 u93 93) u117 117),Z270,Z270⟩,⟨Z1105,(R Z5243 u117 117),Z1105,Z1105⟩,⟨(R u121 Z2117 121),(R (R (R Z5672 u36 36) u100 100) u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3071,Z6883,Z3071,Z3071⟩⟩,⟨⟨(R Z461 u12 12),Z4930,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R Z1339 u94 94),Z5350,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5800,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3430,Z7519,Z3430,Z3430⟩⟩,⟨⟨Z663,(R Z5038 u117 117),Z663,Z663⟩,⟨(R (R Z1604 u87 87) u127 127),(R (R Z5451 u36 36) u100 100),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨(R Z2637 u19 19),Z6048,(R Z2637 u19 19),(R Z2637 u19 19)⟩,Z3677⟩,⟨⟨(R Z912 u114 114),(R (R Z5133 u36 36) u100 100),(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z1876,(R (R Z5581 u93 93) u117 117),Z1876,Z1876⟩,⟨Z2884,Z6376,Z2884,Z2884⟩,Z3866⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35696 ok35696)
