import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1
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
private def s28224 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008905281637974068) (lf 90117) (lf 90117)) (node (lf 127005338427555) (lf 136347495727144) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323595) (lf 1103463281693196296) (lf 130306155323595) (lf 130306155323595)) (node (lf 811059) (lf 1071984264596013076) (lf 811059) (lf 811059))) (node (node (lf 1269899) (lf 112159246434380) (lf 1269899) (lf 1269899)) (node (lf 16040452263) (lf 864790090273521716) (lf 16040452263) (lf 16040452263)) (node (lf 6107619411) (lf 1103492972534120516) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 999895880608120864) (lf 3293455) (lf 3293455))) (node (node (lf 10403094675) (lf 7084324429206577840156) (lf 10403094675) (lf 10403094675)) (node (lf 3691421737) (lf 8486421108292781178934) (lf 3691421737) (lf 3691421737)) (node (lf 15101305037) (lf 7674593206973476683784) (lf 15101305037) (lf 15101305037)) (node (lf 3391821) (lf 1044949473899970598) (lf 3391821) (lf 3391821))) (node (node (lf 121506572230805) (lf 954862082686615592) (lf 121506572230805) (lf 121506572230805)) (node (lf 15235326147) (lf 8486421113790339317824) (lf 15235326147) (lf 15235326147)) (node (lf 135805324288167) (lf 7674539165976971395084) (lf 135805324288167) (lf 135805324288167)) (lf 3441023))) (node (node (node (lf 1204359) (lf 954863185621057590) (lf 1204359) (lf 1204359)) (node (lf 2751766537) (lf 7084369473998944649260) (lf 2751766537) (lf 2751766537)) (node (lf 8707854109071898083468) (lf 134699569905676) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2023543) (lf 1044926383081701398) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980976582794) (lf 1117009264881107028) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 132504104607917) (lf 8043735278220454035508) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002018649834406084) (lf 134706148212846) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326235) (lf 6494001601647080685604) (lf 3326235) (lf 3326235))) (node (node (lf 14295474325) (lf 8855247889082935050268) (lf 14295474325) (lf 14295474325)) (node (lf 11584834533905444192282) (lf 8265123229802647207990) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 123160269373598) (lf 7969849198544423469064) (lf 123160269373598) (lf 123160269373598)) (node (lf 3440987) (lf 7674728336952530599984) (lf 3440987) (lf 3440987))) (node (node (lf 4228112407) (lf 1035927976698888232) (lf 4228112407) (lf 4228112407)) (node (lf 954875284410613892) (lf 8265123235300205346880) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16644907238) (lf 7969741114352389636108) (lf 16644907238) (lf 16644907238)) (lf 98965375057960))) (node (node (node (lf 2483134469) (lf 6711361547) (lf 2483134469) (lf 2483134469)) (node (lf 97318390292645) (lf 7822284272944942678060) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198023) (lf 1103496267982045206) (lf 13893198023) (lf 13893198023)) (node (lf 136905775456473) (lf 1044943975268007958) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1433739) (lf 123154362826848) (lf 1433739) (lf 1433739)) (node (lf 12282388627) (lf 9150566944242804670516) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 7305586267904576503816) (lf 6510288983) (lf 6510288983)) (node (lf 3309867) (lf 1044942876695887908) (lf 3309867) (lf 3309867))) (node (node (lf 10134659209) (lf 85768618328092) (lf 10134659209) (lf 10134659209)) (node (lf 4228341807) (lf 954868679756480570) (lf 4228341807) (lf 4228341807)) (node (lf 1013431976714764496) (lf 8191327221019652587528) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3408231) (lf 7969885257028256448574) (lf 3408231) (lf 3408231))) (node (node (lf 2617548835) (lf 1035933474257109032) (lf 2617548835) (lf 2617548835)) (node (lf 5973352519) (lf 9150539935839179931724) (lf 5973352519) (lf 5973352519)) (node (lf 16175177901) (lf 8191237151226128269324) (lf 16175177901) (lf 16175177901)) (lf 126452897726504))) (node (node (node (lf 319495) (lf 1008911878707740736) (lf 319495) (lf 319495)) (node (lf 4228259887) (lf 819754094939258932) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 1103496268921569316) (lf 123709085573325) (lf 123709085573325)) (node (lf 3482023) (lf 1044931880908357658) (lf 3482023) (lf 3482023))) (node (node (lf 5435957257) (lf 774704900767809564) (lf 5435957257) (lf 5435957257)) (node (lf 3691307031) (lf 1035927976698921014) (lf 3691307031) (lf 3691307031)) (node (lf 1558297154224209946) (lf 936823494652723208) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309887) (lf 7453340380972290916390) (lf 3309887) (lf 3309887))) (node (node (lf 120407194837147) (lf 1080949679992782876) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362592289) (lf 1117009263874179130) (lf 4362592289) (lf 4362592289)) (node (lf 1603336999258325028) (lf 8191020978444014092300) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391859) (lf 1044953873959813188) (lf 3391859) (lf 3391859))) (node (node (lf 55528894341157) (lf 123151745466408) (lf 55528894341157) (lf 55528894341157)) (node (lf 13758980291) (lf 1117009263874310228) (lf 13758980291) (lf 13758980291)) (node (lf 202317723713584) (lf 7969687075554907602964) (lf 202317723713584) (lf 202317723713584)) (lf 1080958477629521964)))) (node (node (node (node (lf 155659) (lf 1035926879402246196) (lf 155659) (lf 155659)) (node (lf 1035923583015338118) (lf 810742494819418156) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 121510062301381) (lf 1103472077786349576) (lf 121510062301381) (lf 121510062301381)) (node (lf 2007251) (lf 855766396733489174) (lf 2007251) (lf 2007251))) (node (node (lf 80999653353768227677749252) (lf 1080976069815566412) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 35737416605737) (lf 8486367063997741006900) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 1103496271203270726) (lf 14698569923) (lf 14698569923)) (node (lf 3227925) (lf 936853181466918944) (lf 3227925) (lf 3227925))) (node (node (lf 12013756563) (lf 8486276978811053899804) (lf 12013756563) (lf 12013756563)) (node (lf 8120623145) (lf 8043735279319965663286) (lf 8120623145) (lf 8120623145)) (node (lf 14832738461) (lf 7674611221371986198536) (lf 14832738461) (lf 14832738461)) (node (lf 3375445) (lf 1044957170481479718) (lf 3375445) (lf 3375445))) (node (node (lf 120956816408724) (lf 98962757812264) (lf 120956816408724) (lf 120956816408724)) (node (lf 14161633475) (lf 8043735284817523802176) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941383) (lf 738667307118886924) (lf 135805726941383) (lf 135805726941383)) (lf 810733703893778460))) (node (node (node (lf 1335435) (lf 100064618643510) (lf 1335435) (lf 1335435)) (node (lf 10994520702000933650442) (lf 819749696892747820) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 6376005711) (lf 1103490769752735756) (lf 6376005711) (lf 6376005711)) (node (lf 8121147447) (lf 7231979443291280621590) (lf 8121147447) (lf 8121147447))) (node (node (lf 253963) (lf 123154362794070) (lf 253963) (lf 253963)) (node (lf 1080969475564880044) (lf 8855392017465150701620) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 48934106587159) (lf 6051162634893771505672) (lf 48934106587159) (lf 48934106587159)) (node (lf 3277089) (lf 7969741127546529169444) (lf 3277089) (lf 3277089))) (node (node (lf 117108525670533) (lf 7822239228152575868956) (lf 117108525670533) (lf 117108525670533)) (node (lf 483357) (lf 9150566945342316298294) (lf 483357) (lf 483357)) (node (lf 1843297) (lf 7674728314962298044424) (lf 1843297) (lf 1843297)) (node (lf 3375457) (lf 7969885249331675054128) (lf 3375457) (lf 3375457))) (node (node (lf 12819095707) (lf 5771837480) (lf 12819095707) (lf 12819095707)) (node (lf 1630279) (lf 9150566950839874437184) (lf 1630279) (lf 1630279)) (node (lf 16040878251) (lf 7305676342096147333132) (lf 16040878251) (lf 16040878251)) (lf 105557411561483))) (node (node (node (lf 9463472261) (lf 126453166161978) (lf 9463472261) (lf 9463472261)) (node (lf 97318390243469) (lf 981879282807259180) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714439) (lf 134705744920602) (lf 16040714439) (lf 16040714439)) (node (lf 1121531563521933528) (lf 1044949472826228758) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1695879) (lf 1080987064931844192) (lf 1695879) (lf 1695879)) (node (lf 434197) (lf 9150593965840568942644) (lf 434197) (lf 434197)) (node (lf 66526963769429) (lf 8781325793804024987656) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244337) (lf 1044949473765752868) (lf 3244337) (lf 3244337))) (node (node (lf 10067542152) (lf 7822284264148849655836) (lf 10067542152) (lf 10067542152)) (node (lf 106115691372719) (lf 105559827677242) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709823844560) (lf 5682263784414951669772) (lf 123709823844560) (lf 123709823844560)) (node (lf 3539303) (lf 8191291221909447508030) (lf 3539303) (lf 3539303))) (node (node (lf 11208532131) (lf 1008918473160097832) (lf 11208532131) (lf 11208532131)) (node (lf 5436383241) (lf 1080976068271964236) (lf 5436383241) (lf 5436383241)) (node (lf 7584210991) (lf 8191246158425383026700) (lf 7584210991) (lf 7584210991)) (lf 131948911853579))) (node (node (node (lf 1368199) (lf 105559827677195) (lf 1368199) (lf 1368199)) (node (lf 7449468971) (lf 864790088797077556) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 1103486373450989606) (lf 123709085556881) (lf 123709085556881)) (node (lf 3227913) (lf 7674728324857902694426) (lf 3227913) (lf 3227913))) (node (node (lf 9731940489) (lf 864776894657396764) (lf 9731940489) (lf 9731940489)) (node (lf 105015642841239) (lf 7822284278442500816950) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 6493992579054663139336) (lf 122610245001371) (lf 122610245001371)) (node (lf 3227975) (lf 7305793449980110340134) (lf 3227975) (lf 3227975))) (node (node (lf 981870491076804746) (lf 819749693805658152) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 12953567408) (lf 126450683002938) (lf 12953567408) (lf 12953567408)) (node (lf 61029808136231) (lf 6051207673089068548108) (lf 61029808136231) (lf 61029808136231)) (node (lf 3375481) (lf 8191327255104513048646) (lf 3375481) (lf 3375481))) (node (node (lf 810742502000967812) (lf 136347495612456) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 8043708269824413548682) (lf 1080983764853276758) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507191877809) (lf 972858889278324756) (lf 132507191877809) (lf 132507191877809)) (lf 98959939239947)))) (node (node (node (node (lf 548883) (lf 1116991672695062580) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 810742496698466348) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323533) (lf 1103490769484300296) (lf 130306155323533) (lf 130306155323533)) (node (lf 2023603) (lf 7231862349700968775702) (lf 2023603) (lf 2023603))) (node (node (lf 95118293082253) (lf 116554004594699) (lf 95118293082253) (lf 95118293082253)) (node (lf 91880723694654925561987088) (lf 918833285802065972) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 1531272257522516036) (lf 1103496271471706186) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3277079) (lf 891820483057057824) (lf 3277079) (lf 3277079))) (node (node (lf 46732801187861) (lf 7084360458003596869660) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120705065) (lf 8855392018564662329398) (lf 8120705065) (lf 8120705065)) (node (lf 6510338139) (lf 7674638242969750470664) (lf 6510338139) (lf 6510338139)) (node (lf 3490133) (lf 7969930282029413957674) (lf 3490133) (lf 3490133))) (node (node (lf 1302559) (lf 100059450884136) (lf 1302559) (lf 1302559)) (node (lf 6778626117) (lf 8855392024062220468288) (lf 6778626117) (lf 6778626117)) (node (lf 8781695141208057757862) (lf 936825693675978764) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 864776894657298443))) (node (node (node (lf 1597603) (lf 1080963975187660854) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 864785690750566444) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 1103512759985618956) (lf 7449731147) (lf 7449731147)) (node (lf 7986798679) (lf 8191210135125922136086) (lf 7986798679) (lf 7986798679))) (node (node (lf 647215) (lf 126450683002891) (lf 647215) (lf 647215)) (node (lf 1466419) (lf 98962758090804) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 7305577260705321746440) (lf 52232641372183) (lf 52232641372183)) (node (lf 3211559) (lf 8191147092427720228900) (lf 3211559) (lf 3211559))) (node (node (lf 10256632915856606773254) (lf 819740900799725596) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 434221) (lf 9150593966940080570422) (lf 434221) (lf 434221)) (node (lf 53332287299617) (lf 7674737322161552801800) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490145) (lf 1044953872617635888) (lf 3490145) (lf 3490145))) (node (node (lf 14966841503) (lf 131948912001064) (lf 14966841503) (lf 14966841503)) (node (lf 113263053914246) (lf 9150593972437638709312) (lf 113263053914246) (lf 113263053914246)) (node (lf 130857723248810) (lf 8781415867995595816972) (lf 130857723248810) (lf 130857723248810)) (lf 9060401192))) (node (node (node (lf 10000375941) (lf 136348770959418) (lf 10000375941) (lf 10000375941)) (node (lf 792728653582860428) (lf 1116987273641754668) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 62128917192783) (lf 134704133701664) (lf 62128917192783) (lf 62128917192783)) (node (lf 1941725) (lf 855768595756744730) (lf 1941725) (lf 1941725))) (node (node (lf 7600842271574581133446) (lf 126450683117579) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 134152566751396) (lf 8855473082258443518004) (lf 134152566751396) (lf 134152566751396)) (node (lf 15101272277) (lf 7674539163777948139528) (lf 15101272277) (lf 15101272277)) (node (lf 3522871) (lf 7010555472807673069606) (lf 3522871) (lf 3522871))) (node (node (lf 14496743560) (lf 8486367050803601473564) (lf 14496743560) (lf 14496743560)) (node (lf 105565935550622) (lf 112155958018106) (lf 105565935550622) (lf 105565935550622)) (node (lf 6778806307) (lf 6272559594774731063308) (lf 6778806307) (lf 6778806307)) (node (lf 3342703) (lf 7674737355146901635140) (lf 3342703) (lf 3342703))) (node (node (lf 15235080355) (lf 116554004594728) (lf 15235080355) (lf 15235080355)) (node (lf 1477229060987322376) (lf 1008922871206690900) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 16175194319) (lf 1044949472155140108) (lf 16175194319) (lf 16175194319)) (lf 810742500255236140))) (node (node (node (lf 9731907717) (lf 1035933474257109003) (lf 9731907717) (lf 9731907717)) (node (lf 11879702699) (lf 981883680853540916) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 1103489672254357546) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 3195149) (lf 127554354970656) (lf 3195149) (lf 3195149))) (node (node (lf 14026940553) (lf 981870486713860124) (lf 14026940553) (lf 14026940553)) (node (lf 135802505322647) (lf 864791190724673590) (lf 135802505322647) (lf 135802505322647)) (node (lf 999920078253801626) (lf 7674584199774221926408) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3408201) (lf 7674737338654227218470) (lf 3408201) (lf 3408201))) (node (node (lf 18143888236557) (lf 94563771711528) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581232) (lf 123152013983802) (lf 1581232) (lf 1581232)) (node (lf 13208400242012120989734) (lf 7674521151578461880332) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473785) (lf 1044953874765119568) (lf 3473785) (lf 3473785))) (node (node (lf 98967590576260) (lf 1080983764853276712) (lf 98967590576260) (lf 98967590576260)) (node (lf 44535388872717) (lf 1117015860944044118) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789224625) (lf 1044926382947483668) (lf 132506789224625) (lf 132506789224625)) (lf 864790088797028363)))) (node (node (node (node (lf 1138821) (lf 864791188308672519) (lf 1138821) (lf 1138821)) (node (lf 26940786663433) (lf 8486313016404165951532) (lf 26940786663433) (lf 26940786663433)) (node (lf 8117504253868195217548) (lf 134705744773128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1108019663920054450) (lf 7305658333195195957270) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 112711552966797) (lf 116557293060180) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783085) (lf 8486421107193269551156) (lf 106114751783085) (lf 106114751783085)) (node (lf 1531272257522401300) (lf 1103512764549021776) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195163) (lf 127556636950560) (lf 3195163) (lf 3195163))) (node (node (lf 14295408787) (lf 8043591149838238384156) (lf 14295408787) (lf 14295408787)) (node (lf 1405189058732671016) (lf 100062269718582) (lf 1405189058732671016) (lf 1405189058732671016)) (node (lf 123710025195727) (lf 8781442887394336833544) (lf 123710025195727) (lf 123710025195727)) (node (lf 3473751) (lf 7969849220534656024624) (lf 3473751) (lf 3473751))) (node (node (lf 6375612447) (lf 100061329932328) (lf 6375612447) (lf 6375612447)) (node (lf 55531042086981) (lf 105559827857472) (lf 55531042086981) (lf 55531042086981)) (node (lf 136905372803303) (lf 1044925282898968588) (lf 136905372803303) (lf 136905372803303)) (lf 1116978478555529244))) (node (node (node (lf 1409359877) (lf 116553870163979) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1008900880973905964) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027448523) (lf 134700240994326) (lf 14027448523) (lf 14027448523)) (node (lf 16712130743) (lf 8191237156723686408214) (lf 16712130743) (lf 16712130743))) (node (node (lf 1302673) (lf 1008926169741606923) (lf 1302673) (lf 1302673)) (node (lf 12282405043) (lf 8265123228703135580212) (lf 12282405043) (lf 12282405043)) (node (lf 1777753) (lf 6124994647185017716744) (lf 1777753) (lf 1777753)) (node (lf 3326247) (lf 7305793448880598712356) (lf 3326247) (lf 3326247))) (node (node (lf 10671546515) (lf 954848888547131420) (lf 10671546515) (lf 10671546515)) (node (lf 35738356244535) (lf 8855473083357955145782) (lf 35738356244535) (lf 35738356244535)) (node (lf 1585320401054597152) (lf 8781541966586139164680) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3424613) (lf 7674728344649111994430) (lf 3424613) (lf 3424613))) (node (node (lf 10625756967207516225564) (lf 105558888153128) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 1035941177349128326) (lf 8855473088855513284672) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1974509) (lf 7969849200743446724620) (lf 1974509) (lf 1974509)) (lf 6711214087))) (node (node (node (lf 13221666949) (lf 105562176667712) (lf 13221666949) (lf 13221666949)) (node (lf 1062946280693858444) (lf 7822239241346715402292) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7584096337) (lf 1103473179177041956) (lf 7584096337) (lf 7584096337)) (node (lf 210014640652350) (lf 7674611231267590848538) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 3288473613) (lf 1080990361923141643) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 954863182198292534) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 747672307484590088) (lf 1794139) (lf 1794139)) (node (lf 3277113) (lf 8191147093527231856678) (lf 3277113) (lf 3277113))) (node (node (lf 50031738740763) (lf 8486457122796149047324) (lf 50031738740763) (lf 50031738740763)) (node (lf 1581121) (lf 1008922871206674490) (lf 1581121) (lf 1581121)) (node (lf 1859779) (lf 7305577262904345001996) (lf 1859779) (lf 1859779)) (node (lf 3457393) (lf 7969930296323065118788) (lf 3457393) (lf 3457393))) (node (node (lf 1351717) (lf 1035944469373550632) (lf 1351717) (lf 1351717)) (node (lf 12175202411205714526218) (lf 8265123246295321624660) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1080995317645164718) (lf 8781650055176219508748) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 94567328596012))) (node (node (node (lf 221195) (lf 1116998269764829248) (lf 221195) (lf 221195)) (node (lf 11745452199) (lf 1080962874132086836) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898653840) (lf 1103512761998884906) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 3162383) (lf 127554489204768) (lf 3162383) (lf 3162383))) (node (node (lf 1543675923) (lf 1116978477548240924) (lf 1543675923) (lf 1543675923)) (node (lf 1107989974220161174) (lf 7822338321638029361206) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 14832853205) (lf 6494001586253917896712) (lf 14832853205) (lf 14832853205)) (node (lf 3195211) (lf 8781541983078813581350) (lf 3195211) (lf 3195211))) (node (node (lf 18143888187405) (lf 819754091852234792) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 1117024657037197370) (lf 5033746499) (lf 5033746499)) (node (lf 135805726957799) (lf 6125012663782550487052) (lf 135805726957799) (lf 135805726957799)) (lf 3416479)) (node (node (lf 88859811084653856798556166) (lf 1080987063388209192) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1495239061920104460) (lf 8855446081551400173658) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1085497268139327664) (lf 1044942875622146068) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 954862082686615563))))) (node (node (node (node (node (lf 155653) (lf 98965107015732) (lf 155653) (lf 155653)) (node (lf 127005875298467) (lf 1080990361923141672) (lf 127005875298467) (lf 127005875298467)) (node (lf 114912724082829) (lf 1103464381204840456) (lf 114912724082829) (lf 114912724082829)) (node (lf 1666396739890462770) (lf 693636808134836246) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1400971) (lf 112159246549068) (lf 1400971) (lf 1400971)) (node (lf 16040583343) (lf 8043645206227906461748) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 1103496271069052996) (lf 14698586323) (lf 14698586323)) (node (lf 3326223) (lf 127555160375328) (lf 3326223) (lf 3326223))) (node (node (lf 10403111059) (lf 7822194192156302082076) (lf 10403111059) (lf 10403111059)) (node (lf 8120623157) (lf 8855355989767643299894) (lf 8120623157) (lf 8120623157)) (node (lf 15101304989) (lf 7969741112153366380552) (lf 15101304989) (lf 15101304989)) (node (lf 3440973) (lf 8191327237512327004198) (lf 3440973) (lf 3440973))) (node (node (lf 121506572230797) (lf 98961818288168) (lf 121506572230797) (lf 121506572230797)) (node (lf 13624729795) (lf 8855355995265201438784) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 7969687071156861091852) (lf 128108608413863) (lf 128108608413863)) (lf 3473791))) (node (node (node (lf 1335431) (lf 100064618528822) (lf 1335431) (lf 1335431)) (node (lf 3288670217) (lf 7822239236948668891180) (lf 3288670217) (lf 3288670217)) (node (lf 1695823) (lf 1103472078054785036) (lf 1695823) (lf 1695823)) (node (lf 991351) (lf 8781397859094644441110) (lf 991351) (lf 991351))) (node (node (lf 253969) (lf 1117009263874179083) (lf 253969) (lf 253969)) (node (lf 132503030833297) (lf 8265096207105371308084) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834406036) (lf 5460866824533992112136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178785) (lf 7010510435711887654948) (lf 3178785) (lf 3178785))) (node (node (lf 12147925125) (lf 9150395794262824747036) (lf 12147925125) (lf 12147925125)) (node (lf 532539) (lf 981884781036519478) (lf 532539) (lf 532539)) (node (lf 1008928926708908190) (lf 8191210127429340741640) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473755) (lf 7969876242132420296752) (lf 3473755) (lf 3473755))) (node (node (lf 6375596055) (lf 1080963973643681832) (lf 6375596055) (lf 6375596055)) (node (lf 112163408068740) (lf 981890278594658368) (lf 112163408068740) (lf 112163408068740)) (node (lf 136355549880550) (lf 8191102043237306908684) (lf 136355549880550) (lf 136355549880550)) (lf 100064618266664))) (node (node (node (lf 4630618117) (lf 9328951354) (lf 4630618117) (lf 4630618117)) (node (lf 97318390292621) (lf 864785692227010604) (lf 97318390292621) (lf 97318390292621)) (node (lf 14966972619) (lf 134705744887830) (lf 14966972619) (lf 14966972619)) (node (lf 1121531563521933528) (lf 1044946174291296278) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1695883) (lf 123152013983755) (lf 1695883) (lf 1695883)) (node (lf 1482805) (lf 1008905279289163828) (lf 1482805) (lf 1482805)) (node (lf 66526963769431) (lf 7674521149379438624776) (lf 66526963769431) (lf 66526963769431)) (node (lf 3440941) (lf 7674737337554715590692) (lf 3440941) (lf 3440941))) (node (node (lf 14563860629) (lf 1035913683047759900) (lf 14563860629) (lf 14563860629)) (node (lf 4228341791) (lf 105558888153146) (lf 4228341791) (lf 4228341791)) (node (lf 123709958095064) (lf 1044953869933281288) (lf 123709958095064) (lf 123709958095064)) (node (lf 3424615) (lf 8191246185913173721150) (lf 3424615) (lf 3424615))) (node (node (lf 2885984291) (lf 1080969471201902632) (lf 2885984291) (lf 2885984291)) (node (lf 5436399625) (lf 112156897624140) (lf 5436399625) (lf 5436399625)) (node (lf 15906480301) (lf 1044942875085275148) (lf 15906480301) (lf 15906480301)) (lf 126453166161960))) (node (node (node (lf 581639) (lf 1008911876090232843) (lf 581639) (lf 581639)) (node (lf 7449485359) (lf 8486322028001467220020) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595533) (lf 1103500666968145956) (lf 132505178595533) (lf 132505178595533)) (node (lf 3547567) (lf 7231979445490303877146) (lf 3547567) (lf 3547567))) (node (node (lf 3288604689) (lf 810733698323644444) (lf 3288604689) (lf 3288604689)) (node (lf 7986405415) (lf 1080963973643714614) (lf 7986405415) (lf 7986405415)) (node (lf 1558295504352788506) (lf 972852292208558088) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3350935) (lf 7969849215037097885734) (lf 3350935) (lf 3350935))) (node (node (lf 120407060603027) (lf 1008892085149630492) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356162593) (lf 119852807929914) (lf 35738356162593) (lf 35738356162593)) (node (lf 195719848296484) (lf 1044916486805815308) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424627) (lf 7969930297422576746566) (lf 3424627) (lf 3424627))) (node (node (lf 88253503491431971867082756) (lf 6711590952) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14698520779) (lf 1008926169741606998) (lf 14698520779) (lf 14698520779)) (node (lf 202317723467824) (lf 1044919785877618708) (lf 202317723467824) (lf 202317723467824)) (lf 1116987274648551468)))) (node (node (node (node (lf 286731) (lf 1035926877187244043) (lf 286731) (lf 286731)) (node (lf 1035927981061849222) (lf 7084360466799689891884) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323589) (lf 1103475376321282056) (lf 130306155323589) (lf 130306155323589)) (node (lf 2007219) (lf 127553415413782) (lf 2007219) (lf 2007219))) (node (node (lf 81000833945388945089052676) (lf 1080976068271767563) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 62125695672361) (lf 8855301945472603127860) (lf 62125695672361) (lf 62125695672361)) (node (lf 14698569875) (lf 1103500669249847366) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 972881979022753824) (lf 3162391) (lf 3162391))) (node (node (lf 14161240211) (lf 8855211860285916020764) (lf 14161240211) (lf 14161240211)) (node (lf 4362510377) (lf 8265096208204882935862) (lf 4362510377) (lf 4362510377)) (node (lf 8265136760400524181660) (lf 7969759126551875895304) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3391829) (lf 8781650069469870669862) (lf 3391829) (lf 3391829))) (node (node (lf 120956816408716) (lf 1035926877187244072) (lf 120956816408716) (lf 120956816408716)) (node (lf 1613893) (lf 8265096213702441074752) (lf 1613893) (lf 1613893)) (node (lf 131407143297191) (lf 747674506507845644) (lf 131407143297191) (lf 131407143297191)) (lf 810733698323546123))) (node (node (node (lf 1597579) (lf 100062269456395) (lf 1597579) (lf 1597579)) (node (lf 11745468587) (lf 8486322023603420708908) (lf 11745468587) (lf 11745468587)) (node (lf 7449747535) (lf 1103496267310956556) (lf 7449747535) (lf 7449747535)) (node (lf 974951) (lf 7305766419586253045782) (lf 974951) (lf 974951))) (node (node (lf 385035) (lf 123151745466379) (lf 385035) (lf 385035)) (node (lf 1080961229026328720) (lf 9150539922645040398388) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 52232775721031) (lf 6124949611188743929864) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293473) (lf 1044926384021225508) (lf 3293473) (lf 3293473))) (node (node (lf 117110136348821) (lf 819740899860201500) (lf 117110136348821) (lf 117110136348821)) (node (lf 532533) (lf 1008906378800791606) (lf 532533) (lf 532533)) (node (lf 53332690018385) (lf 7969876220142187741192) (lf 53332690018385) (lf 53332690018385)) (node (lf 3408225) (lf 7969903263730184568880) (lf 3408225) (lf 3408225))) (node (node (lf 14966579355) (lf 119852807700520) (lf 14966579355) (lf 14966579355)) (node (lf 5839052867) (lf 1008911876358930496) (lf 5839052867) (lf 5839052867)) (node (lf 16040681643) (lf 7453250294686092181516) (lf 16040681643) (lf 16040681643)) (lf 105562444922920))) (node (node (node (lf 10000343173) (lf 131948912001035) (lf 10000343173) (lf 10000343173)) (node (lf 130304007577765) (lf 1080958476085805100) (lf 130304007577765) (lf 130304007577765)) (node (lf 16040845519) (lf 134701180551200) (lf 16040845519) (lf 16040845519)) (node (lf 136905574121688) (lf 8191327228716233981974) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 1433759) (lf 1117015861950873696) (lf 1433759) (lf 1433759)) (node (lf 3557072917) (lf 1035926877187637300) (lf 3557072917) (lf 3557072917)) (node (lf 8120901717) (lf 693629111553441800) (lf 8120901717) (lf 8120901717)) (node (lf 3309873) (lf 1044953871812329508) (lf 3309873) (lf 3309873))) (node (node (lf 118757323341960) (lf 864776896133988380) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115691372703) (lf 1035933474257109050) (lf 106115691372703) (lf 106115691372703)) (node (lf 1859683) (lf 666609712812425228) (lf 1859683) (lf 1859683)) (node (lf 3162479) (lf 1044949475510583358) (lf 3162479) (lf 3162479))) (node (node (lf 11476967587) (lf 112156897542184) (lf 11476967587) (lf 11476967587)) (node (lf 5973254153) (lf 1117004865827799116) (lf 5973254153) (lf 5973254153)) (node (lf 7449927727) (lf 8781541968785162420236) (lf 7449927727) (lf 7449927727)) (lf 136348502523944))) (node (node (node (lf 1630343) (lf 105562445217856) (lf 1630343) (lf 1630343)) (node (lf 4228243495) (lf 918833285130829876) (lf 4228243495) (lf 4228243495)) (node (lf 132505178579089) (lf 1103489671985922086) (lf 132505178579089) (lf 132505178579089)) (node (lf 3260681) (lf 1044942876024799258) (lf 3260681) (lf 3260681))) (node (node (lf 11879456909) (lf 918820090991149084) (lf 11879456909) (lf 11879456909)) (node (lf 100617327796375) (lf 864791189785149494) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 7231862342004387381256) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260743) (lf 7674728331454972461094) (lf 3260743) (lf 3260743))) (node (node (lf 981871590588432522) (lf 94561892663336) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953567408) (lf 131948912230458) (lf 12953567408) (lf 12953567408)) (node (lf 13208400242012121219142) (lf 6272568601973985820684) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3408249) (lf 1044953874094030918) (lf 3408249) (lf 3408249))) (node (node (lf 98967590576290) (lf 1008926169741606952) (lf 98967590576290) (lf 98967590576290)) (node (lf 1679437) (lf 123152013983830) (lf 1679437) (lf 1679437)) (node (lf 132507057856721) (lf 127553281196052) (lf 132507057856721) (lf 132507057856721)) (lf 98965375107124)))) (node (node (node (node (lf 548899) (lf 1116991671687872523) (lf 548899) (lf 548899)) (node (lf 2751782949) (lf 8043591158634331406380) (lf 2751782949) (lf 2751782949)) (node (lf 121509793800333) (lf 1103496267042521096) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859795) (lf 7674584207470803320854) (lf 1859795) (lf 1859795))) (node (node (lf 112710479126669) (lf 116557561380948) (lf 112710479126669) (lf 112710479126669)) (node (lf 91882494582086001678942224) (lf 8043699249423435006004) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1531272257522515988) (lf 1103500669920936016) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3293463) (lf 936856480001851424) (lf 3293463) (lf 3293463))) (node (node (lf 10182836931262867980292) (lf 7527082315773431414812) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1405158271735988264) (lf 9150539923744552026166) (lf 1405158271735988264) (lf 1405158271735988264)) (node (lf 6510338135) (lf 7969786148149640167432) (lf 6510338135) (lf 6510338135)) (node (lf 3359063) (lf 7231979457584931782704) (lf 3359063) (lf 3359063))) (node (node (lf 2214846491) (lf 864791188308672552) (lf 2214846491) (lf 2214846491)) (node (lf 6778691653) (lf 9150539929242110165056) (lf 6778691653) (lf 6778691653)) (node (lf 9076843046387410583718) (lf 972854491231813644) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 1035913685262712860))) (node (node (node (lf 7158066364012550996100) (lf 1116992772206690358) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 954857684640153644) (lf 26941055131685) (lf 26941055131685)) (node (lf 6375989319) (lf 134700106776596) (lf 6375989319) (lf 6375989319)) (node (lf 7986798647) (lf 1044939577221431318) (lf 7986798647) (lf 7986798647))) (node (node (lf 81605370723245044590002182) (lf 131950455947350) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 1035926877187522612) (lf 3691421747) (lf 3691421747)) (node (lf 103367511432038939215151174) (lf 1044916486537379848) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227943) (lf 1044931881579446308) (lf 3227943) (lf 3227943))) (node (node (lf 10256777031044682629126) (lf 8855256896282189807644) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 434205) (lf 1035927976699265078) (lf 434205) (lf 434205)) (node (lf 1585320401457315920) (lf 7969885227341442498568) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3514795) (lf 8781623053369664536624) (lf 3514795) (lf 3514795))) (node (node (lf 53330676293661) (lf 136347495383080) (lf 53330676293661) (lf 53330676293661)) (node (lf 1035941177349128326) (lf 1035933474257403968) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 130857723052202) (lf 1044931879968833548) (lf 130857723052202) (lf 130857723052202)) (lf 5771689995))) (node (node (node (lf 11074117765) (lf 918839882200645643) (lf 11074117765) (lf 11074117765)) (node (lf 1062946280693907620) (lf 819754092120686644) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 6510223437) (lf 134704670638112) (lf 6510223437) (lf 6510223437)) (node (lf 16376496348) (lf 972862187813208090) (lf 16376496348) (lf 16376496348))) (node (node (lf 1187857) (lf 131950455947364) (lf 1187857) (lf 1187857)) (node (lf 134152566751380) (lf 9150620987438333214772) (lf 134152566751380) (lf 134152566751380)) (node (lf 16711885013) (lf 7969687068957837836296) (lf 16711885013) (lf 16711885013)) (node (lf 3178809) (lf 7231916401692590342182) (lf 3178809) (lf 3178809))) (node (node (lf 14496727176) (lf 8855301932278463594524) (lf 14496727176) (lf 14496727176)) (node (lf 105565935485086) (lf 981896874993221690) (lf 105565935485086) (lf 105565935485086)) (node (lf 1892579) (lf 6493920523659648335884) (lf 1892579) (lf 1892579)) (node (lf 3375473) (lf 7969885260326791331908) (lf 3375473) (lf 3375473))) (node (node (lf 12013887651) (lf 981901273039798312) (lf 12013887651) (lf 12013887651)) (node (lf 1477229061658411016) (lf 116554944135252) (lf 1477229061658411016) (lf 1477229061658411016)) (node (lf 16175194287) (lf 8191327223218675843084) (lf 16175194287) (lf 16175194287)) (lf 819749693805658119))) (node (node (node (lf 79174032212100) (lf 1080969472745799744) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702695) (lf 1008905279020417076) (lf 11879702695) (lf 11879702695)) (node (lf 1080978823360118928) (lf 1103490771766001706) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3244301) (lf 855775192826560544) (lf 3244301) (lf 3244301))) (node (node (lf 14027202705) (lf 1008892084880736284) (lf 14027202705) (lf 14027202705)) (node (lf 135801968320663) (lf 8486367065097252634678) (lf 135801968320663) (lf 135801968320663)) (node (lf 990912328639266970) (lf 7969732104954111623176) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3424585) (lf 7969885243834116915238) (lf 3424585) (lf 3424585))) (node (node (lf 2214830107) (lf 1008900880973791272) (lf 2214830107) (lf 2214830107)) (node (lf 1597507) (lf 1035951066443415610) (lf 1597507) (lf 1597507)) (node (lf 131407277777123) (lf 8191029985643268849676) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506553) (lf 8781623070961850581072) (lf 3506553) (lf 3506553))) (node (node (lf 1368103) (lf 1117012562409111592) (lf 1368103) (lf 1368103)) (node (lf 1495239061920104516) (lf 136347495727190) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1085498367919587536) (lf 1044928581970771988) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 864790093830291508)))) (node (node (node (node (lf 1204357) (lf 864791193073483830) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 8855247897879028072492) (lf 2751782921) (lf 2751782921)) (node (lf 8707800064226900869260) (lf 1103512759717183496) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2040053) (lf 7453232285785140805654) (lf 2040053) (lf 2040053))) (node (node (lf 6346382602072256233604) (lf 1035944471588290644) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 132503030849709) (lf 8855355988668131672116) (lf 132503030849709) (lf 132503030849709)) (node (lf 121510599237829) (lf 1103503968992739416) (lf 121510599237829) (lf 121510599237829)) (node (lf 3244315) (lf 999917870841004064) (lf 3244315) (lf 3244315))) (node (node (lf 117108525670547) (lf 8264952078723155656732) (lf 117108525670547) (lf 117108525670547)) (node (lf 1405189058732654632) (lf 1035927976699150390) (lf 1405189058732654632) (lf 1405189058732654632)) (node (lf 123710025195679) (lf 7231979435594699227144) (lf 123710025195679) (lf 123710025195679)) (node (lf 3490135) (lf 8191210149419573297200) (lf 3490135) (lf 3490135))) (node (node (lf 2080595991) (lf 981884780365135912) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 1035933474257289280) (lf 117111747289283) (lf 117111747289283)) (node (lf 136355549880550) (lf 7305658327697637818380) (lf 136355549880550) (lf 136355549880550)) (lf 94567328481320))) (node (node (node (lf 2483101701) (lf 9060401210) (lf 2483101701) (lf 2483101701)) (node (lf 3288703013) (lf 94564711350316) (lf 3288703013) (lf 3288703013)) (node (lf 14027448519) (lf 1103473178237517846) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 1044942875756363798) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433745) (lf 1008926172627337306) (lf 1433745) (lf 1433745)) (node (lf 12148170915) (lf 981883681524891700) (lf 12148170915) (lf 12148170915)) (node (lf 53332287348821) (lf 6493929528659879837704) (lf 53332287348821) (lf 53332287348821)) (node (lf 3162411) (lf 7674728330355460833316) (lf 3162411) (lf 3162411))) (node (node (lf 12282159251) (lf 85767678803996) (lf 12282159251) (lf 12282159251)) (node (lf 4362592315) (lf 9150620988537844842550) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212113) (lf 7969930263337716285448) (lf 123710025212113) (lf 123710025212113)) (node (lf 3457381) (lf 7969876249829001691198) (lf 3457381) (lf 3457381))) (node (node (lf 10625756967207516225552) (lf 981890277923356712) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 5436399685) (lf 9150620994035402981440) (lf 5436399685) (lf 5436399685)) (node (lf 1941709) (lf 8191210129628363997196) (lf 1941709) (lf 1941709)) (lf 9060515880))) (node (node (node (lf 13221798021) (lf 105558888153099) (lf 13221798021) (lf 13221798021)) (node (lf 1433647) (lf 819754093999734836) (lf 1433647) (lf 1433647)) (node (lf 6510223377) (lf 1103478676735262756) (lf 6510223377) (lf 6510223377)) (node (lf 210014640521278) (lf 7010555466210603302938) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 5435957261) (lf 1117019160485757030) (lf 5435957261) (lf 5435957261)) (node (lf 3691405335) (lf 100061329965110) (lf 3691405335) (lf 3691405335)) (node (lf 52232909840411) (lf 855758700152094728) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309881) (lf 1044931881713664038) (lf 3309881) (lf 3309881))) (node (node (lf 85232590831888008332066826) (lf 8855392004271011168284) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 532543) (lf 116554944118842) (lf 532543) (lf 532543)) (node (lf 1859747) (lf 7453151215494289850380) (lf 1859747) (lf 1859747)) (node (lf 3482023) (lf 8191291225207982391364) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 1080980466318344232) (lf 29140078370853) (lf 29140078370853)) (node (lf 12175256455500821782538) (lf 8486511196778003169364) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 1974385) (lf 1044917586854330388) (lf 1974385) (lf 1974385)) (lf 864785690750451723))) (node (node (node (lf 352267) (lf 1116998268757737483) (lf 352267) (lf 352267)) (node (lf 12819226795) (lf 1116991671687921716) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 1103500667773452336) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 855780690384781344) (lf 3211535) (lf 3211535))) (node (node (lf 1812111379) (lf 6641602571436743295004) (lf 1812111379) (lf 1812111379)) (node (lf 1107986125593821334) (lf 918834385313693750) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14832853197) (lf 7010510420318724866056) (lf 14832853197) (lf 14832853197)) (node (lf 3293515) (lf 7969903258232626429990) (lf 3293515) (lf 3293515))) (node (node (lf 2214830101) (lf 98959939239976) (lf 2214830101) (lf 2214830101)) (node (lf 13356277955) (lf 7822338327135587500096) (lf 13356277955) (lf 13356277955)) (node (lf 131407277777095) (lf 6272586616372495335436) (lf 131407277777095) (lf 131407277777095)) (lf 3359103)) (node (node (lf 88859811120682653817520134) (lf 1117015860944044072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1495237412451287052) (lf 1117015860944076896) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 974947) (lf 7969930269934786052116) (lf 974947) (lf 974947)) (lf 98965106901044))))) (node (node (node (node (node (lf 286725) (lf 98962757812235) (lf 286725) (lf 286725)) (node (lf 127005875364007) (lf 1117019159478976552) (lf 127005875364007) (lf 127005875364007)) (node (lf 130305886871749) (lf 1103466580228128776) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023669) (lf 7010456384819777716246) (lf 2023669) (lf 2023669))) (node (node (lf 1663115) (lf 1035940073541779532) (lf 1663115) (lf 1663115)) (node (lf 1450033) (lf 8265006135112823734324) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1103500669115629636) (lf 14295916739) (lf 14295916739)) (node (lf 3178773) (lf 882809985133166624) (lf 3178773) (lf 3178773))) (node (node (lf 12013723795) (lf 774704903586414620) (lf 12013723795) (lf 12013723795)) (node (lf 4362526761) (lf 9150503894947532996662) (lf 4362526761) (lf 4362526761)) (node (lf 14832804045) (lf 8191102041038283653128) (lf 14832804045) (lf 14832804045)) (node (lf 3457357) (lf 1044953871946547238) (lf 3457357) (lf 3457357))) (node (node (lf 121506572181645) (lf 981883680853491752) (lf 121506572181645) (lf 121506572181645)) (node (lf 14161600707) (lf 9150503900445091135552) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526599) (lf 8191048000041778364428) (lf 131407143526599) (lf 131407143526599)) (lf 3506559))) (node (node (node (lf 1597575) (lf 1008906381149601846) (lf 1597575) (lf 1597575)) (node (lf 90067113590792198824411146) (lf 819749695953223724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 1103473177566429196) (lf 5436465227) (lf 5436465227)) (node (lf 8121147495) (lf 7969786155846221561878) (lf 8121147495) (lf 8121147495))) (node (node (lf 385041) (lf 119855827861590) (lf 385041) (lf 385041)) (node (lf 132504104607889) (lf 954862083760619572) (lf 132504104607889) (lf 132504104607889)) (node (lf 9003002017000365523092) (lf 5534653800828964536328) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211553) (lf 7305658340891777351716) (lf 3211553) (lf 3211553))) (node (node (lf 14295408773) (lf 819740897981153308) (lf 14295408773) (lf 14295408773)) (node (lf 483381) (lf 8486484158687564480566) (lf 483381) (lf 483381)) (node (lf 123160269275294) (lf 1044939576281907208) (lf 123160269275294) (lf 123160269275294)) (node (lf 3490139) (lf 1044942877501194288) (lf 3490139) (lf 3490139))) (node (node (lf 6375858207) (lf 1116992771199516712) (lf 6375858207) (lf 6375858207)) (node (lf 116561454579844) (lf 8486484164185122619456) (lf 116561454579844) (lf 116561454579844)) (node (lf 16644964585) (lf 1044926382410612748) (lf 16644964585) (lf 16644964585)) (lf 100059182333963))) (node (node (node (lf 2483200005) (lf 126452897726522) (lf 2483200005) (lf 2483200005)) (node (lf 130304007577771) (lf 8855301941074556616748) (lf 130304007577771) (lf 130304007577771)) (node (lf 16040714443) (lf 134700509429786) (lf 16040714443) (lf 16040714443)) (node (lf 136905708437736) (lf 7969930271034297679894) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 1302663) (lf 1035951068658057312) (lf 1302663) (lf 1302663)) (node (lf 3557187621) (lf 8486511179185817124916) (lf 3557187621) (lf 3557187621)) (node (lf 8120901719) (lf 8191029983444245594120) (lf 8120901719) (lf 8120901719)) (node (lf 3178801) (lf 7969885242734605287460) (lf 3178801) (lf 3178801))) (node (node (lf 14563860617) (lf 1080949679992553500) (lf 14563860617) (lf 14563860617)) (node (lf 4228309023) (lf 981890277923356730) (lf 4228309023) (lf 4228309023)) (node (lf 123709958095056) (lf 1044957168468213768) (lf 123709958095056) (lf 123709958095056)) (node (lf 3457383) (lf 1044943977952362558) (lf 3457383) (lf 3457383))) (node (node (lf 2886000675) (lf 1116998268757737512) (lf 2886000675) (lf 2886000675)) (node (lf 5973270537) (lf 1008918473428697164) (lf 5973270537) (lf 5973270537)) (node (lf 1957999) (lf 7453376395475658784780) (lf 1957999) (lf 1957999)) (lf 131948911853575))) (node (node (node (lf 1122439) (lf 105559827677191) (lf 1122439) (lf 1122439)) (node (lf 3154468903) (lf 8855256909476329340980) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 134705745002532) (lf 132506252353743) (lf 132506252353743)) (node (lf 3178761) (lf 7674701303260138422298) (lf 3178761) (lf 3178761))) (node (node (lf 5436088337) (lf 819740897712603164) (lf 5436088337) (lf 5436088337)) (node (lf 34638307581975) (lf 1116992771199549494) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765570287405265141786) (lf 127552475889672) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162439) (lf 8191210143922015158310) (lf 3162439) (lf 3162439))) (node (node (lf 711654513434574986) (lf 9150593952646429409308) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 532513) (lf 123151745466426) (lf 532513) (lf 532513)) (node (lf 1892455) (lf 8781316788803793485836) (lf 1892455) (lf 1892455)) (node (lf 3506547) (lf 8191291226307494019142) (lf 3506547) (lf 3506547))) (node (node (lf 99517413499043) (lf 126450683002920) (lf 99517413499043) (lf 99517413499043)) (node (lf 14698537163) (lf 119853479051350) (lf 14698537163) (lf 14698537163)) (node (lf 132507192074449) (lf 747678904554356756) (lf 132507192074449) (lf 132507192074449)) (lf 819754097288069172)))) (node (node (node (node (lf 548875) (lf 1080962875676033076) (lf 548875) (lf 548875)) (node (lf 1035927981531652230) (lf 7527082324569524437036) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 114912724033677) (lf 1103486371437723656) (lf 114912724033677) (lf 114912724033677)) (node (lf 2023651) (lf 6125057705276382412822) (lf 2023651) (lf 2023651))) (node (node (lf 81000834017446539126980612) (lf 1117004866834595916) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446953) (lf 9150449850652492824628) (lf 62126769446953) (lf 62126769446953)) (node (lf 46734814781461) (lf 134705745281094) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211543) (lf 999903577189629984) (lf 3211543) (lf 3211543))) (node (node (lf 7748434236364146507923) (lf 6715425576528734748700) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120705077) (lf 954863183272247350) (lf 8120705077) (lf 8120705077)) (node (lf 1826911) (lf 7231916385199915925512) (lf 1826911) (lf 1826911)) (node (lf 3424597) (lf 7969786166841337839658) (lf 3424597) (lf 3424597))) (node (node (lf 990878240020267148) (lf 1080962874132037672) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6778560579) (lf 954868680830386240) (lf 6778560579) (lf 6778560579)) (node (lf 9076870068535266394310) (lf 855760899175350284) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 810733704162213916))) (node (node (node (lf 1335443) (lf 1035927978913873974) (lf 1335443) (lf 1335443)) (node (lf 11611234467) (lf 8855256905078282829868) (lf 11611234467) (lf 11611234467)) (node (lf 5302214727) (lf 1103500665357533196) (lf 5302214727) (lf 5302214727)) (node (lf 974935) (lf 7453340372176197894166) (lf 974935) (lf 974935))) (node (node (lf 385055) (lf 9060515926) (lf 385055) (lf 385055)) (node (lf 1080969475564880016) (lf 981883680853770292) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 52232775720983) (lf 1044912088490803208) (lf 52232775720983) (lf 52232775720983)) (node (lf 3309861) (lf 7231916400593078714404) (lf 3309861) (lf 3309861))) (node (node (lf 7822230220957683957892) (lf 8043600157037493141532) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 532525) (lf 8486511180285328752694) (lf 532525) (lf 532525)) (node (lf 53332690018337) (lf 8191237149027105013768) (lf 53332690018337) (lf 53332690018337)) (node (lf 3440993) (lf 7969930285327948841008) (lf 3440993) (lf 3440993))) (node (node (lf 12819095703) (lf 123151745237032) (lf 12819095703) (lf 12819095703)) (node (lf 6912925767) (lf 8486511185782886891584) (lf 6912925767) (lf 6912925767)) (node (lf 15235375275) (lf 7674611223571009454092) (lf 15235375275) (lf 15235375275)) (lf 116557292929064))) (node (node (node (lf 11074084997) (lf 136348502523962) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 1008900881242652716) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 134701985955872) (lf 1712209) (lf 1712209)) (node (lf 2007277) (lf 1044957169407737878) (lf 2007277) (lf 2007277))) (node (node (lf 1695903) (lf 1117015860944044043) (lf 1695903) (lf 1695903)) (node (lf 3557072917) (lf 1080962874132430900) (lf 3557072917) (lf 3557072917)) (node (lf 8120967257) (lf 6051225685288554807304) (lf 8120967257) (lf 8120967257)) (node (lf 3408183) (lf 1044957170347261988) (lf 3408183) (lf 3408183))) (node (node (lf 14496743572) (lf 8265006121918684200988) (lf 14496743572) (lf 14496743572)) (node (lf 864796144030826654) (lf 1080969471201902650) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 6913040483) (lf 6051198665889813790732) (lf 6913040483) (lf 6913040483)) (node (lf 3285391) (lf 8191327250706466537534) (lf 3285391) (lf 3285391))) (node (node (lf 11476983971) (lf 1080976068271767592) (lf 11476983971) (lf 11476983971)) (node (lf 5973352457) (lf 9150666036628746534988) (lf 5973352457) (lf 5973352457)) (node (lf 13503521126143398363182) (lf 8191264172823892541452) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 136347495235595))) (node (node (node (lf 1122313) (lf 1035933474257108999) (lf 1122313) (lf 1122313)) (node (lf 7449468967) (lf 954862082686664756) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 1103496269055787046) (lf 132506252353681) (lf 132506252353681)) (node (lf 3293449) (lf 7969930273233320935450) (lf 3293449) (lf 3293449))) (node (node (lf 14026940557) (lf 954848888546983964) (lf 14026940557) (lf 14026940557)) (node (lf 105015642742935) (lf 8043645207327418089526) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253867210) (lf 7305649318299359805448) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293511) (lf 7969876236634862157862) (lf 3293511) (lf 3293511))) (node (node (lf 1286173) (lf 864785690750451752) (lf 1286173) (lf 1286173)) (node (lf 1581246) (lf 136347495612474) (lf 1581246) (lf 1581246)) (node (lf 13208400242012121219110) (lf 7010438364923710062604) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3424633) (lf 1044957172628963398) (lf 3424633) (lf 3424633))) (node (node (lf 94569074278532) (lf 119853479051304) (lf 94569074278532) (lf 94569074278532)) (node (lf 44535388921925) (lf 1035951066443415638) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507057856689) (lf 1044925283435839508) (lf 132507057856689) (lf 132507057856689)) (lf 864790088797028359)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991672963498036) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 22542605918217) (lf 8264952087519248678956) (lf 22542605918217) (lf 22542605918217)) (node (lf 130305886822541) (lf 1103500665089097736) (lf 130305886822541) (lf 130305886822541)) (node (lf 1859763) (lf 1044925283570057238) (lf 1859763) (lf 1859763))) (node (node (lf 95118293049477) (lf 981901273039798283) (lf 95118293049477) (lf 95118293049477)) (node (lf 91882494649641645491191824) (lf 8265060178308352278580) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 12544182333624451366932) (lf 1103503968455868496) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3326231) (lf 127556502716448) (lf 3326231) (lf 3326231))) (node (node (lf 10537312403) (lf 7822230220953321111580) (lf 10537312403) (lf 10537312403)) (node (lf 1405189058732671028) (lf 981884780365398070) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 6510338127) (lf 8191147077034557440008) (lf 6510338127) (lf 6510338127)) (node (lf 3408215) (lf 7305766433879904206896) (lf 3408215) (lf 3408215))) (node (node (lf 2214846487) (lf 918834384642424872) (lf 2214846487) (lf 2214846487)) (node (lf 5704818693) (lf 981890277923536960) (lf 5704818693) (lf 5704818693)) (node (lf 9076870068535266164902) (lf 7305649320498383061004) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1035913683047514123))) (node (node (node (lf 1089541) (lf 105557411708939) (lf 1089541) (lf 1089541)) (node (lf 3288703019) (lf 94563771826220) (lf 3288703019) (lf 3288703019)) (node (lf 7449731143) (lf 1103496267847827476) (lf 7449731143) (lf 7449731143)) (node (lf 7986667575) (lf 7305793441184017317910) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187979) (lf 136348502523990) (lf 1187979) (lf 1187979)) (node (lf 3959857203) (lf 1080962874132316212) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 675614713043927048) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260711) (lf 7969849213937586257956) (lf 3260711) (lf 3260711))) (node (node (lf 10256777044239291965446) (lf 9150404801462079504412) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 368669) (lf 1080963973644058678) (lf 368669) (lf 368669)) (node (lf 1585320401457315872) (lf 8191246156226359771144) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3375461) (lf 1044957171152568368) (lf 3375461) (lf 3375461))) (node (node (lf 10625612834976808796176) (lf 918839882200645672) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 126457193447558) (lf 1080969471202197568) (lf 126457193447558) (lf 126457193447558)) (node (lf 129757540335786) (lf 7305766414088694906892) (lf 129757540335786) (lf 129757540335786)) (lf 9328836648))) (node (node (node (lf 13221601413) (lf 954868683179196480) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907596) (lf 7084369478396991160372) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 7583965261) (lf 134705073340448) (lf 7583965261) (lf 7583965261)) (node (lf 7449862207) (lf 7969741122048971030554) (lf 7449862207) (lf 7449862207))) (node (node (lf 1140957193) (lf 136348502524004) (lf 1140957193) (lf 1140957193)) (node (lf 1098977826827436180) (lf 9150666023434607001652) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711950553) (lf 1044919785072312328) (lf 16711950553) (lf 16711950553)) (node (lf 3211577) (lf 7305703377987562766374) (lf 3211577) (lf 3211577))) (node (node (lf 1269787) (lf 9150449837458353291292) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 1035940071326974010) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504007363) (lf 7010429357724455305228) (lf 15504007363) (lf 15504007363)) (node (lf 3408241) (lf 8191246189211708604484) (lf 3408241) (lf 3408241))) (node (node (lf 15235113123) (lf 1008922871206674472) (lf 15235113123) (lf 15235113123)) (node (lf 1663051) (lf 1080980466318360660) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 1044953870201716748) (lf 16040911055) (lf 16040911055)) (lf 94567060160556))) (node (node (node (lf 1138699) (lf 1080969471201902603) (lf 1138699) (lf 1138699)) (node (lf 12819243183) (lf 98962757861428) (lf 12819243183) (lf 12819243183)) (node (lf 8855446076609906966672) (lf 1103500667370799146) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 3260685) (lf 891803990382395424) (lf 3260685) (lf 3260685))) (node (node (lf 936845489248239752) (lf 85768618180636) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 855784546461073558) (lf 8855301946572114755638) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 999919527894007962) (lf 8191093033839028895752) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3457353) (lf 8191246172719034187814) (lf 3457353) (lf 3457353))) (node (node (lf 15944730714125) (lf 1035922479140667432) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 1080987063388209210) (lf 4765294659) (lf 4765294659)) (node (lf 128108608643271) (lf 1044917586317459468) (lf 128108608643271) (lf 128108608643271)) (node (lf 3187075) (lf 8781650092559614853200) (lf 3187075) (lf 3187075))) (node (node (lf 56628540153895) (lf 123152013983784) (lf 56628540153895) (lf 56628540153895)) (node (lf 12248998395249496195084) (lf 1008926170010091610) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1085498367919587504) (lf 1044931880505704468) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 918833285130780683)))) (node (node (node (node (lf 1335429) (lf 864791188308672523) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 9150395803058917769260) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 1103463281961631756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007253) (lf 7969741119849947774998) (lf 2007253) (lf 2007253))) (node (node (lf 7526974222789667537028) (lf 1035944469373550603) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 132504104607919) (lf 9150503893848021368884) (lf 132504104607919) (lf 132504104607919)) (node (lf 119311307415701) (lf 134705745428568) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277083) (lf 127557845057568) (lf 3277083) (lf 3277083))) (node (node (lf 10537312389) (lf 810733701544968220) (lf 10537312389) (lf 10537312389)) (node (lf 4228341787) (lf 1080963973643943990) (lf 4228341787) (lf 4228341787)) (node (lf 123160269373646) (lf 7305766411889671651336) (lf 123160269373646) (lf 123160269373646)) (node (lf 3359067) (lf 1044939578966261808) (lf 3359067) (lf 3359067))) (node (node (lf 4228112411) (lf 1008906378532012072) (lf 4228112411) (lf 4228112411)) (node (lf 117111747289221) (lf 1080969471202082880) (lf 117111747289221) (lf 117111747289221)) (node (lf 136355549880550) (lf 7453232280287582666764) (lf 136355549880550) (lf 136355549880550)) (lf 98965106622504))) (node (node (node (lf 4630585349) (lf 5771837451) (lf 4630585349) (lf 4630585349)) (node (lf 26941055082509) (lf 1035922479140782124) (lf 26941055082509) (lf 26941055082509)) (node (lf 14966989007) (lf 1103486372377247766) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 7674737329858134196246) (lf 2039929) (lf 2039929))) (node (node (lf 1695889) (lf 1035947767908483083) (lf 1695889) (lf 1695889)) (node (lf 12148170899) (lf 8486484157588052852788) (lf 12148170899) (lf 12148170899)) (node (lf 5973401685) (lf 7010438362724686807048) (lf 5973401685) (lf 5973401685)) (node (lf 3195179) (lf 7969876235535350530084) (lf 3195179) (lf 3195179))) (node (node (lf 12282224791) (lf 981870486714007580) (lf 12282224791) (lf 12282224791)) (node (lf 4362592311) (lf 9150666024534118629430) (lf 4362592311) (lf 4362592311)) (node (lf 123710025179345) (lf 8191291192222633558024) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506533) (lf 8191237178713918963774) (lf 3506533) (lf 3506533))) (node (node (lf 10625756967207516209168) (lf 1008911876090232872) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 5973270597) (lf 9150666030031676768320) (lf 5973270597) (lf 5973270597)) (node (lf 1941677) (lf 7305793435686459179020) (lf 1941677) (lf 1941677)) (lf 6711214091))) (node (node (node (lf 73735) (lf 981890277923356683) (lf 73735) (lf 73735)) (node (lf 3288719403) (lf 8043600170231632674868) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192721) (lf 1103489671851704356) (lf 62128917192721) (lf 62128917192721)) (node (lf 3195139) (lf 7674638252865355120666) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 1117019159478976523) (lf 2214731785) (lf 2214731785)) (node (lf 4228309031) (lf 1008906378532044854) (lf 4228309031) (lf 4228309031)) (node (lf 1558297154224275530) (lf 882780298318970888) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359035) (lf 7231979452087373643814) (lf 3359035) (lf 3359035))) (node (node (lf 85232590957989897410068490) (lf 1008892084881113116) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4362592289) (lf 1035944469373550650) (lf 4362592289) (lf 4362592289)) (node (lf 195719848542276) (lf 7674512144379207122956) (lf 195719848542276) (lf 195719848542276)) (node (lf 3506545) (lf 1044949475913236548) (lf 3506545) (lf 3506545))) (node (node (lf 55528357437477) (lf 1117009263874179112) (lf 55528357437477) (lf 55528357437477)) (node (lf 12175256455500754599946) (lf 9150593983432754987092) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 62129856716849) (lf 6125012668180596998164) (lf 62129856716849) (lf 62129856716849)) (lf 954857688062918700))) (node (node (node (lf 614411) (lf 1116998270033264704) (lf 614411) (lf 614411)) (node (lf 16040452267) (lf 7527136372163099492404) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 1103512763341062206) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 891809487940616224) (lf 3244303) (lf 3244303))) (node (node (lf 1812127763) (lf 6715389547731715719196) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220062870) (lf 8265060179407863906358) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14832853149) (lf 7231871349203642138632) (lf 14832853149) (lf 14832853149)) (node (lf 3342667) (lf 7969930279830390702118) (lf 3342667) (lf 3342667))) (node (node (lf 2214830093) (lf 864790088797028392) (lf 2214830093) (lf 2214830093)) (node (lf 13624713411) (lf 918839882871832640) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777063) (lf 7010456379322219577356) (lf 131407277777063) (lf 131407277777063)) (lf 3383707)) (node (node (lf 88859811120685952419553286) (lf 126450683117608) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 1495239061920055308) (lf 9150666047623862812768) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 974931) (lf 1044949472692011028) (lf 974931) (lf 974931)) (lf 98961818288139))))) (node (node (node (node (node (lf 548869) (lf 98965375451188) (lf 548869) (lf 548869)) (node (lf 819750800901554310) (lf 6715425585324827770924) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 112713566560397) (lf 134699301470216) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007267) (lf 1044919786011836438) (lf 2007267) (lf 2007267))) (node (node (lf 1155085) (lf 1035940071326973963) (lf 1155085) (lf 1155085)) (node (lf 62125695688745) (lf 864790091213045812) (lf 62125695688745) (lf 62125695688745)) (node (lf 14295916691) (lf 134705745264708) (lf 14295916691) (lf 14295916691)) (node (lf 3195157) (lf 891817184522125344) (lf 3195157) (lf 3195157))) (node (node (lf 14161207443) (lf 774704904525938716) (lf 14161207443) (lf 14161207443)) (node (lf 8120705079) (lf 954863182332723254) (lf 8120705079) (lf 8120705079)) (node (lf 14832803997) (lf 1044926382142177288) (lf 14832803997) (lf 14832803997)) (node (lf 3342673) (lf 8781623047872106397734) (lf 3342673) (lf 3342673))) (node (node (lf 86321998758028) (lf 1008905279020367912) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235342531) (lf 954868679890862144) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 8781343810401557757964) (lf 127008828350631) (lf 127008828350631)) (lf 126452897726475))) (node (node (node (lf 1204363) (lf 100062269456391) (lf 1204363) (lf 1204363)) (node (lf 10994466657705893576714) (lf 8264961094718503436332) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 5436465223) (lf 1103489670241091596) (lf 5436465223) (lf 5436465223)) (node (lf 8121147479) (lf 1044931880639922198) (lf 8121147479) (lf 8121147479))) (node (node (lf 647185) (lf 119852807929867) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 8486457135990288580660) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 9003002018649834291348) (lf 5682227753418909384712) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3244321) (lf 7674593222366639472676) (lf 3244321) (lf 3244321))) (node (node (lf 14295670933) (lf 7084369465202851627036) (lf 14295670933) (lf 14295670933)) (node (lf 483373) (lf 8855419040162426601526) (lf 483373) (lf 483373)) (node (lf 122610177917086) (lf 7305793433487435923464) (lf 122610177917086) (lf 122610177917086)) (node (lf 3318163) (lf 7674737344151785357360) (lf 3318163) (lf 3318163))) (node (node (lf 10671579287) (lf 105557411708968) (lf 10671579287) (lf 10671579287)) (node (lf 116561924366468) (lf 8855419045659984740416) (lf 116561924366468) (lf 116561924366468)) (node (lf 16040878283) (lf 7010528436916257636364) (lf 16040878283) (lf 16040878283)) (lf 105562176487464))) (node (node (node (lf 4630683653) (lf 126450682773515) (lf 4630683653) (lf 4630683653)) (node (lf 95119232770189) (lf 9150449846254446313516) (lf 95119232770189) (lf 95119232770189)) (node (lf 14966972615) (lf 1103489671180615706) (lf 14966972615) (lf 14966972615)) (node (lf 136905708437720) (lf 8191291199919214952470) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 1433735) (lf 1035951066443415563) (lf 1433735) (lf 1433735)) (node (lf 434213) (lf 8855446060660679245876) (lf 434213) (lf 434213)) (node (lf 6510288981) (lf 1044917586049024008) (lf 6510288981) (lf 6510288981)) (node (lf 3211569) (lf 1044946175230820388) (lf 3211569) (lf 3211569))) (node (node (lf 14563844233) (lf 1116978477548388380) (lf 14563844233) (lf 14563844233)) (node (lf 96111964126363120197550110) (lf 1008911876090232890) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 123709958062288) (lf 5534689831825006821388) (lf 123709958062288) (lf 123709958062288)) (node (lf 3506535) (lf 7969930293024530235454) (lf 3506535) (lf 3506535))) (node (node (lf 6644129827) (lf 954875276826345512) (lf 6644129827) (lf 6644129827)) (node (lf 5973352517) (lf 9150593979034708475980) (lf 5973352517) (lf 5973352517)) (node (lf 7584211047) (lf 7969885229540465754124) (lf 7584211047) (lf 7584211047)) (lf 131950455947304))) (node (node (node (lf 1237127) (lf 105562176782400) (lf 1237127) (lf 1237127)) (node (lf 4228243499) (lf 9150404814656219037748) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353741) (lf 1103512761596231716) (lf 132506252353741) (lf 132506252353741)) (node (lf 3211529) (lf 7969849208440028119066) (lf 3211529) (lf 3211529))) (node (node (lf 5436219409) (lf 85765799608348) (lf 5436219409) (lf 5436219409)) (node (lf 93696104730988573316399126) (lf 7527136373262611120182) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610245066907) (lf 6125057697579801018376) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211591) (lf 1044939578295173158) (lf 3211591) (lf 3211591))) (node (node (lf 8043492070650799079562) (lf 810742494416699432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362477601) (lf 6711590970) (lf 4362477601) (lf 4362477601)) (node (lf 61029808365639) (lf 675616912067182604) (lf 61029808365639) (lf 61029808365639)) (node (lf 3252619) (lf 1044949476047454278) (lf 3252619) (lf 3252619))) (node (node (lf 99517413499013) (lf 131948912230440) (lf 99517413499013) (lf 99517413499013)) (node (lf 14698504387) (lf 1035947767908483158) (lf 14698504387) (lf 14698504387)) (node (lf 132507192074417) (lf 855765297221861396) (lf 132507192074417) (lf 132507192074417)) (lf 98965106671668)))) (node (node (node (node (lf 286739) (lf 1080962874132037643) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 7822230229749414133804) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301325) (lf 1103489669972656136) (lf 121510062301325) (lf 121510062301325)) (node (lf 2023635) (lf 7010501420816051503126) (lf 2023635) (lf 2023635))) (node (node (lf 81000834017453136398098442) (lf 116557292945492) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62125695639569) (lf 7822338320538517733428) (lf 62125695639569) (lf 62125695639569)) (node (lf 48933972254741) (lf 1103512763877933126) (lf 48933972254741) (lf 48933972254741)) (node (lf 3227927) (lf 1071961172301299744) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 810733698726395932) (lf 1220629) (lf 1220629)) (node (lf 8120606761) (lf 8486457137089800208438) (lf 8120606761) (lf 8120606761)) (node (lf 53332690034775) (lf 7305703361494888349704) (lf 53332690034775) (lf 53332690034775)) (node (lf 3473749) (lf 7969849217236121141290) (lf 3473749) (lf 3473749))) (node (node (lf 120956816359564) (lf 1116991671687872552) (lf 120956816359564) (lf 120956816359564)) (node (lf 5704884293) (lf 8486457142587358347328) (lf 5704884293) (lf 5704884293)) (node (lf 9076870068535266394278) (lf 891789696731185164) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 85765799510027))) (node (node (node (lf 1597587) (lf 1080963973643681799) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 9150404810258172526636) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6375989323) (lf 134705744805900) (lf 6375989323) (lf 6375989323)) (node (lf 974903) (lf 7969849206241004863510) (lf 974903) (lf 974903))) (node (node (lf 647199) (lf 126452897726550) (lf 647199) (lf 647199)) (node (lf 1080969475564863632) (lf 1008905279020646452) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 48934106488855) (lf 7231790284410349322248) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162407) (lf 7969786163542802956324) (lf 3162407) (lf 3162407))) (node (node (lf 1237015) (lf 8264961085922410414108) (lf 1237015) (lf 1237015)) (node (lf 532509) (lf 8855446061760190873654) (lf 532509) (lf 532509)) (node (lf 53332689952801) (lf 1044942874816839688) (lf 53332689952801) (lf 53332689952801)) (node (lf 3473761) (lf 8191327243009885143088) (lf 3473761) (lf 3473761))) (node (node (lf 14966579351) (lf 126450682773544) (lf 14966579351) (lf 14966579351)) (node (lf 98531217821735768159698950) (lf 8855446067257749012544) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 130857723248842) (lf 8191120057635816423436) (lf 130857723248842) (lf 130857723248842)) (lf 116557561364520))) (node (node (node (lf 13221568645) (lf 136347495383051) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 8486511174787770613804) (lf 130303739076749) (lf 130303739076749)) (node (lf 6510223439) (lf 134703328296992) (lf 6510223439) (lf 6510223439)) (node (lf 2007261) (lf 747682203089240090) (lf 2007261) (lf 2007261))) (node (node (lf 1695919) (lf 126452897726564) (lf 1695919) (lf 1695919)) (node (lf 99517816152213) (lf 1116991671688265780) (lf 99517816152213) (lf 99517816152213)) (node (lf 136904298930389) (lf 6125012661583527231496) (lf 136904298930389) (lf 136904298930389)) (node (lf 3424567) (lf 7305676356389798494246) (lf 3424567) (lf 3424567))) (node (node (lf 118757323341960) (lf 864776897073512476) (lf 118757323341960) (lf 118757323341960)) (node (lf 105565935550638) (lf 1116998268757737530) (lf 105565935550638) (lf 105565935550638)) (node (lf 6778806339) (lf 6124985642184786214924) (lf 6778806339) (lf 6778806339)) (node (lf 3309935) (lf 1044953873557159998) (lf 3309935) (lf 3309935))) (node (node (lf 12013854883) (lf 1117004865827602472) (lf 12013854883) (lf 12013854883)) (node (lf 1477229061658427460) (lf 981901273039814740) (lf 1477229061658427460) (lf 1477229061658427460)) (node (lf 16175194343) (lf 8781559983183671934988) (lf 16175194343) (lf 16175194343)) (lf 810742494416699403))) (node (node (node (lf 9740061023700435124228) (lf 1035933476472012864) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 7449600047) (lf 98961818337332) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670284) (lf 134705745018918) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 3178765) (lf 8191327230915257237530) (lf 3178765) (lf 3178765))) (node (node (lf 11879456905) (lf 85767678656540) (lf 11879456905) (lf 11879456905)) (node (lf 135802505322663) (lf 8265006136212335362102) (lf 135802505322663) (lf 135802505322663)) (node (lf 999920078253867162) (lf 7453223270889304653832) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3342663) (lf 8191237165519779430438) (lf 3342663) (lf 3342663))) (node (node (lf 18143888236565) (lf 954857684640038952) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953567408) (lf 1035947767908483130) (lf 12953567408) (lf 12953567408)) (node (lf 13208400238163494748198) (lf 7453160222693544607756) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3449251) (lf 8191327260602071187536) (lf 3449251) (lf 3449251))) (node (node (lf 98967120789636) (lf 1035947767908483112) (lf 98967120789636) (lf 98967120789636)) (node (lf 44535388921869) (lf 1080987063388209238) (lf 44535388921869) (lf 44535388921869)) (node (lf 132507057660081) (lf 7305658332095684329492) (lf 132507057660081) (lf 132507057660081)) (lf 864790093561856052)))) (node (node (node (node (lf 1106053) (lf 100064618299446) (lf 1106053) (lf 1106053)) (node (lf 3288670247) (lf 810742497637990444) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 1103503963624030216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1728691) (lf 6494001593950499291158) (lf 1728691) (lf 1728691))) (node (node (lf 112710479093893) (lf 1008922873824018516) (lf 112710479093893) (lf 112710479093893)) (node (lf 91882494649641645491159056) (lf 918833286741590068) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 1531270608053633044) (lf 134705745363024) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3162395) (lf 936857579513495584) (lf 3162395) (lf 3162395))) (node (node (lf 12147925139) (lf 810733700605444124) (lf 12147925139) (lf 12147925139)) (node (lf 1405189058061565992) (lf 1008906378532274230) (lf 1405189058061565992) (lf 1405189058061565992)) (node (lf 6376087639) (lf 1044931879700398088) (lf 6376087639) (lf 6376087639)) (node (lf 3424599) (lf 7453340386469849055280) (lf 3424599) (lf 3424599))) (node (node (lf 4228128799) (lf 954863182198259752) (lf 4228128799) (lf 4228128799)) (node (lf 6778560517) (lf 1008911876090413120) (lf 6778560517) (lf 6778560517)) (node (lf 9076870067985174806694) (lf 8191093036038052151308) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1035913685531148316))) (node (node (node (lf 872488965) (lf 112155286781963) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 981879282807029804) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449862223) (lf 1103500665894404116) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 7674728322658879438870) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187975) (lf 136347495612427) (lf 1187975) (lf 1187975)) (node (lf 3959873587) (lf 1116991671688151092) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215052822) (lf 6051207670890045292552) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3309863) (lf 1044939578160955428) (lf 3309863) (lf 3309863))) (node (node (lf 84023517546408279781031942) (lf 864776894657544220) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 1116992771199893558) (lf 1564735) (lf 1564735)) (node (lf 1585320401457250336) (lf 1044943974328483848) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3391845) (lf 7305793463174249873470) (lf 3391845) (lf 3391845))) (node (node (lf 10625756950164884652048) (lf 954868679756480552) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 126457663250566) (lf 1116998268758032448) (lf 126457663250566) (lf 126457663250566)) (node (lf 130857051963562) (lf 7453340366678639755276) (lf 130857051963562) (lf 130857051963562)) (lf 123154362794024))) (node (node (node (lf 11074183301) (lf 954868679756480523) (lf 11074183301) (lf 11074183301)) (node (lf 1062944631225090188) (lf 7527091336166825705524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 16443572256) (lf 62128917192781) (lf 62128917192781)) (node (lf 210014640652382) (lf 1044926383350136858) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 2214731789) (lf 136348770959460) (lf 2214731789) (lf 2214731789)) (node (lf 134152566636692) (lf 864791188308705334) (lf 134152566636692) (lf 134152566636692)) (node (lf 136354476007636) (lf 738665108095631368) (lf 136354476007636) (lf 136354476007636)) (node (lf 3227961) (lf 7969786164642314584102) (lf 3227961) (lf 3227961))) (node (node (lf 50031738724379) (lf 8265096193911231774748) (lf 50031738724379) (lf 50031738724379)) (node (lf 105015575691422) (lf 116554004594746) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007331) (lf 7231790286609372577804) (lf 15504007331) (lf 15504007331)) (node (lf 3441009) (lf 1044943978355015748) (lf 3441009) (lf 3441009))) (node (node (lf 8338730055520019054755) (lf 116554944118824) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 99739700883462732043010058) (lf 1117009263874195540) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16040911023) (lf 1044957168736649228) (lf 16040911023) (lf 16040911023)) (lf 94561892663307))) (node (node (node (lf 106507) (lf 1080969473014235200) (lf 106507) (lf 106507)) (node (lf 16040468655) (lf 1035926877187293236) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670224) (lf 134705745051690) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 3326221) (lf 972868784883023904) (lf 3326221) (lf 3326221))) (node (node (lf 1204243) (lf 1080949679992406044) (lf 1204243) (lf 1204243)) (node (lf 1107989974220161190) (lf 9150449851752004452406) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 15101305051) (lf 1044925282630533128) (lf 15101305051) (lf 15101305051)) (node (lf 3490121) (lf 1044943976341749798) (lf 3490121) (lf 3490121))) (node (node (lf 1946378261) (lf 1116987273641295912) (lf 1946378261) (lf 1946378261)) (node (lf 5033730115) (lf 1117015860944044090) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643239) (lf 8781325796003048243212) (lf 128108608643239) (lf 128108608643239)) (node (lf 3219847) (lf 1044957173836922968) (lf 3219847) (lf 3219847))) (node (node (lf 88858040197222780681601030) (lf 1035951066443415592) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12248998395249496195084) (lf 8486511200076538052698) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1085498367919390896) (lf 7305793440084505690132) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 954862086109429812)))) (node (node (node (node (lf 1597573) (lf 864791193341919286) (lf 1597573) (lf 1597573)) (node (lf 26940786647049) (lf 819749694074175532) (lf 26940786647049) (lf 26940786647049)) (node (lf 8707854107422429315212) (lf 1103466580496564236) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007221) (lf 8191102048734865047574) (lf 2007221) (lf 2007221))) (node (node (lf 7527046280383705464964) (lf 1080980467862077524) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 954862082821095476) (lf 106114751766673) (lf 106114751766673)) (node (lf 121510330671253) (lf 134705745477726) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293467) (lf 127558247759904) (lf 3293467) (lf 3293467))) (node (node (lf 12147990677) (lf 8486313007608072929308) (lf 12147990677) (lf 12147990677)) (node (lf 34638576050203) (lf 1116992771199778870) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008928926708908190) (lf 7674701293364533772296) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3391835) (lf 7305793455477668479024) (lf 3391835) (lf 3391835))) (node (node (lf 6375596059) (lf 100062269456424) (lf 6375596059) (lf 6375596059)) (node (lf 116561924366530) (lf 1116998268757917760) (lf 116561924366530) (lf 116561924366530)) (node (lf 16108036326) (lf 7674593209172499939340) (lf 16108036326) (lf 16108036326)) (lf 98959536488459))) (node (node (node (lf 1409392645) (lf 119852807700491) (lf 1409392645) (lf 1409392645)) (node (lf 11068262641749675245580) (lf 1116987273641410604) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 16040730831) (lf 1103489670912180246) (lf 16040730831) (lf 16040730831)) (node (lf 206716307161176) (lf 8191246163922941165590) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1302667) (lf 1117012562409111563) (lf 1302667) (lf 1302667)) (node (lf 12282388643) (lf 8855419039062914973748) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 7231799291609604079624) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260715) (lf 8191237164420267802660) (lf 3260715) (lf 3260715))) (node (node (lf 819742003734659206) (lf 1008892084880883740) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4228341815) (lf 918839882200645690) (lf 4228341815) (lf 4228341815)) (node (lf 123709890961617) (lf 1044949471886704648) (lf 123709890961617) (lf 123709890961617)) (node (lf 3359079) (lf 7674737351848366751806) (lf 3359079) (lf 3359079))) (node (node (lf 1335331) (lf 105559827677224) (lf 1335331) (lf 1335331)) (node (lf 4765294601) (lf 8855392030659290234956) (lf 4765294601) (lf 4765294601)) (node (lf 16175177933) (lf 7969876222341210996748) (lf 16175177933) (lf 16175177933)) (lf 9328951336))) (node (node (node (lf 188423) (lf 1008911876090232839) (lf 188423) (lf 188423)) (node (lf 3288719399) (lf 8264961099116549947444) (lf 3288719399) (lf 3288719399)) (node (lf 101553901350691461298487312) (lf 1103490771363348516) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3318163) (lf 7969786158045244817434) (lf 3318163) (lf 3318163))) (node (node (lf 3288473609) (lf 1117024658043895920) (lf 3288473609) (lf 3288473609)) (node (lf 4228309015) (lf 100062269489206) (lf 4228309015) (lf 4228309015)) (node (lf 1558297154224275482) (lf 891787497707929608) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244351) (lf 7305766428382346068006) (lf 3244351) (lf 3244351))) (node (node (lf 87421711769747) (lf 85768618557468) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362592305) (lf 1080980466318344250) (lf 4362592305) (lf 4362592305)) (node (lf 195719848542244) (lf 7969660049559096819724) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359091) (lf 8191327254005001420868) (lf 3359091) (lf 3359091))) (node (node (lf 55528894308389) (lf 119852807929896) (lf 55528894308389) (lf 55528894308389)) (node (lf 120410416455883) (lf 1080980466318475348) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317723713616) (lf 7010456383720266088468) (lf 202317723713616) (lf 202317723713616)) (lf 1035922479140667403))) (node (node (node (lf 1155211) (lf 954875280248963148) (lf 1155211) (lf 1155211)) (node (lf 12819226791) (lf 7822284277342989189172) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 1103490773510832196) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 972874282441244704) (lf 3260687) (lf 3260687))) (node (node (lf 10134659219) (lf 774704901707366428) (lf 10134659219) (lf 10134659219)) (node (lf 4362526773) (lf 918834386253217846) (lf 4362526773) (lf 4362526773)) (node (lf 15101305045) (lf 7305658325498614562824) (lf 15101305045) (lf 15101305045)) (node (lf 3375437) (lf 8191291208715307974694) (lf 3375437) (lf 3375437))) (node (node (lf 86322065875085) (lf 918833285130780712) (lf 86322065875085) (lf 86322065875085)) (node (lf 14161584323) (lf 918839883811356736) (lf 14161584323) (lf 14161584323)) (node (lf 135805324288199) (lf 7453178237092054122508) (lf 135805324288199) (lf 135805324288199)) (lf 3408255)) (node (node (lf 88859811120685952352403462) (lf 131948912345128) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 114912724082885) (lf 1103458883646619656) (lf 114912724082885) (lf 114912724082885)) (node (lf 811091) (lf 1044957169273520148) (lf 811091) (lf 811091)) (lf 98965375336500))))))
set_option maxRecDepth 524288 in
private def p28224 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x421a1d9c021005e0eca34ec0790d390ee603583b88d7f086484b469d82ba08a435f869c8dbf1c9c37046b384d601840ce90910d66409235bc2e10d6d1ace35987670dbd386e16e82df1c3529262898a488dfb1b8c37e46978cde1dd434b50d38676287a098c0f90261434604081ab216d433e017801b074943360268faea1970c9451850c988964292863c1c903d9431605c80bd0a4d430e2f880ef04e60db415646bd8d7a08a2860c5230a5206ea33fc327126d02ce33f80b2a17f0c245a750bd81de42ee011801d00e542e6079843b01a142de07990b5887a034282ed05d011942ce492833d126d42c62f8859ea15f01ec834507d80d241f27d6cfad037542b61bc83dca08b411405950ab84ca40923bbc0f321511b9e37386f98eee1be2854c08304e20342853c2a301a1411e059904702654296034827301a1428e21e8526a1430b9435b509f85ca41a284ec0bd0559426e16c8356a13300dc04646838d0602ca33cc679016507c60f881f88ec31de43b08602a12f037c35b49918676264284ac5f105592b6e19e8adaa127017410a803b00dd424618f8346a11f19a4364505381ba086412f86b6a0670d8c14b46b780ba414c39386b703ee003c0029032a0a70174336869320a5411682281fca00b17c4155467b84620a9a32ec2752009005600a80b30cf61972360c7270d8142360e582548ddf1b8c377505da0ba02ca835d06b0369422e05c82a6a11319a4339508781fa04c2112c31f04494216240850f09bd405e0349016a10706a4840c27506a53eb634786a68d7f1d3435f470780ca012c7d646778e0e1b8c33b507f81d60924153507d8b060eda831c07f01d60924831507b84e6081a83cc33706d9405e1399016a0ef137c3bf871f8ef21c7a3b6c76f0ed91a0634080b29f971c6c39987848e171de438546bb8d763f2c14850758c5a144c32d500583520d5a3bdc77d0ef64012839c43f01a1416607490588d7b02cc33d86bca0e31dd435d506f838a15a40ff506d8ece1aca835c6a70cd31d9c334506980be02cc8238136a0cf1b1414b46dd8efa1b72832c0cd06ad19c63bb867085274084149502d8abe180c8168734a0c7014c04d505780f601840e29057044e1ac4830c7770d79411682286b2a0bf018482b505d8cf21dd4337505b81b208f4149505980fe012404d467d8cfa02ca374c7670dd1415e0e281f8a0ab0de425883ae8d97017c365505380de000c0985051809a3eaa363c6710eee1b1a827c0fd0d954136042843901a1412e82380b28d971b2c059468f8ece1a3a824c0e306ce408a823c68f208b1d9c33e46cb8cfe3f14098465f8cbe1b2a345c7750d15410e02f803b01ba407e03780b3203e1992817c74d0d391d663ac86588d5f40bc3575041833604c281fc367052140f63ba86ae8d331ddc34c46e58eea1b9233dc7770cf540ee0719036a073018410b836703ee06d435787750d4540de0da90358166407c351500d869e40341ab46918d221d3435a5033826201bc818c68b205f1dd43324687836a044c35287770d0d40b63be875ea05718ac7eb502980be04c2813c65f0d6d07c635b80b30cbe1a020f5c1eb003a07c20b5c08102d540960e281f682d7040c0b550238522408605986c5203f1dd433c501d818a031c1ab501b817202ec1ab501980d209fc80bc1c9040d4056034827f039208223acc7830bc219863308758a027188c32c8f8b9f1618fa808c04f1f41403e07782aa86a302040b5434f86a2032c1a7500d84ea0dc2368c4cd08b23f52331c6630da1402e0e781d10c3140262698646a00f189431f50058c46196a801c11f1fff187c7ff50018c620eb42594fff85720b4a7fec6390c8d3fee7f685348c87186c3214ff98c4618fa7fbc53508fa1cb438684929feb014c0f64ff38c5e196a7f8c0cf0a493fbe2998fed8e161de43954feb824206227f4c4fb0ca5191e30d86468ec71d8c301446b88d617da386c76f0e193f9e30d85990c6e19127f2c7090e3b1df438e46438b32190a7f1c4b31fc31c24389c77d0e250a76152829d01a13f7e284809303153f763038f969fb709ec1174fd98b7613ec1f184169faf195c2ef877b0efa1d4a7eac63f1fa714cc23cc76d0ede1cb2237c46f017a11e27e8c4bd1e4711f42484dbf9b7e08f47914fcf80b20e9a7d2c3831f490b4630f82d09f9b1abc7e5c7750d893f261e08d36876301ac1d84fc78dd63f163a686908aff0ecc2ba857f0c313f0e06180c900653f06035844107613efe2f985f904ee3ef622580d09f77140420e4fb98c6e19227dbc02f06fe0e0409682cf0c313ed62e186528c97186c3254fb3887a11da7d8c5a50b3e18dc3234faf80ca3eb607780729f5701940394fa9822e07940194fa784ee17627d2c08508820fa27cec08506fa3e727d1c43b0a4301ac1bd83b28a3b1484066851c9f43019407880729f3f019421d83b29f3b0ffc21c83e89f3710ec1d84f998b8618247cbc5090ca53e560e6822e9f271dac39bc7790e6d3e462e18f8f8a02194a7c6c6170c1e069c0d482f89f171da47c4c77d0ef53e1e242848700653e160e68279041d3e0e287848109b93e0626084531ef13dfe26284cd172d3df67be83070622267426189989efb3df41848aeb09862bba7bec9b9098626f24d1c3070622268a7bdcb9f09822ec25e3c45508b22f1a7bcc3ad079d) (q (ReplayFast.packedGroup 6 0x1c7c380807900fa1d3a1fbc71f0e0201e403e83f722ca231c3a7d15d22f10fde46888d90e3e1c0439b91930c4618f403e807707ee231c8bf889d22d61294251838b09721d3c2ae863f110e152c3b885bb0cc2166c22c85df0b8a16bc20383ff1ba145fe468871f0e02464c311807900fa13248aa915b0c7e22f48c388870ee60f8c3ef8731233a0e2c7ec9197089a1e5429985390a1a05ec8bf84eca33b1c2c39b855d0bfe12421fbc8d111b21c048c9807d00ee467444383f7113a0e641fd43f78e3e1c0403e807722d612941c5845507ed4676468871f0e6e464c03c807d0b76467444e916b094a0e2c2ae88b10a9617fc27288bd07c616d42d784ed04fa14642ec44e58a2e13928cec8d1072622c425f919b88fa1c2c2485199890612928cbc099031d465615c82d4a327464c423c7950652211a8c9c11f2323202c1928846a31f211c27b83251016463630f8652a31716f48c4c7df230f0c9c42351858926460e38887730c7d460627d83e309d945fe23d8493116245f6385851322f71cac2995179917a45de28884e0a2d701e403e847b090645aa8bac27b06a545ce3b5863ea2e304a4252516f8992124c087818ea2db120c27650a78536429a8b5c4e3117945a609582d4a2cf0484251516580f201f427b84ff22c1458e1508370a2c322f48aa889ca2bf0a841b7515d80fa01dc27d888708a60fe28adc07d00ee38b2770c12b05ad38b622b83f89c3738b470d82e11dc145663ef91578b7a194a190c2b7067e0c828aac47f09c51bb603086ed0dd2409c33e800b03f1454e03e84310cf1454600d81e89fbf14247ef80d100fe062a8a7c4fb09e543de0da90f70111453602a809ca297017c258876f1f8e04da8a3c03f00be035c8a3813122931a2c337514782f202228a2c61f03dd450e2a985aea283140c0c7513f80920272716ce1b1c5944f60d3810302c944ee2e1841ea1ff09d487f82aaa273022487b81b6a26f04240b2513581de44ce0278faaa26306841729028a25f07ac0f682bb05a5424615580cf08e5127602c849c8b13156c84845858b0a162430c512d8a0e194a895c509013d0e1e1c383850c311af603d8267063e1af2894c501082d449e17286e10d2207da892c6912051448e21d83b8a24311fc26e511f8382424c35781f6a23b11241dc511b85720b42089c0fb022542560799094a233019c0d680d0a22f16ec2da511585c240a2889c0191f55435e13281c500f6018433e906d21ad444613b85e70555443e16e90aaa21b02e41a945ef8bde194a885c5f108ed44261268652a20f0b4c0f7510584ea06c485b4fbd83623ef2881c5530b6944062e880d0a1ff16fc32950fd81fe04fa87dc43b076d43e602d83a0a1ef19c43524113808a0b2c08950f586fe0e92879c03702e241aa878c44707713ef61418fbca1df111c1db46898112044c3448672a1db16e42da50eb888e0ec2874c2e12081439e1f8808aa1cb17ac32950e381da0614207809ca1c30dec1d850df80620e8a86ec61b0ca51a163458684a1b712c409b50d98506176286bc1f705b20d3224ec49d074942e616c813ea15b16f4129509985c241be85586912081417638d8602a0af03a47d5505586f60e92829c5bd04a91aee03d823303861aea1bfc38106fe1862127c24f0ca540c60379031208141163988532a073097c81c5043a04e19b403742fda0da42aa17ac2f50c220bf281cc0e320711aee12e86baa06701dc82e41f180c207c27e4c061208915fe035857e9f6f01647db4fa9832a410a7bdc1231f51089603d82248efb0984819477980fa42b23bac06320dd1dbe21790548ecf3dfc7bd4131832a04c2039c06b00e51d9603590b88ec70654829475f80ee42623adc26520ad1d461e68fc880df017403741f780c207da046c0770119089e03d822682b701e40ad415d80f20572044c07701110f6603e83d8875f018c1d741fb80c207ea0ffc06103fd07e603081f883fb01840fe413780be04da099c05f026504d602f813487af01f41eb43db80fa0f6a045c0770115023e03b808e8e9f115c1f9422980f608a21eec07d07b91d2e3b787628e871dbc3a147178ede1c5a379c76f0de51b3e3b786ce8e731dbc39c47018ef21c0236bc7670dad1a263b386888cf31dd433c47338eea1d2a398c7330e611c9639987248e371ccc38d47118e661c4237bc7330ded1d163ad87448e0b1d6c38246f58eb61bd239dc75b0e751d363be875e8e7f1df439f46e38dc61d42393c7270e9d1b6e39386da8d5b1c9c35646d98e9a1b62354c74d0d51180e3b286028ebf1d7c301506b81ba01748354347863e06741338346a1570184855504181fa017c82050d58a0e3faa83ec43b20f941ee034907a9fb7020c7ed4fb98c363ee27cdc06b1f350fa604283e8813f01fc04f42d58c3e0b52103c069040d083e034820e841701a4105420980d20822106c069041908be041822e9f2b020c7ca44a38c3a128a09fc067027d027603f809c813701fc04d40a180fe0282253c61d094d128630e84a0894b187425242d38c3e0b4a16bc61f05ad191630d86448c93186c32441678102059a0b2c08102c905a60408168876b01ac1da43b780d60eda321c6370c853f061c18fc0a12f03c48284f8580d23e1235dc6bb044d41ae835806ea123156401950878b86094a812c2dd0d651b860ce806105ca) (ReplayFast.packedGroup 6 0x141424f851d14d629d426083911ebd1e362e3902c8f130b6c1fb86390c420ca4192832712be2d8c09084d311f61e3448b890d0f120cfc15b8ff7123641d43bf8ffb09f2246424087610a9a2472816c4571fad3fee30291569fef13fc8b54fcfa20a15225b1c3f705b6257c19383250652043c31c8b6311f6245c4868915067e231c48d84d506da0dc413a829f06ae06b40a88f0b80963eaa5b1c3f705b6257c1938325021e18e4310836d06e20cdc13a828506ae03340d888491f9e0a847858b6314b2231c52d4b63864a0c9c19b8b631f9f285450888c7141d2d8e1428275066e18e431b8621054243641068b630eb22ad25b1c6211e16231c5b14f0b958e1d662e3875896c72a8c55489810a263c2a4afc327064a0ca4191810f0c7218843028a0b14aa2444540833f024229fc4638a8509aa140c32985430a921704286844d151610062e38fd685b70fdc31c86210c2222c409382d103b20b6c4af832306522524493894b056e11f4200894e92bf257c49b8925060a239a4afc1d9065e2b5c5a189a7169207d42a68ae30e6a1cfc1d6856e9273144c80048d192720cbc5a048bd89763fda16dc61105a2049c1fb810f0c42234419a832905b622f44af8a3516bb41e4463495f8c420fdc093861105a2234419a832905b622f40ec8371021e0a141509079118e2d9c4af8ae296b70b7c70e4ae38a9a157a4afc73d0e6e1c443aa892916d624be2e385e0925311f425d8492917b07645ab8a330a262d6c2a6855f0e6a3e2483a8657066e171c1b582a116bd0b6e4688329066a184416881d9024e0fdc31c862112520b6c5ad854d0abe0db41b88735066e0a847c4892f16bd0b6e310863907ee184416881d911a20ca419a892912be18dc0f2820b0c0a22f45b2837105b6092c23f865309ee2d8a4afcadf0a9a0db41b8855f066e0a8439a8ae31f1224be2e38658925328e426a864b06da0dc413a8357017206c48028546917b11f40f2820b05b707641b6837104ea0a841ab80cd036206b486c88bd135a2dc45ba81f50b8e100416d8e2291a3184416881d9024e22c41fb810f0c7218dc310836d06e20cdc13a8357019a06c40d688bd16ba0c9c4af892912ae24bc23e82b711a124a61938337118e24a44818513054223b480c895b21b23c2e0fa85c71e15257e0ec892b120a0a84477895f12c207d45b7c54d0b8e157c2b68b698e7e1cd25aec93b1272231c49f48bd89aa22f42a348c788fa231a4b1c47d0976144c7fd849292131dfc2a687370abd23464b184018a9a40b21fbc6390c6e1844200832306520c9c46888b105a224241fb895096ab12ec51ec513128741d429a87978e621e121fbc7930f2e0db41b882750542092c1ab80cd21b20fda468c32506520c8c0878a891566247c5318121067e0db41b88aa704ea11f41ab81b110922b14463c4bb20ea124c438c70d0f01212626a88458a06150a200c637108a29dc199832b128610045a548458c6e23440938b5c8803211431b8b69021e1884090836d16ba0cdc23e84930e1e1c243828f890802196a422c637108a212425c88c710e229dc5b983330656250c5a5850322d5221e51e8b5d09a6221a51ec63911a229dc19983310656250c51e8b4b11bb0db41b88275053e0d5c0d481ad030e23660a480951f55234630882d3118e2da423e863915c2043c249870f0e121c147c484011fe60cdc19e836d169510065b486050c1e143428b851316de2dcc27b84ed0ca60f542a2844d08022d541c783f2918f2da43088847097a2d7245ed09702a122c608f82d2913b141c8b3487189722da425d8b5d110e049c0908870910f183c251880b0a0e21c653b83331285211e09382d29017184416947df89fe194a3c3c10102c90fde1208f7b0ab216c21d3c847074e1e1c45e83f711ba1f7c26a88c68fbf12e41fb88dd00f201f428891770e421c7c38687170e5614cc269889d116211fc7e8862d077612ca3cac48309411e1e27e83f711ba186c8c5865287f716e432943f587060ee21d3c07900fa01dc3c388c7074e0fd444e850509f2221c8bc88bc874f0e9c1fb88dd07f61e1c46387950fbe0e9c1fb88dd0c36131c32985c30b82221c23788d111b20e4422a8f588f0f1e1c03a880b1f9e1f7c196887122d715242a1837122b344141b64fcf90160fdc46e8dd18c36455a405c4ff07ea22721fdc89d0942183c32343a7874e202c44e83fb093e1e543ef85c31ba1202e1d387950fbe170c1fa8dd08f2b1e54198880a8f2b0fec19a811f0f290e9e1fd83a7093e0fdc46e861b1f9e45628b2c05907453f3e19a83310f2a04ac40543a79f9e0fea1cfc39f003e0e9a201c40308dd1c8e076809e87f745ac44e83f507ee237430d865322d6227403e80770e46221c1c7918707f51c8e2e1918887eb0fd446391650a021c84443870d071e45fa1fac07900fa01dc3919155117a13ec4438453071e0fd48c3c7030e1a45fe7e888b08e4701f403b87230e0a45fc45e84fb110e114c1c783f4a2ff1c8438684c708fe12441c988d0a2d701e403e807722ba22f48b5850509fe221c463917988a645dc391870507f145ae251860f07ee191c46e43f787ee131445851618a2214d28aec4f90906128a1fbc3f70e9f1dac7fc43f787ee16e438f807900fa1d3c46391650ca618748c791608e9f0fdc2dc874f1ba3194c30f91908e9f))) (q (q (ReplayFast.packedGroup 6 0x160c7eb51df8baa154c2c651dd84f209142dc82aaa3b70df41f45037832e0d8481b51d981f605d40ad44e789ce0d428ebd00b040d1bee1ec85cd0e4e1bea8eac19b01fa04da8e9c26503fd4746083813ea39f187c7da51cd831645040808350a397019c032814aa39301a4104802901a1471e24283a2a38b140c2a251c3872215728e0c55f0bfe124a8dfc4c7237b0e4c8ce448d8bfe12342b051bb8eaa178a8dcc3e3083d137628884dca36f170c04c8254a36b13448ae5103810a020c88151b386d60a142f051b18e721d5a751c2df1d4546be38984b4a35b07742b151ab88aa177a8d4c085010213f427850f3832643ca8d3c6370c893b9671882e11dc922ee2898517117546962f28476a347114c29951a189aa191a8cfcf890cb14626042807f005600642dd9188a32f0e642ae46038c06464e3888490a323142420e518f872612428c5c0c1017e0d5c1b65189874a107a6f3c07f01060a846f3518788fe124a8b3c03700dd15ce2b986189bcf170412a4ddf83ba2b8a6c6cddf22ce379c0ba8d8c9bbf377c728517fa19a0dc28bcce671d1605c46dc516b80fe0204281818a9bbf377c0bc8d7ca2cf05bc0b88d549b2705d46c9515784f20734104504b84e63f5a823c055013d271e4eb8391138d40b62fd85ff0965074e0e981d50c313fee03d825d0d013f5e0e482088dcf10b41bc83af0dce0f727e7c43106f215a41d74f5f81fa1f9a5bac07d085e19e20f1c2150382078a5aec12305ad2d360d48164968b18ac32c4b3f88920eda51ac2710482072c117495f92be345c10d8eda92bf085c1118d068ef71dec3b44883871e0e4c441492fa1120222492c08304f6034246ec5bb0b61221e07c80fd1a91212608483508fcf017c82347d580b600ca3c6c5550c7618623c4c0cf017a42ec10447598bba0a5a32ec1a7020604fa1fac44107e9159e0ca904b02690fde0d4827b06990abe075809e85530abc05d82a887db14248cb42db8c2218e416d82d307ee0ca4192832707da159c3ac891b11ba28522b3c327064a0ca4191861105a618144888a0b150a1006281915687db18e416d861105a60fdc1918329064a0c9c31b86210c0a10045448a81122229545058513067e41d43bf87850e161c7c39883ed0ca617042e18a8b0f1a29f21f6c5070a1213f453f8a7d07da2a0a200c327064a0ca4200856711f51006194832511ba247c48b890d067e41d43c1866106e20a14150892f12410fde1fb84010cb90fde31c82db07ee1d6430882d3080229ca3acc4d5029a0db41b881ad0e9709d41ab465d87ee184416d82d30c720ccc32e88dd0fce24fa32ec33106661f543ec8f5f11fe13542818849092f0db47e7837088030fdc16d863908020ccc198849711fe159e1b6837104ea0d5c05c81a9035a06240c381490a12012404f449788020ccc1fb82db0c722374492440187ee18dc16d88870c220b4c3108a6f0a26100424b890f066a282432e836b0542159c53c87530b8e2d7232ec90f066a282419b90750f0619841b88567850a0a844978a78892f144c1b6833720ea1dfc3c2870b0e3e1cc424b44018c220b6c1698a6f0a260fdc31b88870c721884302865312be282419a890f06da0dc432e818887ef18dc16d88870c220b4c31c86210c0a0fdc196832f065628244878a6f14a60cf42008a730a2641d43bf87850e161c7c398895f092e194a24fc36516a9125e283850909fa29b453583ed14e1100630882db05a60fdc195832f121e0cb45048637110e188430284d50a06212432985490a1a1704226840114f10fde30882db05a629a424b83f7168d125e1988a31066624dc31c8ad705662d0c31b88870c421814289849f0cae1dfc3c2870b0e3e1cc424b86530b82170c5a6878d167d127e5a185130c42183430285c50b8e2d342e085af0ca60f5428384fd16822d1423e84bb1f061c8438b85670e95125e283850909fa2d0459f8b4507db11f425d84911f060fb429943f78c220b6c1698a69066228c419989370c6e221c30285030ca6170424b42db8c42043c1fb8789093e1d6416d8333065624dc5a18b4d0242171c5a08b75146a2d1a5bac9290a261c245aecf890cad28d61fb8789093e1d6416d832b092f2d342e38333126e188426a850310921524286844d1fad0b6e3ac82db0f12127c1fb810f0c7218843028a6f14a629e4534833d0b8e0cb419786591412243c3bf81210e1629b4494847d14e6125c28186530b8629ac1cc8a748eb30b6c3c4849f021e18e4302875914de294c534833d065a0cbc504890f0b8204843298a6d0a06231c53947598f12127c1fb810f0c721884302833306620cac49b8a3115ae2d0c09085c105662d04329847d09fa140c5a28b470a1e24a425d87091f121c4c3a686570acf159c259449f8f120b6c1fb810f0c72188424f812106da0dc419b828504ea0d5c0d888490eb20a845ba8a3516ba3d7e5398331147128d651a833114dd2dd6536833114651d663ac8b6b16be2d745ba449f8f1218e424f8333124b249418088e68fcf18e43f3449f8f120b6c087863914de243c19a8a09093e29b45ae8a730fcf0db41b88275053e0a841ab80cd03621f9c5b1c4d50c951f9e32085430a8e1404239449f85b61e2453787eb0fce0fdc310860509a63fdc5398513093e194c4afc5c10b8629e43c68a6a893f29bc539851309f2) (ReplayFast.packedGroup 6 0x135a885c53f0ca5417e0ca80e30fcd40b60bc8fe981ae43da7e3cfc7075d360e0bc816f1b0504ce0d184b102653d5e7ab83c91ecd126e0358c8c8743009400b84fb09360e82670c4fb0839337e03580170046451462f488382f2035c0454697804a005c27f8882808f011c34b4cdd99ba33841dd8cde9ebf01ac0328d371a5e0eec69f4f5580ce019465f8ef58776330a71fc021002e13440964d4185ca1d8a68cc23d0119345e2e3856a8007037c10c825f0cf21f9c332800300dd33167ab83cb1ed532c61df83c51ec132be64488d3879231fa467c3c507863dc244fc1c503e12226132905e910b085488f48838a020e8243fcd37077a34ba439c5c10ca5219e10890e690c3220c43f83911131215674883c31d2520c67b383cd1ed51bae37586e91f8a19f400481329053345c683480d8c3e3e5a401c5ed0b49165637c86b08b23165430685908fef188c32b47ef87c616ba3ddc5c3013210823d6c19b1ebd125606280211f2e059a158c1e10ac500e66628495007234640358025002e008c3dd84d30f5a0ac4430881b10aa216422c8f7510e616641d2886703de1fbc4378393075a3ae2158ccc50f76134c24a8d1900d601a40328025002e0c2c15888251042208c22c88310b3220b441483a5075a0e4c8858d268563331426984950c8212e468c806900ce3dd417d88010fee1fec158845908fa20342cc88031012153482e47bb998a134c24a80391a3201ac0348025002e1eb4182886110aa116443988590b3221bc1d28867075a07d48fe47ad892a331425c8d190f6e1eb471f87bb0f621f043f0c39308fa482c80047dd9252043c0a44039998a134c01c4495892a346201ccd190072125677a8d40807300e40878d19198a32bc24a8025002e0e9425c861b0192031403580650fba166471f889f11a622cc229839308fa2224249870f0e7646b43f085c30ca613ec28f8d2d07863d523eeccc50072043c657849509721f7446788ad196222623eec039021e34646578495004a005c1d2806b00ca008c442889b111e227c1d691630f5a07b43ee81dd1d720f2467648859a32114c66284b90726126438787090e761c4c4428fe18a9a1572442c8af110a331425c83931a32113406480c500ca157481683c31fb2147c6964495998a12e444b88c111920e4c2cc88a9118a11f48008fe1092932be68c8cc50072043c25c8459112e23041c988a908fa125438787090e761c4c2ae902d07863fa201cc0391a32009400b83a5195d32c623e90011fc224a201cc3591a3232c401c8d1900d601a4901c3c307923db477440398072038431e806b00ce009400b821b00de19ac36c831905c20e941e183c91c69442e10d8ee8996332c47f4c0c9018a019401280170a4a0e946964d3589f64632658cd190192031403580650776149469a4caf80d632bc1e183c91bed32be035806519620eec6574e3f8b3238fa7b6c025002e0e926a0c06b00ca3db41e18d44998b331468c806b00ca3bd46a083c31ed138fe22c87c6998b346477a86470c7238fc1e68cc49c7f208c1e08e3e9eeb18e490347ef8fde077c4334f65898e12f44544eff8f62208c0fa88ae9db3209446281f50f6d3316035806700ca350466284af1a69346668c806b00d2019c0328ef51db235046628d051a6a0b842578ffd10453b6668c86471a323bd431b86390c963b643d887a30f820eb471f4ed9819202dc034821b04463bfc8858ed89deb032406285249ddf07fc34881369c8f032405b84711fd238e606480b708ee16fc2384d199c72480c06480c500d601a403285251c8e346477f8d051dea17c476c8223240134669018e39018a03242928e470aca12e477791a50be2134c68c4eef80d6019469e8f6504364802723c5650192031c05b806b00d211dc2ec8eff1eca15a47ba4e39a406190406480c5016e01ac0328025002e134c2928e391c8e11dc69e8f65074a0efc7ad4e47804a005c01185990f8220b444d88cf074a481c1c981ef1012077c75f4e39819202dc0348067004a005c72384770b32226c46783a507263bbc1708e389c8f01a40338e46a407134c25c920f234e4844901882ca423469c90780c50192149425c80c700d2019c71f921106aa3b9490a8633075a484a90ac33d10dd484606280c90a4a38fc25c86450c6e48441b65213818a03242928069115222bc29987291f12195c2b48f08a4230cdc90983ad242222a2909d211118938fe035806900ce38fc1708ef4a4231884822c65b208a1e12907c6390c89345e1088d16a41b13f4329520b9fc21242904c2a103d9481e034806705720bea902c06b00d23bde1d68ef6a407209441191f5104148061d687b0a3ff0eb48fec3931dd147ee03491fb0446088475051fb80d2019467c821d19cd47e667e82231da534660128017074a019468c889b119e1f041c982170436343268cc06523f215a41d687b1042e086c68c51f9a3f21ec43d687bb08fa0e4c80083cf0dea1c628fcc06b00ca085c10d8d0ea3ef46fc8bd505d8c62417480051f588fa400429991f38e261ca28f8c06b00d2019401280171de234041df83a51dd5391e77f82e11c8d469606480b7234947be8a28256a3db007410351d986be085c14b50e784be07c234bc0db033e05d426d90e70d2e47628f5c4fd031d47a60e091e784da07e28f2cfc30771478e2a985b6a3c3)) (q (ReplayFast.packedGroup 6 0x40da980c63720114bfe090818ea5fb144c5ca479f8a2e1e7a97dc5c70bbd4be69608303061a2bba2c9c5930b1e4bde22483b09d87144c2618f8a89c7055427144dd88fe1372709ce111c260f241dd8cec9c27384c2588ec29c233ae42588e108e6b153457187350e763e2439f877124e2345c2559006a5eb183c80452f389661c5c390502384c6408a978c5bf21b94bbe269915c97cb14445f252ed9f5605424b9c1e103be25ca975c63b0aae1862960d2c117614ba602880eb01354aa69548ba8a5cf286419a891ea5cb0c444c149078666241a971c303061e267a970c507024212927c9cf930c7d2fae28b8beaa2cb13e424191649fef13447fb5165894245741be9164a5bf13e4241805b00ae12927e9cfd31ff1464e8c9873ca5bb07840ef896ca54b4a9431f518f898e463a96dc39318b94b661cc919ca5af26241848a60a4a3140492852d5861a26fa969c6050c0e16322a0c5010a812456507833512294aee95d873ca5a3007483d491d866a247295ec4bf25794b3e28986568e9b0acc319874ca59b07d4755526f8e621c6c388862d08fa144c93752cb8c760bea964c71305be12d2963c29d06e115062338540a58b184432252c381e60a9a956c33112054a2e19583311481241e1988906a50f4a1c55592ad17254a1e9459286a5830bfc59852bf861e26f2955c30d255549e695f927912454afe197833315194af62ae8f931ff14aee38884988e9f46743a752b9861225f295bc30b139d2e061868b80a56b0c3c4da52b3862225fa958c3991e454abe7a38f4107763cea956c2ff16254aae18589faa5530bfc59452a7931e0c14533525380ce494a3f4cd7d1b0e19546c2478b8f160ccc192878e8f171e2c19487e8a54b1dac38f8f82a54710e423b52a18c6e165a94fc4390a814a760428f870942128c1be811b00654a6e066835488f314d423c863e97cb144c5f251718a0a0e748b8529989a6128294bc8c90a2622ca94ac1a906a545ee38f917aa51f0cac947529394e60c8c5424b61864a2d82948c31113014a3e1928b4ea51b007c0f7528b861a0c0c574528986062bb2943ca7f060e296293dd27b15094a161838a5ca507145c55752818bf618fa8b7c5090ed61c2c8b74919865224622b6c2130ad949fe388873ca4fb171c809527b860e297a93cc32b12a949de23f9275a4b2124a939c7550bbd49c631585c70cad2f3e2888513179d49be24884b324db0eec2994fe5898e12f455744dd89ba3f94248526b8a2e2fb2934c393233a1daa933c05b074949961998926a4c71c743945261976a0c2c4ff523fa47e05425b9cae316e5497e92f832506562d0292fca6d064629fa4a1c1b3128549760888928a4b70e4c7e852598e221dcc7fc5257825e12d292ac4b90c8d494e0328148a4a3119c2a24b458b8e2d122b3c05f0acd48c6490832914f12446918891097a713045e9524f951629941838ad4927f326c1998325127d326e53983291235315664d852b0a623152926c915065229b249bc32506660cac49b491192220ca4534524b94ea0ca448e5231865e0c8c4874c9b98a614bc64d46fb88621bea8e6c503239944e606b9138a3df06bc09f46bd833a1af28ecc64d23dd345e3158d16a29709848ec46b784361ada3acc0e70eb140fe071903ea24f068c8a54d1984d6449a35fc25f0d7d233e22688ce998b010468c4cb1996233128dcc4fb2371078e01d81e2a00b03cc80244e589021392112c26704491df6071877ca31310b43bc477584d21dd23b7c0630edd451602d92308a4706ac29150e383564512441c03f11051eee28487baa0af14048c4413180be04c2039c0ef00e51d7e06a875e89cf06ac273500b8aee402a7cac04920ad203e02890e28feb09e47ca47cf889609f4068448d88ae14ca11dc23b0b7a1232381c4d10a91123619283310fad0fe6142836e859b126424882cd091908fe2f1828506e108ee11d85bb0fe908ee2de87cf0b72203c11f8805072201f403b845507f21c0c39c823b0ac51e7e31686568d8715348e1423f8f3e16f42dd823f0f9e20143fa86c303ba1ce41c88562847f01dc03d85bd0f9e20140ee823ea49309cc1065247805a006c0f752458392082a921c2e12475490630a8592a087410c0fe523fa1fa054a91ec0ed014148ee0e0821303ed474e0e291d29ca7015c09648d191a20c8c19489489b270c8c194894a9b07360c6c98e52a47313fc251523781e6151a467c3c31ead20c607782ac8ea320c469f87511a8520c64678830925f00dc4975235a3621782273c10b09cd48ce0e0826b03ed44fe074913ea4630904917c1cb03d948b60d58786a067036c2159032a457155c0194f8b8c463e2c32b522986f63e6a87bc0ad014a05c411c804121ed489e2bd911ca44b09ac16e8fc8925f0354497806e89d7042c2758350a44703740374523888613a429152218b7615641f085aea43f487c91088fb03be241a910c1db03ba247290fc8e111ea078447148738a0621ca90ec1ad06a9402e30686070c26402c90dc2730411486602a809a802b01e407e819b0029485e00f83b0a42b485444b84c3111d485626484bf1151479e2b491e6a25702dc00b912b0135484e284818e9eab019c7aa83bf078638da908c5050949482e23f849090cf07044334405804a005c20283a2a3fb14f426c851ea28b13a40b3511f8c3a) (ReplayFast.packedGroup 6 0x1a403386150c1a0bea400cb690add1ede3db8cc9119601ac0348e11104a0c0440088a91182184431b8847118a3b6444b83ad240a3d943208ef2918333244658e11115223240358069004a005c32290090b32225c1d288c51db247fc4604e119992232c01c806b00ce009400b80231eea3ff440081ef1182077c26988a9112e0e941c98e10999333244628625061e0c2440088250572211c1698897021e22a490a8d3988fa4612664c30f06123be440048c99a72200466488c900d6019c0328025002e008c18788cb007218dc8d39009118207bc45481df234a0e947094d39999234e48d388cb06123be64128e238c76481a69cc8c9199215e4460806b00d2019c0328025002e481c4128309119600e480491a5074a22a444b8393197e0b842588ee89993232406480c70bb12326464806900ce3324465830f0612200441282b9108e0bd49039215066e18ec93e88c4999301ac0348cc90aa64a82664c03900d601a403388c50b8e332471193cf1df1332601c806b00ce019410d8cc91a724f3e25888a8a79b485445084bb11954f2e2c59388a7933ffc0f74b6f8c562dba3acc2630eb11afe17086bea75316e49d4513b813244ea662c0d9198946e62dd91b8a54f13f4953479589f21e52375c6392341106e02f86ea8833106c3288418a4670b7491953c78d6a19ac9e2c06f000a07e23d6c0790f594f0e14f829901a14f062689238a77f13442a153bd836614d23bdc77b1ff14eee2888ff2a773020404284f2a76f32c46a153b18c1e184408640e981d2027a9bed3b117254be69be8f1906ce3a2a93dd2f924f54ed630a860d05f13a267448186a64306c41a95319a6324c82243c483090e0d42238c0b7019211c29d9caa324162ae29d8c4bd173d4ade95b8a9ca56b4ad453e53af85721e329d6c323141138d62658e34a75704848da53a98b9e16c29cdc08527354e9e08f818ea1a70cf486953a589e210f429252a782c64a9a9d1c52509e10a9e06782a6a74309c413b85b0a73f09c4117533181724cc2845c0cb21150a9e05e82a6a73b06a41a85151805a45429cdc37d006528e6198832514714e661508258a71b185c1695319899a4c629c5c4670e453c9e25887ac9e432bb42888aee9a23344479083bf1e4d4dee0b084eea62718ec9c686188f031e049bd4b6d8a262db24c8d38b1322264a972d2e515020c3c4dc5291a6264a4453f53979e323ad41198f0ea72b0bec9c9c1070c31443605d910ca7230aec15e8032a71b0afc9c6536d80d2031c9b6538f835e05429c6c2c100654e2e19e833f134d4e2614082088007018400152e5861a4b929bdcb4f067e2bda9b8c4530a712f3e5e7937aa5574aac9b85387820605229c2c16103114e0e26384c1153d4e06240851720014dd69ba8b92a32302648c8537f823e0b5a56dc33b15b54c869908b12a63f132c98f537d86be0d8473f537b97a2145c5ec4e819d020d7c1b38e8c9d033c6c1b08e80a6f316f4906537796820cfc574537593ba0c2c5554781867a0cec57246cf8d9e1e029b9c50321b944ee284913aa57f04040c552aba5564afc5d853719592261c1888a848d7b071435e536f8a223fba9b6c067018a4dae1a982f4a6d302440c552a7891613ba4d2d2b9134a4a9a98aca8d15aa0a344c752b9a62a4ae271ac4c5170d32fe71b8cbf078638d29b3c65d03114d962818652a6c702ec05c8354a6c307840ef8976a6bf1844323535d86f60ed292cc39324b149a6934863e87f30cdc1fc5259a4b2482a9adc27506a93af631d858e9b7f36fc75e535989aa15229abc7450e3111a61c991ac88c311a423080d09feb072c7fa5343a6863fe29aac2df1fe53fae0aa8feaa45715549155353a5d600ca9a8c4c5155d4d3e1cd84a4a69b00c40f64fcb9f9612d29a5d07920e94d2609782f4a35f46bc3b4534793760c1c4cd52c1936e0c1c4cb5289a5822b22942d289061a4a12944d28915054aa69548ac0a68b1c749925343a5b21daa9a0c30b13e9467e8cf8752a0ef18b4240851720ee196a04bc09724252af67f38abca67f05540c451f7898e47da37bc6f70e794ac625d92b0a5e314249784a4994920cc4988435da0ea0d7429a4be98a22144c5f44a498a22292297ec51125f946c68d885e2a3ef11648fb527388b246fc939533d8732482c99dd27f0ac54ce608784b909254cde22a83f2a66b18d425a5333817a1492998c0cd08e14cbe1888994a2fb4cac2994475819a11d27e8c4c722fa3f427f7c38f08a6131c7f7920aa65b144c938532b8e621d728c1c62723063f42994c38f1fa14c9e17f8b9ea64b11fc26f52b9a64a0c1c95c532592f20c4452a53238c5e1962990c4c716614c7e2668b8aa63b4c6c56484c715554c6e26684cb15454c662658b0aa62f4c544d2c9a505fe0c044e25315861a0c3c1818992a6270c3418789b697e30194033815097bb2f7426384cd26252f765ee84cb17e12f765e884c517b92fc625e8bf0a62713045eb52f58a0e048426992f5094545ee842850f22f5498e508832d15011386299926309c14c46289851115594a9e9538a8ca61f25f41968966a61b09c407582aa9d1319740a4452d817a147a295c52b1e9214c4746452b8a5a14ac744530b9d163d1c2978f4ca613063c074814a934b26941858af6a60f143c8bd8f82a09f017c827530588a61334299530388b6)))) (q (q (q (ReplayFast.packedGroup 6 0x360e6c18de08fb30c9419887d8a81f006401481eea81b01fc0419052a747030c05f808501024e8a881c5bd22053e5e2e18f96a3c7021404191e2a81705d46c552418c224902405c64b028e202c3225409828e0b4a889c0b52225501e2e090dca80b04841f64fbb8b860a649e1846107be3eeaa01c25727ff03ac04e4c7b8986123a3ffc2c90ffd31367ca81488fff186c30f8ab7091e1ffc30f83711502313430e864f0c3631ec1b393ff18a531ee30e861f06e22a04626864f0c3631ec9ffc4d727f7225c2a247ff8ffe0c449fd53fda7fa0bea9fdc61f13051ffe24793fb27fe03bc032864f0a8a187c30487ff15022abc1b6833704ea260c1848a5b069603443bd931128030f9427653ff8c9e4fec2a2810f0c36187426b815298d330646348c96a7fb051464e5059848641629fdc48f0c3e2a0488fd11f06d94fe62a284d6989b0d841af8c4ca7ef14bc0cc81baa11342243af53f58786317a88fc337112d31ae1e48c6a98d30f0c6464c3d8c36447a61dcc3b18d20b8461e53f38bce169261dc2df05ba30ea9f8c5970b41456652c83091301316e26689d4989f31842f88c5a949b070410a81fa92e7186c30f89a4891f12e4087848f02a525964c38ac303ba28520edc973149a076c4fa448f821e123c4b24bd7861e265a4b2c4b9029a193c30d861d17ae45645ee448f8972043c327848f1f2a063c4b285492022313c643848f0972043c327861b0c9a187c7ca93ef0b4a063c4b28549202217c462e93f1184d487e0bc921e92cb186c30e861f263a044426384cb12c94fc60bc8259243d4fbe30f804d03de072c0f5864d1f2a433412a53ed8be216929f5cc5f078631829f4c66500dd2f5e30d861d27d22f5a8a6c40d22994fa630e8e350c3e0c342658a9ea7cf186c30e8bdca7cb187482a4fbf819a193421e8fbea7c73e540a9502181ce40829f0c5bd0aa616c2896c61d2259073e10381cf05a148b68a7922d09d94f7e8ce9172a1bf007486f53dd85760b429edc221044646c68d885629db7112c221914290533b6c4148cf69db73b6c10c82151d653b6e755821f1db5423e328818a9fab4a8410f908e9f97189c2878fd48cb718b47e5865aa7b311f431690750a2612ec7e540e989ee140c0b34049809203a29ebc05909414f567918fe388fa3f8a9d4c55327514f4e28384a4a057171c815512988ce44a29dcc5cf228535e60bc816f1af12d2e5a5833f15e54a7e13f820698433084109821d1db5308675982171d55307e6108c4502f2307a610c17502de30826eecddd1a9d456603385490a860dc48ac85430a9210f40d783710a4e4ee4304929f0ca54f460788de99f36379600f8faa9bc3357c6f081711bd137766ee81711bc94f3e6ab83bd1ab14f36017813ea75f28044c781e112ed4c2e0ed81dd159d4a7e2dd929ea54300ec95047df8c3a1f7a0e9c1d3045d4b162be8208a11f423c1484e05832e3812950c21f00dd102e329840b253f17bc0798472a53302e406684728e0713fc3815275803649d26bdc07b00f235ea810c26320421d6235dcd531a9a1aec6a85275805e0e8a91ac0ef06e13eb60ca8fad2051383616e8e0c880b0b8420252158b7a4dca542c30506022a12295c52b2615481e0e68279040d481607791ff84e60ab28d2c1eb218e0ae402b82d28027003400981f0a30b10dc2158532a2930f8c8a750db8502083285ac519253e13b27c9c50f0a693d9696282d09ebf4e44019811705a53d5e23e84bf24e93c0e27e90dc9df3110c1f44edf8c3e4eba76cc5bb21b9392e09382d69c8f184416848b5916a0fe470f4e399f26158a70fc5c7246a2b8a709c5531c23450c7e0859699930d2c1b449098e8a1e0a465c3e709d9232613d8356916b24245a24883810601fc128879a8a43160c290483b8392081a3fdc0f100ca06c485a47dd810609e406841d5845e07542d745718346436a098c883229204c2277c1f50ae10e861d0883b17e2032406285250f6e13bc28987dd0972144c3bd47dd80d2019c3ee44ef8f6e0c0c18787a30a2612e445a43a190762fc41d087fb0c7a12e406480c50a4a01a403384d70606208c17a82fb19920cdc30b877b09de229241dc8c910761fea464c8cb0072232440846578cae1eda41dc3251075236e25c8bf0918b1edc43c80390a262162430c3d50b5d0e8670888c510c20e8418783030f4622d645a88da9c231edc26683a099930314033806500420594090814891b701a403382f4918b2314465c5130f6d231643083a1061e1ec2277c4f909dd230623e84b2916b0cdc3bd48618f6e1fec28980c9018a14941d084c300d2019c3bd87dd866e230417a87e487431edc1d088110ff6195e2898038880b0b7c76f43a18f6e10141d08cc90192031429288a1116a4f34035806900ce21847818e4b1ed21f74310865b0cae0b942b488330c76236a430c4050742135a3eec06700ca1dfc38587dc874300e44628641114a181403583a10ca638e47b68f5f1eae233c1df8f5c8743181403583a109f6391c7af8861119e3d72452c7b70a26144445248c58c720314032923e880b183c3db80c9018a14944628651119633242898511114a13b420292989993144c45a48cb80722322462c8c511930c9442648c58f6e00e42898511114a13e486e48c180d2019c454c2df05ba387a24cc1110931225e286877a904b) (ReplayFast.packedGroup 6 0x4b4193832d14d1123e2478af1067e2d22247c33d06762b7a151cb4b067a0cec570429ba1a6288419f8a30836f2bbc19f8b46829f15342b7413989fa4dea096c32b0662432a089c49b022604b460341138c36187c15089a5029e04b430d861f0542044c09c875f1866123c62941399862044e16c814f025a04e4302860b028a30e417d82f917fe3e546258c330c9e063c5a68c45183e41043428112829f0a8c785412d8c36187c15094250ffe30040a482a1093630043ff8c031892304c4b9867300d204e4302860b05460a6c2e082f9029e06dc6218209025a00c421183b8836f080c469414f8c0a182c3ff82a1093630044b982f918063124609867300d204e41518c11084e04b433985c11886312460a8069029d04b60ca80e50c3a187c03f8243025a05fc605816d180a01ec07e90410d961a3c13486a7183606dc7de852f182d3006150861b0c3e26943398c150ffe312403486050c160a8c14d85c105f23eac00e8209029f30040d88edb029d3006327861b0c3a4fe25ffc04d18451ffe6248c150ce6126c14d82a10462051409784b912e6050c1768c01181a0d843ff8197186a302483f8c2317fe00d48164c35981a186c30e861f059629fc546847d0c4e30642f38c1b0caa30968d78ff8982b0a8c60a8c35184a1d7c9f385f1193930d632785490ce601a461a93e70c9e152460a82a112e6324c62a813d029e111c64591350776321261acc1518630a8c612cf0b0299305660a81509847187c607c1c903dd123e24792aa8ce7193c30386050c16186c15182a10ce6019c6078973027a053c0618c1505ee30f423285451f7e111c7de93f0982b019c150849b12e604f40a7861b0c3e30543af92f723b2304a607c67300ce186c30f82a1028205143af8c0f186e2694955813d0a62053c97b8c34981f19cc15081450ebe04bc302860b0c36187c4d292ab05ee0cdc6078c490ffd303e30e861f181e4f649484c0fa7b2186c30e861f26e9123e30d861d0c3e123c63d84bb26e91d7e033864f0a92150c23281af029d1abe00f83b887e30fc481946738542412a24dc49b0486303a337c4370cf1199e96a8988893719bc01d861b0c3a08c424d85f10bce16842b286671856326406a86af18da160c64483bf19060e7c1f5875f0ce619a461246af81aa1aba333c61b093616842f3866f01c20f0c611866700763096110806e8ccf0f0c1e4861d0462199c338875f07d60fbc1cf8c811f8231fa611c565186230a42c18c250d5f085484986af23d119be3378241181f186c24d8a4da7521682337ca4d1846035403b85c104ae0174327861b0c3a0a8c1428231093616842f885e7189e319c1e483c30856317462f8cdf073e160c1f5841d18b21d7c220826d0cde42a40c88678949b09245268c0f07924f9462e4c0f949a09249fa412d80a204b2526c249050a313c24d414f8c3e0a8c2e090a7215201fca0782568273053c14d802d0c0a182c09c80ff0542187c30d89a505f6082416c8101181e491c017801b0c3a170462488d327d600ec11083a5149a0f24a104a4d988e40c461f414f981e038406e8c4918a104e6607806d029e04e40a448d3a796160c2f9414f8c3e186c1508c9f0c3e491c607814f0042009c85393ef005e006c4698c610c3a0e941e48c5c91a7182c304810d054203dc607814f0042009c85393ef27fa00bc00d861d18820e9424d861b0bce16846488a4d0cca424c4694a4d8c3616842b28a4d11a7234c2c18c6a91a70f0c4694a4da07a1a2c10a9131149a47a444482d918fa0fdc63c4c91879230fa620cc0f029e008401390a727de4ff4017801b1882508c332805d0c3618741d28c83192e179c2d08c99077e322422084470b06324464a8c6d034609b45ba5423981e00bc00d861b0c3a424c24d8c6d074a16842c18c8328430efc64453fd81c2037462853ef8c36187423284d6829f303c03682a1029d4bde30d861d08ca2f720a7c61f0c36327c0a751d98a624aaa607c01b05463eac607504b8c0a182c30d861f2845315630d861f192631549554fa98c0a182c17d4c9f82762692607cc0f182631262f8849a981f0a8400d8973027600bc302860b0c36187497b83a50b42303c1dd8c110b060bea621d1572096095a24dc49b25ee181c30e85c1190e325c1cf85e907fe16ba24dd3ef25ee325c2f48ca1077e3234150897309361814305829b23b2310c17c8c4900fe090c124910518ee319462b8c9f00f609a411084371f51476621d813d076200ac3b24c49a7de30bc06a82a112e60b6497b8c97077e323421d849b007a181430582a318860be462491d91f35312612090a918ca06a4110903118914fbe97b86070c0a182c15085c1192e30644b985e927de3e54a10858d04ae32348ab83bd27f94766018801f23b1509616c89a4a8434bdc1518fab003e5082a11c2fb134950867cd8c96a5ef0a8c2e0844d0be650841dd83c9191a30647d5801f25ed5086a108f952846321c9f2c05527c9508e2268c68a843170422685f30c9e1874643839f284210742d58256a843193c30e839f00b61074a0fc37d07493b9675582211a0d22a64548ee4a83b0cec19e8adca83725f496e89bea83321c4905541787860eec697541589aa14723f5c01d00620e923ecc30d0f411f463ec87eb064e1f42a09c085010643b2a08c4570a71378623e84bf0925)) (q (ReplayFast.packedGroup 6 0x6bc6b087fb1a9e09ac03081910d461aa433c93c70866159469d8d58a1771fec6a7826b0322352c06e86b6a0ff35446a990058482401269dc42f1a7541be06680b908ed412e0718d4aa07f0d9c6a5425d84ba08cc81f4f9f81be4a8261ac0df06be09847ea823104661fd46a847fb9f3e41bc6b1904b20fe35946a387fb019630d4853c583041141fe83f80b9003a3eac83750a1819a02e490b8faaa09702e40658c229f3f06b40d78d551ac2412c77747fb9ab210d405c91331aae0b641dd8d5d212e35343fd8f9f1aa941fe0658c6d041141be0f88d46a097032c09e8c6d0419412603c86caa087106c2b3807b001a35441d7856522ad07c60978148800b07c433c800527d141067d58ca2a073162c88e4d19835a04fa62cc2ed18b2430c6ae4c59a26a355c62c85830776356262cc273217a0822606c2211a99038607093f6836b0f0c6ac41359a96019409a85691aca358c14a8d5b181a03bc6a9825f06ce48ec0da86b4981b1114042828301a206a46a4906f03f716ac6a841358382352c072819500ca07ec35a8fc5036a04d48148c0d06ce12c4443826d1aa635840408d6501de3ef2609cfc70db635546a581950ff6353c62c86b51f8a04d481484b11826221a62cc1c123ce48ec0fd8d6504b6097c21f8c591aa51fee13f80f11a96065488990111f561fec6ab801d1ac20dd410484b10aca34627e3c6db1aaa352c0ca8213043a444c6a78d53226a09fc0778c1f1f56355c60182d9003a0dd410485651f7e35743fd8d61096234667e381348db734646ae86db043a354c7dfd13518351b6e0318d4b032a109c07290331a9e0b7c1b081b520721a4c36d8fbea073352c0ca8063026a40a42588009110e35840598081035609841378d531aca03bc86441b59a9603940ca86a90db206d4189c333062540ce16f81c1042609ac0fb90318d6a41b47e2867d1f9b00248144d1985be352c0ca8f9f1a9e0704109826b03ee346435a8d491f8a04d42588c139ac206ac6094fbf858e0c4a7cfc0f105be352c1b0833703b206547cf91951ac6430c6a9836904c2354c10e897d0f520764031941b137e0784128904922ae10d42be8d649f3f307c6a98369043a264a785c2df1a8d3bbe32a8d649bcb37947cf4de9a476353269dc3f51ab5003e0d0805f05ca34ac33e906920da003c0ff4d2b8012002c7774cdf84fe30146a74c9f80f6071443390e71a9a08648288ca29933096c13982751a9e35540e282e5192b07fc34891d49927176c2ee84771ab932466a382ed1aa932061e08d5e83f30bb409f81052725070e0e18265042a07e263fc0ef194603cc63ec3c31ab931ee6ad83f51ab131e61e18ca2986f12c461b4c6d8afa358a635c3c71abd1ffe07890510ffd319e2c18789077131662b285d90bce358a629c06501de0342627c3c3078a357429e8d5e980303cc0588d5c8d67354c111806d01ea054c06980bb24464a8401a80051a9a30548738d4f03924f24103426780f6099c33e40a78d66328c0538d5f18020f146ac4c0188460edc3598c4f1aba328c6008d650862314c6ad40a78d66328c21180a71aba109c6ac8c11a1c202c61e48d56814f1acc65180a70162108c09e8c551ab210cc6088d6098ab0b6460e90e121f60ec46ab85650c760e1c01e82eb1a9e086c82146b3828a1aca629cc531ac201b4211813d1822054a629c433182d1dde12f82651aa61ddc6a84c51887e3042359cc1d189e35743598d5505d20bc46288d59086a300c1418d6498a30e1c7cd4c4f884e10946ac8c4b9f82356a359c6b3189303c40a946b382a6352c09d813d00ce0b64057842306c237a46ac842d086610d46ad8d611aca0214068828104fa09dc6a78d511aa6071410b90390d6605b48718d488fab0dfc3ea429580c6109403e80e507760f046ab8d5f009e44d46a981cd188e19e435186c5187e11641b38297052a085c10e82311a9e431c6a64c47832a05146a34c4585da353a61ecc3d1ac1310e03e8d630776355c89a8d53039a352c072842700c6066433c8c42839b096c12e825f04c635446a78d65039a4b12621cd4b0a5e06641dd8d57226a354c0728c418d4630fe1b381ba987b12c42558d47187305146af4c37827e351a61ad0bb017a00c41dc8c338b06358a601c43318063582618c3c11ab92b861de8ae0984747b47d54c1fa5a23eaa60dc3bb1aad305e7e08d58981b227c6a88083181a328c1ac83671aa609d407790831a9201e47e481f105c207046a38d4d22320904153489f80f6227a606c061181a2d34000807b00f20d6416c8d5107ee352260ac19103323584609c43d182314f42924b4da78e1aa435b81b51a8e05b400082dd1aaa303403c8d4902062d32606c67903e219940029222800307f47e4903d00024fa2108c211043235346518c07980a425c6ae4c05842e0f0c651826d0ad20f046af81451a96351c1b382e10eb23f340fe4c03885a109c6ad8d5d010a1fea600c57b1ac51afe35f8d4697ff42846a34b4b983a194a4b9c15512e6328c0a28d5f07820ef46ae8ae1a022355a4b9c1ad078a0efc1e18d5f1aae357421e853d23de147c00d802f020e0e8c1ff914e91a743343ffc2131a991d7e32a8d608d1f19546aa45798ad20dd421a83ae8ae715e42b946858122063a339c6731a560f0c7ac467387760efc69d460b82e2010429791388937) (ReplayFast.packedGroup 6 0x35846ad86fd0ef3136c3bc46bd8ebe041c0828c1d0d7a15cc6b146bd804e008400180d10ebe31ec0818d4918d6353c017846d192a1af46ad4c95805e1d7c64a911d1ab231ec0818d4900f209a40ce8c6b1a9e018401380210006034423686830dfa0de400183dd1bd313642934c958ebe31ec0818d4900f209a40ce8c6b1a9e018401780270042000c068846d0d061bf46b08c951ab6136c649c3dd06f2324a64acd490d7b01842d586bd1aa111b62368d610866324e88e8d5888db000c88e8d59084e35742ec846d0a4931ee01080270006034c33780d1087e35723afc021004e000c6b28c7b01a619bc0688d5d087a1d7a63dcd6519261d7c6358d4f00c2040c6a4807904d2067463d8681204e00bc8788d590ad20b74912923b0422086c6a68d53219a328a63dc435086231ea649cd6518d6353c0308103005e324c3068c6d1aca35240ce807904d200b4059902f0d5219546b08c9508863b6c117c22f0b6d32560ce80f70006149c29284d90a5205746a5833b0375324e0838105183a154c30c4c6d885610d46ae8f9b1ab131ae09d802d040d09ae0c98d4a84d309a46b2826b18da09ac12d8c47805a0822134c26b04b600b42e282691aa2311c1049143045f16f41174c4784d6096c016820704d235442d682631aa609bc6aa85c5188e3564135825b005a307416082ef0c32122c104858d18d6328c2c08fbf1ab931ae1df8d571f3a31f2623cc471ab6110462cc02f0761311e135802d07aa311c6aa8c591aca09a41318d511aa63f6c2de85af2016358a62cc02f2071311e135802f04de40e46b24c439ac2356c1e18c42988b149c6b0426b9a9e097c6a98003004e096c622826b1aaa008406882651aa200b47ed829f22e931160108d4f188a35741328d5104d635541368d65014a096c07b8003183a112c6b0835706a60b641608d4b06b216a4297939505e23eb46a34c439886328a622c26d1aca000c21f8776987b00c41da4c1384da12c42b48c94910f017c0308c451a8d1ffe215826f0cf91fee030866f04360b74855906d04ce1eb60cb8d4a8ecb09c480246e18892000c13b8c53003201ca35acd4f038235648f386b920da409c37786e1187a353c6ac81c123ce1ad47e2906d086a09b40308d4b04ba357433787651abe05146238d470cfa0b847e6476587823562370c43504da15a40308d4b0af20ebc6ab800d009e1b846b0825d1aba19bc1e08681188e357a370cd4b033219f40698faa8b0303cc12e8d610006019488986e11aca44d46ab90971a9a16046a781c10f5a35643b282750d1d1eb612e8d610ffe0ef48f38d5f0d7205143778d47096215e22c0c00300ca03cc88986e11aca09746b084371f56007c84b8d4d0be2160460f8c670b4a0b6462c8d590c8e304c6a346e184ee41ca070c3590cde352c0cc903501c106fe6a881bf044f09a41134293843a353212ec6db1ab2352c21e80f10dc2357c623853d08ee358c84b85f11a9a354c10e8d4b0be2354c07185e51aca098c21a90971a9a176c078806300ca000c12e8d4f0fba354403d8233052509762f88d530bca359413190971a9a03c412e46e1a0221b8212ecd4b06ce070407180650006479c35a906d0d521b2412e82971aa2324c49285291aaa065c0dd46e1a79e1b6e8758d6327a20e0e00f80731aa60e0c6ad807d06f6355c6ae842518d607346a580e321de311c2bd85831aca353c2ee80610cf20d9c10b90668267409c8e9400380061b6c6514003800635740998d59019a304236dc13321423562337c0e51a9504ce0018d5d026631e209ac5650bb104ce0998d47028a000c6408d5c8267000c6ae84270ff6353c0c88d4b01ca04cc2588d61036206ac6aa8d49110e09ac17290488267000c6ae8d4b01ca109c0998d55035235243d687fb1a9e097c6a981331aaa000c6ae84270786328c3fd8d4f219a353410982e1026904ce0018d5d0786328c0998d5f0172414436d8d4c826730c4001cd631a961fec6a78c1d0266354c12f80e3000504ce06680b9019617c415584771f224a62001c7fb1a9e1b846b08d3b0cde01e40048d49034e06a46a38d5502660b9400146e18dc206bc6a346e1835635240d88d550ff6353c17286e100071a440014d3b886634ec6ac40038ff6353c0018ca3212e37a2337c0031946425c6a687fb1a9e01840c880b30d023f1481390330cde351a819c7fb1a9e06b46aa82dd247519be0018ca3212e35343fd8d4f00c206440998887035240cc6aa41338ff6353c0c8911480071fec6a7866f1aaa06b40d48d471a92000c7e290e88007358c3378d55036235840d48d4b01ba000c6ac8d3b1a9201e43fd8d4f00c2064433590931a9a04cc0594d3b886e10bc6b2877d1ab504ce3fd8d4f0196099412f907e800719bc6aa81a91a9201e46a580dd036235840d68d47110e358c3fd8d4f0322032c21984b10266000c7938fc51aa609943358d51212640146a6466f9ac61fec6a78191019a02e413590bb1a8e069c0d78d491ac2352c03c80dd0cde354c2f883611a761a8c0dd852908ed34ee3fd8d4f00c206445ba86791ab610dc2198d651ab21df61c192268cdf42ec6a38d4b01ba069c6a48079035e35846b187fb1a9e064406680b904320d8c69d81bb0a5211dc3fd8d4f04d601840c885db0bca1df46b2866f0d8934ee85d8d471a9603740d38d4900f2))) (q (q (ReplayFast.packedGroup 6 0x15c434a86ef021a41a403d807d001a35446ad83af0aca083c2d682ef0c310436016810c820f05746a7802d1aaa041c0fb904b1aa609cc086c10d0aca08220fbcd55044a356407b80e31a8e041c0d184b104d241a41358eee82bb0bc40ae8d53044a35641608d650ad207dc0718d47034612c413480f7021a34ac83441f7844a35640718d4701ee09c413a8d511aaa0b940fb8570858305746a980e31a8e068c1128d59096209a407b827718f60b020aec0e31a8e068c1128d59096209a407b904b02ba3594160c7e704d701ec03e8d510b56356a0aed04b01c6351c0d182251ab212c413485690422004e3768013075d040e2198f26816705746aa826b1aa6040c00180b31a9e038c1128d591a8e0b046018ca31a96426c3b142c182ba35541358d530206000c84d826b1aa6412c2b9415d84d6354c0598d4f01c6351c172815c84d709ac6b280b31a9e038c6a3819b04d2009c001827718f60b0462986b719450b061358d65044a3564222844b087e0f720aec103209602cc6a78573044a35640718d470042009c0018423084e03446ae80f1194635046a54103a09609ac6b280b31a9e038c6a3819b044a356413480f70006033c141827d1aaa3544172831f020615cc0ae843309b23112135c0b31a9e038c6a3819b00f208946ac82690ad210d416085911aa6412c135857f19460b941d98d548b230b0406782251ab202cc6a7856901c6351c0cd80f7000609c413a8d511aaa071464c831f05ca304c25787750afe35846af86b10cde1a646ae91fd02b90b061128d590166353c2b480e31a8e0b04170810c8583038c6a380b31a9e0b842bf410d844a35640718d4701ee0084013800301a619bc0688d5d087a10e46b091271ab502ce01685910166412c90d8d52816705542c8810d01c6351c160827f01663552160c591188d04361128d5901c60084013802d0006108c21a84331aca3584140820f01a20b04086848b218916460aa82251ab2038c0108027005a000c2c8827f0b4e081c16c82c1021a122c2b98423086603448628d608b4f15941128d5901c6351c07b8021004e00b400180d30cde412c0688d5d1aa610f421c907b1ac2356c16c91268b23038c0aa93b1005a16448258d5320f60b0417c45919aaa358c2be8d65020e15fe1128d59086a15ce0718d4700f2066c236c0f704d21b2a059c19b00f2017c13480f701663f14083902885e3038c1708d46844b08940718d4705e20a221d9c27504f6354c6a8904b0432227a178cc3305e10d1e0718d470042009c001834685e300bc17883b8868f44140798d55214a0b946a742f1844a0b640718d47005a033c107828985c2353a112cc59088e35840718d470846068c21d8d5d0cde03dc13484411ab601f436541f78d22474a083c0e31e15040e34f86df0d821a6c83681c505ca08940fb8289068d038e07181071aca09dc6a982811a9e085c1418d5504fa354488780e3020e35941408d4f020635241418d5504fa354418f81c504d20bc4358410781c6041c6a9827504e209cc6aa8d511a9e11b435883b30aca0b748e943b388da1ac407181071aa609cc6a782751aaa09c46a883b31ab20b743ba43b381c6033c1d9446d8206352407181071aa609d46aa82711aa20c7c1398d4f038a09a4178d0610451041e0818d4901c6041c6a7827f1aaa09e46a8831f08da328c111828506be0bc2236c0e30176006c7d542f186d2269a083c0e30176006c0838219208109ae825856910ce301c6a64107805e31b4030904b04d6038c0818d4900f2041c0828269005e1a0481382f11aaa09ac0818d4900f2038c067802f076235642b4922485e3033c13d8d51038a479c1788d5884d7040c1358d4885e330742bf8d6281c700bc07182f107623562178c2f11aca15cc01380210006038c06880d30d7a35546358d4f0206352403c82690ad210d46a581930ebd0bc62b980270042000c07180d101a61af46aa8c6b1a9e01840818d4900f2041c0828269005e30742d38d5b0ef20bc423686190b520d5c6a882d9038a42ac358906d20c21be433e822902b21642178c0030d7a0bc46aa4779983a000c08281070d7a35542d38d5b0aca16143bc8d588b4f169c17886188ef315cc01380210006038c06880d30d7a35546358d4f02063524134842d0ef2358413580791f920b644b9477980f2067c3afd09b1f9116462a98c928ae7038c0838105005e30746b185730afe35622b9c0270006038c6358d4f0ae635941088d5318a60f622b9c105020e038c60e8c6b1a9e358c2b985d90bce085c6a942f185e20d5a1eecc431ab90f6610d8ca286ef359422584451885038e1bb8c6b1a9e040c083866f18f635746b2843b087a10e46ac84f507b2038c65180dd81ba352a071cd490cde357421c8d5b087a358426d843b1aca352c0718d5307ba16042c843dd9a9e19bc6ae843b1ab215a44f743d98422354c10d88d319450dde0818d4904d60ddc22084391ab235741e183c11872328a1bbc1031a9201e4134842318d6353c03086830dfa1d7c6ad8d65084601e413480610d061bf4340872706ee136c6b08447087a35646ae856906f2173422a83d886ef108c017801b07ba0f6c1bb83eb0746355a3afc4230892112c2228d591ac21de46ad46bd98d6353c03081031a9201e4134819d0ebe31ec35e84230892112c22286831ab2) (ReplayFast.packedGroup 6 0x14bc620401180c635940398d5d1a960a546ad844502ba351c0068003002212c46b0813500f2352487184e92282147a09ac1a51aa607340ae8d4700be352c0ca80731aba19bc21386790d4600442588d6100c6359414a8d5b088a000c61f85290a4900466a5815d1a8e01cc6ae866f034a354c0e68427032a106c09a905f0ace0eec00882d91aae0ebc899856501760834144413580e635746a580631aca0a546ad807b03f5018e0d28d5300e635740e58d59190235640398d5d026e353c108813500c5072e0398d5d085606946a981cd0cde352c0ae8d47032a017c1b386db1ac214bc0e586ab0d46197c33c875900f6002410b8d511f5a353c16c9206834b352c88980731aba19bc0ae8d47032a017c07781a51aca10ac8668fab1a9a007c0a681f71ab2319c6a782e104da40c491d41f780e635740ae8d47075204dc7e386b4834b01cc6ae8d4b00061b840d28d59052a356a039c15d029a05746a3825d1ac207dc6a980731ab212c407b85810be2359484b8d4d1f8e27942e389e683ef4f440e6904b01ee35940ae8d471a9609746b08437032a35647d084b1003a013c20d8d570af20dd46a783af0aca410c16c820a80e710ec2c086af00e5072e8258c3e834b111413b8c5282bb05146af815d034a30c46ac41a582ba35640a28ae11abd05760a28d5f1a961b6c6b0819902ba4f446ae415d82ba354c89a83c71aad05760ae81cd050a352c337844d001a000c0d28d5906ce051436d81bb1ac2151c3518fc1027e356c5ba888706d2217a0d2c3c1187105766a58531187104de6a582951ab60ea47df8d5318360194006804f22664e6c05e81c90526018e6ac8d631a960a546ad80850bba098c032842700c619bc00181370cbe05146a3819506ce1a043e492c70f5104d66ac81351a9d04de6a583670eb104d66028376821b068c0d28c908217358c61e90a6820f351c0d08bfe81ef03dc6a98d630bca10fc0018107016a02dc05d80f11a96328c0858d4f021a05746a88137026a06646288d60826b0b641118367026a355c01e922320d619ac36c8312826b097c82582d9110a35340e58223001a016c9cd80331ab60dec6ac842d026a000209bcd531a96328c6a781371a8e0034001813e82bb03dc6a98d63020e352c0788ca3087e17940858d4f026e351c0068003217203dc6a9825f04460d9c82590ab20da1b2411a8290826f0b843b1410d9892041a085c0bb026d041e6a985e5087e000c0838d5f021a472c06880831aa2042c6a781378afa1762085c2171abe04342f2843f026e40fc0854137826a2222085c21704be412c085410da096096c141827d050235546a88d4f05ba0d7c10b90ab021741b436482910466353484b8ca307960f146ab8d5906f6489a083c5e5087e11dc2398d532096000c29e8d611a9634ec0cc810d1a9e018410b810b0aca04dc083828304fa35546a882dd05fa099a083c10701a104de032806702671afc651410d80060a042be91c882170d9c825800300c2097c10b8c9f169a3544651808304fa019406840f79ac6179421f8c1d01e603dc2c0857b1946356408483bf0816355a084c4730a0211da083d057099e166a07bcd63087e17947d340e385da1a3a059c3511a91003e0068029003200ac0428d5b1ac610b46ac857b23c900360018027004200bc0718d47044a35640598d49001a108c21a8433085a109c6b28d611ab6357427483e90a46352c230828104ee0a0c6a78d531aaa09746a08ca2801b003c0068d61021235941358107021a038c6a3826901ee352c0ca87e6821300346b0800f020e04340598d49044a35640718d4704d203dc0108027000604246a990d11aba352c0ca83c31946314c2218d5b00fa1f9a084c2251ab204246a78569001a35840078107021a038c6a3826904220574009400f821a04246a782251ab2038c6a38269021604cc0fb8d650ad2003c6aa827504f6354c6a8821119be22246ae86b90dde3f3c2bc8d5b1f3a355a099c0cf021a04246a7800d1ac208946ac80e31a8e03dc051866f209635746a9834704ee09c409b8d651aa21a4c2b4813283ef04340848d4f01c6351c13480f7050609f46aa8d5103420b94857410b821a04246a7800d1ac202cc6a480e31a8e09a407b84e91ab601f408581f71aca0a0c6aa81a1213d07de0598d49001a35842748d5b09b204340848d4f044a35642b486e68217033c086800d1ac2038c6a380f7014619bc8258d5d1aa60d1c09b868d0df2042a086c1091a9e00346b082251ab2038c6a38003095e357c086866f2096041c6ae8d53019e14f41a3827704e2147c6b28d510ad2474c2ca810a821b038c6a3810d02bb06546a5410d81c6351c0848d4f05c204340718d4704d203dc365800d1ac202cc6a48021004e000c03e8d5b088613a486280d0821b00346b080b31a92000c067810d00fa356c2748526821b038c2368d46821300346b0810904f2354403d826904e6354c82580e31a8e017c13f8d5503421a0c37e810b0cf21a8c06780031a960d8c0d090c0821702cc6a482251ab2136427491891ab504260598d49021600bc00d8021004e00b460e820704124c4c2bb8d62820f0084013800301a619bc068843d1ab90036016815d1a9e041c13f800d05b2081a006c15d1a9e041c13f80e31a8e068c1128d59096202cc6a4810b021209a407b802d183a)) (q (ReplayFast.packedGroup 6 0xbac6aa80631a9a07243ea81c080c7004461a8ca28003003c6ac8011194608440098d5304be00446518219001a000c09f80a705b2001406981fd000240f405486650d66352a009c00f1ab231fc002400f800a02f40088ca321c2003c60080f4801f0034001813f000a034c05e80b70022328c60e80f318aa354c7cd90fb0eee09842aa863b026e353a002c0af1ab2003c002844703f23582002c0051aba02bc6ac80111822328a007c0051aba004465180b1015e35641bd80af1ab20ec40088ca300ba004c82580631a9e097c0578d590882356c10c84471ac22dd436280051aba11246b285dd052e0d640078d51000602cc8ba8d548167004c0318d4f04be412c0088ca300ba02bc6ac84411ab6111c6b08b750d8a00146ae84491aca17748a5400f800a357400780af1ab2004c0318d4f04be0044651821920960174001807b038a227c7fd85650d820f246ab837b223a0ee46b280cf204208a41ac833b21ae3552002c0f7015e3564002856521f5001606e8d5b1aca02bc6ac843b000601ac00280e1124a35440318d4f038a003c009825f0022328c10c800d11121ac435c90610df21b8c11485cd0bb611cc1f583db09b20564059400581ba356c03e80050026018c6a7825f209603746ad807d0022328c02e800f015e356410c85651f46355c01e901e800b003c00980631a9e097c0088ca30432412c02e800481c31eb46aa40dd815e305a007c0af1ab2003c6b284311895003e0708d610026018c6a7825f20960044651821901ba041c6aa80af1ab201ac0078fbc81c3004c0318d4f04be412c0088ca3043203740838d55015e35640358003085210dc2178d5d1aca356c141904c81bb003400180e2815f003400180e1015e0374071c0a7027d03860d28d5d0022328c07083c51abe30546a540e180c6353c0d28d5d01c2004c12f801119460864825800d0006037409f82d9000103862b480f71ac9037600980631a9e004409940638022328c06e8d5d036a03746ae8063019e00446518d630a4202c206ecd6301ba41f46ac40dd80c609e407180dd04fe3554009904b050a038408586bb06c6352a085c1c900b64f2492240e38022070465140dd80c60a0413c80cf0022328c2bb80e31ab607049d480dc81c70f542db40e18022088c651406380d2000c0318d5d209a356c07180e11ab1038e0318d5d00d2000c21d80d10056358c2c1912281c3018c6ae806900060f540708d61087a1f74071843d0022328c627847681c703dc6b185eb0b6503860318d5d002603dc6b281f904c60de4216807d20960044651805d001a000c33e86e901c21dbc1d78d4701c630da070c26320960044651805d22a619942b28fd725423532031cd630396004c8258011194601742c191e121de35346b0803b043e10a40318d65187a098c107810d07ea356c03e901e80c7160c00184490399004e6a98d630026018c6a782730b06042a031c0111946086c0318d5d1aa6004c035815d0022328c00181bf1a9a070c6a888890d62418407081fb1ab60214068827704ea35946aa842b0ff507ee0df8d4d038635446a9815d11121ac483080e100c63574009806b1ac60044651800307aa10943fd8d5504ea03443e185750af616da070c1c504ca01ec0318d5d1aa6004c0088ca300ba033c2118447089235846b2822701c219ea0e1c0631aba354c0088ca3228a02c20dfc0631aba354c009806b02ba00446518003037e199481e81c323d235446b28449215106fe0088ca30cde424a031cd530006358c009843b037e353c031806b215235440e285f101ee35940ae82a9046207ec3589061044d07ee0088225194506fe13985832391018e6b185f1002610ec23b9141183a08d403140139ac630740df81fb0be2004c1198d4f08ee08d48a08063855609c46a882751aaa0d640088ca3001a000c0b2821b00c508d623981091f6908ce0fd80f7037e000c13991c923c64292009cd6303f617c400991ff1a9d004e6b181fb0be206fc6ac80111946004c6ad80dd03830efc6ab40dd87fe11ca009c0111946037403e81fb01ee35941368d59086a358c2f881bf02ba0044651800d0006070423b8c4f1ac2352c0cc8fc900260b6461b4225843622220fdc1cb1ab906fe6ac8d630022328c06781bf03f6425463e41fb83f60a840d28d5d0022328c1df8d57081211bc27f839e83f7033c6b1801119460aac2f88c7c838300441ec41bf819e358c0088ca3037e070415585ed231a08840f58d4c838300446518b4b049630320dfcd590022328c63e815d019e03240618d630022328c00180f70be242dc21c8d65055635846ad81bf0076353412590dd0b4906fe11885f1037e353c0e08d4d0eca1d6c6a841bf83f6199483886e5037e1dbc0718d46837f41ec90381be83f700440fd8ca2838308c48f481c10d6241842d2822721ba09146a841fba446352a0aec011194605746a781fb1ab208462b48d6501ee31f20fdc56503f643ec6ae41fb8022328c2b283c926ba355a0fcc1991a9507de356866c839b01ac068802b077105762b28d6302ba42c46ae415d8aca05740e5cd59034b004463c415d84e6042a09bc1f91aa904d67d587890d5d01ce0788de4802300446b14063a04a3522008c0731aba19bc6a5815d1a8e065402f81a51aa607340318d65002235642bd922707ea0e0c6ad8d6116ea) (ReplayFast.packedGroup 6 0x161e7d385b088bf049c16b8847057a0dc48668fff029234641b64447a2c6169213ec127088e0b5a0e9c5af0b6a09f40e9444786e243340a94261819e0d5a10fc3911c71085610a88cf282e34da10acd3f1eba0efc7b341db8cba09820e4c54d0429068e28384a6800300047e0842c80bf076c4b240478ca2063a021caa5071e2a5a000c5870b1601340e481351f2a1bf416c82050e4e03bc90282ab1f560d6488d82310032006c025875b028a1d8c066843b0882111c10f845f03460db43468165008e017c2d7865123ba15142788765059600046f58de31be643dc0214765a6224a0c55c476380ca4f0c3afc34b06d91d6e0a682ed06d91d6630e8bdd19391c9e7e0858b0b0e1c9c3fa85b68e4f3e5402685bd04b11bf61d880cf017a308a37cc32514651bde32a8f4688bf393474f8dd7228e37fa0e4c04f21c202f47d5404d839201343498fab01763f5c22f86f722fe01347d5910d0d9d117e0268c0e811b023422f46f7809a0724349814127911bbe03b807d1afd1bb603c904e8dd302fc1a946e3860e25a233bcb9f0a2e2ea2046c67701191b8627f84a68dbf3e1c252410380f2040a256c6df096212b47a046df9e8612bc7a646db8db61b7c5cf830913711b7e183830513d11b6e4cc8b1f06222baa367c63b05f30ae417c448b8c321226245848900651b2e197832915ae42fc4d346c78d8e2cdc4cf831115e11b1e3638a01060a2eda363c309060e26fa362c6c50d8e249c18489548d8f0c1418889348d8b239447c830711d105d601f81748d830e2476f40479c7639246ba8e071bb639340238e428d7f4adc5c246bd897e13244f046bb8d9e0b9a35cc30915e91ad611092228d6318e492a86eb129a252c35989490d6225447f3895308b21ad47e846b192961acc4a48631075a23a44a786b107261ade2a6870f042b1cec37a87450ac20f4410a856e8d6b0e4c4a746b38c724022358c94924b6252a357c329064a248a356c5bd0ab608b42d8419d833a066c0ca81a11ca106763568193033a3822356ce051c0504d66338583006204d405d82088d57020c3e746a3835244da350c5f101e6444421f82348d3f2cb41d68b168d3715340ef85608d3315642ad85208d2b0b8475141a38332068c70546939f5602ec103469185c238ca1f8c32511fd010e6fe8df91c02010c1f8468f809a44ba344c1ad06da422a0bac0fb02ea1a22341c683030d1a360c3818f09fa4e72341d1eb02d51a0607984768cff01ec03b8da88cfb0e6495d91968cf712ac2568e2a8ceb107490c84168ce71ca4299466f89821204287905c8bf30c0457445eb88ae178a2eeccc50d8e416a2e9c44507d116a614183528b4f016c82a459ba1660cec19f892681ab03548b3459581ae02322c8ca01176e0c2c5674581a56a0c34959457f8b5a18622bcd231064a0ccc4a24575820a34620e6c1cd09e514c624085308ae70cfc83a4571867e3fca29eca6f0652245a298c5170965148608c81250065146e25e926e89df18b4967414f8c4a053a276c4f72169137e2e18d3489b3090c98644cf848e3fd224dc0ef183d125e118849a88db14149a744438b7e44a221cc213246510ce2e09398885f13e48b6442d8b724ee2214c0771af505ae0d3816a884703b48a6401580be005220dc101270d102e283929c880f13f49c24385857e4baa1bdc37b070a12921ffcfc1245210721f7d28525510f76280854887b7017c0d0868080ab01541be840707450f660d4892481bb037433983c507820ef469440dd81ba0f641e583c71a610f667a883cd1a4d037606e8f5284ff09fc10643d78a9a4af21dcc39909924f7a1d9c4cd23461cac39687370eda4a048e143af88fa45ba1c1c6f71f010de6289904486ef170489643758c6a0eb42a681f50add0d8e1c993d4868f0eb428993d481c311ec92b80e083af080c0eb43138c6a0eb427742c18582496a17ec503092d0bce268889c85e311fc8c384df021e4cfa177c7270b990b0693f855c852b18dc323429389fe4efa144c4cb2685037606e8f6284f3493c13c8af5061a2cf213cc2ff06062ef2138c199032e1dea136c54d24e2242468b426ba33e177a134c5050941099e9af82d084cb15348cb42618092052212ec71f0e5608ce0bd853484530adc3b042279ffe446c09190c6844b0cec83a421f9bda39c46cc8e151d8e3b241f7813084330e4c1c88bbe8423065483541fd89060f8c91684a483f715f486d41f983f2240419188fe83f30cb433f41cd82ca05a40d584ec8387070c0e289ca83970e1c1d841c5871e271a0e1c393138d070621984b1075d01460c58051031106fe7b88f610792350a0dac2b91dbe4d4a04ec0510139069656d8aea82bb49ec944415b9dca086c1098cf68273146c09c41598b761fba09bc4570bbd04ce2df8f8e821b170415085f88217174c8804107873a484207bc5c304b103d65f3851317ed038e5f48bf881c3183c30b82f881bb19cc1e48d32816717042e18472816328541938a72815f4d9c0a440a78c2222c2045c5bf07c64ee2031c1b10a49004e1f19116802303b404d400f8b864642006c6150c1a0bda003c42901b60fbc26d815b0d4240bc37e867507ae001c04540058bb211142da40038b76450a000c0011a8e00440f84001800a02dc05a8011194600340018c1d027e003c6ac80131aa600046a782ed05e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x471a273c50705e60484268854309ce062200bc0170dbd195e00b86aa8917005c2454489802e12222fec0170d31148600b852087b3005c1ec42fd802e0bf22fdc017245506d600b81b48217005c08545ef802e3eea2cec0172625162600b93c28a7f005c7af44e3802e4e6a24ac0172721118600b84608817005c2054471802e3fda1ebc0171fbd0e8600b9104853b005c14e4355802e3dea068c01701a100ce00b803284fb005c7c340a1a47a028407585f684d70e641eb425d8cc208fa108c11f07d907a61118cfc837b170c86e41b98c3e0ae40e5418d87320ee42fd85fd232615720bbd2d922e505ce04c913b031a0f5427140ed8bee044c09940e98a123b62064c50f0192461c45e870902e64d12064c17704ba4c92062cffd26723ffa05bc5c30132095a035c0ed08e501a630e83fa80cb005c24488cb006500e600b8588804b3fb49de4023873609a2010c2031d79005e00b876d0041005e00b826b102e0dc200bc0210eda0e84010876d1eea00e426980c51046009403580b7111e09ac0348065002e008c7b688ad03da1ec41c982a123f102de0108f751dfd01ae3db80c9016e22cc23b845923e20b847b6806a818f0efc7754025804200e406284d3111e3dd4411876d0f6e186c06480b700d2009400b8023234e07b41d288ad0b3208d4035839311660b8422c8eea818b00843b68657004100e6010876d00721edc289826b00420a54457827d111e472c087876d0072229446d81d9115a153433e888109f603a445a9296816700ec10840678d2a3834707402180ce00843e5406797e209ac1b684b900ce40747ff911b1c46043c093877680cf12e413580670742494c71f911f2389019e03381b90a7e031401080c9018e02dc3ce83030f4606f432985ef01660aaa0dcc26b018a008406480b70d0211c4150850906da1e7487f8303037a1e8a033c06700ca052471f83a0821316ec280918c81d316e48c6406b80d6019c0328f55197e1e2471e40c586e209aa010c26b06e203a401085f10f81008606280210f6e07a403580690212114c44685050372086c90141b980421edc0f480c50212114c44685090f32194427d864f092a09ac07482a1225601a403281b9199e32ac0b88cd8837300843db81e9018a0424229888d0a0a22842638065042606e426b8cf2837309ac07482a1002e008c0f6410984d603a4150806900ca005c01181091a02084c0f68cf0821301a400b80230442086c0f68ea681d300843db81e9019202dc034847711be1164074821b0b4a3c02074c1e911be00843db8459016e032423b80650b4a34fa062c06900ca03144af81b910361692062c06900ca005c01180c5231a200c3f7815a818b07a4034806510221f54180815b1066200c3ee40218fbe0d540f487df11be16743cc80c9018a02dc01080e909fe1a5c28081091142223422a838f1d2605cc73447df83d216743cc826b066a458c3f1459d84d607a401280170046140c1b8835522c61f8c46a81ed0f82077440187df0ca622841d292da86ab01a40328017004616940ad87f503dd07a613588470b3a019c032835506120c3c5f8814903d20dc41b683370fca208c412911b0fea28d4328882c8fcb1674184806500ce052408783550c4e1f9469c88208fcb211c184830f17e20194033814903d2446c71187f50d2e14fc03580650b4208520f4c26b0fca38fc0de85030ca60dc42de81e8908f1674033806509ae05422cec59d00ce01941d08127029120b680985c50b6120a609591690c2e128a40dc01700461f543d381ec8feb09ac00b80230fea463240bc26b018a0e8488d88098e960db23fdcd05042633d23fac3710fdf092c0f641e9818e02dc0348065002e008c15581e90bda056a178c51105e11f9e2de85b08fbb06f432947d5802e008c0f741bd80d2019c7d441b98faa086c8fd40a3837a028c0dc47c7877e3a5a3e0c26b00d2019400b802312be48240ad478987923302160c3930a9a0b023b6c4d517e116762688bf0895b13e48cc449d8b3a20a21a6c4ad1c6103de04c80f6867304ac9c693d284d71db49b6826b060e205c191876c84d71db4135936d17e2031c0628833069a213419c87fb0f120efc3e0806700ca009424e81488f8301a403387e71c511dde3bb88af1eae226a3bbd0070ed61cdc38581d915c622b46f0889886ab132c262888e84d74db43b680c7018a1ddc1aa87dd04d6166419e87fb060a48043e0426b818e03141aa87dd0eda0cf43fd862f0fde0c143c4863707861f1c3fa85c504d51fee035806900ce10123fac06b00d2154c2cb47ef8b3e1dda3f3c2e11db91f765f884d50cae208a3c9c54d075a15745b48d16880b1014715478980d2019c0328cfb05c232f23bbc76d018e03141aa864b0c8a184431b8777115e20b419e82ff101222c426984d50f26226c3db81b316a91dde035877706c21e2441183ad1d311dde03587771e8a0eb441147d580ca47ec10987cf842e33a23e1c5a50f5b0a542cf47a78b8246323c4c06900ce1de616f82dd1c411dde03480670d231a44773476d818e031403480670eda4dac40d476d8eda0c243d3477589ee0fea3b6c0c7018a01ac034806710f221643b686370c720d54437881b075a1dbe2028e2b05ba38623b6c879234223123b1c1590c2646023adc4ad1c5d1c9e483891d142d1bf648583331435) (ReplayFast.packedGroup 6 0x18361c4858709ae0ba408b805706e228d4084861f073e183451081ed12ca00c45044a21873e135c2de910b0b662cfc10a45b38b6216cc04280388c1b0ba402b8371146a154c30690c703da00c440d880f8c76164a306c2cf0c3e16f49f083552216161410a45878c8a469c907860d06da0dc440d8945146a16f42c3438986e21f0c2d28a350c3e1904174859f059e154c30c8a2106ab154c2de910306aa0e242da410d821a10cc40787a6968b01641d24ae183862ae674a8e6b1b8643cc69742e985d20db253ccd031dda0f2477e4a7594ea34041e08cfe94eb0f141e68ef0947728ec10b821b1a2528ee68182231dad1b263648d02946728cc17082dd1c5d28ce5ad8ee2940f340c77983c31df907068bf8a06818f031c0e04a31a69a0e92510c81b1ffe0ae48d2814305f5287e7b08d43276e0f2487d8f708d33016c1cf83a50d324d3250bc3c91f363dc2364ceed077e3bca21ccbdd09ae350c74e8ecb1e0a227c35a8f4f0cca40f421c46898a8e13dc8624369913e1a241b4429181be097c14886c90cd241b49e24a09876a0852503c2d7009648d47d5468982a21a2491f49a38446088410d8ea092cb25941b846e599da33c41dd8cea8383281c680406f80de282410d831b13461b4c01b86e51ad236540e08d9694133a941e18ea680df00ec110806e940f33f41dd8cfe85d30b4c174814893df086c063c0c707920f0c77440c7818e3bc2052cd0d0776343a037c31b0da61b6481e866b244601bc06a80a51b12359c9218d8a938f0f241df8e3c93470c6c36c866b244603544d149a7994a32ac8748ca6934736441e18d8e92e732d466c90e9199524ee22c893a90ff32c443f496b887a150a4b2c0f32121038e5f480e28e7f1cfc384495386e21bac26a8267219a22824a8c4531799038e5f7851701c52516067906484c306c41308062927745f42f1493787264cec92d481b86e20db43a5827510350bce09082f28f1b1e342fd859c91fb18943138b9a815f3e5405748fb865e24aa25fc8fd11f5123619f8b4488db049c236426388ae04dca08848d0bc646141318199207505de25f817682e7461c905810f02e52496041807f04ad248618489b48d971b2c362414b89fe049c9b3814a904b132c2628a9e894f13342628bec834713fc2688825094d052e28184d103464c240a542f38a06063c04a83ed05e613448e381a2923b13dc3d34495892a0b42488c4531535243e96e941b03ba282a485c32f06562432484c32d140d241e22c8bc492070cbc19689029203041416948fd865e0cb447e48ff89a20bf2235c5bf08d50636264818c8a6318b429848df89863f2a426c327109900862ab80208ddf140c9ac46b580761ad22bac0790ddd0ba6174857483fb017480f41b58c3e06d20e2c3eb0389067e27d81fc800f067c003454f81be3f521c6c38d0a9e15723e0cd930f82237a47dc927066a2882470c94d06522d1a46fcd931685236e5208335129123561c98af88dd3030437448d395520c945af48cf931a0c944d848cb864e0cc453c48c5a61e0cc4195896c917b4e741b648b38a064afc8a046f98df2283c1938a6c8df30cc437c48afa516283c1968a7e915b11340074173871605ca452c8a512820cbc5a448a586460ca44a742af84920aba450c36d113f48fc0d681508c5318a44cc46b993461ae44e1486790ce23ec193890e913704446f04899866624ca447c9f90986279a446c15301fe05423f2cbe50fc9222619e8978910f069c0bf8148910b24dc48848819bba35e4a058e4e81eb03d4288926a90b32164474832d11c11a8e35181a90f0e0b4a43cc879064e0c945034879943e0cc45294845908a29d41938a16892f125c1968323143d125e56b8327144104b60968497275a282a437c30d15d5219e19a83291411217e017853e905313cc8ae41db83b6062237ec6fd10520cd44904859866a0cbc4b6484d866a0cc44874847871e2f22422c325066228ea419c049031d20b60298057031d20a616183310df920960a990110a91208e328837107430db42a183a10a912086065881b81720aaa40bc98b064a26ba401c30f15a11af635e8c5a85eb200c17a48119ba639bc0b88e9a9007455c9c485b08fef26f4195898689430d2c250465b835216a20f8c47d0a26196c0f888c68feb231c9ec81f1821e07c23d1c30d156507e60fc87a306520cd451847ef8062007c0f647e597d62fd23f1cac3061e27d20eac1d50b651f7e0a6815100963e823eec14d02a204747d547d58faa0cc4192896a894b052489984a489e7120c27c81cd020213ca2c6d3b50b191f564bd832712cd14b605c852c8f9702e499947c1865e24ea3dbc1b311dd1ec630e827d0b39128e8cd877e894304f417a439d979e1fda1cdc505073a128c250839b0a410e76282848504fa14841ce84a68aab155c2aa414ba266052a2aac6130aaa148425147a3865e07e23cec01b012a1a323ccd3d7094505a608081688f131464a00477785723ffc1aa82d08edb4c7418193188e47140c1b8836d22c61d2c0d881a9238a49440c580510e451b7e04c850903150bf68b582fd108905ce28481728d57140c0c4816b02991a6628091ce8d2f17542eb80d08d2b17548ef8441228511ae152846a8d0305ac0a4467d824e3ffa236ce4b05a6079c0f2861708da14fa095c507025620a40d1923900b6)) (q (ReplayFast.packedGroup 6 0x15e422b81370bd61714142821d044616f48a18259080644fc67847398c464bec2e3873891c7446c49f46fd8dfa246c22b86a30a26130c7e94527890a1b9c88d85269003121488d9163057d1d0e4c3856d866623ca242c0070ada0c3c18484848e7313cc3ab456d9226149e471832912f513ce2a687390e8615b4571448594a60ca4486443d890a1c0c149843d09e6149c05f847089e7134427991b4890b121488d8801104b0c3c3734801a4961bb629e8627104a18fc3b591bd2499155e1c988fc890b12142ab88008c531c9c376830f060618a44ca899902ee265a400c00710020c3c489c33306062392400c7270ddb456414486ec8e4f4b8c96b46ed946225fa2abc4d10e060a4c21e855712a51a8e5088335122d127624e924a8ab313443ca901112a5155e0788472890b458c3518485231611c2242ca790e4e3fe4525876a816328e405843e18a9a20020ebc55703ad02162ac83e0804712140114065810a01920cdc19b0dd91d6630d87588d7f160435f43798c5a0de2473c651049a062c0c7810127390f3e1e78a9a8f13244c1948a6a8dcf0ccc19288e6899b2854506818d141d04e68b585030f1204e224ec333064a25021f9d15709390f3e563818d15510ee626691a308a60e44288851307e61b9c1e7439987720e6402f8562949746f448a496b9fc246b450c40858102021427848fd8996460a430d0c5246d1fce4b585488fb346ac99b85c510c11eae7bf830d01b51e8e3d183110fb11e8e3f9830f0f55189631386250f4623f2433d31f06221af2426c8cb149504a62838129031d0fc628392fe857f219c426833307e1075e15f81d69067051c4194a37864a28da570ca0d064e29aa56dcaa3152a0e3c9d94ab997ae296253cc4cb122928c61848a56923728c448d4915922a0ccc9564a31866a0ccc50a40db899a4d42046c0db0119288684480d4854f0a9c2fb4a17a5820c441848ae888eb02e423a49ff85f6050c7ff49ef8c4e30920dac4890369273605a80c1055a50322d1c4d70b463cc24e4c117024600ca346c8b1023e0b5c15e837106da1a34157c053055d09ae4ff826b1399271e1828b3a900318cc0fa88011bbd269e4798329135925565ab934316a118a631386288f8f082c92293dc84d7276c4f3826b14051b8e371896c86e7269c4aa8329169d029605283670f8d029668883730149241e22a8906934f0cbc191894692e70fa42da414f875a053a085c10b0b61259687280dc920711347ec48558b8a48820dbd41d036d1f1e66e885507921f1a423c4fd10911d8e28685c50ec504e609c80d0841f033c1074649908e19222f9cb3f21f617ca306c965120618324b2cf371a360f1479d4953a71e48fa481c3cb077a347246dce8706ce3c5246ad2a3083d2236957888d1e720f0479b488d877a0f1c79f487f9c120b847394847864e0cb45a74823819e4a6a324ca3f0646291a053c0a70c91161e1c98586834b069419f8adb1685203e066923e901334947a583c31e891fee6918f4307863d22372c4d504cd1b5636a86e517c11d469bb833b067a2b62372c38f07262f2a36ac39107262f02351c00703f11a8648188da8d173d1c69083c31e8113ce8b284f28c1b34841df8f4087c30f8488b460b80960b5a2e8cf05042e3cc22d9c84717bd165640483708b0f188c71c408f811e29e22c2c0cf017a0aaa21cc0fb0d0d016e02d8a30871321fc9db422f86fa08bc1df83c91e7d0df679c8d1b07863cda1b9c3c907863c7a174c4551391001e00382e922fe0b5a003c11f000d0da61c98fd08637141c284839e85d3001c08f82e8846b3d849db8a171a8508be68e83bb1a3d001e22f8006842b16e42e78e1083ef32fc4e38ef51981074e05a80c105550706063821713de343c68883bb1a1904364f786e4821333fc1de8cfc81fb0e7c2719116811f023c68083cb1dd5023e1e683c719f9001e0e080070b720d6430f80fd05d2048c047911b05a23d94086836906e20db430b86110c2a0aec8c586a309ae0a9483d81d30a7e042404d815b06fa2b82047c00701fa0ba408b81230b72458c1b8808f0ba217a42e783b7146a07dc876855b03d907dea0f821483c7351410d8f0881fb001c2dc80fd05a2185415d837122c6179c9cf85b081fb16e41b882e922c6179c02b8117011f48bc2d94007846a446c1ac82d105ae0aec0918007011e0dc483d815b087204241b6839f27fe070c3518ab8811f1694003c23505a21844322859f046a0db41b8827505a2184432282bb0c2a001c7e0857b045e16ba003c565046a0b5c133836d06e209d416882bb22364a7c35189530c22191431e8123057a185430b861f0b2e1a842ea806306ae206c05f8191046216f46e8803306e603f42da84f509b2142c1f582d10576446c16b836d253e050c1ac82c3000d01be0fb81e2800f01bc003831b0daa1b4c338868b12e6269c2ca80d70082023c0b88ccc800f1fec1c4821319de32dc6668cd71952001c678438999ce33646558ccf0c16340207ec5bd0b560f84a01400781fa05c40034005800a16c21aac8d515fd08d61b8860d0712161c51a815300ae223411a8369218e28c40f680290062156c4078355274200142d943558b76208c2378bdd037d08d651a80570b7a079414c829f046a16cc7d380050ab23f0a11ac0570b7a16cc167861f06aa17542c282350ea1) (ReplayFast.packedGroup 6 0x23dc4c689e71136276a041c6230d7a18fc3b886610bc2171c31186bd0c7e1dcc39880830ed502061b88068801b1874034800d07e2141c8848370801b02040349163026e188c006828501c2036c31f87710ed21d147c4871302ee15340bd830f156a0eb49c081c9157e0e2c0cf417b93ce27e41d690750a2615bc19b84b703e64d220bbc8031405036e06d830f111d038631180e10c7e1dc433085e10b8e05ec18789e502ee27da0bdcab3158a05de289893a81c3188c25c80db094e171c70f854d0bc20b143aa87610e6e11ec7f0838b04d100360348081026e188c8b185c30c7a09641298f9522ae0fcc070863f0ed23e2438981771406279c4fc938109de41d44f885c5066e00340ac41778462015c0348359010204dc2e182591f2a094c8ab863d22c60fcc31180e10c7e1dac39b817700d204dc311863f0ed23e2431e91630b8609647ca825307e6205c1638743265a14f20bbceb319ee3aac571829081c31b9c06d408183b2038412483f101010386414806919920384a02850721aa20b41d1848725c103860ec80818c4601a48b18081104a1db2040c0db094e020418783330e6a23ba041c70b0bfe08ca040c0db066613144b04069810218f4972817b01c201a494881770105038631e87a302f6020402b92e50c4e4aac26185130c7e3e2c3bd87690b8a0cdc38980e102fa4a4422e83b282fb189c31f87690e2618ec23e88c113de0ea4097858c82f74b943d1808100ae05ec0be84790a0218ec26880230aaa164c101839a82fb1314313863d0d7e05dc10f929103b20bcc09b417ba5ca11e497286270c7a4aac261817b280a22120bdc63f0ee61cc43b886610ed61c0431e86bf08a64dc41c8821f058e0ff40be836500ee2a2c3f682628103020444292e505e611e2083c38b1c7102063d18885020e063404c8080820f05ec31e92ab25ca130c312863f0ed21c4c7c483af0b82041a0bdc63d25564b94261862502f6221404c94050101041e27790750a26171419b86ad244203842908107006604ec9da82f482f718f435f863f0ee219843b587010e6e16f48e1839102f61b0c2a587d9058e2b42094c095025105ee31f876b0e6e2b8c10f8b81153103b6a078924810703b435f405782f6440c041817b00ae1ddc360842c80af18f422380570c7a0684948817b010603b414486be8343015c30e84ff07f6020a09ed01505f5015e0d08fff024e400c087808300ae379c2d4405783423ffc08b812705720b440f28057021e187c041877702f618ec2fd8007091604f4311839c827b400c7ff812705720b440f2861f0c76015c08b85fb091618f426b839f0a16439409e86cf05ee050410290a701b904f630f82b905a243947ff811700ae17ec00385570b8204f484085f6827b02e409e92ec8aaf15ec2be8596873b219c31f876b0ed21c2c7c4855710aa0e722abd1871bc2277c1888b948343020c0d0916325ca11e62ab92908343020c0d0863d02f60ecc8b192e525561eac313863f0a263e2c3b4877b0b8a1c4c19b80e108bb154c35692210f62148408343b3a2c60ebe31e86bf25ca0ecc95541a19bce1e8a0bdc63d0b41020e31e85a481031af431e92e525564a4431383af0c7d011635e8081058e24fc2bc853d008a49343b28fd30c4e11f44f784790ef6117407c81a102f61a1a040c2c70a7a3d5c926407f8102020c03f908f04ad16a64688f570f81165e31d92cb05ee165c09e85a8831b18f435f92ab031a4a4245ec39307222dea459c50702421a12034c4ff00d121e698d83cf24fa1bce3798a9890df188c31f87691f121dac39b8325058e255483a8b728bff0b1c2ff4233958a2acc553891f0a2608cc494476d8c7e1dac39b8ae3123e0ca453b45ff8e161cdc571855f0bfe0ccc164849312b111e623c893e8c5309bc2e641638c2600e40b191488bd7001c14145d789fa4a9c0324415823e4dfc04b83ed225d0a0e24284150bae45ac23882830c51175e20a84850bae141c09083f121aa1a1432e88d88baf17ac1c985d68ad73fe43b886610e8a1dac39b86230a9a3f8497d85c7077615aa3a7cff90ee219843a68159066e17148d945d78bd61db43a745d58a12484c0c58115273910563ea830910f10f5e284812107e2062420a84872421025e08e8096812717542eb869707ae024c4378351022a484a35ec6bd061e4c6a437c09323d62d148dc45ef94e629b41788a708507142404c85c31fba062c4598f9922d621bc0d5828306a217bc1b7486fa30222f2141c1b106ae09ec14188dc905300c49464789899a0c9c3c484cd15c20c9c9a18a6c90030f8c414476d8c7a1db23c4ca73099229b23b1c21716dd17ae55c830322b1121624285ea8ab30a4c2ac87028e9b404c3b1877a81db119c2dd85cf01d91ce62a6874c8007171400146fd8dfa0c1c49046fda65e2b9a379cac5031a2a9a293c5131fa504de09b911b0a4d05de31381768d972a3c2ab8a908b3b154c2ce4137826e17ae31e86ca8a4f04dc442443d887a0c0c437443d95020c1c52d4137826e121488d849c8773262419988f4826f121488d813707720c3c3c443b992fe0ccc47543b38a260eca09bc485087a2004293911b061e1bf4471857908ae0ee41948739026e29da1dcc4852236149c187843d10021bf4471857908ae1ce448f8137826e1d543ab875d0e021bcc39883b8826f))) (q (q (ReplayFast.packedGroup 6 0x6fc3bf845b089e173483a80ad0ffd0bd617a805d872611647e887b300b90bd64e882f388b241e41bc42f195460c2c5c542ed918e2e72175c35b093d0b1e31585c709e61d5c2f0821d0ec50b168f984b4847f0e4c8df84590de24f6c1e9418b8eaa08fa02fc05f0c72062c32342278d6e496a0c5c2b90c72089c4ff405f8316017c35988c5058e0b14457893706622a02164c2c905d60c2c557893715450bae5c582cd926e2e5a164c9d5126e2782163c30b065a284449b8a0e858b290449b8a42850b0e4c4db405f83161acc02f890f065622bc1b2835b16aa498a122c8d508dd062e31c861b241e3ff425c9009000e07ac162837106da1d7c1a482c7050a3f9c2f6920d059209140c58ae30e7a1c441c9893724162f8a122cb5917b62f445518bd9056a15345e782448593001c28e86f914920e4c75f92f1073d0a1619b8285000e161462980b10592001c0f8884d072611648d842c9800e1be2163c36d06920cdc3af83711ffa001c31c900909720b347f3805f0df21f5416381dd07260b22166c05f0b0a314c37c87d5058e07740f88a10859328440cf8a18858b001c15f429180be077410e822103be284c2888d1484fb3ac41118cf4818f084c063426b9d5a088c675426984d2268c3e78ce684d30874109822119f1098e2cf920e848b120482e415782ae2b0211ac393151d08ce23f860324160b14387873b0ac1087e1c9819e84330e441c186c2840b0b1c1958937173d080e3578a7b0666251a0f9cb61155501761c9805c83db07b40f7ca1d064e29ea0f6c331064a28fa0ebc45906f1075622c85332656177a0a7c46f073e053a0dfc4a309dd06ae0cc8f2283431cac3bf818c833f131c315834683331c243858f890e560636289835c83172b145f68a4f03c224da0becfc107fe107a02ec45923ee46fc93984c70de21cac3aa918507a614e42f1805d01be0d940cc902282f7114c7e84177898e11f449c414f8daa04e426b8bdd1eb104e65e3895117f9015e8c08159002645243e581ab0cad0156546832314f500360068055003200a40f6911b0fa1015602b8007001a015415f412d82de421202ac057001a01541b882fd06da09d425c8337069604e407980d108ca0aaa02ac05509721af408ac12127c60fc202ac00d00aa3fe43b587370e161c7c08a812d029e284c5078a15099a1424178414f801a3fe43b587370e16188c096871f064e17bc536850907322b82096c30f066204b44b741159ff21dac02a8057001a1f541878115237a283a08ac7d5061e3fe43b587370c460c9c6ef811514ee29b42e78553073205645704055801a0154283812103120fc47ca86808273225c8e2412d858e0b248e0411591960cc4193856b0f1229dc2a9874e821709bc981405582420fc4256840700aa10bc3e58525208e033c22583d703a9024e39b870b0599015e02b80930c46400c08a8e3502150456006805720060c4442c410b8c7e1dac00691bd0d4103de26893ab0d55036e34b88dc812719f402b40698b72042a02bc12d001b0034003800d1ffe049c801810f0b51008611685d6801b01a402b800d06e20db414f82990696024c31d802101b604dc8b582f3012e093412288e7008e075c09c811d0911036e1b885c3124a036a049c069001a015c8b1836d06960dc414c829f050a0084049813705fa45ac17984b90b12188c31f876b0ee21cdc330809711ce14648e2844d0bc605dc10c8fe0812f0e7c28180451f2a194c6438c65183208840e14093804201a4006836d06960cdc1b882990b86140449283a108c212e49fd402180d200341b6834b06e20a6414f940f049609242388021008b140c8e686530c1204e2010c8250dd90036010805700d2458c022800d0c7a01fc35e84d70126170c2848080812718f426b86bd073e11bc7b08f710386086418784550d95020664e865280ff01fc30e940507e204844598507012a0dc412181d704fa005c252927507461e341bd82eb24810086034800d008a02dca07882900ae1af4040829f01ee025c0f780210406128404940f7816e015c8b1863d21f211bc82884d7037d02de30e83f10242435404a824927923324243838481073e547d5804f08410116034805722c618f404186bd016e04dc2e184d70eb2011476540e184422882022c3590ca613ec02240b781061af4006806900ae18f492388291ca6135c933814d016e0dac8668234816f18ec02b82ed0aa6164a041c083026e170c05b40db8d2a162205bc5050c3a194a041c61d0106170c2828652810720a4006863b0c3a015c040824b0482020c24192df070a07ba041c5530d2a25ca007c39313b50036006805700d2458c31e8bdd09ae045404180e1001e188c31f829f02ee03dc3b887690fba153405b83ed0e8a3e24389814102f6455c0ad4083801a18f45ee805709ae0454765806922c60d6409b85c30c4618fc3b587710e161d140be8285010605dc06d830f0426053c55a417d97ba135c76582310b4609641298f9522ae350c782825f0a9d045631e800d09ae2f7402b882924ce02048668a1e81ef0f3c187826a801f038414280690c46003435e863f0ee219842f1844d01ee170c28480b701320fb400789250316455c08a84a10b120f7c1a840f78c461af431f87710cc217842e38817061e1bca070c069001a1af48b1836f01ee0cdc437887881b7) (ReplayFast.packedGroup 6 0x92404b4005800a089402a800d002e081408680ed0b223f9c35981b500be020403fc38f02f5017e23e810d0246116426085c3013214242898fd10a660e2c39587bb0e160914249810f0d09005e002822500aa003402f807f09ae2f74104826322c6169400b8f61071e04f40a785b3047e2f0a09ec5c3013214241f687bb02fa1f7c0a0838880ff003430d8fe71ffa12e41b683371f2e08cc03f8ab1064a2d9a03fd07506f21dfc483870b17924ca45ef405f800a089402a86b300be01fa040cb7f13960c2c54b4005801a0014102810d01da164426086b3036a04f40d0830b0f7a1ee409c89fc800b08940b68055046200341ac826b0b42001426b8bdd04123a7400b8a1f1ec23e541ca8dd51fd209c40ca819717e64f645fd4017873e0c6c2e18080800b0154112826b0b42458ca0283f1000a11bc7ca803121be2822002c22500aa43541f88f950242106c04a850722c6005c019837107020a6426c824d000909ae90791630b3d098e3f18bfa841308245f041b5836a275a0dec4fb037908fe483852681271304049423395860c945b84225801a1272063c459018d08264eb830f1549073627d83e3039908163338311061e2a1a0f9c3b71ed1077628d87850449024e9c0871b012506d6552830b171904e6263813883432a94565818d8a36024c0bb413d950e21944348bb3171a04e6289851b02ee47d43c287150e2e116c22784ef20ea1c2c39685cb125214d4088903682474984566410d95864d045d540ed95622e6418589e2818f14cc3cb927081271e1438b872d031901762638bd280ab0034422402989c61072007c2171e6900360149003001e0154006837280ab001c014c00d001e00a440a832510a100a6007800d00520154014800d001e031c049805d02da14a416c835922c60c542d286d70d4e028c62b8400818f00a4006800f03dd00a604980c70052139c006800f040a4dd2063c00d001e49e4014c093001e0034014916308e20dc41b68299053e0d2c02e85a5018e03b412582490089031e0ef80c681db31947c886d5073e3b02049c00d001e024c02a8093001a003c94740b78652248a049c093001e00348b181ec80bf0dc415291630a0e04841f8912d031216fc02f904725c1024e007800d01262b544c780ed021a048c55580b71591048e007800d15922b540908459156e00340078ad515924c542f1875d0e622a341b285390a6e12e4287915d15810436007800d24f203b6007800d012600a456a8ac9131e0b1c569805d00fe2aac05bd31d047d01fe05b85a500fd024e014805d0126003400780ed02170c945bc40ed801a003c19281f316ee2db4007800d23ee2dda063c3251365024e1f890d5280a025402f8121001e00349e985a521be04e423793c91bfa0b2c764405f9f1a121a02ec00f001a080a015c11113b900a600681ed001f18e43238029001e001c31c8fff02861ba417c40298d66003ca0780c3018202d401580190052483c7d583b1074a017402f8fe7041209a42f880c70219017e375800f00be024c07686512745024e3e8800e80bf003c35986eb241e167c02e9103017e030c28f801900560e9405a8fab281e074c148826b04fa22ec1c9889280bb1e843d787b50726496c387873b05621e6c2de80ec801f1bac007402583ba24da007c05d1ffe446c012800f2236001c0ec867d2006017c1668937065e257202fcb8b065e255a012c6391fce191c0a18092801f18e4323805f00ba446c3bb80311ffe048c08b810f046218e40a182f901260cdc0da84b9000e19f4801810b001e2fa476f847b027a02b4249802512c104f64ad894317a9003e09e823f001d04f65e7832f11da0a3449d410ba5fa042c1768b90821747dc0eb8b86815b231c1b0896281270ae409e82f880bb017c31c86b300ba3f9c32384b90126458c056810b072606845578ac524b60eb431886b683430e4c1858bad172e1a6c93f925a821727dc16089e0815b0bc44ea40938592098c056805d0c72191c25c805f1fce024c0858a81064629ba085d25b0e121c2c389817703422a22049c3930c72191c25c85c11fce0c2c0498b9b0a9a18ac34d82330e7a2e5438884991e061ac2049c39301261dfc395830b24b61c3c39d869b074e21b428981bf06d241d419985350856042a164c2630d66497a131c05d22c6017a056c05f0d6601747f386390c8e12e48b182f3072602b44c1819f131502b61c980930e2a0cac4e0817713710176359805f04c602b402e87f70592077c949405d8aca017492f84c703560bbc5ce830b15690bbe1c9847d24b6146c1b481bf0c5a144c384870b0f0a116c2278713034241d425a887504de0bbc1ed41ab898e08fa02ec23105e6003e263805d001e270c0d589e685e7260419589b6815b098c2b286b300be02b417982fb06922fbc563835d83be24da1a4cffd0972017c1a48aaf24b60e4c8de870f127e1d542de855301d21c143ec8a948693077c49b832516c90bee551832516b10bce4d68325130d02b67fe84b90462003416c80ad05e60bec1ac8349156a0c541c983690a361b4c0df844f0f0a1ccc314907486930c641928b6a8633146c3c2934a85f73ff425c823e85e73ff425c88d305f60bcc54f42fb864a0bcc5ab42f58a260de41fc893a815b0d6400682d906321b4c36b873305ea26344ed800f0f921f144f380931fa2)) (q (ReplayFast.packedGroup 6 0x2c418f861b062a1c3c2de8ffd097224fc07482c084db09b45614315a5260c5418b431fa5260c5e56480050bd62b0a18ac31501d2326a18acac3152a02c42de82f38cc21c1439d91c30722152c3ec42c1a25a483456d406f8e161c7c037426d85e62b2455783ad0582134c3c9826d07161e543b242c185820be2179c63d1586057600285eb02b90b8e3fb829b800a2a14577830b14bd0a5e19f9076852327bc16f877a84a30a6c128829716ed0946128829b14e600141484297800a0a5a14dc9ad000e001413c425185b6094214bca7306062b72148cadd05fe2d1a128c2510c8d09e65a3830515b909465b284d304a107261c981c884a3001c53982f9135a0d745b84163991a0efc64340238a0a008c1da8f690a3a120c02b879902c620020fdc1df267906ee903901904a506d61808ac082e7001468c4123836a273a086c30501db001453380ed126a048c002810c81db10540028ae50d1a03b20b4c11f26fe140c416912e82cb2bcc0cf8aea81b3035c06c8e8281cf0cec3a640db959a0bcc31e800504f103560b1815880df11fc0b94061823e036c04e80e713223b8c0308d21028207ec7458a331c5e264c47281b3022e2674037816502d2020448e908a80df399c8bc909920b23c3a030c0db013a039c4c88ee300c201bc78c825f01be4be474589930f5223a451982e3024e44f4733917903260354332866b0cda19e4354865f03760a5c28a84512089035603692230d6a00f475a8f3b0846169c345406f80da036c04e80e713223b8c1618e8b00de035431e86c502a244f48bc40d581ce264406d82c3013a3b8c745806f1b72035433586d904a228cc18b42519322036c6dc913d22f224bc118908b21f901be83192e91d6a08c403786b483f7036c04e814125f228cc4c940e7813a039c148809d01b6039c128829b023e28ec2cd81fb1a060884754906302a2368489e81711ca907ee10982dd04362b5c6798a351a160c7c669913d02a1039e0258faf0536036c04e81411466207440c8ad70096043c16185d11f420d241a0834306963b5c77e8e771c3a039c0938ae9062a1094213842b1df607ec779434b8ba2207440c810f0586085c73f8e251e5a03940938ae9062a1094213842b1e563ca40fdc77d03f50c562b386791eae1b4c18a43499dc6085c78c429b81b64be438380db013a09441b082919cee086c67142519dc6086c69040dba6c6036c11bcfab0036012c68c814c840f262c4e082ff134107ee78382171e65036e06d80cb247d036e90e8150813b02749b1929f003a3eac17d409d813a081c1338207013a0d3406d920704a24e5c11b86470c9618dc0fd86ad0415094606d8990846f259c4b482ff12d9081e1a4809da40e027441d924505024f8406d9207069e264404e90171e323c3c1a582371b72014c863409d934a4dfc06d9207069e264414d93970522081c05d834b04a2421c04e82d686971b8c4bb42919106007414840db8696269406d8365a02e0a6e9ee907a852300c424a40db86960d3c06d924506ca088410e829081b7481c1a5834f01b60a4410e8365009a0a6c5268d4286cb0d944d2429ba40e0d2c1a7883b009a0a0469087810d724f84145829a86cb4dfc75a84850f010a464d2834f1a263c64026878126fe121206dd20706960d3c11182211e623c3478c8eaf03f615dc3c0883b1e660c4418480c10176032c32a8ad701b616dc9f08f2f063e1fbc1488e5e86970d341a5822304420d24757434d852a49221a5c34b052a082c106801d01763eaa1a5cd13043a33cc1a4c2952489089e25e822685f7001444f42f9800a0be458582fb13a90be617c8b8a85f7001c1808aa285f32c2c18289d485ef0dc41b682750555029656480a513f50a0e00282830e4d0bce002828285df001450b409585fe2602010c5bd04b242b404a802085db281417682ef17750bb6176800516760c0450242f1a8324eea177c005138d0bb60038ad285b3001436342cd800a165213ec68b00bf09f402f42cb800a4a1a04bc0970eb50b2601b803f19650ae61878a5a85630c041848ab6854f27a418189828533001421e8ab7264e2c7a148c4e91df10a163bc869083630db400281b1201909f61e683c51e7d09c653a8a0684d716ec33a426383d6319411fd3af047e4c2c9b08a1c847f28049858a50846712d416f9074844b13548d0864b0c6e167a104c4d505f90816002834e837316f49f092071c2506d654e83011609068600292b8832f00144d2417b93060bfc4cc414f9dba086c68d413d89864a9205fc0bf027a24d205fc5bb101a02fc533413d86522b92091c32f15ed04360038a6681db0c8c57b40c39f8243ec9ae8416817f0c9457240a586022cc2040c0cb0101025e33d834c810302e4156405f9a3a0f0468f4017819e4272006c285137d0016002805f002e1bac0068080802f0034002805f0102025c31d805f000a005c15c861f0186030405a8019001a19f47f382ad08ee3eac0dc801910d643d40524097800a030c05f801700be1ba415c80c1016a00348e482f70c7202063df886b0622235a02fc007002f00140068807064a210a002c00d000a005c80188a480ab2e4c5d88bbb033e2e7a022d0fb076e2cfc1534017800e001600680050dd6005c1028590802f015400286eb08e20dc42de9163001a16941b6834b053e0a6424e80450132) (ReplayFast.packedGroup 6 0xbe08580da8043008415882a68043001415c89988027154c0094009800a00bc010800906221e92017c009060e00860108007000a00242f5882b06062012010c009000a207418487a88017143c7c184810c620eb426092f28013041c004800b0f220ca441a400b865e0024083878f06461e42004c107001221ec08687cc8013041c024800900161f6c19187d680170c9c196883480130164010802f0aea01dc03e807b1b5600246db910d07b1002603e802f00ee0084004806b1b9d0026010807700fa00bc2ba865b1b6e02640b58d6f0476373406284b11b8a2cfc03b807d0016002405480ab0aca162c6ce82e5224a07fa035c23b0279016604c8021005e08ec03b807d019e15d40b58d6f1b9a4a546db8059089204ac6e2405980fa01dc0ac402f84760264010861b00ee00bc06780cd088a11041a9807900ea05ac42484eb0b5a186431c863704a20e9c7c2826f00d500be11d80990042016403c842900ee01ec32d8da702be46dc080802e82bf01ec03b842902d635ac6d78fa50cfe04ae25880c482034bc4040402f86a200bc08083ed07d101e6010842900f2420c8294079804208ec0e640598476026401080770b56016431c8637069e0e9c1fa8f8500ea01ac0b5818280b302642d5861b00b245d403a884909d615fa03ac23b004201e403b87e880b316ac09586df0a124bc491086ad0b7a02e4010807502be484c01980590489060e1378250825708ec04c802100ee3e948ed83e9005e090c0b5939d04a203141378dc91b820f6c0c1812b10c5060e0c1872924d909be06280770caa372c2588d7684a301dc6dd8db51ada12c44558511114d090e11d802100f201dc6c28d870caa08146be423b813214720e6c07700f636c46d786551b4d05666e7813d8caa3732095c33b04a1031642d833b1079026630d9378804300842e08f0306ee026411d81830e12073403c807d22ee14443928785025620d442b83250ae211fc3f880c5103904ae191883726de20e2010c0990042056411d807d00ee060c37f8e2d02790086095809909fa08ec148824310ea222c22980210676212a010c09909fa0a4403c807b0041090e04c807900f609bc14c8459004339647328247048609ec99080208533026414c8457067620da14cc07900f63964121835f1cb90a462018475274909be03c807b10a620d48ad83250dfe1fc436e90030642207211dc863064609420c1c183039b2174191883e83071c7403c807d22ed056643a8323109504f64298323106d04ae0c18dd080934854024406b9b4637642b48dc880934dcc09e804909aa450420883dc809313540ac812b073e073402485030c3601ac32183890a924e2c00f9122839b04f48a0406b8a0615243f9806a827b047c0ac4107820e04f40aec4d5046d056611d9372820f05640ae81cd116e05740ac81cd04de01f403c88bf020e228c8aa87210e2e1c3425d8f2309c20eec298426f82b205740e68511117d041e0ac815d039a117c08341cd800e073411b84d3112a0c6445341cd846e134c0e6832504dd07360e687210e1a1ff43fc8481231e2012137c1cd0e421c3441c847f231e21020e6c07900fa45547c1889082bb056446688b9115608dc03c807d09ca1c8438684d305f2496c461415982ba04f204dc46b02b2026c309801b039905760ae80070f15057630d920d000e08ea09ec007020f204c192884e81cb13f4010882d0bad035600285eb01ca18f431180d505960574264926881cb035400285eb05de132c002848526fe076406a85eb0b0e0bba06ac0050bd6188c24280d51dc20ce41a181d9020d035600284850a0e18f42f5815d0532130c2898ec31ff217143b9873101ca4c142c09171027a0c549d180d4827b130c7fc87730e62144c98287690e263b0c3bd826f0c4614c409e93810da20eac37d40e589863fe43b987310ed21c4c3b5871f1d86144c3bd826f0c4618f423d8483052227bc2598315086a421446f80e522c1091604c82450f75055e0ab8a7a87bf423412c422d806216f42ad822d0b62174c2da43db9ae612bc6e443d78906428a1e9c6310c6a26821c4c96507110f3e1e783cb078e34f21e7cf5b079a34b21d9c33311dd017e16e805e875f266458c81df11690426364810907960f14774420f876a0edc018820e874b054c7ca836b829a19746c1427f84fe0daa11bcffd06da22841b880ef046d0dae924836a8747298408889308743254c80886e1024a3e821cec6a306620ccc482402597222e74522802517690e6e1698149057a47ba1ccc9970726267a1cac395042e086c65d43959972088c70b4385800a26720f4c1e91a1a086c76941e9842e07a2013c13f005a009c00d885e870700141808b0087030c94128437b945217ac51741d78982075a15cc00505722c7a0cdc459237e46ea096c12d1f250396072819a86e700142fc436f867e4c8a1a6c1a50c190d2e467800713860c8c4d843498a120624909865d18990d0e0028f7c821b0c2c0864341800a121209ec62702790c7e00286fc80d3504c034414ba006052a141c0050db5068614181a0862f001498b40db81b62b5218ac00507dd03f686780fc8583135437585490a86254c7d087df003647ba136cd2504363b9a058d29304da2b1c8b180b084db0b0452f862f04da2b1418f8637062a1e0c0588251067e19642e281b88583)))) (q (q (q (ReplayFast.packedGroup 6 0x2c0a052c301000a06ac0954023805e0c04185800515e2008c57a82c703562bcc980837280470014180830b005e14a40528af11e42206440f8fe715e62bac26083ad013208641b98ae709a6008a052c02f06020c2c0028af1014a2bd40d5837309a6120c44e9264814b0014180830b005e2bc440f85291fce2bcc575854d0432144c2608ae715ae0ad482e847b08fa015c1b985fd25dd00be161802f05c6029427b82c0814b0c2c002802f06020b0c1718aeb234218dc57983ad00d6145c3108af100de0dcc27f82c080df12f41b1402f8586002c11b8301000a13540178331144d00be11b84d501520be41808005162e06f457e800522c602ac597400f8586001418b80a50602001418b8331145e0b0c007806f162602b4150802f03562cda056c371062d029605680a4815f1a5c46493e0815b0c0400280ad066624d2056c00506020b0c47f82b9162602b43918b3c815b001405580bf160902a6269823680df0c0427c8005066624d41f88121015d002e035800b046e003c1808309004202a4555806f0162143c28d878520f23fca037c00b046e00840078301061202a455584bd00d601bc4918635090200141d2810f230e1c243898517096a04bc0a88371009621847d540a980160014056806b001608dc0078309060201bc01080b10a1e130411b8923000a02a47ca836b1f2a049408c8fab017214b40b38810815308dc491800512a648fc0a881a702ae39ba037c00f001608dc184830105fa01bc08a8aaa80df0084058806b0a1e031456791f70152036a007c00b046e00840058237000a068400784c1097a02940568b12801f002c11b81a101da00140078b1300de02b614983a10e0501be0058237034201ac00280a50a1e01bc28e8f7680df002c11b80f4801f002c11b81a101da0014071400b80d612e400780ad09a61354320800b00de042e1c080b080df0014085859f00de2c64086cb1d03562c1a037c50f021a048c5868b3508b23fbc198853315fe28a4395870b00de0e8c8c341238a1e048c588812b83aa0cc42e281b91445048e28791f703f62c0c0748898821b296453291f714c1042e0028fe70216143c0868a5914c61f84530410d800a3f9c085810d161e2c342a6866f056a2b62086c0051fce042c1ae8b33104e0262085cb191636296c58381df0726153423f91930ac1002e05684d509a612e4035830102163f9c0058ab115662a7c1c9854d0c6611fc30182b714dd002e7f38301016218d428784810602048c0868acb03ea0eb4005900127aa0f5438c838f0e8a2a5c189856f0b7e17142a585ae821b18d40864123954a2a9c1ba93572001042e05684d5060202c4269800f0c8212e403580050b3e041c287810b1552075449d85c5051606e4507410b815a134c18084d50162041c31a806b0a1e120425c810b159a04368c787091f121c4c119410b8c6a143c24084590a661cb438b84b505be075a083cab5156206ac54f4101800a2c4459c882f013102b6056800f01eb169400283010662458c1bd40e386ba2cda056c1a1015a0084268800f155603162d28acf22c608fc49b40ad897201ac058802109ae120428781a101da02b42298a9d0a0a29ec19482971fd6248a056c0ed0042005631a80b1208a14cc16f82c4801f068400a9163001e08fc0568acf015213440628aaa815b068400a9163001e08fc0028301166e04040078015015300140d080a522c608fc0f5806b0042143c28e8ecc801f01ac00284d5234e5054054800e802b01ac00a84d5234e505400787e501c60b1c07a400f800a09fc0074015834212e4002802f015a0c045678107014a116455b84810a1e18d48bd93070a6624ec0ea872b0e5a0874143828f08621cdc38b838d0abe158c25a8551072e0052083c1a1005e02b41808acf097213445558ab7072646f492d89370c6a1b34378877f0e1e084c110873b07a215741b68601066e0b9c258857114f502b60d08005166e03b40ef80ad014a04062688b13018b24dc01040ad8342001459b80ed097211640d58b13004245ec199815521aa24d2055d32908aa097438740a98eca0c0403ec5110a2e2c5a007cf090426003c766406b81520c040358abb000e01f2035c0a906120c0403e800700d608dc26984d50eca2ab455080b123ee0e4c55f819f157902a603e800501522ca411b8b23000e29740ef84d3162a24dc58440a9800a01f4187800714b90266004813880fb00140548aed0622043403e8b210132468203ec00501522bb4188810d01563f9c03e830b14ba03143088b1505a6043c09380ad161103160028b2320122c241c9819f162902ae054800516462bb4188810d164e0b1c59286372342402459081ab161102a618280a9174e0c245d48ba3044a0b1c5d08ba5035618dc8048b8881530c1405483011506391c05540a986120c145d480a9234240245c48ba101562e9c0d58ba281570c241828ba9234240245c48ba11fce01f45d1821f172902a61828ba306120c145d4863700fa153430881d901320c141808b9515060dd43a087370ac20b4c1c9812717110266308800515da0c2c52e88b1065e24b2007c1e31e124334007407d800a2e941828b2480f702d406082ac80ef001403b4079866228da03bc30f0606266a015c02b131d01d61b6819680d700140da8b2880b300145728a7b060226ca024c0050245) (ReplayFast.packedGroup 6 0xc241828bb7072601ac33b920b00ba1c24176871d085a0f54890405f805e0194308805f0c9650247f3805f005e02fc0348005011e1f1c4af408f800a0d3c0029249001e09b40d282a300ba1d4202fc06900ca00bc05f8fe7001e0c14002864100be024c04d83b721de4d7487d820f1046150404788bd05ba053a04dc02f00be024c032864100d202fc7f3802f0c3e003c18280050f8e04cc45e839f01ba17c40f4405f80ca190401780050c220b4c03080bf1fce003c18287c705a2017c8288141017a4d8c3e583b711521dbc2558b87098e2e5a02fc02f00ca184416880051fce1f1c32082d300c202fc00782fb01360edc02f806f0f4e016a04dc005101d017e037839f0812017a037c10905ba183202fc05f14e901a6007830500ca2e6401780bf171a184400284bd00d213540374069801e0c145cc80051756144c28d8785091e3fca032c0bf1fce003c18291a10c8e12e40328b8d17322eac5d9807f033e05dc2898b7f07161c5438b91f525e21c2c38f872d089a253c4948fd9025a01aa032c647097202fc8d08fe7001e0c140328bad17362e3c289851b0c5e11f492d87850e124b247f940658c8e12e405f91a1001e0c140328b87172e026c97e8069001e0c140178b87072607d47f380050b723c0c4a583351486137c3e3839f069e3b7204dc00f060a00bc1c9863300d23fcc82282f10efe114c035873716fa137c6ef8a4280d300140d24065801e18cc32384b9234202fc03282f906ea0eb428987470e8a1c6c3c19355096d0196007805d86ea1cfc92d402f801e008c1848305000a00bc5438a8d1fce18bc5448a8103ea15341d6837507c21d043a48a0b0e6e1c2c33185c10d8629f492d8a7f09a61414061834f14d20adc19f822905ce12a47a0402f805e008c005805d0b42186c11b80a909721354058916300ca01a42dc920d01361cec4b5409b8e324b9c48a8177073901a6011802f001601742d080a9046e12e426a80b100ca458c1c5809925e201a204cc391046901a68dc8fd90bca026a032cacb154a2ac4289819f00fe47d41c58903152d017602e916303d501767f38023001e0c240f7800522be0a842e0843303763e54134402f801e008c184802f1fce065c8b181ee805f00140179207041a082c05d80cb03a201a2017c5b9001e008c1848305005e458c00581eb00ba08fc96682ec80bb458c0f58c2102b60a947d5804b1f2a186c90692e703ea07ac7558da51be2487c73c402f951207d454085f31ded008e1878022801f0174007802f0a060b02017c00500ca0174294800f005e135411b890b14a9003e0328005001e01f60d08a6680cb017400282c300fa03b41a0811f26fe22c428182bd057645040c4882d1f2a221c424839b00c901f602e8007000a468426a80bf0c6e024c03e8b1b161e12f4030815280fb017404991a10c2202fc26a8007000a01f41d483ad069e0d3434c82d080fb01748d086111162001c002807d11f62baa03ec05d0126468431b80050f8e01f2049c6e5212e135413390510d120b0203ec05d234218dc308860f09aa001c002807d076e43bc9ae90fb09da0b4c03580610a2e0f3a03ec05d09aa2d8c03e8223043609c476a85f1044901f602e80bf09aa001c0028d33097a0d3c3a88d1c80df0184169405d815a026400280bf00ba2cbc17c8fe7165a18ac5958393162e1a7c113405d815a02fc0628099000a017457a8ae915e23f9c1c9816480bb02b406380bf00de031404c800500ba2c4459a807d1639017605f80051fce01745998b1b161e01f6260819924b5017605f800500fa0174586818d163101f605f807d097e137c049821911f5024e57c8afb06aa067a03ec4fd280e125a037c06b015a026400280bf01262cbc17c8fe7000a2cb43158b2b162e1a7c03e806e812702b405f806b018a0264002851101262bd458884c708fe4dbc5818b350726463c26e870f0e160f5439d872b08d24ef42998a2d115a24ca049c06b015a031c0628fe70a2202fc002809315d62c6458384c7072611fc9b7849115f616e4385880d0e564ef44954093800a1304240809316662bcc5878199231d024e31684c1000a0eb49c080930e322ba40e48af0818f0314056863d004602640028a55053629947f38a63018e296c049806a818f00147f38a6314aa298452d84c1075a086452b85b909f6030c1a78a53067607747a084d314b10316056863d004602640028007046e02c453284d31fce296c52c8a63043e2982056c00f01da029400780ac814b001c0d0400f861e003a04cc005014a001c0d0802314ce02a404c40a5814a0c5c056c2d901aa03b2052c005015a02fc0524099813202c2056c0ad017f0b6c80440ad800a02b42638ae906462b62056c0050159029605280ad95de0c8c13c40a5800a02945788b19161a077456f40a588b200140d58b0715d20d6c1bc4099800a29640d58a608047003c0178023015202947f38301000a458c04c83311455026600283310fa6289404c8a22814b00bc01180a90586002c11b84b90602001405280ad0a26040419880c714562c3c0de807f070502b60118301000a2c6c1d78b1c814b00bc1618023001602a41808005015a0294289810c815b2cd458c8b0d08b20cc403f8fd1145206f41aa40a5804618dc01782c3001602a411b84b9060200140528b1d16220cc403f8a2d037a)) (q (ReplayFast.packedGroup 6 0x1400a92070612006c27b82c11556008405580130091006e0178025004602c422c801b046e12e417a81068037003c184802300350096007802306120c145468039004600bc0078305004900e631b91a1008d006e55581ab159d0056017803f00ba005405485a4802b017c02e8015007e00bc00584f70582169200ac065007213ec033805f003600bc00285bb07c6018c00a8069089a3e54670406381d2406c4a2847704d500e602f8023016200e4031802f0046017c02e8237097202c400d833700dd00e601180b1005e003c18480db00720052037c379020d01a6011805f0162003c00d83370612008498e81f11555019e032802300be02c400d8337007e00bc2d29383020e06f4031837880cb017402f800a80c700bc01184591221017e003805d840a006a012ca8b15120b1c543401b807e00bc2d2802f007e006c26987ac803700bc1b6800f060a0894023801b10ee2ed45c88baf0726131c5ce802500fe06fc03a88551705006e1b6801b001e0c1402e894906522d0202ec36d005e089400d800f060a23841b6801b001e0c140d5894f06522d22023c02f001e0c140118a8b14fe2a1c0d580b0803700bc01f801b001e30ec1b6805d060a008c02f8151008e052426984d50552047c7cb8a7f150202c403f8a7c80bf00bc01f801b001e0db402e830500463e54031814d030e134c26a805f20a2019c9bf821d151629fc543819b0161018e090811f023a051c53f8fa114661bbc7f2405f8f9622a40258a810a2602c2025c0b91162211c9d340478036003c1ca82e105be01a201cc4570091006e0238007003600bc002807b007205040238063005e273403a804b007e09a42cf863700dd00e6023804b05a6184401c81450c8d00e601f802f008e018c2cf82d30c2201ac4e6801b007201d400281b90af6012c8d080310b7a02fc097800f060a197409f808120de07048c6839f01fa0c6c209806500be25344a493d9129501be023804b017e187c00781410286047c7db82cf070e01ba03dc081027d01d6035849503ca14fa035c1e716b901a667d82231da10196023800f05ae44f4267805f1b19018e0318143008e187c01f802f1f61018e023804b005e0aa416b87ef017e006c002806302a6135409f805b019a41bc1d881c080c7011c34782d680bf001416e88810b35012e02e803e808f012c097803f005e003c1828023008e017601785a480970db402540559e8e0b7477e404b805e008c007804b01620c145458a87035629fc007830900460c148048a8c803704bc0078309060a008c08280ff00360b5402a836d151a29a454091a120120cfc02e80b080ab003c011803f005e0c1402380748097468403a401b81fe041400d802d220d011e31086410c6e08dc5458a8914d207d424682b7067e1aea01fc02f001e00fc10b821305ba011c025805504da433478e4055805e00fc109800f05ba011c02582e1042e01544af8e270282017c480915080bf015401f8217001e0b840b98e2680ab00bc01f800f008e0b8410d800504ea20842c281d30556314c06980eb198e32b487e803f043633940078305004632cc164817900aa33540c9843880ab00fc10d800f05c20194663404b9842056c75b8275201d011e007803f05c20b74109802f0612008c0258c2102b63adc70a8275028220c473882d7028a08dc02a8f951bda366412b8179008e248a02acded1ce213646cc81790d06248a025c231001e00fc17082dd042e008c002804b0482091c4af8f1d1c4e36cc0a080d91bea05d4730837107ed012e007803f05c20b740fa83050046012c02a819715122d8c7dc8a810162134c02ed3d914fd01560258005069e012c007803f05ba085c017828504da3c740a0883105a609dc30a87e68097003c01f82e10436085c0258e27219a331a025c37106da06b4002874a807f00fc1b6804a807f012c01f806d12be3b94017800f060a008c00282751cf20154031805d1e0203cc155823100d209246d2803700bd01a6166804a80bb39e44a2805c80c72d8c00380b080bb14a429780631e1101560258007007e01b44af804b1cf23b940078309060a008c002881500aa08c414f824900ba369401b80af00bf06440d48fe902e2395a02ac03f00da07ac772404b807e01b44af802f000a02049ad803f00da003c184800504da1e0401f806d001e0a144af802f002e0204154807b1dca0c140118b6300aa2a0429280b10a263c2201fc00f060a008c0028d07007e012c0cb8b63150202c42898f090a3a017c1428141028a3c148ae84bb14fd017e4118062809700fc00780050096017c032c0050cb9017e01f8d07001e0c240028e5700be050473c8df1069e05bc77387810b360514053405f807e003c002804b869e0a1201fc0071a0e003c18280231f2a36940258237028a051c7108e791be2065407c80d702f200fc343404b9a0e48d46838f951b4a003c011800b06123eac0258e7923d637c40bc892280bb003c18482ed005e008c06d82c7159d0056010800f0612008c058851315564c7423e801480ab00140f281e7279a14fa017c02f000e017c0178055024e068c0078309060a2ec45a780050f0221f414187670a2641d43c2873123462e142368327148d01560078309060a017c5db802f0c3e2e4c141937d00ba1dd45c98393176201fc02a808b1709017602f8283001e) (ReplayFast.packedGroup 6 0xb846cd8def1d9e39d475282392059023e1cc8e911bee04c46de408d92e20c9c4d44075a662165200fd163003d01b678b8e5b09b63c6a00fc08d000a03c42268fab0032007c32584d500ea01b2046c5c10be2425c7ca825880db002c1718991004605ec034403b80da3c7a01cc03b007100ae01d802a811700ec1764089807607b2043c03b0405021601d8814810700ec55b407f80762a7203dc03b11f101e601d8a7a80cf00ec5554049807626ca020c9c500770014024403791fe00ec01b800b038500de47f803b073e08242818529046205b41ac80670b4a3a54051804f0d4e1a94334867100f2370c06b8089008200dc760917f1a5d01e67ca8059049a34bc7608f9f1e4901de1c9806a80df170c280804e80db3ae411e8dbc80d73c4c1b38e8480d3002c4dc400180021672033c00110e5019600081ca80c70004099405d80024d9202dc00123ad0166000824e809f0004329404d89f600a2024c049009a016402780d5090a02940058307063e052c144899680b30354242821102d10136026804f0092029402c810f05de0c3418384cb00b649dc01480e714a50166242805907da0bbc02dc2890b010166183830d1211013e02480d5090a013c9d58049009e029400984cb00160a2418f89910e99013e02480a50052013400984cb24b1013624281210092035407b84848093029431e82d8808f0a4c0d784d1029900ee0008f968063002c4c84029808e00ec014800b13d900a6024800b005201344f584530016274c1b489de805300c41048028809b01340278029000a0db41a485d5103605fc36f404f800e2a4c1928b52809b001c018802922c64bc403c8a92809300c497a8028808f002c19189aa806300c4023800b00ee001c4c24047801600149a38030807f4ac443885728077002c4dd4031801627ca014c029001626ec19788f08053001c0148325123100a649e833314e1006e12f85dc801f002c1a540018c3e000430d801a8003000430d93f30052003c01d8c188053003c3038605005200c42c98c19003e3eba018c0010c364fca014c001001e186c59f85a1191a30647ca80290bd210fc7d34001801e186c30f80010b42306465080ef1f56007400f921b076a31bc646856903420bb2000c6050c9a384c000861b0b4a044c018803b800a126a018c61f03d6003c30d80468003003c30386050b1e4b4c60c80ef1f56007c000400f801e181c302803b01e601747cd90fb087600c401f84730bd2163c002907a807f003c01d805d0c363f0430e9229009a327426b84430c9e19340be84d90c0e16d201dc00f1f82193c326803b009205f201dc03b0c3a0e7c01f8c968077003c7e0861b0b4a10b42d0400f801e186c30e861f00b2016c6448caf079a0e7c6468c8b07d6169426b85db0226179c29481eb191e317c027842b0076023202dc059001e186c30e861f07860efc64b8c830b4a0e7c08983eb03d6013c0708c6080b30174005806d001e18740b1839f07d631a42068a21185d003e30f823103d6003a026c3cb190d01269f28416801f003c118864f0c361874024805901de44d47ca804d184e30ac36a83c7026e20cc61640598462003c024804f0c36187c023c0471811013e027864f0c3a193402c8c2b07860f246148c2702fa0e7a02cc61b0b4a179c30f80590c36187c1e183c9079a016c0238c5e80b703ac327861b0c3a19347e093e5082e321404f80a109ae007c87591c4809f325c6178f9518d230649f2803e809308c402e8048801f016c30d804f0b4a16843028005240e003a027c2310093187c0d080488053193c30e864d192e30641dd8c87073e433c3f5804f0051016e043806300ca08c402d4065800a193c30e839f010a2d140c7848480c7021c327864d00c601a4303864d00ce01947e085b480d31084034823900ba31da034c05d18c9019e1de83bf0462193c30d861d0daa04dc033823918c620cc60440678c9e31d44198c0a80cb317c11c8c7280c7317411c8c7080bf0b7c99a405d8c364fb202dc61b0c3e07b202cc1a1047e3182026c64f0c9a020a024c61b0c3e098a023c1a1047d00fe1e48c868073002c500402f817246a42de858901220f7c072402591b60d7c1b08e7c804713041bc401580162792009c00b136d002600481fc801f154c10a400b8016001c00783090046004c0028015240e002c14087c727c21922011c00b002a0014010c83b039d004e00a800500161f1c10080cf019602ec0608637069e187c017800f234211dc00982d305a2045c4e4804d06fe0e1c09f80208027002c15e802f000a00543e386372342033c05d8477017e0804065834f0c8a160c09f80130ca2008c0058015001e001403591cf0d260e7c0104013800a002c15e80cb027e005490380130046094c12a82cf1899008e06780cb000a005400587c70c6e468415e813f0c8a160c01780bf017611dc1a7802326fe07e2011c015001e013402d8021845e0b7c0fb401380160054002836480170084005819706da002c007830900b200541398023002600141ab81a921aa02da010c00b00370dc40cb400b8046002c0588013001e005418280050152134c04e84c11501002e00984ff0582004c00281970ab2002a009c025000a005413f80250046002c0178005002a481c00d80db155208dc26a8ab5016201fc0098a9a8037009400780230016))) (q (q (ReplayFast.packedGroup 6 0x844978d811b3e35c400d8dac806300f4014836d006200cc0c28149035a05cc09d85948063000411b803b007a010c0a18029005a00dc0b6800b00220e7c23783590061010e3418148807b00041b8803b053e0db411b81470f3a3eaa01dc0050052206a018c34b038600246948e931c6e02cc75d402d81d20002014d1630016001c3ea4003801600040148011000608dc25c800712fe260c4c089891e461c3c39d802d1fce09944c5402d80020044003898102ba02c4012834a8053000c00380110132010a001c00101d2000c003924a804f057400040038002000c6e88007057d000e000800702ba02c40018393009a001c00589830002143c11b84b924161c24389847f000e0014005897900be00ea001c0030022001c8b1891480070004003815d0162000c0128001000e004454f8459046e12e417a40258002116411b84b9072646740c540038002001c0ae80b1002208dc25c8ab5155211f41c984910e1e1c2439d8f89004e0d2c8d68a1b1ba201343cf80250005009e000800702ba02c40088aa90726167c0008011000e2aa455a82370972469c3228ad10c420d1a010cd091a02330c00d8cd0802302a4000400988b20ba2003c00500ae000400380bf00121974097800b006201440168027004203341db860d02860b5c014906f266216fc406803d00a6103c02c80108053001c01080cd076e009c016803106fa000400380310042033400481af017e19740058051076e00a40e1403d806201446c6804711de4f644764027800202fc0048027219e04fa013c001000e4d7405f80090cba002c0188051035e009c1cf85bf0052000405f839f08124632014c02d0051009e003935d005a00c4028906f0b3e2022003c001017e002432e8007001600c40288fe7005a008406681af20de0204013803d21c20e7c014c02900961fea01ec007001600c40288e8500d63ce479e852f1379009e0008009004206bc7f380bf0cba001c0288081001600340e18e81009600a2010c0270013002c02d802d00ba00c4028814919b6047c0108e090196033c12d803f04e60a043c38e8d1cf63a3c0ce8e5101be10dc08180091d0e00f48708e8480b7016c02ec00100a2002c05f8007006200b40a4810f023e269c02e88c70f6e01a202ec013036623b202dc051001600c402d8001001602fc018805110fe26644ce84bb132d016e02e805b13390176018887e80b728f44cc4057800e0d3a028c031000200b400391a10c6e1354002834f001602fc1128063073e070c79d8d1b078a0f3479b90fb1e71012e28b851113c100b601680f100a100b67ca802d26fe047c828804b030d00b60168051a0a2182c7d54047800a001c1a781b71b1a002c479402d800202f405c802d0f9637a401182c0805b000402880bf000a001c2a3802d008e0be40058061097a2782023c005000e0d3c023402d80a201c405c80b5000a053409f802d10bd014600080b90176015c05f8641028e13543e5805105a6000426a8147000a051405f8f95000e0d3c30b913700b600c46c6805d1152101400588ef11da23cc25893d880bb001400588e48063001c002803080a300043e58005028a190425c80ef1f2a001c05e80b9069e04d47e08065076e438430b91370b3200bc02e8051036e1d440d280c90b35017620c8005000e0d3c4548e1b09b6002c4c881c31cc5015e405800080a3363403688e5124e0a34499404f800216641db4049817e0002023c0310a5501067dc8000807f032c7f840018082022401f8047000e0002023c00b064a0122020c007007f002c0208323009100ee26382f0804b0f5426e80248073017c83a40359312267c17f89be805700d401c800702ba002c015807a8073001408791410a0606c42a2803700ba10440ed40358526043c38193c1008e0f5a019c371009e03ac12682f68053013401284f1005100be27a8028804b0f8c014402389ee00a200ec0050139006e00590988003000406d9163032d000601c80010052007403f8087032e00dc058851108ae40ac2de822d0116006c9b782f30b8a019c3979143025214cc25c840a803b000401485db007201bc0588511003a47dc0334001800201fc27d85c3009d000601c808507d6008c03c8087032e13f401b80b1003617149f086ad0b7a08ac8a183e707ca0094068808302c201440c484890066000403e811b007e019a012c3e5006e13f49b48523005d008e03f808b0b8e006a00ec0b1003a144c041401d81b602c422c902b01160074014808303ae13048bd831d00f100762a9848300ad006e8d587531f1201e41b7800500f9006605f844d2022001400f8fe700e600642f890971f420074011820b1f2a009400585db006a0eb400d84c1097a25bc17c8467038600ea00dcec51ea63bcc7948dc7038a006a01ac9fd12ea27641c984bd1b7d00962269011000a007c7f38073003217c4011800b046e0092011c4d309aa002c1b88022804b01a4196897080470d3c4c88025004601a44e8807713c5008e1d68022804b00940068f368033007c0788019001619143258611028e414416a88c4804726bc4fb89a1067e008a00cc0190bd20dc200cc00b046e00140788fab003a3f9c105807309a600d400c84d51f2a41440a2814706b2007c808807507d616fc23185f5053a4e7c0c8808d135e0c9c4ba408d801602341d68e41011e) (ReplayFast.packedGroup 5 0xa4008843f0892112c222800d012e19748e8802f0a2e3d341e08f428023033400885c10bee007c91f40118016011c4a280bd0022004a018c031001625fc17f89948027001c014810b00661304289800d1f663d32004c0090025000e005800280570014015896705fe25a2020c0330019008e28685170046150a01dc94504c207ca019c00b006500d6020803b0f8500ce1a58459021500a601480328007000c01a40198006081a000c0190001007e00f800080970b04000401d8006007200bc003002d01160018044808f000c4c8404380064b0a01ec6ef000100ee32180008073135400040378c960002019c00300d1004e00180128063000c4da402b800625b2013c4d30001006e001888912f90036006800700360024013800e8053002c002817a804f4bd4000401b80060004006801b0016001c17f833d000a260c25e837905c613548d08637131600a4013401b8002006c0028007001a00ac05886ef121500ae002800b05d62662013c3ad1ec5006e195800c8013002c0028008801b0004001800d09a6004c26a84b9000e0b8c0018069000a002c00a847d003500560018992801b000414a80490006004c0018027001a0014003806900523d8c1d68a8915e60acc01580151ee6176486c828100a90056001800515e600ac5dc806908fa172400a8f47005b000c1a74015802a001432a834505be0b7419f805f1ede391477e87150cba06bc87e8f850ec239b46f48dfb1e22071c07d869c8057000c002882305463d1a014c003167e43bc1db8f731ede208c37b4027800601a425e8049002500960008003000e0894171400d8006000400580071fce01a4012800d098212f4171870300250036001806913820eb47b1935d009200347ac40258002000c00284b909a61354009847d004a2bc45d5801b8036144c339402588fa0e4c791870f0e121bd47bc8003000a2eb400d8af280430eb42cf8f6a80230894000400f80062212004c095132d000e004800300160ecc00580110012000c0148319001d006e3898f890a2600e2007c0010042002c008815d001e000c11b84b913ee006c17c847d09261c2439c89f480430004005815d070a0004010800b001e00240018237097200440028997134223941e98513075a3f8c92e4021801600144cc400f80023f9c0078009000600440058021004e0094014c33311d9009e000800b0012000c0ae856c8043002400580070771006e01580090006004417c811111e50056315862d00290026014802d004e11bc0188371005a0abc01390cd00520014005834b00123a240008237000e050c0f58001000a405c005816d0462092c12090dd0302)) (q (ReplayFast.packedGroup 3 0x12f414980088037008c7b44019800614ec02540158052005c1d6800b21f6042c2608513003a00ec7a08ef31ed20b7401f801500864be2001c035001a00440038005001600a40158017075a0064019810b0982144c22981eb000600ec00985bf008a3b147a081e100350066003803d001d004e0058030802300140038035001600a40088017002600dc02783ad0092002425e802d008e3d02009c007006a005c008802900260edc010401780160062009c007005213040124011928a02f40038029001600d40238011002e00dc00185f1002601249ae8009097a0e4c79d401384fa44cc44640118016011c0038945019a) (ReplayFast.packedGroup 2 0x280010022001c0018029004e0024085800b008e1fd2000c00f0022000c00381471f2a00540009213001a042c2298012802b3e54909800708de0102007c007001d004601c8003800600d487d80050022001c0148017075a005400c80290036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28224 : (runProg 6 (evenMask 217) (s28224,get4 s28224 0) p28224).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4198 := (m.poolC true [21, 28] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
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
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h52 h54 h63 h64 h76 h80 h84 h93 h94 h100 h107 h114 h117 h127 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28224 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4286,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z956,(R (R Z5181 u84 84) u114 114),Z956,Z956⟩,⟨Z1953,Z5958,Z1953,Z1953⟩,⟨(R u57 Z2946 57),(R Z7172 u52 52),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4518 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1174 71),(R Z5343 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2095 57),Z6606,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R Z7441 u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z418 65),Z4924,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1396 28),Z5459,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u126 Z2388 126),Z6813,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3672,(R Z7625 u52 52),Z3672,Z3672⟩⟩,⟨⟨Z685,(R Z5078 u84 84),Z685,Z685⟩,⟨(R u65 Z1695 65),Z5603,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2648,Z6927,Z2648,Z2648⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4330,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z984 28),Z5209,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z1976,(R Z6042 u80 80),Z1976,Z1976⟩,⟨Z3018,(R Z7225 u52 52),Z3018,Z3018⟩⟩,⟨⟨Z297,Z4582,Z297,Z297⟩,⟨Z1223,Z5374,Z1223,Z1223⟩,⟨Z2183,(R Z6710 u52 52),Z2183,Z2183⟩,⟨Z3449,Z7490,Z3449,Z3449⟩⟩,⟨⟨(R u76 Z479 76),Z4949,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R Z1473 u61 61),Z5481,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6852,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,⟨Z3737,Z7707,Z3737,Z3737⟩⟩,⟨⟨(R u7 Z722 7),(R Z5097 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1760 u100 100),Z5625,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2716 u84 84) u100 100) u114 114),Z6967,(R (R (R Z2716 u84 84) u100 100) u114 114),(R (R (R Z2716 u84 84) u100 100) u114 114)⟩,(R Z4128 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4399 u93 93) u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1103,Z5237,Z1103,Z1103⟩,⟨(R u71 Z2016 71),Z6214,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3105,(R Z7276 u52 52),Z3105,Z3105⟩⟩,⟨⟨(R u71 Z325 71),(R Z4650 u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1277 121),Z5395,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2247 36),Z6757,(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3524,(R Z7544 u52 52),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z4973 u93 93) u114 114),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u63 Z1568 63),(R Z5511 u93 93),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2501 u128 128),Z6878,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3786,Z7778,Z3786,Z3786⟩⟩,⟨⟨(R u1 Z814 1),(R Z5122 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1823 36),Z5715,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 Z2813 126),Z7013,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4170 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4442,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1137 7),(R Z5321 u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z6382,Z2058,Z2058⟩,⟨Z3335,(R Z7351 u52 52),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z341 7),(R Z4904 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u28 Z1349 28),(R Z5426 u93 93),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6788 u80 80),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3611,Z7599,Z3611,Z3611⟩⟩,⟨⟨Z629,(R Z5026 u107 107),Z629,Z629⟩,⟨(R u28 Z1612 28),(R Z5549 u93 93),(R u28 Z1612 28),(R u28 Z1612 28)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6898,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3835,(R Z7813 u52 52),Z3835,Z3835⟩⟩,⟨⟨Z882,(R (R Z5158 u84 84) u107 107),Z882,Z882⟩,⟨(R u117 Z1903 117),(R Z5777 u114 114),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7064,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4294,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z966 u84 84),(R Z5194 u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1961,Z5974,Z1961,Z1961⟩,⟨(R u121 Z2952 121),(R Z7193 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z268,Z4542,Z268,Z268⟩,⟨Z1193,Z5347,Z1193,Z1193⟩,⟨(R u121 Z2126 121),Z6634,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3415,(R Z7456 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z430 65),Z4932,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u28 Z1403 28),Z5465,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u126 Z2394 126),Z6824,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3707,(R Z7630 u52 52),Z3707,Z3707⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R (R Z5082 u84 84) u114 114),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨(R u65 Z1703 65),Z5609,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2656,(R Z6932 u80 80),Z2656,Z2656⟩,Z4058⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4346 u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1049 u53 53),(R Z5216 u114 114),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R u7 Z1986 7),Z6074,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3022 57),Z7257,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4594 u107 107),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z1230 u84 84),Z5379,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2193,Z6717,Z2193,Z2193⟩,⟨Z3472,Z7497,Z3472,Z3472⟩⟩,⟨⟨Z484,Z4956,Z484,Z484⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5486,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2454,Z6858,Z2454,Z2454⟩,⟨Z3758,Z7714,Z3758,Z3758⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5106 u84 84) u93 93) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1765,Z5630,Z1765,Z1765⟩,⟨(R u117 Z2758 117),Z6975,(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4404 u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1114,(R Z5277 u107 107),Z1114,Z1114⟩,⟨(R u71 Z2022 71),(R Z6286 u52 52),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z3121 u92 92),(R Z7285 u52 52),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u71 Z329 71),Z4662,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u30 (R u28 Z1300 28) 30),Z5401,(R u30 (R u28 Z1300 28) 30),(R u30 (R u28 Z1300 28) 30)⟩,⟨Z2254,Z6763,Z2254,Z2254⟩,⟨Z3547,(R Z7559 u52 52),Z3547,Z3547⟩⟩,⟨⟨(R (R (R u76 Z593 76) u80 80) u92 92),Z4981,(R (R (R u76 Z593 76) u80 80) u92 92),(R (R (R u76 Z593 76) u80 80) u92 92)⟩,⟨Z1584,(R (R Z5515 u93 93) u114 114),Z1584,Z1584⟩,⟨(R (R Z2506 u80 80) u128 128),Z6885,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3792,Z7788,Z3792,Z3792⟩⟩,⟨⟨(R u65 Z840 65),(R Z5141 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1831 36),(R Z5740 u114 114),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u63 Z2834 63),Z7019,(R u63 Z2834 63),(R u63 Z2834 63)⟩,(R Z4179 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4447 u114 114),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5327 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,Z6414,Z2071,Z2071⟩,⟨Z3353,Z7372,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z361 71),(R Z4908 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1379,Z5433,Z1379,Z1379⟩,⟨Z2336,Z6795,Z2336,Z2336⟩,⟨Z3645,Z7605,Z3645,Z3645⟩⟩,⟨⟨(R Z650 u93 93),(R Z5058 u84 84),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5554 u93 93) u107 107),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2632,Z6903,Z2632,Z2632⟩,⟨Z3858,Z7827,Z3858,Z3858⟩⟩,⟨⟨(R Z911 u84 84),(R (R Z5163 u84 84) u107 107),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1919,(R Z5793 u107 107),Z1919,Z1919⟩,⟨Z2914,(R Z7078 u80 80),Z2914,Z2914⟩,(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4306,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,(R Z5199 u107 107),Z971,Z971⟩,⟨Z1966,Z6002,Z1966,Z1966⟩,⟨(R u121 Z2957 121),Z7207,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z287,(R Z4555 u107 107),Z287,Z287⟩,⟨Z1203,(R Z5364 u107 107),Z1203,Z1203⟩,⟨(R (R Z2157 u46 46) u58 58),Z6654,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3427,(R Z7461 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z459,Z4939,Z459,Z459⟩,⟨(R u28 Z1412 28),Z5470,(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u63 Z2404 63),Z6834,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3713,Z7678,Z3713,Z3713⟩⟩,⟨⟨Z705,(R (R Z5088 u84 84) u93 93),Z705,Z705⟩,⟨(R u36 Z1724 36),Z5614,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2662,(R Z6941 u80 80),Z2662,Z2662⟩,Z4071⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4358,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5222 u93 93),Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z6098,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3032 57),Z7262,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4603 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1235,(R (R Z5384 u107 107) u114 114),Z1235,Z1235⟩,⟨Z2207,Z6741,Z2207,Z2207⟩,⟨Z3500,Z7519,Z3500,Z3500⟩⟩,⟨⟨(R Z514 u12 12),(R Z4960 u114 114),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5492,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2472,Z6864,Z2472,Z2472⟩,⟨Z3762,(R Z7728 u52 52),Z3762,Z3762⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5112 u84 84) u93 93),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5636,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R u117 Z2767 117) u125 125),Z6981,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4416 u93 93),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1123 u94 94),(R Z5301 u114 114),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2038,(R Z6330 u80 80),Z2038,Z2038⟩,⟨(R u126 Z3207 126),(R Z7298 u80 80),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4675 u114 114),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1336 u92 92) u94 94),Z5409,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u76 Z2281 76),Z6774,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3579,Z7579,Z3579,Z3579⟩⟩,⟨⟨(R (R (R u76 Z597 76) u80 80) u92 92),Z4986,(R (R (R u76 Z597 76) u80 80) u92 92),(R (R (R u76 Z597 76) u80 80) u92 92)⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R Z5533 u93 93) u107 107),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u57 Z2516 57),Z6889,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3825,Z7798,Z3825,Z3825⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5148 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R u36 Z1842 36) u52 52),(R Z5754 u107 107),(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,⟨(R u117 Z2854 117),(R Z7029 u52 52),(R u117 Z2854 117),(R u117 Z2854 117)⟩,Z4192⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4451,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u71 Z1158 71),(R Z5332 u93 93),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2078 u100 100),Z6462,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨Z3373,(R (R Z7409 u52 52) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z367 71),(R Z4913 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1386,(R Z5437 u114 114),Z1386,Z1386⟩,⟨(R Z2345 u125 125),Z6801,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3653,Z7613,Z3653,Z3653⟩⟩,⟨⟨Z654,(R (R Z5064 u84 84) u107 107),Z654,Z654⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R Z5566 u93 93) u114 114),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R Z2638 u52 52),Z6912,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3862,(R Z7844 u52 52),Z3862,Z3862⟩⟩,⟨⟨(R (R Z916 u84 84) u114 114),(R Z5169 u84 84),(R (R Z916 u84 84) u114 114),(R (R Z916 u84 84) u114 114)⟩,⟨Z1937,(R Z5800 u107 107),Z1937,Z1937⟩,⟨Z2923,(R Z7105 u52 52),Z2923,Z2923⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4317,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z976,Z5203,Z976,Z976⟩,⟨Z1972,(R Z6022 u52 52),Z1972,Z1972⟩,⟨(R (R u121 Z2964 121) u125 125),Z7220,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z293,(R Z4566 u114 114),Z293,Z293⟩,⟨Z1210,Z5368,Z1210,Z1210⟩,⟨(R (R Z2162 u46 46) u58 58),Z6686,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3443,(R (R Z7472 u52 52) u80 80),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z470 76),Z4944,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u28 (R Z1419 u12 12) 28),(R (R Z5475 u107 107) u114 114),(R u28 (R Z1419 u12 12) 28),(R u28 (R Z1419 u12 12) 28)⟩,⟨Z2429,Z6838,Z2429,Z2429⟩,⟨Z3721,Z7701,Z3721,Z3721⟩⟩,⟨⟨(R u7 Z714 7),(R (R Z5093 u84 84) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1729,(R (R Z5619 u107 107) u114 114),Z1729,Z1729⟩,⟨Z2697,(R Z6957 u52 52),Z2697,Z2697⟩,Z4114⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4383 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z5228 u93 93),Z1082,Z1082⟩,⟨(R u71 Z2007 71),(R Z6174 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3048 121),Z7269,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4623,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u121 Z1265 121),Z5390,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2242,Z6751,Z2242,Z2242⟩,⟨Z3506,Z7539,Z3506,Z3506⟩⟩,⟨⟨(R u76 Z520 76),(R Z4969 u93 93),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨Z1554,Z5500,Z1554,Z1554⟩,⟨(R (R Z2480 u46 46) u64 64),Z6868,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3778,Z7771,Z3778,Z3778⟩⟩,⟨⟨(R Z781 u12 12),(R (R Z5118 u84 84) u107 107),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R Z1817 u107 107),Z5644,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u126 (R u117 Z2800 117) 126),Z7005,(R u126 (R u117 Z2800 117) 126),(R u126 (R u117 Z2800 117) 126)⟩,(R (R Z4165 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4434 u107 107),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1128 u94 94),Z5317,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u36 Z2047 36),Z6350,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7338,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4699,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,(R Z5421 u93 93),Z1341,Z1341⟩,⟨Z2295,(R Z6780 u80 80),Z2295,Z2295⟩,⟨Z3585,Z7585,Z3585,Z3585⟩⟩,⟨⟨Z615,Z5016,Z615,Z615⟩,⟨Z1606,(R Z5544 u93 93),Z1606,Z1606⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6894,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3829,Z7808,Z3829,Z3829⟩⟩,⟨⟨Z864,(R Z5152 u84 84),Z864,Z864⟩,⟨(R Z1894 u53 53),Z5761,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2876 u127 127),Z7035,(R Z2876 u127 127),(R Z2876 u127 127)⟩,(R Z4200 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4462,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1167 71),(R Z5337 u93 93),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u100 100),Z6490,(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨Z3382,(R (R Z7421 u52 52) u80 80),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z389 1),(R Z4919 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1390 u92 92),Z5454,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u126 Z2380 126),Z6807,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3663,Z7617,Z3663,Z3663⟩⟩,⟨⟨Z663,(R Z5073 u84 84),Z663,Z663⟩,⟨(R u1 Z1672 1),(R Z5584 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2644,Z6919,Z2644,Z2644⟩,Z3875⟩,⟨⟨Z940,(R Z5175 u84 84),Z940,Z940⟩,⟨(R (R Z1948 u46 46) u54 54),Z5820,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2930 u128 128),(R Z7150 u52 52),(R Z2930 u128 128),(R Z2930 u128 128)⟩,Z4275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4290 u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z958,(R Z5184 u84 84),Z958,Z958⟩,⟨Z1954,Z5962,Z1954,Z1954⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7173 u80 80),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4530 u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1175 71),Z5344,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z6610,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3390,(R (R Z7442 u52 52) u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z424 65),Z4927,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u28 Z1398 28),Z5461,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u126 Z2390 126),Z6814,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3674,Z7627,Z3674,Z3674⟩⟩,⟨⟨Z687,(R (R Z5079 u84 84) u107 107),Z687,Z687⟩,⟨(R u65 Z1698 65),Z5605,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z6928,Z2649,Z2649⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4334 u107 107),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u28 Z987 28),Z5212,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1977,Z6046,Z1977,Z1977⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7226,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z304 7),Z4583,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1224,Z5375,Z1224,Z1224⟩,⟨Z2185,Z6713,Z2185,Z2185⟩,⟨Z3469,Z7492,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z480 76),Z4950,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5482 u114 114),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨(R Z2451 u127 127),Z6853,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3738,Z7708,Z3738,Z3738⟩⟩,⟨⟨(R u7 Z723 7),(R Z5099 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5626 u114 114),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨(R (R Z2717 u84 84) u100 100),Z6968,(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4400 u93 93) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1105,(R Z5238 u107 107),Z1105,Z1105⟩,⟨(R u71 Z2018 71),(R Z6226 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3118 u128 128),(R Z7281 u52 52),(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4651 u114 114),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1288,(R Z5397 u114 114),Z1288,Z1288⟩,⟨Z2248,Z6759,Z2248,Z2248⟩,⟨Z3530,Z7547,Z3530,Z3530⟩⟩,⟨⟨(R u76 Z576 76),(R Z4974 u93 93),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u63 Z1569 63),(R (R Z5512 u93 93) u107 107),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2503 u80 80) u128 128),(R Z6879 u52 52),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3787,Z7779,Z3787,Z3787⟩⟩,⟨⟨(R u1 Z817 1),(R Z5124 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1825 36),(R (R Z5719 u107 107) u114 114),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2818 126),(R Z7014 u52 52),(R u126 Z2818 126),(R u126 Z2818 126)⟩,(R Z4172 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4443,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1139 7),Z5322,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2059,Z6386,Z2059,Z2059⟩,⟨Z3339,Z7362,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z342 7),(R Z4905 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u28 Z1350 28),(R Z5428 u93 93),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6789 u80 80),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3613,Z7601,Z3613,Z3613⟩⟩,⟨⟨Z632,(R Z5036 u114 114),Z632,Z632⟩,⟨Z1614,(R (R Z5551 u93 93) u107 107),Z1614,Z1614⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6899 u52 52),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3837,Z7823,Z3837,Z3837⟩⟩,⟨⟨Z885,(R (R (R Z5159 u84 84) u107 107) u114 114),Z885,Z885⟩,⟨(R u117 Z1905 117),(R Z5789 u107 107),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7066 u52 52),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,Z4246⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4295,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z967 u84 84),Z5195,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1962,Z5982,Z1962,Z1962⟩,⟨(R u121 Z2953 121),(R (R Z7200 u52 52) u80 80),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z269,Z4543,Z269,Z269⟩,⟨Z1195,Z5349,Z1195,Z1195⟩,⟨(R u121 Z2128 121),Z6638,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,(R Z7457 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z431 65),Z4934,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u28 Z1405 28),Z5466,(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2396,Z6825,Z2396,Z2396⟩,⟨Z3708,Z7631,Z3708,Z3708⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R Z5083 u84 84),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1712,Z5610,Z1712,Z1712⟩,⟨Z2658,(R Z6933 u80 80),Z2658,Z2658⟩,Z4059⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4347 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1053 117),Z5217,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u7 Z1987 7),Z6082,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7258,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4595 u107 107),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1231 u84 84),Z5380,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2194,Z6718,Z2194,Z2194⟩,⟨Z3473,(R Z7499 u52 52),Z3473,Z3473⟩⟩,⟨⟨Z485,(R Z4957 u107 107),Z485,Z485⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5488 u114 114),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2459,Z6859,Z2459,Z2459⟩,⟨Z3759,Z7719,Z3759,Z3759⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5107 u84 84) u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u36 Z1767 36),(R Z5632 u114 114),(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨(R u117 Z2761 117),Z6976,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R Z4140 u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4411 u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1115,(R Z5282 u107 107),Z1115,Z1115⟩,⟨(R u71 Z2023 71),(R Z6294 u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3123 u92 92) u128 128),Z7287,(R (R Z3123 u92 92) u128 128),(R (R Z3123 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z330 71),Z4666,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 Z1302 28),(R Z5403 u114 114),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u36 Z2256 36),(R Z6764 u80 80),(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3550,(R Z7562 u52 52),Z3550,Z3550⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z4982 u107 107),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1585,(R Z5516 u93 93),Z1585,Z1585⟩,⟨Z2507,(R Z6886 u80 80),Z2507,Z2507⟩,⟨Z3818,(R Z7789 u52 52),Z3818,Z3818⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5142 u84 84) u114 114),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1833 36),(R Z5741 u114 114),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R u63 Z2843 63),Z7021,(R u63 Z2843 63),(R u63 Z2843 63)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4448 u114 114),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1146 7),(R Z5329 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2072,Z6418,Z2072,Z2072⟩,⟨Z3355,(R Z7375 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z363 71),(R Z4910 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1381,(R Z5434 u107 107),Z1381,Z1381⟩,⟨Z2339,Z6798,Z2339,Z2339⟩,⟨Z3647,Z7607,Z3647,Z3647⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5059 u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R Z5556 u93 93) u107 107),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨(R Z2634 u52 52),Z6905,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3859,(R Z7828 u52 52),Z3859,Z3859⟩⟩,⟨⟨(R (R Z912 u84 84) u114 114),(R Z5165 u84 84),(R (R Z912 u84 84) u114 114),(R (R Z912 u84 84) u114 114)⟩,⟨Z1924,(R (R Z5796 u107 107) u114 114),Z1924,Z1924⟩,⟨Z2916,(R (R Z7080 u52 52) u80 80),Z2916,Z2916⟩,(R Z4260 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4307,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u28 Z972 28),Z5200,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1968,Z6010,Z1968,Z1968⟩,⟨(R u121 Z2961 121),Z7210,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z288,(R Z4556 u107 107),Z288,Z288⟩,⟨Z1205,Z5365,Z1205,Z1205⟩,⟨(R (R Z2159 u46 46) u58 58),Z6674,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3428,(R Z7463 u80 80),Z3428,Z3428⟩⟩,⟨⟨(R Z461 u12 12),Z4941,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u28 (R Z1415 u12 12) 28),Z5471,(R u28 (R Z1415 u12 12) 28),(R u28 (R Z1415 u12 12) 28)⟩,⟨(R u63 Z2407 63),Z6835,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3716,Z7697,Z3716,Z3716⟩⟩,⟨⟨(R u7 Z707 7),(R Z5089 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u36 Z1726 36),Z5615,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2663,(R Z6942 u80 80),Z2663,Z2663⟩,Z4102⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4362,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z5225 u93 93),Z1077,Z1077⟩,⟨(R u7 Z1995 7),(R Z6110 u80 80),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3033 57),(R Z7263 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4610 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R Z5385 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2210,(R Z6746 u52 52),Z2210,Z2210⟩,⟨Z3501,(R Z7520 u52 52),Z3501,Z3501⟩⟩,⟨⟨(R Z515 u12 12),Z4963,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5494 u114 114),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6865,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3763,Z7729,Z3763,Z3763⟩⟩,⟨⟨Z774,(R (R Z5113 u84 84) u93 93),Z774,Z774⟩,⟨(R Z1814 u100 100),(R Z5638 u114 114),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R u117 Z2769 117) u125 125),(R Z6990 u52 52),(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,(R (R Z4155 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4427,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1124 u94 94),(R Z5313 u93 93),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u36 Z2041 36),(R Z6334 u80 80),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z7303 u80 80),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩⟩,⟨⟨Z334,(R Z4682 u114 114),Z334,Z334⟩,⟨(R (R Z1337 u92 92) u94 94),Z5410,(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u76 Z2284 76),Z6775,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3581,Z7580,Z3581,Z3581⟩⟩,⟨⟨(R (R (R u76 Z598 76) u80 80) u92 92),Z4988,(R (R (R u76 Z598 76) u80 80) u92 92),(R (R (R u76 Z598 76) u80 80) u92 92)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5534 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6890,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3826,Z7799,Z3826,Z3826⟩⟩,⟨⟨(R u65 Z854 65),(R Z5149 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R u36 Z1844 36) u52 52),(R (R Z5755 u107 107) u114 114),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,⟨(R u117 Z2855 117),Z7031,(R u117 Z2855 117),(R u117 Z2855 117)⟩,Z4193⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4458,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u71 Z1161 71),(R Z5333 u93 93),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u100 100),Z6466,(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3375,(R Z7414 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z370 71),(R Z4914 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1387,Z5438,Z1387,Z1387⟩,⟨(R Z2346 u125 125),Z6802,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3654,Z7614,Z3654,Z3654⟩⟩,⟨⟨(R u30 Z655 30),(R Z5066 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1659,(R Z5567 u93 93),Z1659,Z1659⟩,⟨Z2640,Z6914,Z2640,Z2640⟩,⟨Z3863,Z7845,Z3863,Z3863⟩⟩,⟨⟨Z917,(R Z5170 u84 84),Z917,Z917⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5805 u107 107) u114 114),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2925 u128 128),(R Z7116 u52 52),(R Z2925 u128 128),(R Z2925 u128 128)⟩,Z4264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4318,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z978 28),Z5205,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1973,Z6026,Z1973,Z1973⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7221,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z294,Z4570,Z294,Z294⟩,⟨Z1212,Z5370,Z1212,Z1212⟩,⟨Z2173,Z6690,Z2173,Z2173⟩,⟨Z3445,(R Z7483 u80 80),Z3445,Z3445⟩⟩,⟨⟨Z473,Z4945,Z473,Z473⟩,⟨(R u28 (R Z1420 u12 12) 28),(R Z5476 u107 107),(R u28 (R Z1420 u12 12) 28),(R u28 (R Z1420 u12 12) 28)⟩,⟨Z2431,Z6848,Z2431,Z2431⟩,⟨Z3722,Z7702,Z3722,Z3722⟩⟩,⟨⟨(R u7 Z716 7),(R Z5094 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R Z5620 u107 107),Z1743,Z1743⟩,⟨(R (R Z2713 u100 100) u114 114),Z6964,(R (R Z2713 u100 100) u114 114),(R (R Z2713 u100 100) u114 114)⟩,(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4386 u93 93) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u30 Z1087 30),(R (R Z5229 u93 93) u114 114),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u71 Z2010 71),Z6182,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),(R Z7270 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4624,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1270 121),(R Z5391 u114 114),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2243,Z6753,Z2243,Z2243⟩,⟨Z3517,Z7541,Z3517,Z3517⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4970 u93 93) u107 107),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u63 Z1557 63),Z5501,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2482,Z6874,Z2482,Z2482⟩,⟨Z3780,Z7772,Z3780,Z3780⟩⟩,⟨⟨(R Z783 u12 12),(R Z5119 u84 84),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1819 36),Z5645,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7006,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R (R Z4166 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4435 u107 107),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1129,(R Z5318 u107 107),Z1129,Z1129⟩,⟨(R u36 Z2048 36),Z6358,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7344,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z338 7),Z4702,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u28 Z1344 28),(R (R Z5422 u93 93) u107 107),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2310,(R Z6784 u80 80),Z2310,Z2310⟩,⟨Z3586,(R Z7586 u52 52),Z3586,Z3586⟩⟩,⟨⟨Z621,Z5018,Z621,Z621⟩,⟨(R u30 (R u28 Z1607 28) 30),(R (R Z5545 u93 93) u114 114),(R u30 (R u28 Z1607 28) 30),(R u30 (R u28 Z1607 28) 30)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6895,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3830,Z7809,Z3830,Z3830⟩⟩,⟨⟨Z875,(R Z5154 u84 84),Z875,Z875⟩,⟨(R Z1895 u53 53),Z5769,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2878,(R Z7051 u52 52),Z2878,Z2878⟩,Z4203⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4463,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1169 71),(R Z5338 u93 93),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,Z6518,Z2083,Z2083⟩,⟨Z3384,(R Z7435 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z392 1),Z4921,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1391 u92 92),(R Z5455 u107 107),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u126 Z2382 126),Z6809,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3668,Z7619,Z3668,Z3668⟩⟩,⟨⟨(R u30 Z664 30),(R (R Z5074 u84 84) u93 93),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u65 Z1689 65),Z5598,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2645,Z6920,Z2645,Z2645⟩,Z3880⟩,⟨⟨Z941,(R Z5176 u84 84),Z941,Z941⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5841 u114 114),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z2939 57),Z7163,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4278 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4291 u114 114),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z961,(R Z5185 u84 84),Z961,Z961⟩,⟨Z1956,Z5966,Z1956,Z1956⟩,⟨(R u121 Z2949 121),Z7179,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4534,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1182,Z5345,Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z6614,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3412,(R Z7453 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z427 65),(R Z4928 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u28 Z1399 28),Z5462,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u126 Z2391 126),Z6815,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3675,(R Z7628 u52 52),Z3675,Z3675⟩⟩,⟨⟨Z696,(R Z5080 u84 84),Z696,Z696⟩,⟨(R u65 Z1700 65),Z5606,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2651,Z6929,Z2651,Z2651⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4342,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1044,(R Z5213 u107 107),Z1044,Z1044⟩,⟨(R u7 Z1981 7),Z6050,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3020 57),Z7244,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4590 u107 107),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1228,(R Z5376 u114 114),Z1228,Z1228⟩,⟨Z2187,Z6714,Z2187,Z2187⟩,⟨Z3470,Z7494,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z481 76),(R Z4952 u93 93),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5483,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6854 u52 52),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3739,(R Z7710 u52 52),Z3739,Z3739⟩⟩,⟨⟨(R u7 Z725 7),(R Z5100 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1762 u100 100) u114 114),Z5627,(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u114 114),(R Z6969 u52 52),(R (R (R Z2718 u84 84) u100 100) u114 114),(R (R (R Z2718 u84 84) u100 100) u114 114)⟩,(R Z4131 u84 84)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4402 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1106,Z5244,Z1106,Z1106⟩,⟨(R u71 Z2019 71),(R Z6234 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z3119 u92 92) u128 128),Z7283,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z327 71),Z4654,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 Z1290 28),Z5398,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u36 Z2250 36),Z6761,(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3545,Z7548,Z3545,Z3545⟩⟩,⟨⟨(R u76 Z581 76),(R Z4976 u93 93),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u63 Z1572 63),(R Z5513 u93 93),(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R (R Z2504 u80 80) u128 128),(R Z6881 u52 52),(R (R Z2504 u80 80) u128 128),(R (R Z2504 u80 80) u128 128)⟩,⟨Z3789,(R Z7780 u52 52),Z3789,Z3789⟩⟩,⟨⟨(R u1 Z823 1),(R Z5125 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1827 36),(R Z5732 u114 114),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2825,Z7016,Z2825,Z2825⟩,(R Z4177 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4445 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z5324,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,(R Z6394 u52 52),Z2064,Z2064⟩,⟨Z3351,Z7365,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z343 7),(R Z4906 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1358,(R Z5429 u93 93),Z1358,Z1358⟩,⟨(R Z2321 u61 61),(R (R Z6791 u52 52) u80 80),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3642,Z7602,Z3642,Z3642⟩⟩,⟨⟨(R Z646 u93 93),Z5040,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u30 (R u28 Z1618 28) 30),(R (R Z5552 u93 93) u107 107),(R u30 (R u28 Z1618 28) 30),(R u30 (R u28 Z1618 28) 30)⟩,⟨Z2613,Z6900,Z2613,Z2613⟩,⟨Z3840,Z7824,Z3840,Z3840⟩⟩,⟨⟨Z895,(R (R Z5160 u84 84) u107 107),Z895,Z895⟩,⟨(R u117 Z1911 117),(R (R Z5790 u107 107) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2910,(R Z7069 u80 80),Z2910,Z2910⟩,Z4254⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4302,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z968 u84 84),Z5197,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1963,Z5994,Z1963,Z1963⟩,⟨(R u121 Z2955 121),Z7202,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z270,Z4546,Z270,Z270⟩,⟨Z1200,Z5350,Z1200,Z1200⟩,⟨Z2145,(R Z6646 u52 52),Z2145,Z2145⟩,⟨Z3424,(R Z7458 u80 80),Z3424,Z3424⟩⟩,⟨⟨Z436,Z4937,Z436,Z436⟩,⟨(R u28 Z1407 28),(R Z5467 u114 114),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2401,Z6831,Z2401,Z2401⟩,⟨Z3710,Z7639,Z3710,Z3710⟩⟩,⟨⟨(R Z703 u94 94),(R Z5085 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u36 Z1715 36),(R Z5611 u114 114),(R u36 Z1715 36),(R u36 Z1715 36)⟩,⟨Z2660,(R Z6937 u80 80),Z2660,Z2660⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4350,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1056 117),Z5219,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u7 Z1990 7),Z6086,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7259,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4598 u107 107) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1233 u84 84),(R Z5382 u107 107),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2196,(R Z6729 u52 52),Z2196,Z2196⟩,⟨Z3495,Z7514,Z3495,Z3495⟩⟩,⟨⟨Z491,Z4958,Z491,Z491⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5489,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2461,Z6860,Z2461,Z2461⟩,⟨Z3760,Z7723,Z3760,Z3760⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5108 u84 84) u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u36 Z1773 36),Z5633,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u117 Z2764 117),Z6977,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4150 u84 84)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4414 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,(R Z5292 u114 114),Z1118,Z1118⟩,⟨Z2030,(R Z6306 u80 80),Z2030,Z2030⟩,⟨(R u126 Z3204 126),(R Z7290 u52 52),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4667,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u30 Z1305 30),(R Z5405 u114 114),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u36 Z2259 36),Z6765,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3574,(R Z7564 u52 52),Z3574,Z3574⟩⟩,⟨⟨(R (R (R u76 Z595 76) u80 80) u92 92),Z4984,(R (R (R u76 Z595 76) u80 80) u92 92),(R (R (R u76 Z595 76) u80 80) u92 92)⟩,⟨(R Z1600 u93 93),(R Z5518 u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u57 Z2509 57),Z6887,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3823,Z7791,Z3823,Z3823⟩⟩,⟨⟨(R u65 Z849 65),(R Z5145 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1836 36),Z5750,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R Z2848 u53 53),Z7024,(R Z2848 u53 53),(R Z2848 u53 53)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨Z141,Z4449,Z141,Z141⟩,⟨(R u7 Z1148 7),(R Z5330 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,Z6430,Z2076,Z2076⟩,⟨Z3357,Z7388,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z364 71),(R Z4911 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1384,Z5435,Z1384,Z1384⟩,⟨(R Z2342 u125 125),Z6799,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3649,Z7608,Z3649,Z3649⟩⟩,⟨⟨Z652,(R Z5060 u84 84),Z652,Z652⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5557 u93 93) u107 107),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨(R Z2635 u52 52),Z6908,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3860,(R Z7830 u52 52),Z3860,Z3860⟩⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R (R Z5166 u84 84) u114 114),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1925,(R Z5797 u107 107),Z1925,Z1925⟩,⟨Z2917,(R Z7093 u52 52),Z2917,Z2917⟩,Z4261⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4308,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z973,Z5201,Z973,Z973⟩,⟨Z1969,Z6014,Z1969,Z1969⟩,⟨(R u121 Z2962 121),(R Z7213 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z290,Z4559,Z290,Z290⟩,⟨Z1206,Z5366,Z1206,Z1206⟩,⟨(R Z2160 u58 58),Z6678,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3430,(R (R Z7466 u52 52) u80 80),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z467 76),Z4942,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u28 (R Z1417 u12 12) 28),(R Z5473 u107 107),(R u28 (R Z1417 u12 12) 28),(R u28 (R Z1417 u12 12) 28)⟩,⟨(R u63 Z2409 63),Z6836,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3718,Z7698,Z3718,Z3718⟩⟩,⟨⟨(R u7 Z710 7),(R Z5091 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u36 Z1727 36),(R Z5617 u107 107),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2664,Z6952,Z2664,Z2664⟩,Z4103⟩⟩,⟨⟨⟨Z35,(R Z4371 u93 93),Z35,Z35⟩,⟨(R u30 Z1078 30),(R (R Z5226 u93 93) u107 107),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u7 Z1996 7),Z6150,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3034 57),Z7265,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4614 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1242 57),(R Z5387 u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,(R Z6749 u80 80),Z2212,Z2212⟩,⟨Z3503,Z7535,Z3503,Z3503⟩⟩,⟨⟨(R Z518 u12 12),Z4964,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5496 u114 114),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6866,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3775,(R Z7730 u52 52),Z3775,Z3775⟩⟩,⟨⟨(R Z779 u12 12),(R Z5116 u84 84),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5640 u114 114),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7002,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R (R Z4156 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4430,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1126 u94 94),Z5314,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u36 Z2042 36),(R Z6338 u80 80),(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u63 Z3231 63),Z7328,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4686 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1339 u94 94),Z5415,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2287 76),(R Z6777 u52 52),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3582,Z7581,Z3582,Z3582⟩⟩,⟨⟨Z599,Z4989,Z599,Z599⟩,⟨(R Z1604 u127 127),(R Z5537 u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2547 121),Z6892,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3827,Z7800,Z3827,Z3827⟩⟩,⟨⟨(R u65 Z856 65),(R Z5150 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1871,(R Z5758 u107 107),Z1871,Z1871⟩,⟨(R u117 Z2863 117),(R Z7032 u52 52),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4198 u93 93)⟩⟩,⟨⟨⟨Z194,Z4459,Z194,Z194⟩,⟨(R u71 Z1163 71),(R (R Z5334 u93 93) u114 114),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2080,Z6478,Z2080,Z2080⟩,⟨Z3376,(R Z7416 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z4915 u84 84) u114 114),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R Z1388 u92 92),Z5440,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2347 u125 125),Z6803,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3656,Z7615,Z3656,Z3656⟩⟩,⟨⟨Z657,(R Z5068 u84 84),Z657,Z657⟩,⟨(R u1 Z1663 1),(R Z5569 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2642,(R Z6915 u52 52),Z2642,Z2642⟩,⟨Z3866,Z7847,Z3866,Z3866⟩⟩,⟨⟨Z926,(R (R Z5172 u84 84) u114 114),Z926,Z926⟩,⟨(R Z1946 u46 46),(R Z5817 u114 114),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2926 u128 128),(R Z7126 u52 52),(R Z2926 u128 128),(R Z2926 u128 128)⟩,Z4271⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4319,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z981 28),Z5206,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1974,Z6030,Z1974,Z1974⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7223,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z295,Z4571,Z295,Z295⟩,⟨Z1217,Z5371,Z1217,Z1217⟩,⟨Z2177,(R Z6694 u52 52),Z2177,Z2177⟩,⟨Z3446,(R (R Z7484 u52 52) u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z477 76),(R Z4946 u114 114),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u30 Z1450 30),(R Z5478 u107 107),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨(R (R Z2448 u107 107) u127 127),Z6849,(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,⟨Z3733,(R Z7703 u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u7 Z719 7),(R Z5095 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1756,(R Z5622 u107 107),Z1756,Z1756⟩,⟨(R (R Z2714 u84 84) u114 114),Z6965,(R (R Z2714 u84 84) u114 114),(R (R Z2714 u84 84) u114 114)⟩,(R Z4126 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4387 u93 93) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1088,(R Z5230 u93 93),Z1088,Z1088⟩,⟨(R u71 Z2012 71),Z6198,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z7273,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z322 71),Z4631,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1271 121),Z5392,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u36 Z2244 36),Z6755,(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3519,Z7542,Z3519,Z3519⟩⟩,⟨⟨(R u76 Z525 76),(R Z4971 u93 93),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u63 Z1560 63),Z5506,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2485,Z6875,Z2485,Z2485⟩,⟨Z3782,Z7773,Z3782,Z3782⟩⟩,⟨⟨(R Z784 u12 12),(R Z5120 u84 84),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u36 Z1820 36),Z5650,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7009,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R (R Z4167 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4439,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1132 7),Z5319,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2050,Z6370,Z2050,Z2050⟩,⟨Z3319,Z7348,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),Z4703,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u28 Z1346 28),(R Z5424 u93 93),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6785 u80 80),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3589,Z7597,Z3589,Z3589⟩⟩,⟨⟨Z625,(R Z5022 u107 107),Z625,Z625⟩,⟨(R u30 Z1609 30),(R Z5546 u93 93),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6896,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3831,(R Z7810 u52 52),Z3831,Z3831⟩⟩,⟨⟨Z877,(R Z5155 u84 84),Z877,Z877⟩,⟨(R Z1897 u53 53),Z5772,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2888,Z7055,Z2888,Z2888⟩,Z4214⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4464,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1171 71),Z5341,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z6598,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3385,(R Z7437 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z398 1),Z4922,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1392 u92 92),Z5457,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u126 Z2384 126),Z6810,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3670,Z7623,Z3670,Z3670⟩⟩,⟨⟨(R u30 Z666 30),(R Z5075 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u65 Z1692 65),(R Z5599 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2646,Z6923,Z2646,Z2646⟩,Z3881⟩,⟨⟨Z942,(R (R Z5178 u84 84) u114 114),Z942,Z942⟩,⟨(R (R Z1950 u46 46) u54 54),Z5850,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z2940 57),(R Z7165 u52 52),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z4279 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4292 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z964 u84 84),Z5193,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1957,(R Z5970 u80 80),Z1957,Z1957⟩,⟨(R u121 Z2951 121),(R Z7186 u52 52),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z247,Z4535,Z247,Z247⟩,⟨Z1189,(R Z5346 u114 114),Z1189,Z1189⟩,⟨(R u121 Z2119 121),(R Z6622 u52 52),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3413,(R Z7454 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z428 65),(R Z4931 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u28 Z1401 28),(R Z5464 u107 107),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u126 Z2393 126),(R Z6816 u52 52),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3696,Z7629,Z3696,Z3696⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5081 u84 84),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨(R u65 Z1701 65),(R Z5608 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,Z6931,Z2655,Z2655⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4345 u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1046 u53 53),Z5215,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u7 Z1984 7),Z6070,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3021 57),(R Z7246 u52 52),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4591 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),Z5377,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2188,Z6715,Z2188,Z2188⟩,⟨Z3471,Z7496,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z482 76),Z4953,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5485,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6856,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3756,Z7713,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5102 u84 84) u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5629,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨(R u117 Z2757 117),Z6973,(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4403 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1108,Z5245,Z1108,Z1108⟩,⟨(R u71 Z2021 71),Z6262,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R Z3120 u92 92) u128 128),Z7284,(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u71 Z328 71),Z4655,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u30 (R u28 Z1299 28) 30),Z5400,(R u30 (R u28 Z1299 28) 30),(R u30 (R u28 Z1299 28) 30)⟩,⟨(R u36 Z2253 36),(R Z6762 u52 52),(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3546,(R Z7555 u52 52),Z3546,Z3546⟩⟩,⟨⟨(R u76 Z587 76),(R Z4977 u93 93),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1574,(R Z5514 u93 93),Z1574,Z1574⟩,⟨(R (R Z2505 u80 80) u128 128),Z6884,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,⟨Z3791,Z7787,Z3791,Z3791⟩⟩,⟨⟨(R u1 Z830 1),(R Z5138 u84 84),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1829 36),Z5736,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u63 Z2830 63),Z7018,(R u63 Z2830 63),(R u63 Z2830 63)⟩,(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4446 u114 114),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),Z5325,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2070,Z6398,Z2070,Z2070⟩,⟨Z3352,Z7366,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4907 u84 84) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1367,Z5432,Z1367,Z1367⟩,⟨Z2334,Z6793,Z2334,Z2334⟩,⟨Z3644,(R Z7603 u52 52),Z3644,Z3644⟩⟩,⟨⟨Z647,(R Z5057 u84 84),Z647,Z647⟩,⟨(R u28 Z1623 28),(R (R (R Z5553 u93 93) u107 107) u114 114),(R u28 Z1623 28),(R u28 Z1623 28)⟩,⟨Z2625,(R Z6902 u80 80),Z2625,Z2625⟩,⟨Z3854,(R Z7825 u52 52),Z3854,Z3854⟩⟩,⟨⟨Z907,(R (R Z5162 u84 84) u107 107),Z907,Z907⟩,⟨(R u117 Z1914 117),(R Z5791 u107 107),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2911,(R Z7073 u80 80),Z2911,Z2911⟩,(R Z4258 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4303,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z5198,Z969,Z969⟩,⟨Z1965,Z5998,Z1965,Z1965⟩,⟨(R u121 Z2956 121),Z7206,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z271,(R Z4554 u107 107),Z271,Z271⟩,⟨Z1201,Z5363,Z1201,Z1201⟩,⟨Z2151,Z6650,Z2151,Z2151⟩,⟨Z3425,(R Z7460 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z440,(R Z4938 u93 93),Z440,Z440⟩,⟨(R u28 Z1409 28),Z5468,(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2402,Z6832,Z2402,Z2402⟩,⟨Z3712,Z7656,Z3712,Z3712⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5086 u84 84),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨(R u36 Z1723 36),Z5612,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2661,(R Z6939 u80 80),Z2661,Z2661⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4357,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u93 93),Z5220,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u7 Z1992 7),(R Z6094 u52 52),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7261,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4602 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1234 u84 84),(R Z5383 u107 107),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2198,Z6740,Z2198,Z2198⟩,⟨Z3498,Z7518,Z3498,Z3498⟩⟩,⟨⟨Z493,Z4959,Z493,Z493⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5491,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2463,(R Z6861 u52 52),Z2463,Z2463⟩,⟨Z3761,Z7727,Z3761,Z3761⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5110 u84 84) u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1791,Z5635,Z1791,Z1791⟩,⟨(R (R u117 Z2766 117) u125 125),Z6979,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,(R Z4152 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4415 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,Z5293,Z1121,Z1121⟩,⟨(R u36 Z2035 36),(R Z6318 u80 80),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 Z3205 126),(R Z7294 u80 80),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4674 u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1322,(R Z5406 u114 114),Z1322,Z1322⟩,⟨Z2280,Z6766,Z2280,Z2280⟩,⟨Z3575,Z7571,Z3575,Z3575⟩⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R Z4985 u114 114),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5519 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u57 Z2515 57),Z6888,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3824,(R Z7792 u52 52),Z3824,Z3824⟩⟩,⟨⟨(R u65 Z851 65),(R Z5146 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R u36 Z1839 36) u52 52),(R Z5753 u107 107),(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,⟨(R u117 Z2852 117),Z7026,(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4191⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4450,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u7 Z1149 7),(R (R Z5331 u93 93) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u100 100),(R Z6442 u52 52),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨Z3372,Z7392,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4912 u84 84) u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1385,Z5436,Z1385,Z1385⟩,⟨(R Z2344 u125 125),Z6800,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3651,Z7609,Z3651,Z3651⟩⟩,⟨⟨Z653,(R Z5063 u84 84),Z653,Z653⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R Z5561 u93 93),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨(R Z2637 u52 52),Z6911,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3861,Z7843,Z3861,Z3861⟩⟩,⟨⟨(R (R Z914 u84 84) u114 114),(R Z5167 u84 84),(R (R Z914 u84 84) u114 114),(R (R Z914 u84 84) u114 114)⟩,⟨Z1928,(R Z5799 u107 107),Z1928,Z1928⟩,⟨Z2920,Z7100,Z2920,Z2920⟩,Z4262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4314 u93 93),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z975 28),(R Z5202 u114 114),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1971,Z6018,Z1971,Z1971⟩,⟨(R u121 Z2963 121),Z7216,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z291,Z4562,Z291,Z291⟩,⟨Z1207,(R Z5367 u114 114),Z1207,Z1207⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6682 u52 52),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3441,(R Z7469 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z469 76),(R Z4943 u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u28 (R Z1418 u12 12) 28),(R Z5474 u107 107),(R u28 (R Z1418 u12 12) 28),(R u28 (R Z1418 u12 12) 28)⟩,⟨(R u63 Z2413 63),(R Z6837 u52 52),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3719,Z7699,Z3719,Z3719⟩⟩,⟨⟨(R u7 Z713 7),(R Z5092 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u36 Z1728 36),(R Z5618 u107 107),(R u36 Z1728 36),(R u36 Z1728 36)⟩,⟨Z2665,Z6956,Z2665,Z2665⟩,Z4104⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4379 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R Z5227 u93 93),Z1079,Z1079⟩,⟨(R u7 Z1997 7),Z6154,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z7267,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4615 u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1248 57),(R Z5388 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2214,Z6750,Z2214,Z2214⟩,⟨Z3505,(R Z7537 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z519,(R Z4966 u93 93),Z519,Z519⟩,⟨Z1553,(R Z5497 u114 114),Z1553,Z1553⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6867 u52 52),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3776,Z7769,Z3776,Z3776⟩⟩,⟨⟨(R Z780 u12 12),(R Z5117 u84 84),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5641 u114 114),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7003,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4431,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1127 u94 94),Z5316,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2044,(R (R Z6342 u52 52) u80 80),Z2044,Z2044⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7330 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4688 u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5418 u93 93),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6779 u80 80),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3583,Z7584,Z3583,Z3583⟩⟩,⟨⟨Z609,Z5014,Z609,Z609⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R Z5542 u93 93) u107 107),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2548 121),Z6893,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3828,(R Z7801 u52 52),Z3828,Z3828⟩⟩,⟨⟨Z859,(R (R Z5151 u84 84) u114 114),Z859,Z859⟩,⟨Z1893,(R Z5759 u107 107),Z1893,Z1893⟩,⟨(R u117 Z2864 117),(R Z7034 u52 52),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4460,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5335 u93 93),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u100 100),(R Z6486 u52 52),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z3380,(R Z7419 u80 80),Z3380,Z3380⟩⟩,⟨⟨Z387,(R Z4918 u84 84),Z387,Z387⟩,⟨(R Z1389 u92 92),Z5441,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u126 Z2377 126),(R Z6804 u52 52),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3658,(R Z7616 u52 52),Z3658,Z3658⟩⟩,⟨⟨(R u30 Z658 30),(R Z5071 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u1 Z1666 1),(R Z5570 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2643,Z6916,Z2643,Z2643⟩,⟨Z3868,(R Z7849 u52 52),Z3868,Z3868⟩⟩,⟨⟨Z938,(R Z5173 u84 84),Z938,Z938⟩,⟨(R Z1947 u54 54),Z5818,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R Z2928 u128 128),Z7145,(R Z2928 u128 128),(R Z2928 u128 128)⟩,Z4274⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4320,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z982,(R Z5208 u93 93),Z982,Z982⟩,⟨Z1975,Z6038,Z1975,Z1975⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7224,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z296,Z4578,Z296,Z296⟩,⟨Z1222,(R Z5373 u107 107),Z1222,Z1222⟩,⟨Z2180,(R Z6702 u52 52),Z2180,Z2180⟩,⟨Z3447,(R (R Z7486 u52 52) u80 80),Z3447,Z3447⟩⟩,⟨⟨(R u76 Z478 76),Z4947,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1461,(R Z5479 u107 107),Z1461,Z1461⟩,⟨(R Z2449 u107 107),Z6851,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3735,Z7705,Z3735,Z3735⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5096 u84 84) u114 114),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1759 u100 100) u114 114),(R Z5623 u107 107),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u114 114),Z6966,(R (R (R Z2715 u84 84) u100 100) u114 114),(R (R (R Z2715 u84 84) u100 100) u114 114)⟩,(R Z4127 u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4391 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1099 u54 54),(R Z5233 u93 93),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u71 Z2013 71),Z6202,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7275,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),Z4643,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z5394,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z6756,Z2245,Z2245⟩,⟨Z3522,Z7543,Z3522,Z3522⟩⟩,⟨⟨(R Z545 u107 107),(R Z4972 u93 93),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u63 Z1566 63),(R Z5510 u93 93),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2491,(R Z6876 u52 52),Z2491,Z2491⟩,⟨Z3784,Z7777,Z3784,Z3784⟩⟩,⟨⟨Z811,(R (R Z5121 u84 84) u114 114),Z811,Z811⟩,⟨(R u36 Z1822 36),Z5714,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2812 126),Z7012,(R u126 Z2812 126),(R u126 Z2812 126)⟩,(R (R Z4168 u84 84) u114 114)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4441,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1135 7),Z5320,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2054,Z6374,Z2054,Z2054⟩,⟨Z3326,Z7349,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z340 7),Z4722,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u28 Z1347 28),(R (R Z5425 u93 93) u114 114),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6786 u80 80),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3609,Z7598,Z3609,Z3609⟩⟩,⟨⟨Z626,(R (R Z5023 u107 107) u114 114),Z626,Z626⟩,⟨(R u28 Z1611 28),(R Z5548 u93 93),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6897,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3833,Z7812,Z3833,Z3833⟩⟩,⟨⟨Z879,(R (R Z5157 u84 84) u107 107),Z879,Z879⟩,⟨Z1899,(R Z5776 u114 114),Z1899,Z1899⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7059,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4235⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4514,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1172 71),Z5342,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),Z6602,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,(R Z7440 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z415 65),(R Z4923 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1395 28),(R Z5458 u114 114),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u126 Z2386 126),Z6811,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3671,Z7624,Z3671,Z3671⟩⟩,⟨⟨Z683,(R Z5077 u84 84),Z683,Z683⟩,⟨(R u65 Z1694 65),(R Z5602 u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2647,Z6926,Z2647,Z2647⟩,Z3882⟩,⟨⟨Z943,(R (R Z5180 u84 84) u114 114),Z943,Z943⟩,⟨Z1951,Z5954,Z1951,Z1951⟩,⟨(R u57 Z2945 57),(R Z7170 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4280 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28224 ok28224)
