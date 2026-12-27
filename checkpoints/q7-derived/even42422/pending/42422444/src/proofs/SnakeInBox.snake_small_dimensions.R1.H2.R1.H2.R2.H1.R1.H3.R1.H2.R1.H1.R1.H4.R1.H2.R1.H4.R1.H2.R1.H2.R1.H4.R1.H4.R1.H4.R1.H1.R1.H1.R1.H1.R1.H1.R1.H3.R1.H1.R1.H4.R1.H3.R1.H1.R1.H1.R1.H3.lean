import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s28579 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 94567060045864) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 139649520484396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5436465227) (lf 134704670638112) (lf 5436465227) (lf 5436465227)) (node (lf 2007219) (lf 7969885233938512265236) (lf 2007219) (lf 2007219))) (node (node (lf 6346382602072256233604) (lf 1008916276754251848) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 35737416605737) (lf 9150539923744552026166) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151174) (lf 855765297221763080) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3293443) (lf 101166075904032) (lf 3293443) (lf 3293443))) (node (node (lf 116558702747794) (lf 123155772080156) (lf 116558702747794) (lf 116558702747794)) (node (lf 69823350956079) (lf 8265042170506912530496) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101304989) (lf 107764488110088) (lf 15101304989) (lf 15101304989)) (node (lf 3522869) (lf 101166210596902) (lf 3522869) (lf 3522869))) (node (node (lf 6375612447) (lf 14630469672) (lf 6375612447) (lf 6375612447)) (node (lf 1026930679425286276) (lf 1026940568519524438) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911015) (lf 972878683977744396) (lf 16040911015) (lf 16040911015)) (node (lf 3359079) (lf 936857580453101638) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597579) (lf 11543863340) (lf 1597579) (lf 1597579)) (node (lf 11611234467) (lf 8486457131592242069548) (lf 11611234467) (lf 11611234467)) (node (lf 1712209) (lf 1103489671985922086) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 6493992586751244533782) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302663) (lf 136348502523990) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 9371972910223507357750) (lf 12282388643) (lf 12282388643)) (node (lf 6510288981) (lf 882787994900283400) (lf 6510288981) (lf 6510288981)) (node (lf 3162383) (lf 12348801056) (lf 3162383) (lf 3162383))) (node (node (lf 2214780949) (lf 8043735265026314502172) (lf 2214780949) (lf 2214780949)) (node (lf 9371810785588483047582) (lf 8486511185782886891584) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 53332690018385) (lf 108857959956488) (lf 53332690018385) (lf 53332690018385)) (node (lf 3195205) (lf 882806693846089776) (lf 3195205) (lf 3195205))) (node (node (lf 6509830161) (lf 109956934729768) (lf 6509830161) (lf 6509830161)) (node (lf 1035937878814244998) (lf 9150612001129799385178) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 2040009) (lf 8781325800401094754324) (lf 2040009) (lf 2040009)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 1035927978913873974) (lf 13221601413) (lf 13221601413)) (node (lf 95119232770189) (lf 9150593961442522431532) (lf 95119232770189) (lf 95119232770189)) (node (lf 14295916739) (lf 1103500668712976446) (lf 14295916739) (lf 14295916739)) (node (lf 206716307161176) (lf 972878684648833046) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5436088337) (lf 10469310492) (lf 5436088337) (lf 5436088337)) (node (lf 105015777091751) (lf 126457259802696) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354476007624) (lf 12348293128) (lf 136354476007624) (lf 136354476007624)) (node (lf 3490077) (lf 828755800930730020) (lf 3490077) (lf 3490077))) (node (node (lf 85232590831888008332066826) (lf 8412724189696705167388) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1597507) (lf 1035937872303800392) (lf 1597507) (lf 1597507)) (node (lf 1876195) (lf 7453151215494289850380) (lf 1876195) (lf 1876195)) (node (lf 3375445) (lf 909834889216999492) (lf 3375445) (lf 3375445))) (node (node (lf 12013887651) (lf 136347495612456) (lf 12013887651) (lf 12013887651)) (node (lf 12101460473106039095304) (lf 134701180551176) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 1648386740299874350) (lf 891794094777696276) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3441023))) (node (node (node (lf 79791760605864921497911300) (lf 15301640199) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3154468903) (lf 139650191573046) (lf 3154468903) (lf 3154468903)) (node (lf 117112149942421) (lf 76967961526280) (lf 117112149942421) (lf 117112149942421)) (node (lf 16376365244) (lf 738675003700281370) (lf 16376365244) (lf 16376365244))) (node (node (lf 12013723795) (lf 8412490002516081475612) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 123159932829786) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 120410617757850) (lf 90166262005768) (lf 120410617757850) (lf 120410617757850)) (node (lf 3522857) (lf 7674737337554715590692) (lf 3522857) (lf 3522857))) (node (node (lf 10478164982626875817996) (lf 1035922479140667432) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 46734143692867) (lf 1117009263874195540) (lf 46734143692867) (lf 46734143692867)) (node (lf 15369543845) (lf 7969687071156861091852) (lf 15369543845) (lf 15369543845)) (node (lf 3162463) (lf 130854232637534) (lf 3162463) (lf 3162463))) (node (node (lf 1026915284114751620) (lf 7379517379178834346028) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 981897982089117834) (lf 1103496267310956556) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1712305) (lf 6494019607249497178132) (lf 1712305) (lf 1712305)) (lf 10469212171)))) (node (node (node (node (lf 548899) (lf 1138728) (lf 548899) (lf 548899)) (node (lf 22542605918217) (lf 7822320301741961707564) (lf 22542605918217) (lf 22542605918217)) (node (lf 5302214727) (lf 134702523777060) (lf 5302214727) (lf 5302214727)) (node (lf 1859795) (lf 972858889681436692) (lf 1859795) (lf 1859795))) (node (node (lf 774704907278172292) (lf 1117002668079775816) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11215908654132681310224) (lf 1026920777310191670) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 53332287348821) (lf 936830091722391560) (lf 53332287348821) (lf 53332287348821)) (node (lf 3449251) (lf 101166210138144) (lf 3449251) (lf 3449251))) (node (node (lf 3691175955) (lf 7379562406379015110684) (lf 3691175955) (lf 3691175955)) (node (lf 11732696719070564040734) (lf 9371900858127027437632) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 69825498701915) (lf 118759604551688) (lf 69825498701915) (lf 69825498701915)) (node (lf 3522871) (lf 7969876236634862157862) (lf 3522871) (lf 3522871))) (node (node (lf 4228112407) (lf 16643981352) (lf 4228112407) (lf 4228112407)) (node (lf 47833655337027) (lf 1026943867054456918) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805726941383) (lf 675621310113693716) (lf 135805726941383) (lf 135805726941383)) (lf 3260783))) (node (node (node (lf 7158066364012550996100) (lf 1008900883591462956) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131685) (lf 1008900880974135340) (lf 26941055131685) (lf 26941055131685)) (node (lf 12396644407632502259728) (lf 134701315244070) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798647) (lf 828753600967917590) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695903) (lf 1035947770123173978) (lf 1695903) (lf 1695903)) (node (lf 20669939748) (lf 12885606464) (lf 20669939748) (lf 20669939748)) (node (lf 66526963769417) (lf 972859988789870600) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 107758448312352) (lf 3293455) (lf 3293455))) (node (node (lf 5972959255) (lf 9150539909450900865052) (lf 5972959255) (lf 5972959255)) (node (lf 175926223028272) (lf 9150620994035402981440) (lf 175926223028272) (lf 175926223028272)) (node (lf 12986944728738600517712) (lf 130849266450440) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260743) (lf 7305793455477668479024) (lf 3260743) (lf 3260743))) (node (node (lf 1335331) (lf 1144024264971190312) (lf 1335331) (lf 1335331)) (node (lf 44535120453701) (lf 9150612004428334268512) (lf 44535120453701) (lf 44535120453701)) (node (lf 16040681643) (lf 6493947549655459119124) (lf 16040681643) (lf 16040681643)) (lf 3187075))) (node (node (node (lf 1105927) (lf 12885426187) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 9371972904725949218860) (lf 103915728511117) (lf 103915728511117)) (node (lf 981901281160872082) (lf 1103500669115629636) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 136905775325369) (lf 7969849206241004863510) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 114361021636748) (lf 85767678656540) (lf 114361021636748) (lf 114361021636748)) (node (lf 135802102669479) (lf 119860995244116) (lf 135802102669479) (lf 135802102669479)) (node (lf 50033349713947) (lf 111055640723464) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244321) (lf 7305703376888051138596) (lf 3244321) (lf 3244321))) (node (node (lf 120407060603027) (lf 8486529180390187106332) (lf 120407060603027) (lf 120407060603027)) (node (lf 6644359235) (lf 9150566955237920948296) (lf 6644359235) (lf 6644359235)) (node (lf 15504007331) (lf 8781316788803793485836) (lf 15504007331) (lf 15504007331)) (node (lf 3490133) (lf 1071964475802632260) (lf 3490133) (lf 3490133))) (node (node (lf 3020202019) (lf 1117012562409111592) (lf 3020202019) (lf 3020202019)) (node (lf 119311039013063) (lf 16443179016) (lf 119311039013063) (lf 119311039013063)) (node (lf 2089199) (lf 6125057704176870785044) (lf 2089199) (lf 2089199)) (lf 1138695))) (node (node (node (lf 352267) (lf 15435874315) (lf 352267) (lf 352267)) (node (lf 7449600047) (lf 7822320307239519846454) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 101164465094664) (lf 121510330671253) (lf 121510330671253)) (node (lf 14093884496544902529086) (lf 891797393312579610) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1220629) (lf 7379517370382741323804) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 139652607492186) (lf 136352328261814) (lf 136352328261814)) (node (lf 761947) (lf 891803990382395400) (lf 761947) (lf 761947)) (node (lf 3440941) (lf 972867685774458916) (lf 3440941) (lf 3440941))) (node (node (lf 103914386186381) (lf 900819985864507432) (lf 103914386186381) (lf 103914386186381)) (node (lf 55531042054213) (lf 8486484175180238897236) (lf 55531042054213) (lf 55531042054213)) (node (lf 61029808365607) (lf 855760899175350284) (lf 61029808365607) (lf 61029808365607)) (node (lf 3375457) (lf 7969930293024530235454) (lf 3375457) (lf 3375457))) (node (node (lf 1368103) (lf 8264961094718503436332) (lf 1368103) (lf 1368103)) (node (lf 6241738765) (lf 1103478675661520916) (lf 6241738765) (lf 6241738765)) (node (lf 974931) (lf 882806691967041556) (lf 974931) (lf 974931)) (lf 954848891969896476)))) (node (node (node (node (lf 1204357) (lf 9060401192) (lf 1204357) (lf 1204357)) (node (lf 1333088032240467976) (lf 8412616112101741101100) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 7449731143) (lf 1103490771363348516) (lf 7449731143) (lf 7449731143)) (node (lf 2040053) (lf 792716001010778134) (lf 2040053) (lf 2040053))) (node (node (lf 1187979) (lf 1008922873824018516) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 8265123229802647207990) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348809) (lf 693636807732150280) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211529) (lf 891806189405683744) (lf 3211529) (lf 3211529))) (node (node (lf 5838921751) (lf 9150449837458353291292) (lf 5838921751) (lf 5838921751)) (node (lf 140200686117039) (lf 1116998268757917760) (lf 140200686117039) (lf 140200686117039)) (node (lf 52232909938767) (lf 936853181466918920) (lf 52232909938767) (lf 52232909938767)) (node (lf 3309887) (lf 7969930279830390702118) (lf 3309887) (lf 3309887))) (node (node (lf 12819095707) (lf 105558888153128) (lf 12819095707) (lf 12819095707)) (node (lf 56630687883331) (lf 1117018059967332438) (lf 56630687883331) (lf 56630687883331)) (node (lf 16711999717) (lf 828744804740546580) (lf 16711999717) (lf 16711999717)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 12214255627) (lf 4630585349) (lf 4630585349)) (node (lf 11068262641749675245580) (lf 1144008871808516140) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14027399313) (lf 1103496269726875696) (lf 14027399313) (lf 14027399313)) (node (lf 16712130743) (lf 747680007824130070) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 1117015861950873696) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 126456722931776) (lf 1499191) (lf 1499191)) (node (lf 123709622493385) (lf 101165404733448) (lf 123709622493385) (lf 123709622493385)) (node (lf 3490073) (lf 972891874627551264) (lf 3490073) (lf 3490073))) (node (node (lf 5972860937) (lf 1026906483659030556) (lf 5972860937) (lf 5972860937)) (node (lf 106115691421873) (lf 8265096218100487585864) (lf 106115691421873) (lf 106115691421873)) (node (lf 12986944727638820388896) (lf 6051198665889813790732) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3424585) (lf 7969885249331675054128) (lf 3424585) (lf 3424585))) (node (node (lf 6644097059) (lf 1026937269984591912) (lf 6644097059) (lf 6644097059)) (node (lf 44535120453641) (lf 9372063005305799114848) (lf 44535120453641) (lf 44535120453641)) (node (lf 15168258218) (lf 7674539170375017906196) (lf 15168258218) (lf 15168258218)) (lf 3416479))) (node (node (node (lf 581639) (lf 14227767307) (lf 581639) (lf 581639)) (node (lf 846773498580123788) (lf 109963377180726) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12544200349672429731908) (lf 1103500669920936016) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1007707) (lf 882787996645490710) (lf 1007707) (lf 1007707))) (node (node (lf 5570207763) (lf 1035913683047612444) (lf 5570207763) (lf 5570207763)) (node (lf 135802505322663) (lf 136353669906516) (lf 135802505322663) (lf 135802505322663)) (node (lf 104576584816600607743361050) (lf 747687700647411720) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3309861) (lf 882806693040783396) (lf 3309861) (lf 3309861))) (node (node (lf 981870491076804746) (lf 11543085096) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 14161584323) (lf 9371954905720602493000) (lf 14161584323) (lf 14161584323)) (node (lf 55531981545509) (lf 7231799293808627335180) (lf 55531981545509) (lf 55531981545509)) (node (lf 3424599) (lf 108863999950918) (lf 3424599) (lf 3424599))) (node (node (lf 6778331173) (lf 1144037459110920232) (lf 6778331173) (lf 6778331173)) (node (lf 14027399365) (lf 134704133701640) (lf 14027399365) (lf 14027399365)) (node (lf 17114718415) (lf 7674584206371291693076) (lf 17114718415) (lf 17114718415)) (lf 139647037456395))) (node (node (node (lf 1400971) (lf 16644137080) (lf 1400971) (lf 1400971)) (node (lf 16040468655) (lf 8486403093894271664182) (lf 16040468655) (lf 16040468655)) (node (lf 9003002017000365523092) (lf 675621309442588680) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 140204243271870) (lf 828753601236353050) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5704491029) (lf 8264961085922410414108) (lf 5704491029) (lf 5704491029)) (node (lf 12953559213) (lf 139653010145376) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 792726996127137800) (lf 6510321693) (lf 6510321693)) (node (lf 3244337) (lf 7674638259462424887334) (lf 3244337) (lf 3244337))) (node (node (lf 990878240020267148) (lf 1008906378532012072) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 97926681115941660810297348) (lf 9150593983432754987092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13208400242012121219142) (lf 828752500785184780) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3514795) (lf 891820484667686980) (lf 3514795) (lf 3514795))) (node (node (lf 56628540153895) (lf 109962706092076) (lf 56628540153895) (lf 56628540153895)) (node (lf 7315529741) (lf 1103472078725873686) (lf 7315529741) (lf 7315529741)) (node (lf 1007667) (lf 101165002637332) (lf 1007667) (lf 1007667)) (lf 85771235803164)))) (node (node (node (node (lf 1335431) (lf 126452897726504) (lf 1335431) (lf 1335431)) (node (lf 25841543503907) (lf 954857684774584364) (lf 25841543503907) (lf 25841543503907)) (node (lf 16040730831) (lf 1103478676869480486) (lf 16040730831) (lf 16040730831)) (node (lf 8523817079) (lf 936831191234117654) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695889) (lf 119855827861590) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 8486511180285328752694) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973401673) (lf 765694402843820040) (lf 5973401673) (lf 5973401673)) (node (lf 3178765) (lf 107764488110112) (lf 3178765) (lf 3178765))) (node (node (lf 86871553228934) (lf 8412616103305648078876) (lf 86871553228934) (lf 86871553228934)) (node (lf 864796144030826654) (lf 8486484164185122619456) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 105784551419033653416149022) (lf 972885277557686280) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440961) (lf 972878685991010346) (lf 3440961) (lf 3440961))) (node (node (lf 4362346525) (lf 1035933474257109032) (lf 4362346525) (lf 4362346525)) (node (lf 98531217821735768226848774) (lf 1144050653250650198) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16711999689) (lf 7453160227091591118868) (lf 16711999689) (lf 16711999689)) (lf 3252619))) (node (node (node (lf 2483200005) (lf 954863185621057590) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 9150566939844758159404) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839167571) (lf 134703463465030) (lf 5839167571) (lf 5839167571)) (node (lf 1144050661371723958) (lf 855785094336987158) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 2214731785) (lf 1144040758250029158) (lf 2214731785) (lf 2214731785)) (node (lf 11437512780695877238806) (lf 13422477384) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1117015867454554312) (lf 84668703784968) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3293467) (lf 7305658340891777351716) (lf 3293467) (lf 3293467))) (node (node (lf 1261056276323024904) (lf 8412697168098940895260) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 106115624304824) (lf 9371900862525073948744) (lf 106115624304824) (lf 106115624304824)) (node (lf 15101296848) (lf 828743704692031500) (lf 15101296848) (lf 15101296848)) (node (lf 3391821) (lf 936853188446388286) (lf 3391821) (lf 3391821))) (node (node (lf 15235063971) (lf 119852807929896) (lf 15235063971) (lf 15235063971)) (node (lf 48933166948361) (lf 134700240912392) (lf 48933166948361) (lf 48933166948361)) (node (lf 1957999) (lf 747678904554356756) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 2751537157) (lf 14630469643) (lf 2751537157) (lf 2751537157)) (node (lf 3288719403) (lf 123157516910646) (lf 3288719403) (lf 3288719403)) (node (lf 12544200349672429617172) (lf 1103512765085892696) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 208915397443676) (lf 891795195900248086) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 10403094675) (lf 7379472334386467536924) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 15301640278) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120960977617098) (lf 882795691481792520) (lf 120960977617098) (lf 120960977617098)) (node (lf 3309863) (lf 972878685588357156) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236557) (lf 94563771711528) (lf 18143888236557) (lf 18143888236557)) (node (lf 15235342531) (lf 9372062992111659581512) (lf 15235342531) (lf 15235342531)) (node (lf 13134568224772871192612) (lf 828747003226963980) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3391835) (lf 114361558089808) (lf 3391835) (lf 3391835))) (node (node (lf 125905692565667) (lf 1117019159478976552) (lf 125905692565667) (lf 125905692565667)) (node (lf 12175256455500754599946) (lf 76974068596748) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17114718415) (lf 828753600833699860) (lf 17114718415) (lf 17114718415)) (lf 85771235426332))) (node (node (node (lf 80999653353768227677749252) (lf 1116998269764829248) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226791) (lf 8043735279319965663286) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 747678904554258440) (lf 48934106488855) (lf 48934106488855)) (node (lf 3187075) (lf 936849887898239002) (lf 3187075) (lf 3187075))) (node (node (lf 117108525670547) (lf 109961632350236) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564735) (lf 136354877866086) (lf 1564735) (lf 1564735)) (node (lf 15101305051) (lf 891809487940616200) (lf 15101305051) (lf 15101305051)) (node (lf 3391797) (lf 891813892429758502) (lf 3391797) (lf 3391797))) (node (node (lf 1302559) (lf 12885426216) (lf 1302559) (lf 1302559)) (node (lf 117111478853765) (lf 9371972926716181774420) (lf 117111478853765) (lf 117111478853765)) (node (lf 15504007367) (lf 828759097855049740) (lf 15504007367) (lf 15504007367)) (node (lf 3424613) (lf 936856480941473860) (lf 3424613) (lf 3424613))) (node (node (lf 88859811120685952419553286) (lf 123156845821996) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 12249124504285802479628) (lf 1103500666028621846) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13651140118577370775602) (lf 7305793440084505690132) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 1008892087766876188))))) (node (node (node (node (node (lf 548869) (lf 94560953106443) (lf 548869) (lf 548869)) (node (lf 1035927981531652230) (lf 7379562415175108132908) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 5436465223) (lf 1103473179177041956) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 891794096388620308) (lf 2023651) (lf 2023651))) (node (node (lf 702640716170477700) (lf 1026930675263766600) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 91880723694654925561987088) (lf 9371900852629469298742) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215151126) (lf 882786895388639240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3318163) (lf 891802890870751264) (lf 3318163) (lf 3318163))) (node (node (lf 116558232961156) (lf 125354795368476) (lf 116558232961156) (lf 116558232961156)) (node (lf 69823350956063) (lf 9150485886046581620800) (lf 69823350956063) (lf 69823350956063)) (node (lf 14832803997) (lf 108863999754248) (lf 14832803997) (lf 14832803997)) (node (lf 3359031) (lf 1071957877524906022) (lf 3359031) (lf 3359031))) (node (node (lf 2080595991) (lf 15033172008) (lf 2080595991) (lf 2080595991)) (node (lf 8412670170696942895236) (lf 1035947767908483158) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16577781959) (lf 7969876222341210996748) (lf 16577781959) (lf 16577781959)) (node (lf 3408231) (lf 972886377472131142) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1335443) (lf 900814492534374444) (lf 1335443) (lf 1335443)) (node (lf 11745452195) (lf 9150539918246993887276) (lf 11745452195) (lf 11745452195)) (node (lf 6510223439) (lf 1103490771497566246) (lf 6510223439) (lf 6510223439)) (node (lf 8523800663) (lf 828752501456273430) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433735) (lf 139647037456470) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 9371981917422762115126) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 891795194289242120) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211535) (lf 130854232637472) (lf 3211535) (lf 3211535))) (node (node (lf 1543675913) (lf 8265096193911231774748) (lf 1543675913) (lf 1543675913)) (node (lf 1144019320927797406) (lf 9150593972437638709312) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 53332690018337) (lf 972891874627551240) (lf 53332690018337) (lf 53332690018337)) (node (lf 3162439) (lf 891813893100847152) (lf 3162439) (lf 3162439))) (node (node (lf 6510092321) (lf 1008916274136809512) (lf 6510092321) (lf 6510092321)) (node (lf 1035941177416278150) (lf 9371972930014716657754) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 136354878750920) (lf 6051225691885624573972) (lf 136354878750920) (lf 136354878750920)) (lf 3473785))) (node (node (node (lf 11074183301) (lf 1116992772206690358) (lf 11074183301) (lf 11074183301)) (node (lf 103915460059277) (lf 9371954890327439704108) (lf 103915460059277) (lf 103915460059277)) (node (lf 14295916691) (lf 1103490773510832196) (lf 14295916691) (lf 14295916691)) (node (lf 25233924184) (lf 101165136855062) (lf 25233924184) (lf 25233924184))) (node (node (lf 5436219409) (lf 864776894657396764) (lf 5436219409) (lf 5436219409)) (node (lf 105015777091735) (lf 136352864600136) (lf 105015777091735) (lf 105015777091735)) (node (lf 1117015867454554312) (lf 104457765650440) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3522845) (lf 7010528450110397169700) (lf 3522845) (lf 3522845))) (node (node (lf 10404368998033204142090) (lf 8486511165991677591580) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 4765294659) (lf 1117002666804428872) (lf 4765294659) (lf 4765294659)) (node (lf 15369789635) (lf 7674512144379207122956) (lf 15369789635) (lf 15369789635)) (node (lf 3391829) (lf 936856486981271620) (lf 3391829) (lf 3391829))) (node (node (lf 15235113123) (lf 139646433148968) (lf 15235113123) (lf 15235113123)) (node (lf 12101460473106039078920) (lf 134701314785288) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13503584176538181550126) (lf 936830091722489876) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3506559))) (node (node (node (lf 1138699) (lf 15301640203) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 864791189785149494) (lf 4228243499) (lf 4228243499)) (node (lf 121510599237829) (lf 738667307118723080) (lf 121510599237829) (lf 121510599237829)) (node (lf 2089087) (lf 747682203089240090) (lf 2089087) (lf 2089087))) (node (node (lf 14161207443) (lf 9150359765465805717532) (lf 14161207443) (lf 14161207443)) (node (lf 136902151184567) (lf 125358956118106) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 792724797103849480) (lf 1810525) (lf 1810525)) (node (lf 3195179) (lf 7969885242734605287460) (lf 3195179) (lf 3195179))) (node (node (lf 10478164980977407000588) (lf 1116987273641295912) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 6778560579) (lf 1144030862041071700) (lf 6778560579) (lf 6778560579)) (node (lf 1099004218327990436) (lf 738667307118886924) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3277151) (lf 7674728344649111994430) (lf 3277151) (lf 3277151))) (node (node (lf 125355399856260) (lf 7822239236948668891180) (lf 125355399856260) (lf 125355399856260)) (node (lf 5436432453) (lf 1103464382010146836) (lf 5436432453) (lf 5436432453)) (node (lf 15973613744) (lf 828759098391920660) (lf 15973613744) (lf 15973613744)) (lf 10470121500)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176487464) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 900814489246040108) (lf 26940786663433) (lf 26940786663433)) (node (lf 6375989323) (lf 101166076616740) (lf 6375989323) (lf 6375989323)) (node (lf 1859763) (lf 693636808134836246) (lf 1859763) (lf 1859763))) (node (node (lf 253969) (lf 1144024265575612488) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 1035927976699150390) (lf 106114751783085) (lf 106114751783085)) (node (lf 48934106603593) (lf 972858889278226440) (lf 48934106603593) (lf 48934106603593)) (node (lf 3514795) (lf 891803990382395424) (lf 3514795) (lf 3514795))) (node (node (lf 5838659603) (lf 7822284264148849655836) (lf 5838659603) (lf 5838659603)) (node (lf 106115691372719) (lf 981890277923536960) (lf 106115691372719) (lf 106115691372719)) (node (lf 53332690001999) (lf 12348801032) (lf 53332690001999) (lf 53332690001999)) (node (lf 3211583) (lf 7674737338654227218470) (lf 3211583) (lf 3211583))) (node (node (lf 6375596055) (lf 17046683688) (lf 6375596055) (lf 6375596055)) (node (lf 56629748359235) (lf 1117015860944044118) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407143297191) (lf 6051207677487115059220) (lf 131407143297191) (lf 131407143297191)) (lf 3285391))) (node (node (node (lf 872488965) (lf 1026915282100977708) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 1026915279752052780) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448521) (lf 1103486374122078256) (lf 14027448521) (lf 14027448521)) (node (lf 7986667575) (lf 7231871356900223533078) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695919) (lf 1144034161180262490) (lf 1695919) (lf 1695919)) (node (lf 20669939732) (lf 119859653066816) (lf 20669939732) (lf 20669939732)) (node (lf 6510288969) (lf 82469680496648) (lf 6510288969) (lf 6510288969)) (node (lf 3326223) (lf 936857579513495584) (lf 3326223) (lf 3326223))) (node (node (lf 5972877321) (lf 9371900838335818137628) (lf 5972877321) (lf 5972877321)) (node (lf 175926223028256) (lf 9371981922920320254016) (lf 175926223028256) (lf 175926223028256)) (node (lf 12986944728738600517664) (lf 5534689831825006821388) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293511) (lf 7674728336952530599984) (lf 3293511) (lf 3293511))) (node (node (lf 2617548835) (lf 116554004594728) (lf 2617548835) (lf 2617548835)) (node (lf 48933166964805) (lf 9371972933313251541088) (lf 48933166964805) (lf 48933166964805)) (node (lf 15973761226) (lf 828747003763834900) (lf 15973761226) (lf 15973761226)) (lf 3219847))) (node (node (node (lf 73735) (lf 13422878792) (lf 73735) (lf 73735)) (node (lf 103915460010125) (lf 9371981911925203976236) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 1103496271203270726) (lf 1744981) (lf 1744981)) (node (lf 16711884985) (lf 7305793441184017317910) (lf 16711884985) (lf 16711884985))) (node (node (lf 1204243) (lf 981870486713860124) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 123159530176596) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608357357961290) (lf 114354578259976) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277089) (lf 7674638258362913259556) (lf 3277089) (lf 3277089))) (node (node (lf 711654513434574986) (lf 9371972895929856196636) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6644392003) (lf 9371927884122838220872) (lf 6644392003) (lf 6644392003)) (node (lf 1859779) (lf 5682272791614206427148) (lf 1859779) (lf 1859779)) (node (lf 3539285) (lf 909835988728627270) (lf 3539285) (lf 3539285))) (node (node (lf 6778298403) (lf 1026943867054456872) (lf 6778298403) (lf 6778298403)) (node (lf 14027399367) (lf 134702925594632) (lf 14027399367) (lf 14027399367)) (node (lf 1958095) (lf 6493992585651732906004) (lf 1958095) (lf 1958095)) (lf 1105931))) (node (node (node (lf 614411) (lf 15436177510) (lf 614411) (lf 614411)) (node (lf 11879702699) (lf 900819986804178998) (lf 11879702699) (lf 11879702699)) (node (lf 9003002018649834406084) (lf 882782497342062600) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 14093884496544902398014) (lf 936833390257373210) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 172051) (lf 7822239228152575868956) (lf 172051) (lf 172051)) (node (lf 16644513974) (lf 125359358771296) (lf 16644513974) (lf 16644513974)) (node (lf 6241869853) (lf 936839987327189000) (lf 6241869853) (lf 6241869853)) (node (lf 3457325) (lf 828755801064947750) (lf 3457325) (lf 3457325))) (node (node (lf 103914386137229) (lf 954863182198259752) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734143692805) (lf 9150566961834990714964) (lf 46734143692805) (lf 46734143692805)) (node (lf 56631493189671) (lf 891789696731185164) (lf 56631493189671) (lf 56631493189671)) (node (lf 3408225) (lf 972881979425620030) (lf 3408225) (lf 3408225))) (node (node (lf 56627600613411) (lf 8412535047308448284716) (lf 56627600613411) (lf 56627600613411)) (node (lf 7315529797) (lf 134702523645972) (lf 7315529797) (lf 7315529797)) (node (lf 974899) (lf 891813891221798932) (lf 974899) (lf 974899)) (lf 954848892238331932)))) (node (node (node (node (lf 1335429) (lf 119855827861544) (lf 1335429) (lf 1335429)) (node (lf 1333091880732508168) (lf 8486403088396713525292) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 7449862223) (lf 1103496268921569316) (lf 7449862223) (lf 7449862223)) (node (lf 2007269) (lf 101165136347158) (lf 2007269) (lf 2007269))) (node (node (lf 1187975) (lf 1035944471588290644) (lf 1187975) (lf 1187975)) (node (lf 12953460909) (lf 8412697182392592056374) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769431) (lf 82465519747080) (lf 66526963769431) (lf 66526963769431)) (node (lf 3227913) (lf 891809487940616224) (lf 3227913) (lf 3227913))) (node (node (lf 84023517546408279781031942) (lf 7822320292945868685340) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 140200686117023) (lf 1144019866924793920) (lf 140200686117023) (lf 140200686117023)) (node (lf 69825364451415) (lf 972881979022753800) (lf 69825364451415) (lf 69825364451415)) (node (lf 3350935) (lf 972868785286086694) (lf 3350935) (lf 3350935))) (node (node (lf 12819095703) (lf 981890277923356712) (lf 12819095703) (lf 12819095703)) (node (lf 56630687948871) (lf 1144039658134208598) (lf 56630687948871) (lf 56630687948871)) (node (lf 15504023753) (lf 7010438369321756573716) (lf 15504023753) (lf 15504023753)) (lf 3359091))) (node (node (node (lf 1409392645) (lf 12214951990) (lf 1409392645) (lf 1409392645)) (node (lf 11068532859376786292772) (lf 8265123224305089069100) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15101206673) (lf 1103500667773452336) (lf 15101206673) (lf 15101206673)) (node (lf 17114783975) (lf 828759098526138390) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214731789) (lf 1144037459715145824) (lf 2214731789) (lf 2214731789)) (node (lf 34638307581975) (lf 136352327729216) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930389) (lf 882790193923571720) (lf 136904298930389) (lf 136904298930389)) (node (lf 3522841) (lf 118753564753952) (lf 3522841) (lf 3522841))) (node (node (lf 5972959241) (lf 1116978477548617756) (lf 5972959241) (lf 5972959241)) (node (lf 106115691389105) (lf 8412670170690432434248) (lf 106115691389105) (lf 106115691389105)) (node (lf 123709890961617) (lf 6124985642184786214924) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457353) (lf 972874282844225584) (lf 3457353) (lf 3457353))) (node (node (lf 11208532131) (lf 1035944469373550632) (lf 11208532131) (lf 11208532131)) (node (lf 48933166964745) (lf 9371981942711529554020) (lf 48933166964745) (lf 48933166964745)) (node (lf 893029) (lf 7969687075554907602964) (lf 893029) (lf 893029)) (lf 3441021))) (node (node (node (lf 1237127) (lf 1106006) (lf 1237127) (lf 1237127)) (node (lf 846771849111306380) (lf 116560447045686) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12544200349672429731860) (lf 134704133816400) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 1007725) (lf 8781532967083465801750) (lf 1007725) (lf 1007725))) (node (node (lf 1812127763) (lf 1116978477548240924) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 139652204838996) (lf 135802505322647) (lf 135802505322647)) (node (lf 104576584825607806998102042) (lf 765702099425329160) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3162407) (lf 891813892295540772) (lf 3162407) (lf 3162407))) (node (node (lf 981871590588432522) (lf 864785690750451752) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 15235326147) (lf 9150611991234194735176) (lf 15235326147) (lf 15235326147)) (node (lf 1603340847750594628) (lf 7969669056758351577100) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3490135) (lf 1071965575314260038) (lf 3490135) (lf 3490135))) (node (node (lf 6778363941) (lf 1035953265466703912) (lf 6778363941) (lf 6778363941)) (node (lf 14564270277) (lf 134704670638088) (lf 14564270277) (lf 14564270277)) (node (lf 17114718383) (lf 7969732111551181389844) (lf 17114718383) (lf 17114718383)) (lf 85764591550471))) (node (node (node (lf 1663115) (lf 17046757502) (lf 1663115) (lf 1663115)) (node (lf 11745452199) (lf 9150485880549023481910) (lf 11745452199) (lf 11745452199)) (node (lf 9003002018649834291348) (lf 693635708220506120) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 17114775742) (lf 828755800259641370) (lf 17114775742) (lf 17114775742))) (node (node (lf 172037) (lf 8412535038512355262492) (lf 172037) (lf 172037)) (node (lf 12953559197) (lf 126459138850916) (lf 12953559197) (lf 12953559197)) (node (lf 761941) (lf 882798990016725000) (lf 761941) (lf 761941)) (node (lf 3260721) (lf 7969786164642314584102) (lf 3260721) (lf 3260721))) (node (node (lf 990895282651873428) (lf 1026920777309929512) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 117111478853827) (lf 9371954912317672259668) (lf 117111478853827) (lf 117111478853827)) (node (lf 13208400242012121219110) (lf 7674584201973245181964) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3539297) (lf 8781541999571487998020) (lf 3539297) (lf 3539297))) (node (node (lf 56628540203047) (lf 116559775957036) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124504285802479684) (lf 134702523662358) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 811091) (lf 1071957876316946452) (lf 811091) (lf 811091)) (lf 981870489734168604)))) (node (node (node (node (lf 1597575) (lf 136348502523944) (lf 1597575) (lf 1597575)) (node (lf 10994466657705893576714) (lf 8043735273822407524396) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 13893198023) (lf 134702523793446) (lf 13893198023) (lf 13893198023)) (node (lf 8121147495) (lf 972859988789952534) (lf 8121147495) (lf 8121147495))) (node (node (lf 1302667) (lf 123154362794070) (lf 1302667) (lf 1302667)) (node (lf 1466419) (lf 9150593966940080570422) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 792716001010696200) (lf 8120901719) (lf 8120901719)) (node (lf 3195149) (lf 108863999754272) (lf 3195149) (lf 3195149))) (node (node (lf 100065692762246) (lf 8486403079600620503068) (lf 100065692762246) (lf 100065692762246)) (node (lf 1144019871287656622) (lf 9150566950839874437184) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 105785658228184424664121374) (lf 107758448312328) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3506497) (lf 7969885246033140170794) (lf 3506497) (lf 3506497))) (node (node (lf 6509830173) (lf 1116998268757737512) (lf 6509830173) (lf 6509830173)) (node (lf 98531217821735768159698950) (lf 8412724223781565628506) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2040037) (lf 7674521155976508391444) (lf 2040037) (lf 2040037)) (lf 3375481))) (node (node (node (lf 4630814725) (lf 100064618528822) (lf 4630814725) (lf 4630814725)) (node (lf 103915728511147) (lf 9371927868729675431980) (lf 103915728511147) (lf 103915728511147)) (node (lf 6107603027) (lf 134704134553680) (lf 6107603027) (lf 6107603027)) (node (lf 2039929) (lf 882806692101259286) (lf 2039929) (lf 2039929))) (node (node (lf 3288473609) (lf 1144050653854679160) (lf 3288473609) (lf 3288473609)) (node (lf 105015777091763) (lf 119860189937736) (lf 105015777091763) (lf 105015777091763)) (node (lf 123159866671304) (lf 90162369658888) (lf 123159866671304) (lf 123159866671304)) (node (lf 3375389) (lf 7969741127546529169444) (lf 3375389) (lf 3375389))) (node (node (lf 1261056276323008520) (lf 8486484144393913319452) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 106115624304816) (lf 981894675970048072) (lf 106115624304816) (lf 106115624304816)) (node (lf 15101264080) (lf 7010429357724455305228) (lf 15101264080) (lf 15101264080)) (node (lf 3457357) (lf 972881985465417790) (lf 3457357) (lf 3457357))) (node (node (lf 11476983971) (lf 123151745466408) (lf 11476983971) (lf 11476983971)) (node (lf 48933703852041) (lf 82471626653704) (lf 48933703852041) (lf 48933703852041)) (node (lf 69826438291535) (lf 101165002129428) (lf 69826438291535) (lf 69826438291535)) (lf 3359103))) (node (node (node (lf 2751602697) (lf 15033171975) (lf 2751602697) (lf 2751602697)) (node (lf 3288719399) (lf 125356540198966) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 666609712007053320) (lf 119311307530437) (lf 119311307530437)) (node (lf 2007261) (lf 7969930271034297679894) (lf 2007261) (lf 2007261))) (node (node (lf 12013707411) (lf 7822194192156302082076) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 15435874390) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 120960977617050) (lf 891802890870751240) (lf 120960977617050) (lf 120960977617050)) (node (lf 3326247) (lf 101166076379172) (lf 3326247) (lf 3326247))) (node (node (lf 15944730714125) (lf 981879282806915112) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161633475) (lf 981901273039814740) (lf 14161633475) (lf 14161633475)) (node (lf 1603340847750348836) (lf 7010456379322219577356) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3440987) (lf 1071971072872398928) (lf 3440987) (lf 3440987))) (node (node (lf 125905692565637) (lf 1144040757645852712) (lf 125905692565637) (lf 125905692565637)) (node (lf 13893198019) (lf 738667312957390860) (lf 13893198019) (lf 13893198019)) (node (lf 17114718383) (lf 7969741118750436147220) (lf 17114718383) (lf 17114718383)) (lf 774704906874748956))) (node (node (node (lf 95117487743109) (lf 1144019867529101376) (lf 95117487743109) (lf 95117487743109)) (node (lf 16040452263) (lf 8265096208204882935862) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 765693303332175880) (lf 52232641470535) (lf 52232641470535)) (node (lf 3195139) (lf 7969885237237047148570) (lf 3195139) (lf 3195139))) (node (node (lf 117108525670533) (lf 116558702215196) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356211759) (lf 139653412798566) (lf 35738356211759) (lf 35738356211759)) (node (lf 14832853205) (lf 936845484885409800) (lf 14832853205) (lf 14832853205)) (node (lf 3424565) (lf 909828290939273254) (lf 3424565) (lf 3424565))) (node (node (lf 2214846491) (lf 13422362664) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182341) (lf 9371981933915436531796) (lf 125908377182341) (lf 125908377182341)) (node (lf 15504007335) (lf 855785093665898508) (lf 15504007335) (lf 15504007335)) (node (lf 3457381) (lf 972885277960503364) (lf 3457381) (lf 3457381))) (node (node (lf 88859811120685952352403462) (lf 125355869110316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12249124504285399777292) (lf 134701180551200) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 2023669) (lf 7969876226739257507860) (lf 2023669) (lf 2023669)) (lf 1026906486276390940))))) (node (node (node (node (node (lf 286739) (lf 1105960) (lf 286739) (lf 286739)) (node (lf 8486322024707295297670) (lf 8412580083304722071596) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 6376005711) (lf 1103475378200330276) (lf 6376005711) (lf 6376005711)) (node (lf 2023635) (lf 909808494898135060) (lf 2023635) (lf 2023635))) (node (node (lf 774698310208405636) (lf 1035937874518523976) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11215841098488869093392) (lf 981884780365398070) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 103367511405016791359471638) (lf 891794094777597960) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3326211) (lf 972867685371379744) (lf 3326211) (lf 3326211))) (node (node (lf 954848892909928580) (lf 136349911810076) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11732417495893667069982) (lf 9371846814931498893376) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008927827197329564) (lf 111063023042568) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3408183) (lf 7305793449980110340134) (lf 3408183) (lf 3408183))) (node (node (lf 4228112411) (lf 15301640232) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276495052932) (lf 1117012562409111638) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15503777959) (lf 7969885229540465754124) (lf 15503777959) (lf 15503777959)) (node (lf 3457383) (lf 972891875030270032) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1597587) (lf 954857688062918700) (lf 1597587) (lf 1597587)) (node (lf 783720904639398026) (lf 9371900847131911159852) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 6510223433) (lf 1103496269055787046) (lf 6510223433) (lf 6510223433)) (node (lf 8523800631) (lf 7969732112650693017622) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695879) (lf 139646433148939) (lf 1695879) (lf 1695879)) (node (lf 100067571941522) (lf 109964048269376) (lf 100067571941522) (lf 100067571941522)) (node (lf 5973385289) (lf 909809593067159560) (lf 5973385289) (lf 5973385289)) (node (lf 3244303) (lf 891820483057057824) (lf 3244303) (lf 3244303))) (node (node (lf 5972877333) (lf 8412670146501176623132) (lf 5972877333) (lf 5972877333)) (node (lf 1581121) (lf 9371954901322555981888) (lf 1581121) (lf 1581121)) (node (lf 53332689952801) (lf 114355518177288) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211591) (lf 972878686393663536) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293649) (lf 1026930672914726952) (lf 53330676293649) (lf 53330676293649)) (node (lf 1035941177349128326) (lf 9372063002007264231514) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040878283) (lf 6125012668180596998164) (lf 16040878283) (lf 16040878283)) (lf 3506553))) (node (node (node (lf 13221666949) (lf 1144014369970962486) (lf 13221666949) (lf 13221666949)) (node (lf 103915728511141) (lf 8486529189186280128556) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569923) (lf 891820486613844036) (lf 14698569923) (lf 14698569923)) (node (lf 16712130777) (lf 1071957876451164182) (lf 16712130777) (lf 16712130777))) (node (node (lf 11879456909) (lf 900805692213231644) (lf 11879456909) (lf 11879456909)) (node (lf 135802505339063) (lf 139651399532616) (lf 135802505339063) (lf 135802505339063)) (node (lf 1794139) (lf 107756703186952) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 828759099465662500) (lf 3178785) (lf 3178785))) (node (node (lf 10404368998033136959498) (lf 9150593952646429409308) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 5033730115) (lf 1144024264971305032) (lf 5033730115) (lf 5033730115)) (node (lf 15369789603) (lf 7969660049559096819724) (lf 15369789603) (lf 15369789603)) (node (lf 3424597) (lf 972885284000301124) (lf 3424597) (lf 3424597))) (node (node (lf 8338730055520019054755) (lf 1008926169741606952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 119310502125765) (lf 134701583253512) (lf 119310502125765) (lf 119310502125765)) (node (lf 13503584176538181550126) (lf 972858889278324756) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539327))) (node (node (node (lf 106507) (lf 15301959780) (lf 106507) (lf 106507)) (node (lf 4228243495) (lf 8043645207327418089526) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237781) (lf 765688905285599240) (lf 121510599237781) (lf 121510599237781)) (node (lf 69826438225983) (lf 101165404782618) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013756563) (lf 100066027552796) (lf 12013756563) (lf 12013756563)) (node (lf 12886417590) (lf 126458467762266) (lf 12886417590) (lf 12886417590)) (node (lf 6510321755) (lf 101166210138120) (lf 6510321755) (lf 6510321755)) (node (lf 3309867) (lf 891802892481642532) (lf 3309867) (lf 3309867))) (node (node (lf 10478164982626875768844) (lf 1144008871808172072) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 5704851525) (lf 8265123246295321624660) (lf 5704851525) (lf 5704851525)) (node (lf 1892455) (lf 747674506507845644) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 7674737351848366751806) (lf 3318163) (lf 3318163))) (node (node (lf 1026915284114751620) (lf 819749695953223724) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5436432397) (lf 1103472078591655956) (lf 5436432397) (lf 5436432397)) (node (lf 1007735) (lf 7969786154746709934100) (lf 1007735) (lf 1007735)) (lf 900805696441352220)))) (node (node (node (node (lf 1106053) (lf 109960223064104) (lf 1106053) (lf 1106053)) (node (lf 26940786647049) (lf 8043681230626878980140) (lf 26940786647049) (lf 26940786647049)) (node (lf 7449731147) (lf 1103486373316771876) (lf 7449731147) (lf 7449731147)) (node (lf 1728691) (lf 738672804677025814) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 116557292945492) (lf 647185) (lf 647185)) (node (lf 11879702701) (lf 1116992771199778870) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 81370168852488) (lf 66526426882133) (lf 66526426882133)) (node (lf 3547567) (lf 972868784883023904) (lf 3547567) (lf 3547567))) (node (node (lf 3691241495) (lf 864776896133988380) (lf 3691241495) (lf 3691241495)) (node (lf 106115691372703) (lf 1008911876090413120) (lf 106115691372703) (lf 106115691372703)) (node (lf 69825498701911) (lf 130854232637448) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244351) (lf 7969885243834116915238) (lf 3244351) (lf 3244351))) (node (node (lf 6375858207) (lf 900825483422728232) (lf 6375858207) (lf 6375858207)) (node (lf 47834058006599) (lf 1144037459110920278) (lf 47834058006599) (lf 47834058006599)) (node (lf 9076870067985174806694) (lf 6272568606372032331796) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309935))) (node (node (node (lf 1409359877) (lf 12214255623) (lf 1409359877) (lf 1409359877)) (node (lf 24741897609229) (lf 1035922479141011500) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101206735) (lf 1103489672657010736) (lf 15101206735) (lf 15101206735)) (node (lf 17114800375) (lf 7305658333195195957270) (lf 17114800375) (lf 17114800375))) (node (node (lf 7600842271574581133446) (lf 1026943869403299936) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 169328146415636) (lf 123158187999296) (lf 169328146415636) (lf 169328146415636)) (node (lf 8120967257) (lf 84664543035400) (lf 8120967257) (lf 8120967257)) (node (lf 3227927) (lf 972886377069330464) (lf 3227927) (lf 3227927))) (node (node (lf 2214764553) (lf 981870486714236956) (lf 2214764553) (lf 2214764553)) (node (lf 175926222913568) (lf 9372062987713613070400) (lf 175926222913568) (lf 175926222913568)) (node (lf 12986944728738600452128) (lf 5682263784414951669772) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3342663) (lf 7969876242132420296752) (lf 3342663) (lf 3342663))) (node (node (lf 2885984291) (lf 981901273039798312) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 9150621011627589025888) (lf 40136939708425) (lf 40136939708425)) (node (lf 15973761194) (lf 7010456383720266088468) (lf 15973761194) (lf 15973761194)) (lf 3375485))) (node (node (node (lf 188423) (lf 13422362635) (lf 188423) (lf 188423)) (node (lf 846773498580123812) (lf 9372062976718496792620) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 51132995625029) (lf 1103500669249847366) (lf 51132995625029) (lf 51132995625029)) (node (lf 1121531563521802424) (lf 7674728322658879438870) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1543675923) (lf 1008892084880736284) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 125358553464916) (lf 100617327796375) (lf 100617327796375)) (node (lf 104576584825608357357961242) (lf 118753161641992) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178789) (lf 7969786163542802956324) (lf 3178789) (lf 3178789))) (node (node (lf 8043492070650799079562) (lf 9372062967922403770396) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 13356277955) (lf 8412724213885960978504) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 675616912067182604) (lf 1859747) (lf 1859747)) (node (lf 3359063) (lf 936857586492899398) (lf 3359063) (lf 3359063))) (node (node (lf 3020234789) (lf 1035951066443415592) (lf 3020234789) (lf 3020234789)) (node (lf 14564270279) (lf 134703328296968) (lf 14564270279) (lf 14564270279)) (node (lf 1958063) (lf 828752501322055700) (lf 1958063) (lf 1958063)) (lf 9060401163))) (node (node (node (lf 1155211) (lf 16644104312) (lf 1155211) (lf 1155211)) (node (lf 11879702695) (lf 8265042165009354391606) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406036) (lf 891789696731021320) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 140204310388927) (lf 972862187813208090) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1946329107) (lf 819740899860201500) (lf 1946329107) (lf 1946329107)) (node (lf 136352328261814) (lf 126458870415456) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510321749) (lf 972868784883023880) (lf 6510321749) (lf 6510321749)) (node (lf 3178801) (lf 828759099599880230) (lf 3178801) (lf 3178801))) (node (node (lf 121506572181645) (lf 100061329932328) (lf 121506572181645) (lf 121506572181645)) (node (lf 6778691653) (lf 9371927890719907987540) (lf 6778691653) (lf 6778691653)) (node (lf 61029808136231) (lf 936825693675978764) (lf 61029808136231) (lf 61029808136231)) (node (lf 3440993) (lf 7674737355146901635140) (lf 3440993) (lf 3440993))) (node (node (lf 30239724216359) (lf 8486322023603420708908) (lf 30239724216359) (lf 30239724216359)) (node (lf 5436383245) (lf 1103489670777962516) (lf 5436383245) (lf 5436383245)) (node (lf 1007715) (lf 936849887495585812) (lf 1007715) (lf 1007715)) (lf 85770967367708)))) (node (node (node (node (lf 1597573) (lf 123154362794024) (lf 1597573) (lf 1597573)) (node (lf 1333091880732491784) (lf 9150485875051465343020) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14027448523) (lf 1103500666968145956) (lf 14027448523) (lf 14027448523)) (node (lf 2007253) (lf 882787994900365334) (lf 2007253) (lf 2007253))) (node (node (lf 1302673) (lf 1117009264881107028) (lf 1302673) (lf 1302673)) (node (lf 11879686289) (lf 9150566945342316298294) (lf 11879686289) (lf 11879686289)) (node (lf 6510288983) (lf 738672804676943880) (lf 6510288983) (lf 6510288983)) (node (lf 3293449) (lf 972874282441244704) (lf 3293449) (lf 3293449))) (node (node (lf 100615985488019) (lf 900805693153017884) (lf 100615985488019) (lf 100615985488019)) (node (lf 140200551833775) (lf 8265123235300205346880) (lf 140200551833775) (lf 140200551833775)) (node (lf 69825364418639) (lf 891820483057057800) (lf 69825364418639) (lf 69825364418639)) (node (lf 3375425) (lf 828759099868315690) (lf 3375425) (lf 3375425))) (node (node (lf 2214846493) (lf 1008911876090232872) (lf 2214846493) (lf 2214846493)) (node (lf 98530627489893313900199942) (lf 1117019159478976598) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2040039) (lf 7231799298206673846292) (lf 2040039) (lf 2040039)) (lf 3391859))) (node (node (node (lf 2483134469) (lf 864791193073483830) (lf 2483134469) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 8412697176895033917484) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1008921229322158224) (lf 134701986332720) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 17114783927) (lf 7969786155846221561878) (lf 17114783927) (lf 17114783927))) (node (node (lf 3288473613) (lf 1117018060974129252) (lf 3288473613) (lf 3288473613)) (node (lf 11437512784544503578662) (lf 139650862661696) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136903762026697) (lf 891797393312530440) (lf 136903762026697) (lf 136903762026697)) (node (lf 3195163) (lf 1071975465952673824) (lf 3195163) (lf 3195163))) (node (node (lf 1261056276323024916) (lf 1144000075715493916) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115557171377) (lf 8486457146985404858440) (lf 106115557171377) (lf 106115557171377)) (node (lf 123709823844560) (lf 6272559594774731063308) (lf 123709823844560) (lf 123709823844560)) (node (lf 3490121) (lf 882809992917844030) (lf 3490121) (lf 3490121))) (node (node (lf 11476967587) (lf 1117009263874179112) (lf 11476967587) (lf 11476967587)) (node (lf 48933703852101) (lf 9372063008604333998182) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693613) (lf 693635712783958036) (lf 7315693613) (lf 7315693613)) (lf 3473789))) (node (node (node (lf 1368199) (lf 704523) (lf 1368199) (lf 1368199)) (node (lf 846773498580074636) (lf 12214517814) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12544182333624451366932) (lf 1103512764549021776) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1007709) (lf 7674737329858134196246) (lf 1007709) (lf 1007709))) (node (node (lf 3422773267) (lf 1144000075715117084) (lf 3422773267) (lf 3422773267)) (node (lf 135801968320663) (lf 14630469718) (lf 135801968320663) (lf 135801968320663)) (node (lf 121510733439179) (lf 792723697592205320) (lf 121510733439179) (lf 121510733439179)) (node (lf 3211559) (lf 909828290805055524) (lf 3211559) (lf 3211559))) (node (node (lf 1286173) (lf 900814488306286632) (lf 1286173) (lf 1286173)) (node (lf 13624729795) (lf 9371972920119112007752) (lf 13624729795) (lf 13624729795)) (node (lf 1603340847750594596) (lf 6051225687487578062860) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3539287) (lf 936859785516154954) (lf 3539287) (lf 3539287))) (node (node (lf 6778298373) (lf 1117018059967332392) (lf 6778298373) (lf 6778298373)) (node (lf 972891882211819716) (lf 16442441736) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114718439) (lf 738671709057744916) (lf 17114718439) (lf 17114718439)) (lf 85770966990876))) (node (node (node (lf 1155085) (lf 17046683659) (lf 1155085) (lf 1155085)) (node (lf 12819226795) (lf 9371846809433940754486) (lf 12819226795) (lf 12819226795)) (node (lf 52232775721031) (lf 81366008102920) (lf 52232775721031) (lf 52232775721031)) (node (lf 17114710206) (lf 882806692369694746) (lf 17114710206) (lf 17114710206))) (node (node (lf 696341) (lf 8486322014807327686684) (lf 696341) (lf 696341)) (node (lf 12684992669) (lf 136354743648356) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 891806189405683720) (lf 6241820701) (lf 6241820701)) (node (lf 3309873) (lf 855785095410728998) (lf 3309873) (lf 3309873))) (node (node (lf 990895282651873420) (lf 1035927976698888232) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 125908377182403) (lf 8486529211176512684116) (lf 125908377182403) (lf 125908377182403)) (node (lf 13208400238163494748198) (lf 828753600296828940) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3375461) (lf 7969903274725300846660) (lf 3375461) (lf 3375461))) (node (node (lf 88858040197222780681601030) (lf 11543429164) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249052440094292082700) (lf 101165137092630) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 811059) (lf 7453340371076686266388) (lf 811059) (lf 811059)) (lf 981870490002604060)))) (node (node (node (node (lf 1204363) (lf 139647037456424) (lf 1204363) (lf 1204363)) (node (lf 1342097980609806346) (lf 8265096202707324796972) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 16040714443) (lf 101166210834470) (lf 16040714443) (lf 16040714443)) (node (lf 8121147479) (lf 82469680578582) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433739) (lf 125353386082390) (lf 1433739) (lf 1433739)) (node (lf 450611) (lf 8486529194683838267446) (lf 450611) (lf 450611)) (node (lf 53332287332425) (lf 101165136265224) (lf 53332287332425) (lf 53332287332425)) (node (lf 3244301) (lf 114361557975072) (lf 3244301) (lf 3244301))) (node (node (lf 100066162565254) (lf 9150485866255372320796) (lf 100066162565254) (lf 100066162565254)) (node (lf 1144019871287656606) (lf 9371927879724791709760) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 105785658228184424395685918) (lf 936857579513495560) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3522881) (lf 972870984309342250) (lf 3522881) (lf 3522881))) (node (node (lf 53328528777233) (lf 1144019866924613672) (lf 53328528777233) (lf 53328528777233)) (node (lf 927851487757353094) (lf 9150593986731289870426) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1876169) (lf 7969669061156398088212) (lf 1876169) (lf 1876169)) (lf 3408249))) (node (node (node (lf 10000375941) (lf 100061329932299) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 8412724198492798189612) (lf 97318390292621) (lf 97318390292621)) (node (lf 6107619411) (lf 134704671424600) (lf 6107619411) (lf 6107619411)) (node (lf 206716307161176) (lf 891813891356016662) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 5435957257) (lf 774704900767809564) (lf 5435957257) (lf 5435957257)) (node (lf 101717107957927) (lf 123158724870216) (lf 101717107957927) (lf 101717107957927)) (node (lf 136354476007636) (lf 91262015504392) (lf 136354476007636) (lf 136354476007636)) (node (lf 3391773) (lf 747687704405524516) (lf 3391773) (lf 3391773))) (node (node (lf 1269787) (lf 9150566931048665137180) (lf 1269787) (lf 1269787)) (node (lf 106115624272048) (lf 1008916274136924232) (lf 106115624272048) (lf 106115624272048)) (node (lf 123709823844560) (lf 7231790286609372577804) (lf 123709823844560) (lf 123709823844560)) (node (lf 3490125) (lf 1071961177267748926) (lf 3490125) (lf 3490125))) (node (node (lf 12013854883) (lf 125351037157416) (lf 12013854883) (lf 12013854883)) (node (lf 12101460473106039095364) (lf 134700509380616) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 69826438291503) (lf 855765297221861396) (lf 69826438291503) (lf 69826438291503)) (lf 3383707))) (node (node (node (lf 4899086345) (lf 15033491552) (lf 4899086345) (lf 4899086345)) (node (lf 4228259887) (lf 126456051843126) (lf 4228259887) (lf 4228259887)) (node (lf 121510330785989) (lf 675616911396012040) (lf 121510330785989) (lf 121510330785989)) (node (lf 2007229) (lf 972859989193064470) (lf 2007229) (lf 2007229))) (node (node (lf 14161191059) (lf 774704903586414620) (lf 14161191059) (lf 14161191059)) (node (lf 9076626847213796245654) (lf 16643981398) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 120960977551514) (lf 936838887815544840) (lf 120960977551514) (lf 120960977551514)) (node (lf 3408169) (lf 1071957877390688292) (lf 3408169) (lf 3408169))) (node (node (lf 18143888187405) (lf 1008900880973791272) (lf 18143888187405) (lf 18143888187405)) (node (lf 15235375299) (lf 1008922871206690900) (lf 15235375299) (lf 15235375299)) (node (lf 15369789637) (lf 7305604284502109274124) (lf 15369789637) (lf 15369789637)) (node (lf 3490139) (lf 118759604600920) (lf 3490139) (lf 3490139))) (node (node (lf 94569074278532) (lf 1144050653250650152) (lf 94569074278532) (lf 94569074278532)) (node (lf 14698537163) (lf 134702523580428) (lf 14698537163) (lf 14698537163)) (node (lf 1958097) (lf 747678908312502292) (lf 1958097) (lf 1958097)) (lf 819740903148535836))) (node (node (node (lf 95118293082253) (lf 109960223178824) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040583343) (lf 8412670160794827784246) (lf 16040583343) (lf 16040583343)) (node (lf 47834326425623) (lf 792714901499052040) (lf 47834326425623) (lf 47834326425623)) (node (lf 3227907) (lf 747687700647411744) (lf 3227907) (lf 3227907))) (node (node (lf 85771907383428) (lf 10469687324) (lf 85771907383428) (lf 85771907383428)) (node (lf 35738356211743) (lf 139654620758136) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832853149) (lf 972874282441244680) (lf 14832853149) (lf 14832853149)) (node (lf 3473717) (lf 936849888703545382) (lf 3473717) (lf 3473717))) (node (node (lf 2214846487) (lf 14227767336) (lf 2214846487) (lf 2214846487)) (node (lf 1026937276696404162) (lf 9372062998708729348180) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 16577847527) (lf 882806691430170636) (lf 16577847527) (lf 16577847527)) (node (lf 3506533) (lf 8781623064364780814404) (lf 3506533) (lf 3506533))) (node (node (lf 819750800901554310) (lf 126455380754476) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249124504285802430476) (lf 16443179040) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 2007267) (lf 7453376399873705295892) (lf 2007267) (lf 2007267)) (lf 1035913685531148316))))) (node (node (node (node (node (lf 548883) (lf 327691) (lf 548883) (lf 548883)) (node (lf 26940786663461) (lf 9150449846254446313516) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449747535) (lf 1103478676735262756) (lf 7449747535) (lf 7449747535)) (node (lf 2023603) (lf 7969930269934786052116) (lf 2023603) (lf 2023603))) (node (node (lf 774704907479523466) (lf 1117002667811340360) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11215908654132681342992) (lf 1008906378532274230) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1777753) (lf 909808493555515400) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 792724797103849504) (lf 3350935) (lf 3350935))) (node (node (lf 116558702747780) (lf 139648446742556) (lf 116558702747780) (lf 116558702747780)) (node (lf 11732696719620923834398) (lf 9150539929242110165056) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332690034775) (lf 114361557975048) (lf 53332690034775) (lf 53332690034775)) (node (lf 3424567) (lf 7674728331454972461094) (lf 3424567) (lf 3424567))) (node (node (lf 6375596059) (lf 15435874344) (lf 6375596059) (lf 6375596059)) (node (lf 1026937276696404100) (lf 1144034160575987798) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 131407143526599) (lf 5682272796012252938260) (lf 131407143526599) (lf 131407143526599)) (lf 3162479))) (node (node (node (lf 1597603) (lf 94567060389932) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 981879282807259180) (lf 1417261) (lf 1417261)) (node (lf 6510223377) (lf 1103500667102363686) (lf 6510223377) (lf 6510223377)) (node (lf 7986798679) (lf 6494001593950499291158) (lf 7986798679) (lf 7986798679))) (node (node (lf 1433759) (lf 1008926169741606919) (lf 1433759) (lf 1433759)) (node (lf 3422855189) (lf 116561118134336) (lf 3422855189) (lf 3422855189)) (node (lf 8120901717) (lf 936831191234035720) (lf 8120901717) (lf 8120901717)) (node (lf 3260687) (lf 972885277557686304) (lf 3260687) (lf 3260687))) (node (node (lf 2214780937) (lf 8486457122796149047324) (lf 2214780937) (lf 2214780937)) (node (lf 35738356162593) (lf 9371972915721065496640) (lf 35738356162593) (lf 35738356162593)) (node (lf 53332287299617) (lf 118753564753928) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227975) (lf 1071957878195994672) (lf 3227975) (lf 3227975))) (node (node (lf 87046201075363972919820304) (lf 1117002666804314152) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1646665) (lf 8486529217773582450784) (lf 1646665) (lf 1646665)) (node (lf 16040878251) (lf 6272586620770541846548) (lf 16040878251) (lf 16040878251)) (lf 3539321))) (node (node (node (lf 13221798021) (lf 12886007872) (lf 13221798021) (lf 13221798021)) (node (lf 97318390243469) (lf 9150611975841031946284) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 1103496271069052996) (lf 14698569875) (lf 14698569875)) (node (lf 16712130745) (lf 7305766419586253045782) (lf 16712130745) (lf 16712130745))) (node (node (lf 14026940557) (lf 954848888546983964) (lf 14026940557) (lf 14026940557)) (node (lf 101717107859607) (lf 14227783764) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232909840411) (lf 108856349032456) (lf 52232909840411) (lf 52232909840411)) (node (lf 3211553) (lf 7010555471708161441828) (lf 3211553) (lf 3211553))) (node (node (lf 120407194837147) (lf 9371954881531346681884) (lf 120407194837147) (lf 120407194837147)) (node (lf 5033746499) (lf 8265123239698251857992) (lf 5033746499) (lf 5033746499)) (node (lf 1892579) (lf 666609716973174796) (lf 1892579) (lf 1892579)) (node (lf 3473749) (lf 107764488323140) (lf 3473749) (lf 3473749))) (node (node (lf 1351717) (lf 1026940568519524392) (lf 1351717) (lf 1351717)) (node (lf 13490512069) (lf 134701985955848) (lf 13490512069) (lf 13490512069)) (node (lf 1958119) (lf 81370168950804) (lf 1958119) (lf 1958119)) (lf 9060024331))) (node (node (node (lf 221195) (lf 15436144742) (lf 221195) (lf 221195)) (node (lf 7449468967) (lf 9371810780636921724982) (lf 7449468967) (lf 7449468967)) (node (lf 119311307415701) (lf 792710503452475400) (lf 119311307415701) (lf 119311307415701)) (node (lf 14093884496544902529118) (lf 855768595756744730) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14161240211) (lf 7084369465202851627036) (lf 14161240211) (lf 14161240211)) (node (lf 136352328261814) (lf 136354072559706) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869909) (lf 882796790993436680) (lf 6241869909) (lf 6241869909)) (node (lf 3391789) (lf 7969930278730879074340) (lf 3391789) (lf 3391789))) (node (node (lf 103914386186389) (lf 12214255656) (lf 103914386186389) (lf 103914386186389)) (node (lf 6778593349) (lf 8412697198885266473044) (lf 6778593349) (lf 6778593349)) (node (lf 61029808365639) (lf 101164465258508) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342687) (lf 7969885257028256448574) (lf 3342687) (lf 3342687))) (node (node (lf 125355869642884) (lf 8043600165833586163756) (lf 125355869642884) (lf 125355869642884)) (node (lf 5033730061) (lf 1103473178103300116) (lf 5033730061) (lf 5033730061)) (node (lf 974947) (lf 855785094202769428) (lf 974947) (lf 974947)) (lf 900805696709787676)))) (node (node (node (node (lf 1138821) (lf 116557292929064) (lf 1138821) (lf 1138821)) (node (lf 1333091880732508196) (lf 8265042159511796252716) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 6375989319) (lf 1103489671851704356) (lf 6375989319) (lf 6375989319)) (node (lf 1108019663920054450) (lf 747680004065984534) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81605370723245044590002182) (lf 116554004594699) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 1144014369366655030) (lf 12953460911) (lf 12953460911)) (node (lf 5973401685) (lf 1071938082556772360) (lf 5973401685) (lf 5973401685)) (node (lf 3178761) (lf 91265773649952) (lf 3178761) (lf 3178761))) (node (node (lf 5838725143) (lf 8486367050803601473564) (lf 5838725143) (lf 5838725143)) (node (lf 140200686117047) (lf 1035933474257289280) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690001951) (lf 891817184522125320) (lf 53332690001951) (lf 53332690001951)) (node (lf 3277119) (lf 891803991993270310) (lf 3277119) (lf 3277119))) (node (node (lf 10671579287) (lf 954868679756480552) (lf 10671579287) (lf 10671579287)) (node (lf 56630687899719) (lf 1035953265466703958) (lf 56630687899719) (lf 56630687899719)) (node (lf 1892581) (lf 6493929535256949604372) (lf 1892581) (lf 1892581)) (lf 3342703))) (node (node (node (lf 2483101701) (lf 12214919222) (lf 2483101701) (lf 2483101701)) (node (lf 26941055082509) (lf 1116987273641639980) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206729) (lf 1103490772168654896) (lf 15101206729) (lf 15101206729)) (node (lf 16712130791) (lf 7969741119849947774998) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 1035951068658057312) (lf 1187857) (lf 1187857)) (node (lf 20669825044) (lf 125357211287616) (lf 20669825044) (lf 20669825044)) (node (lf 8120901705) (lf 765696601867108360) (lf 8120901705) (lf 8120901705)) (node (lf 3408153) (lf 108857959956512) (lf 3408153) (lf 3408153))) (node (node (lf 5972959253) (lf 1008892084881113116) (lf 5972959253) (lf 5972959253)) (node (lf 106115691421881) (lf 954873077937373256) (lf 106115691421881) (lf 106115691421881)) (node (lf 12986944728738332016672) (lf 666609712812425228) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3408201) (lf 7674737344151785357360) (lf 3408201) (lf 3408201))) (node (node (lf 2886000675) (lf 1008922871206674472) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 9371981940512506298464) (lf 48933703852103) (lf 48933703852103)) (node (lf 15973564586) (lf 7305604288900155785236) (lf 15973564586) (lf 15973564586)) (lf 3391869))) (node (node (node (lf 319495) (lf 14228185172) (lf 319495) (lf 319495)) (node (lf 792728653582860428) (lf 105565330604086) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51132995624981) (lf 134703462727750) (lf 51132995624981) (lf 51132995624981)) (node (lf 1040507) (lf 7969876227838769135638) (lf 1040507) (lf 1040507))) (node (node (lf 1812111379) (lf 1026906483658653724) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 126458065109076) (lf 105015642742935) (lf 105015642742935)) (node (lf 104576584825608357357895706) (lf 6308495368) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3195173) (lf 855785095276511268) (lf 3195173) (lf 3195173))) (node (node (lf 981871590655615114) (lf 819749693805658152) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 13624713411) (lf 9150593976835685220424) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 6051207673089068548108) (lf 1876069) (lf 1876069)) (node (lf 3408215) (lf 972886383511928902) (lf 3408215) (lf 3408215))) (node (node (lf 55528357437477) (lf 1117015860944044072) (lf 55528357437477) (lf 55528357437477)) (node (lf 119311039013061) (lf 134703462531080) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718439) (lf 7231862348601457147924) (lf 17114718439) (lf 17114718439)) (lf 136348502523915))) (node (node (node (lf 1269899) (lf 16643981323) (lf 1269899) (lf 1269899)) (node (lf 12819243183) (lf 8412616117599299239990) (lf 12819243183) (lf 12819243183)) (node (lf 9002984002601856041108) (lf 972854491231649800) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114775790) (lf 828752501724708890) (lf 17114775790) (lf 17114775790))) (node (node (lf 237589) (lf 8043600157037493141532) (lf 237589) (lf 237589)) (node (lf 16644571321) (lf 136354475212896) (lf 16644571321) (lf 16644571321)) (node (lf 794717) (lf 91265773649928) (lf 794717) (lf 794717)) (node (lf 3211569) (lf 7305703377987562766374) (lf 3211569) (lf 3211569))) (node (node (lf 846763051944411276) (lf 981884780365135912) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 55531042021381) (lf 8412724220483030745172) (lf 55531042021381) (lf 55531042021381)) (node (lf 65427854647335) (lf 972854491231813644) (lf 65427854647335) (lf 65427854647335)) (node (lf 3490145) (lf 7969885260326791331908) (lf 3490145) (lf 3490145))) (node (node (lf 56628003282983) (lf 105564659515436) (lf 56628003282983) (lf 56628003282983)) (node (lf 6241787917) (lf 1103500665894404116) (lf 6241787917) (lf 6241787917)) (node (lf 1007699) (lf 972878684514615316) (lf 1007699) (lf 1007699)) (lf 85767678558219)))) (node (node (node (node (lf 1204359) (lf 125351036780555) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 9371846803936382615596) (lf 1400875) (lf 1400875)) (node (lf 14027448519) (lf 134701181026340) (lf 14027448519) (lf 14027448519)) (node (lf 2023543) (lf 891795194289324054) (lf 2023543) (lf 2023543))) (node (node (lf 1433745) (lf 1144030862645379156) (lf 1433745) (lf 1433745)) (node (lf 12953460881) (lf 8412724203990356328502) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882121) (lf 747680004065902600) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326217) (lf 104465953177632) (lf 3326217) (lf 3326217))) (node (node (lf 819742003734659206) (lf 8265042150715703230492) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 140200551833759) (lf 8412697187890150195264) (lf 140200551833759) (lf 140200551833759)) (node (lf 69825364418591) (lf 936856480001851400) (lf 69825364418591) (lf 69825364418591)) (node (lf 3408193) (lf 855785095679164458) (lf 3408193) (lf 3408193))) (node (node (lf 6509830175) (lf 1026926274868150312) (lf 6509830175) (lf 6509830175)) (node (lf 98531217785703672605851654) (lf 1144040757645852758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892553) (lf 7305586274501646270484) (lf 1892553) (lf 1892553)) (lf 3506547))) (node (node (node (lf 4630618117) (lf 900819990092513334) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786243596) (lf 8486484153190006341676) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1728595) (lf 1103512762401538096) (lf 1728595) (lf 1728595)) (node (lf 16577781943) (lf 792716004097916950) (lf 16577781943) (lf 16577781943))) (node (node (lf 5435957261) (lf 1117019160485757030) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578646) (lf 116561655005256) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930377) (lf 909811792090447880) (lf 136904298930377) (lf 136904298930377)) (node (lf 3277083) (lf 828753601907441700) (lf 3277083) (lf 3277083))) (node (node (lf 1261056275651919880) (lf 8265123215508996046876) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 869299194305118384) (lf 9150539933640156676168) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15101296856) (lf 6493920523659648335884) (lf 15101296856) (lf 15101296856)) (node (lf 3342667) (lf 891817192172601406) (lf 3342667) (lf 3342667))) (node (node (lf 12013838499) (lf 1144030862041055272) (lf 12013838499) (lf 12013838499)) (node (lf 44535120437257) (lf 134700106678280) (lf 44535120437257) (lf 44535120437257)) (node (lf 892973) (lf 738671705165398036) (lf 892973) (lf 892973)) (lf 3506557))) (node (node (node (lf 1630343) (lf 1138774) (lf 1630343) (lf 1630343)) (node (lf 1433647) (lf 119858981978166) (lf 1433647) (lf 1433647)) (node (lf 12544200348022960848916) (lf 134704670687320) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 893021) (lf 7969885235038023893014) (lf 893021) (lf 893021))) (node (node (lf 10134659219) (lf 6715389547731715719196) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 15033172054) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 120410684874907) (lf 101166075904008) (lf 120410684874907) (lf 120410684874907)) (node (lf 3227943) (lf 936849888569327652) (lf 3227943) (lf 3227943))) (node (node (lf 18143888236565) (lf 954857684640038952) (lf 18143888236565) (lf 18143888236565)) (node (lf 14161600707) (lf 9371981927318366765128) (lf 14161600707) (lf 14161600707)) (node (lf 1603336999258325028) (lf 6125012663782550487052) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359067) (lf 972891881070067792) (lf 3359067) (lf 3359067))) (node (node (lf 88255274378863047984037892) (lf 1144039658134208552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1663051) (lf 1103463281961631756) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 6494001592850987663380) (lf 16040911055) (lf 16040911055)) (lf 85764591550475))) (node (node (node (lf 3020136461) (lf 105562176667712) (lf 3020136461) (lf 3020136461)) (node (lf 16040452267) (lf 954863182332723254) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 738671705165299720) (lf 52232775720983) (lf 52232775720983)) (node (lf 3162371) (lf 891813891624452122) (lf 3162371) (lf 3162371))) (node (node (lf 5704491029) (lf 105563585773596) (lf 5704491029) (lf 5704491029)) (node (lf 105565801250972) (lf 139653278580836) (lf 105565801250972) (lf 105565801250972)) (node (lf 761885) (lf 101166881308680) (lf 761885) (lf 761885)) (node (lf 3375413) (lf 882806693175001126) (lf 3375413) (lf 3375413))) (node (node (lf 990895282651824268) (lf 1144014369366392872) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 125908377215173) (lf 9150611997831264501844) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040911075) (lf 828755799320117260) (lf 16040911075) (lf 16040911075)) (node (lf 3391845) (lf 7969930296323065118788) (lf 3391845) (lf 3391845))) (node (node (lf 88859811084653856798556166) (lf 119858310889516) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124497688330010636) (lf 1103489670912180246) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 679987) (lf 855765299369590804) (lf 679987) (lf 679987)) (lf 1008892087498440732)))) (node (node (node (node (lf 1335435) (lf 11543085067) (lf 1335435) (lf 1335435)) (node (lf 11745468587) (lf 8412670155297269645356) (lf 11745468587) (lf 11745468587)) (node (lf 16040714439) (lf 1103486373450989606) (lf 16040714439) (lf 16040714439)) (node (lf 8121147447) (lf 6125057705276382412822) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695883) (lf 126452897726550) (lf 1695883) (lf 1695883)) (node (lf 417811) (lf 9150611981338590085174) (lf 417811) (lf 417811)) (node (lf 66526963769429) (lf 855766396733407240) (lf 66526963769429) (lf 66526963769429)) (node (lf 3293453) (lf 118759604551712) (lf 3293453) (lf 3293453))) (node (node (lf 819742003734659206) (lf 9371846795140289593372) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1144019871287591070) (lf 8412724209487914467392) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1843297) (lf 972886377069330440) (lf 1843297) (lf 1843297)) (node (lf 3547567) (lf 855785096081817648) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 954873077803057192) (lf 53330676293661) (lf 53330676293661)) (node (lf 8486430125394151096454) (lf 9371954915616207143002) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16711983305) (lf 675621314274443284) (lf 16711983305) (lf 16711983305)) (lf 3424633))) (node (node (node (lf 11074117765) (lf 981884783385329718) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 8486511174787770613804) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698586323) (lf 134706147819630) (lf 14698586323) (lf 14698586323)) (node (lf 25233924214) (lf 936849887629803542) (lf 25233924214) (lf 25233924214))) (node (node (lf 3288604689) (lf 819740897712603164) (lf 3288604689) (lf 3288604689)) (node (lf 101717107957911) (lf 125357748158536) (lf 101717107957911) (lf 101717107957911)) (node (lf 136354006204616) (lf 96760244731912) (lf 136354006204616) (lf 136354006204616)) (node (lf 3440925) (lf 6494019616045590200356) (lf 3440925) (lf 3440925))) (node (node (lf 10404098780955983101962) (lf 9371927859933582409756) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115490054320) (lf 1026930672914841672) (lf 106115490054320) (lf 106115490054320)) (node (lf 6913040483) (lf 7305577262904345001996) (lf 6913040483) (lf 6913040483)) (node (lf 3178833) (lf 891820490707484740) (lf 3178833) (lf 3178833))) (node (node (lf 15235080355) (lf 126450683002920) (lf 15235080355) (lf 15235080355)) (node (lf 12101460469257547055112) (lf 16441933832) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1648378493358686254) (lf 882786895388737556) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 3408255))) (node (node (node (lf 4899282953) (lf 15033171979) (lf 4899282953) (lf 4899282953)) (node (lf 7449485359) (lf 136351656640566) (lf 7449485359) (lf 7449485359)) (node (lf 121510330785941) (lf 693631310173929480) (lf 121510330785941) (lf 121510330785941)) (node (lf 1810621) (lf 1071939182069006358) (lf 1810621) (lf 1810621))) (node (node (lf 10403111059) (lf 8264916049926136627228) (lf 10403111059) (lf 10403111059)) (node (lf 9076653869361651826838) (lf 17046683734) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 990912328639266970) (lf 972867685371379720) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3457321) (lf 7969876235535350530084) (lf 3457321) (lf 3457321))) (node (node (lf 10478164982626875818004) (lf 1026915279751708712) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1613893) (lf 1026937269984608340) (lf 1613893) (lf 1613893)) (node (lf 15369789605) (lf 7674539165976971395084) (lf 15369789605) (lf 15369789605)) (node (lf 3539291) (lf 1071975470918910040) (lf 3539291) (lf 3539291))) (node (node (lf 125355869642914) (lf 100067101294636) (lf 125355869642914) (lf 125355869642914)) (node (lf 14698504387) (lf 101164466003980) (lf 14698504387) (lf 14698504387)) (node (lf 1958065) (lf 8781397857995132813332) (lf 1958065) (lf 1958065)) (lf 819740903416971292))) (node (node (node (lf 95118293049477) (lf 109960491614280) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 8486457137089800208438) (lf 1450033) (lf 1450033)) (node (lf 52232641372183) (lf 101165002031112) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260675) (lf 792723697592205344) (lf 3260675) (lf 3260675))) (node (node (lf 954848892909928580) (lf 119857237147676) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 69823350956087) (lf 900825484362317888) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101305045) (lf 104465953177608) (lf 15101305045) (lf 15101305045)) (node (lf 3506485) (lf 972878685722574886) (lf 3506485) (lf 3506485))) (node (node (lf 4228128799) (lf 704552) (lf 4228128799) (lf 4228128799)) (node (lf 954873085387358340) (lf 1008926169741606998) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16040911047) (lf 891813890684928012) (lf 16040911047) (lf 16040911047)) (node (lf 3539301) (lf 7969930297422576746566) (lf 3539301) (lf 3539301))) (node (node (lf 1035923583015338118) (lf 136350985551916) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1695823) (lf 134703462531104) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 7674737328758622568468) (lf 2007251) (lf 2007251)) (lf 1116978478555529244))))))
set_option maxRecDepth 524288 in
private def p28579 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e5e3da86588f271ecc32c45f98f2e17e2342c7930bf1002e342800a8d031a04005467f8cfe002a33ec67d001519ee33d800a8cef19dc005507b809e41ea844c17b21111e5620b8794a08f015482344cd8ca21332335c64f0cd53f360388fcc9f7b01c47de43e180e60f82044c06d011107f602a81fc840b0154102420180aa08020ffc05503fd080e02a8202844b01c41124fa180e23e82236c61508d90e7e02b839e823f014c08f408180da0202043c06d010d046602981188ac7184c2b144738c2a11ca237c61508dd11ae30a846a88e31854238464d8c2219320a6c06f0299052e037814a82a301bc0a843a180ae0e821d1c05707453ebe1aa8fae9f1701547c5501f80a6407a844c067019e055c09f4fb98a9600a2375c7910dd505c6178824c82df05c432f816e8507097405f83270505144628985111f720c221d2c0570749421e32584c0a093172433a47118eca1c4280dc50d144d1cde38987368d3f096c05a901b04561a7a36cc00b20921b62842c1d11f3d420e0d9907584f623de02a90748dc71b8c10e46a7845e02d480c408f8d4e023a472c8e505fe23da840c0ad003a046283ac58103fd1c8e391868e8513012c144479580aa0f2c83a47838f2a1e0a83fc50d15a941f62868ae883f307e4047507b84c2406a350c04b011e1a843d4868f00c200040f35079852a02b283bc04707011aa616783228b87023c35487650f1a170a144c20b0512406a352c08f0d4a1a4c03050758b0a0e8a355c6ab011d41ce33283089f5714947d550718d42023a834c665064e131c58e41e783ce07da7dcd069011d0a267dc82888f2b1ec43ca85f88d3f01e434f86d8a0df044456f506d808603f2835c29306751bc634986f08d330c9c14441f98d3207e2834c6a70e1f1e2c38750238016023c811867a8dcb1d94372411b80a6046a35cc18500ce1ae2833c1b504a11cb6389872ca0cb0f4c25f46b9860a04fc38887650d711a1e343808ea0c700fc1209061836a0772351c6a3011d40960479025027d3eae04784291f561a8282fc06f0196054282ed04d065940a60d99028822f014c0c98116a0b718ec17744cd89ca10f428384cca0b3141c5d5505784de0c7a10dc06904354156140832ca0a7163c0f150518c960bba1cec057082e0d341ce504f8dca1a7e3b2869ea09b1e7c38c504b8f3a40f2824c7650d01411e13681fca08b18fc821c6590f3a1ec43d746df8f221b7a820c05301ae046a803c43b094e139c803468b8d161d2281fcfc90a5540f630c863e8eb31ec43ac479f8f421e7a81dc6a9011d40e63a987710f851d0e3d88742a06f0484155466b8c461434335503583220c8a3ddc7bd0f763ffa371c08f20461b8a36bc7990dad1ab60c982c302391a4e3cc8692823b014c08e4113809a023c3568112a06702a41915031855240ae7fd863e810b01b4042469b8f561a6a80bd01705091cae36a86d38f561b8a34cd02b0dad1a1e35087a90d311a0e05a822f050919e6396808f0d0e1aaa001c6d30db219e4341868f0e56000a817c6a5011d000e00180608e4f1e6439346ef80f20a0c34d87ab0ddd40b6039841501591ab6356902b8f321a92143c08f0d520a1c37ac6830de9000e0018396a05309e402a82c103f91ade3c586b6810701b404150278f521b4a35ac7ab0d691c8e3d48722a04b1ad4811c7ab0d45053e037814ea043025414c501f81ae045a80ec6830db1079e36c808f0d061aa20efc1df0026079a80dc1af03e940661419017811e1bb43d486a0a02b025404b8322a027119c08150119f2e18f2807c057069a0e82806c0151f33009c0ee47ad8f5a19620a9c06f02a50c7630c8f9886370c74053831aa01702a418f47098b9e19c2346c68d0e1106f60de81bf0c1d40260f88e2ea00f114c802c7490c821a2e34587a49fcb13bc7f2500389e2066c29550018c3618f27ffc6191fcd3ff61558ffb8f3a1be63d886f89ff31e7432046898d121e7c31e4ff784fe0ca27fac627071e12027f9c6310c220b8c3264ff1837200a27f7c6250cd53fb60d1832a8e071ef43814feb8e861ec43b54fe9833e0caa7f3c64f0cd53ec615586fb8cb23ec437d4fe5884a14a23abc111056d1d163d087448d771d5c3de86ba9fc71bfc09d86b18d161ac27f0c05f093232a27efc38f00be340a7eec7bd0ead1c1e3448707056d3f6e2408fd98e821d363de874c9faf1afc7eac7a10df53f4e31584951fa304442414fcf85e619827e6c27504493f2e31e85291f931e7c3d0876c9f8f189417f82b49f8b122c7e1c43908a13f06008802506fd3efe02283869f7b06d411f82249f530d547d44fbb81fa008c0f14fb98da61ea43764fb785e219822c1c057073915e62bc85830c1d3ed62ad8fb38cb21de47d8c7a10f6506e60db81b90c1d3ebe02b841b073914b6284852c8ec31ea43b04fad8c2218b43264fab8f521cfa7d4c07308360f827d3c073069e10541f04fa585ea19827d1c4cb0cb21d5c3de87ac9f4306ec1124f9f8c7e15543ce87778f621dda7cec65109d216dc1198f9b8cb21bac3c887b49f3318fc3348f978f363e563de87ba9f27187424d86409f2312a43214f8f8c3e19027c6c441088600a27c5c1bb04e60812586c4e50ca2141c21e84ca960312442128f8695ff2bfc249849716012bfe57f84a916193e265888b2309222c0a7c3c38f0779) (q (ReplayFast.packedGroup 6 0x1bf2698c2f100da01c414982508ffb0a7407782aa8ff70a7415547e385e601b403787e28ff310342e147f59b6e056469847f19a96355c1598d5a82c7058c32c47eb8b6e43523ecc7d905d51f9e039806f09b91f8e28081748fb31f6417990b48fbf128421d84528fb3459c3f587e301de215c00e800f01fa027400f81fd0fbe1f648b487f102221fd427f8fe10fce43d42cc87fb03c61ff40e881f11c3d1fd63f887f50ff212542838e5ca2d3215c3fa84b509661f9c3f887f900be04442838caa90af01cc03784fb22d11fae3f587e38fc620ca3f5c0ef01ea1faa3f1c7e3003a003c07e916700da01bc8b9811110ad45ce6c38d2b02b236223abc62b0ead45c621c848f08a545be229916d855645ae380874aa16b01b400e800f00de42d40b75169887e137a8b3c09b003a047a2bbc5770c1d457e3cb877b0aa54576007801f03c542a68b3863e9ccf01cc03890a89ad335a47334dbd8c3e45a26b4d15d1b7a056c6b447078e0e1f02733d15f1ccd45a615b864122cf1a343d34d5f82ba055c6af5165a20a11428b1c65f067d45862e485e2a2bf36b40ae8d5aa2bb055c0ac8d3a9adf056c6b746798cf20e528adc273037607fa8acc26d22a9455e4d88367133d07060e081c30c1d45560d981fea2a72bfc17a8082848705a412180888cef013c0d58676a2a301ac2058770a29f02d405f8c608a4f148c2938d24a29b00f4062823d0109452e0c8814aa293188433451479f4e136c2318533098545167a283b71ead450e6f683b71bd1450620f83a2a27f09ac11c81fb836a0892069c0d303060134351902f022619ec36b839103f51eee3dd879aa27b0f9489dc3e31a7944e68218f8ea26f0b943264ddf84b6097c6ef513587760edc72751338086040a84ec183213944c63b787b2a25f01c413a80aca25b09e40fe512b808e00a2894c18f01be047a887c41b221d449e0c88275063144960628084a2473f5438c51219f2a199a88fc1f11de9447629f8554a23710e424484528f871dbc3e1511989fe198288bc4ff08d5041e06c814a8203041c0088100a22b10fc235511384ee3ef2888c4b321fd443e1aa839e82c71b0c0b1510d855a17d42ac43878c223e921bec37d002a0e1a885c047070d4426020834f06fd441e14e8701055144163a487b2a2071424880c4e50a5543fe27d843f08d943f63a187770aa617cc22844d38a26134a87dc43f08e143e60e382a8a1ef1434249852aa1eb0ddc23950f3853a0bfc15b50f18bee0aaa877c5410b55133e28484cea1db186432050eb84ea0c7a874c1a30a61434e27890d2a1cf10fc26c5079851a41e2867c4e7219d43962e985d1015a10cc29c50e38ba602b2870d04d0655437e07b8162a1bb19642f28640a1b70a4c2f150d985f2435e2e48670a1ab410c32050d380ce0194868c19f02c11a2626686890eb5433e21d84d0a06b09d481a50cd802207721e2c34d078a160a3c1c7830ae5432e0208082a193010c0f14723872e1c8c03050c78c26078a862c5470b55430e2808176a1833cb479883b91e513cb61d683b31e5942fe2b08381070a0f4c27d846c81cf052c0a780e709b11a3e3478060a17b01040424fb9832604622c4c54d1f71161e2c385890c1d09261248660a177140c33050b98c6a19ba1acc35906ae183a812c06904c64092371c06904c61b8a85bc417073d42d6081850302e904fe35a813ea167014c0c980aca163008c07e50af866a1982856c03d010942ae2ec866e84df064c137833305860c62854c5c90b5d429e29f8558a14b02ac21a50a385ea094a850c34307291c4e2e580ac8db71c4c36d509f8a8216c284ec0d3027d426e20b8582a13315fc1d2424b8496198284bc027070142563088660a1270d341d2509180320772847c03f010542363498060a117107c1a6839ea0e31a1437b41e5804607927f7c3a708691d4e3a985f89f77064c08e4f89818e020a57fc0c701091ef601e80888f7319643dbc71d06550d4e1a983510c1d1ed638186f68f631ecc3b785288ddf02d401a822f0ddd1ebe39e87b28f57035c08c47a988760d9422847a1879a0e8a16fc3a7210d0b5e16b860705bd1e660c685108ddf0194377469f80ca1a7a353c0650d4d079e02781e683f3013c0fc428984b60a22001c05100051a6612e8698863b193c18e479180863eea3c7caff1f111e3602181dc8f17193c7f7406180960182269c65109a5133e32884ce89971944265413f80ce04fa0fac04f03e905060338140828b019c0a2439780a20e5a03cc06500f10e560288394873701441cd439980a20e620a1c067028507ee02781fa83ef013c0fb421d80d208721ecc06b07b1199e327866689a3194426846698c9e19a23a8c7a10ea11cc63d087308ef31e843bc47878f621eba39cc7b10e711b9e3d886e68d7b1ec435e467d8f3219f23b8c7a920e119de3d486768e3f1ea43c3471d8e3e1c72380c71f0e011b8638f86e08d871c7c36146b38e3e1aca3b7c7710edd1d763b8875c8ea71dc43a947498ee21d2239ec7710e791cd63b887348d831dc436047858f221e1239dc7910e751cce3c887328ef71e443bd46858f7a1a123c0c7bd0f011c4e389878e8ecf1c4c3b347658eca1e32368c7650da11d8e3c587628d971e2c365467b8f5619ea390c7ab0e411b3e3d586ce8cb31ee432c47b38f6e19623d7c7af0cb1) (ReplayFast.packedGroup 6 0x82476b4f2da4264814917923507620ecc9228f2ca46b48fc6934f2d875a0ec402a8f771e12178491a8f2c90530bd44145213a3de015c909923f1a3d484e91e83a7014a024c02b923f1ede0edc909523da40a33bc458923d245d491602a8019242e485440a52438bd60aaa91fd20519de48fc45852418df21fea91ed23d247f125c44d523d874e02940498435003600341bf846723da015c00c8d1f2467485c919923aa3db015c02a8f0d23da3c2a91dcee307763b8291ccd97024e370291bd1530cc148d61058814a467082440a522fa45e3232918c0a1002e054a917c0531b8f371c6cf522d8c7a1a143cd522b99160ebc64452058a3e4812914c017001a198417980fca44f07c440d52238dfa1b7c108521fa43e1982902c3a7014a024c9028435244548961e187350f49488e2128d24a443198419a82eea43f03f490ec2f305dd48168f78425074e48141d980a5012610d47c2521b8a7e154a90cc0531cb6049c75852178ac2432290ad2150412083478885e11de5485675d8ee704161784766520599de48142128cef00ae01547bf8f0d0bc23cc4105881b00ae014c72b86430f4a1dbc093852ea42710d47bf52118df20aba907ce3b024e3a627a1c3ad1e8546e60b580809cd315848dc4d5d9aba39a40ad8d6a9abb05740ab8d5ca41b17dc2f58480a417184c330520980ae014c70b81231b81481e30c8666a40b12a424888a0a407028c050832f0641480617982e8a3ff1e748fec6f9055147e68fc8c7518b6056463951f9a3f231840ad8caca3f305740ab8c5ea3e7074c2da855aa3df0e9c67784c0a36f099c12d8d0d0bbe33da677ccef236e192c8fc91ef23e60ec41d48d0108ce20e28f9c64b238147be1d38057003600348f791f31a0547be1d3801b001a0ec41d491eea3f7479468151f9a36e192c00b800d1072040c25a884a8e471d0c3b5800989da14aa000c00900021c8a8fbc4391fe947d61788293067d47ce1d883b70b360e0c79f51efa3de34028e8c05723a20ec41db8df8a3a3015c64283a9190520e602991d0821b20e44074109821a042481151e587620edc79f405980b2408a8f0c0f508b146de8fb91f523c247cc006801923b608248db91e4a3ef478469351f5a3c233bc02b8d2707623e0a8f9c5a1101947c602a8053025604cc70751ef8b360e0a70fc4791c3d3bbe75c820d1ddd47b602b8055075e0eec6744ef1841a3bc28f5d1eb1102122c44d51eb8912127443e51e9840e082467e51e79a960aa2378c7d5033e3ab2142c6f10509479602991e39c4a337c0938e84a3c316848de51db80aa014c6768e2f024e3a328ded1bd113612ac43e51bd892a12644404839912607c441c4cefa37a476c0298e5d19de47648efc1271d6547761c78818a3b746f467791db23b2014c0998e1ca3b733bc8de812b23b3015c0298d27195611e46904cefa37a33bc6938053195604a46674cefa37a476467791db05c6204441d81f10b2a227a8edc89b10ee476c02981a31c39476e8de88771136068c0958eb299df014c02a8f1319de04ac71851d99a1646f402980571eba3d4472183b308f2168443e51d7913e20ec0f88810a3ab34240948c9ca3a3473c8e88c7f00a6474e0908c9ca3a3014c66091cfa39e049c0968d90a39f36ec0918e12a39b005c0068102a397049c7504dc78246049c6e351c980a632ac667812119193f662768fd8a24344843b451c780ae3d428e2c6f90555366e093812d1b3546f632591bc905707340e8882a909f03d442751c389fa19828dec5a1014a024c21a91bca383015c0298e3d1a06049c74d51bf8416082476251bd80a638fc68381271d3946ee1058f22a373003400c81e2a36f166c0f151b580aa014c18782d6a367029404984349fb310e48d88fd91fa546c607a911aa35f096c0f34003800607da8d6c6090c1a07128d5c18f023146a61a183ab0729469e0d591a584ce07da8d1c10301fa4686281846aa33f005400d8021004e3e34237519d883e0e7a354c2790d51466e1a783e08ce318d43385199898e0512839c18d04d241ca8cbc35d0c1d4656071811ea3270dec0218562a323068c8c7d0e10c8546360b38106a31703bc07a89248fd303bc07a87e8a103014c84046bb8f3a1ddc2a941618d7605828c4c5cf0c6619ba8c3c5b707e5444e2d99112a21b0da488684550be617dc2ac8d4b055544363a3874b0ef61c04886516f8bd217ac8b751858a0214e28b3c635061e19ca889c3670aa542b62f5863e9dab42b40b94e6f8a82427c88985aa8e7b14fc2d9855307e61cf43be486b8a82087c2d648658b6e01dc419c7970e760ff2410c4e50a12132a404c2ff06551fe602080888fb3339477b83ad1df11f267ea82a883db12a427890d483071f64410883322ce0274036800f003e07f4404918503da07c4435858f10ca07840e78cd71ae202c4711806f1cde01cc76a886b0f9220cc04e809b00c60acc76783230306198c2e787f91db94616410807300da003c038801f1dd635d477d822b045a3bb475b85e103c2158477e83e31ded460e03980710b5d1c263198708a30308bc6bb517f80e601bc27e84dca2fb0444721517b854a183a8bcd1310a5545de2d084ba8bf317e43a48450a2eb36ec6d581591a7145ce27c87e6a2d30aac85ac7010f4e19027f0c06d001e01c400f81e304a5356e2aa8d4b8ef6))) (q (q (ReplayFast.packedGroup 6 0xdc3788cc0806f202c3788527048a200402b8181006e2f246818d01081e0ea41a18d070a66034c1cd923718d10e6e0248065016646dc35540d380ae340c0298c9d08fe103c396839b0ada1774686403790161bc429382450146015c02480190212209c0698d15190a192c6358c6d006e198492e8d511c96491466d8155240233e411282b1040e1a7c67a4c6ba46e14e2633d25d2371034e12285270de2034c413c017001a14cc27f850101fe209a5ffc05319420ea465340d38a4e1bc412281091002202c0698660904f47446444109802e003430a8103176d034e02980d318e2392c325921c81a7034c32f865d001a006432581dd1f6e0bba069c47f0cbe14e42078093001a454c32f85390c96034c2f080a3003231f466a8c6724ba209c1128cf081a7197c05f825b18c600ec6418c6b19b233cc01a8cb28077028402480170686209c17a8e4b029631dc62d8c73035600ec032810901a5202e3788527048a200402b805500a62f0c6748ce5192e31e4673847f075233ac299880b24ba35448dc9245104e318c671480b80aa2f0c33046f180ae015402986f1101638b40938e8a9017202c01886f1048a36546fc853317fe35ac7154e4b802e003407e4e2b80a6015c0938e3c9ad714cc02b80531ad6365e0938d969ad7192c00b800d247e487a5ffc0a300ae012400b800d0032370474d8bff0c9635443308e8324ba082407e91b9248a05549008d6b1d260894158869f1d2137e60528d9501263fba6cac80b076e1bc46ca4dbf8a02130a6cac05300ae39540938eaa9aa3192c00b800d0032040c177878d08ca3eda405c5270de2015c0298e4b024e3a92378c3a71002091429383ad0762202c6ca864b097e119491f840f00aa014c02f805d0de2393471585dd245248dc7298e151aa2099c2b6818105d2019415881f88de3017c37888009b2b0eb42938053241d202e0298d95024e36fa293c3a7003600341c08df90a4e163c02f91dd1021149e12285270c960e9c260800d00360dfc23384631bf220040298c7108fe202c29c4ffd80a606040c58c928493028c04990af04920a626ffc1ab03e937e612291ef00ae014c91c8c848a4f0e9c00d800d0a4e0dfa6c8c701055d149e12284671b76014c6c8812718fd148600d800d08c60dfa19ac3351a060ee479f433587660eac6804245848a0e9c00d8017001a0cd428084ff06fe149c0828520903318743204527802e003408280570a4e32141dc8df88a4f0ecc1d58c82866b2f3419a452180ae322c70083ad1bf50cd6122880100ae006419a85211032149c8f68dff1efe3ab41db852524663dba6ffc3a700ae014c8f583b907763db472a846908ee223240cc521074e20648f583b3075e11d41d5888d08d2345a40cc05500a6006440c83ad07623ddc7888e5b242e11fc77382091021148600b800d0a0213fc07f4245900209149238dff0a423ff429a88189ffb0e9c29a91bc8a43015c0298d1d1a3e328c29084770a6a226a6ffc05700a63ff48f691b30776395479784771bfd46ce02b80531cae049c7564ffd87660ec490c4f2d9ffa18fa6ffc20b10212f361d391b29017015463c8057190a006c00685dd0702323c2c7923c848b09142f0833580ae0cd44058e01077637fa405c3b30762381a19ac05724563212122c80100322f349238f2d0a6a091419a8527103211d41d7889b0a46332a19ac05500a60cd41d983b11cb64854378c47f10210cd619a80a30126015c8f6923b04120a64408880b102a0bd424886f0a48f0e9c05280930a6e10d291ec56d113d3cb602b92531e5a0ecc917c3b11ead3cb67a78e5187763d325e6c3a700ae19849258bcd0bc239441d883ad07663dda728cc4b076e310a40cc053199a348c654852508fe226a293c05700a6331c68f8527194611dc44d4801874e48bc7968e512492491c1d683b3103220042f0853c903348f47bd48019e5a394429e8e512492491c1d983ad00a6200475381271c9d20069178e512492491c1d9925700aa014c00c88191c6a38bc90b820b1c4a49748dc8d53045e200292ec017001a0bd407e48199ca2492492383b31032049c74a48199ca2492492383b323b6394492492470416206292dc5b503a60abc92ccd4b0ab520661d983a7003600341c085dd0b1e20642b681271d69495e1d383ad076619849258c48848b09143c65247a4923cb49178e51074e015c7c183b9248e3dc292ac7bb2079494e02b8d031a120ebc68352499e5a48bc7289248a4a308bc80b52378126003491b51b9812600348dc524f8dae07da5e6c05717a62f3c1d58bcc99a7081c8d74c6381460064113822519a6318c1148c64a49b40ac3fd4cd3845608bc6694cf1845a33c2925c01b001a18543098382a4930e9c02b8d271a420eac68d92478a6e48f600d800d08d20dfa728cf2d245e394491e85331a162f549149050a47b3944917923d1a4a0ea48f78d1aa0270e9c809523f802e003491f4cf38146005c0068019239a03f423382f5044a33ca659c1af04c201a40298017001a040c07e861508ce19846508167240232cc15880d2a48b028c0498017001a0a64914923f8c2a040a91ece5100ae3482728ce51075a015c02992359cb2049c7574e519ca248ba909ce9d07623a6a8f7c4672399404e00d800d06fd394600b800d2026014c72881271d513cb68f78f2ca40b) (ReplayFast.packedGroup 6 0x30261778c08a323189417f8668a307115c8a9c7490ef9453e319858c9cdb39b43e051458c821e748a1c6f90e86383a898c5f708a5446e8ff86429cd3193c73451058f0e1e4c3ce8fd5248618fa870c19f02c942fe8828456a173192c6605091a28631fa843cfd5055d413637b82a8a09714242868b5aa04f48443ce482188762082812c32d209a18fa809d1451a11404600a81e29ffb17ec3304fef883a178a7dec29104a93e867e486428f771eec3204eef8a1a14aa755c3691f893a961c78e009d271d2c38087fa9d2343847c74e8b83b6158a736c79f207939a63c3904a9cab03dc7264e53806e1f92726c4591c9745ac1574e2b8c5a19ca70cc49d093e12245a14e15836a078a703cdc51c0e14947044e0fa1e2114a705c64f0c3243526fcd0430c85366e30e90d49b2b124c86a4d6f833e3312432c4f710c935ae25691909ac3011c85f4d51830a4092371c1850dc51cf61b3873c9a9b098c184428981760a22407c61d101d33d627691b08fbf139c3ef4cf3830e4662678c5b92305134e21e84d2899f13942674ce384c6086a34cc0bf0d3114b6272852c8d53064c3544cc981be46aa661c0bb229d32b617f878a994f13b488d43898af60e22652c2751f7932861398fa0800315b40004c6d84ee02b2635c1d30469318e3458f9298bf03d48b84bff896619325fbc30f0ce12f360e785b52239238613682029137008c00881e2912306cc100482981760002001c0c7010d00060008002904f010c082480f891a10e4242480198da35bc73647f789fe11b23e3c6270c3a188c5da46f1a39e32748e78129198107d60d5826503e91bbe02f89dc8daf13e4366c43f09b51aee30c8cf08d3f3bbc105869e8a4f0c7c85c83188a4314840e681d111c1148645e81d3119d0e6e2808fa48713180c2fe8609037a09b40ff42df891e125424d8b70849316cc2a942458c3614fc35d863e827304e44488493111904e624f848d1135034e27783f4811716cc7cf40398ada469201bc05300720b7c069803701160ecc068c12d1c35022e02980551952325c1d783ab194e32842f08c9b195611d47348c95040e204201cc05305be034c01c808b01a2324c1d380a50126006c00683ad027210d4671839a81a300dc09682df00a62ee4045803901a60e9c5e6839b0a421982045c03905be034c1d380a50126022c1af83ad086a2ffa045c03900a60b7c0698037074e0294049808b192632840688435194d034616f805318c600dc2128e69192a034464d824518ba1bc44058c9105ea055c3fb4245884a00dc0ae822f10522002068c65f0cba014c124824518ba0bd40ae87f68117014c07483b1179a1b3201cc2df18c6034c01b80390116034209cc05324962fda045c3ad005a0e9c09c812d0116014c0508055002e38547078e1d0dde192c2f08e69030e35347088e0d1c16082c0a581550dad04e61d6802d00a60e9c02a8049025a38547078e1d0dde17842078d4d1c220194058825b0d461a6c7348e0d01de209a068c03900a60b7c5dc8c89101e317c62e805305be00e40698cab1ffa103c6498037006602cc0ae80d08213131c65240d180a6015464b80490bc2326c12d86a30d36209c03c8c95044e149a01cc2df18d6014c069839b007239a464a403980a60b7c6358ca7074e318c069839b2496042432580372442326c061840300aa325c2438049007206ac103881b0f8e204412d838f071218748d781f70c7a1b543cd87a50cf61d3435880d1027206042414c6b81a60b7c029803701d20ec4366cd9b1c310e6e0298bff075a0ec472642df806e048c1cd8c6b006e318c06980e902421b3416f4c6187523492366c64b074e12fc27f8471087e029400d8ccf08fe22649188cad098e0f84664439b806e0484635803701a6318c366839a8ecf139c21d845087370e9c92580cd01d20294049812319961bbc2f08c61197e453c21a8055197a096c03280490a3e32248e4818b081e11fc1cd81130ece0ac4159851d1986198c9014cf1a022199a366c03702421b32669c1ab19a51b361d38c6b18c61b348434ce386fe336623186608d9b1b3406983a702120ec49258093001a31840428fa501051b360698c6b006e033463180332026118c1d3801b001a192c1c0854f00ca0ec41d3924b00aa32f42b09221197632fc0d5825b040e08bc0eb86cd204e19dc1c581f6998b44c42984cb3858a0aec3074c898a661982632c1dd0ac5317e033806500d2028c05080170032203c62f8c65044a0bd40a5480f812600348a946efa4961bba3eac80f01ee1f52641c4490c1d31ae01b812318d531b60ae81571ac131ae01b8125006e04846664c678c0a18341704c63806e03a441c46ef814a024c006843522a6042433046d78356096c3778827064a1a7436b81f505620ba2413c22f00f1202e049800d0109034e01b80d3101603a4904480b81a604b401b4801884a1fda378c0a1002e05a40a5469f84123b22293c00d212109160518093215e0a62084c01b001a13fc1bf40d380ae00dc0298ca30242331a01dc60908e100de1d380a5012600dc21a86f10a4e015c01d8d031a020ea4683403b848a0b7c01bc6f10a4e09144008057101600dc0698cc7198a1a7c01d85e1197d00ee0298c9308fe31d420788270212096c3308d5118ce318c8a7803a8d3f0ea4665439b80ca096c05a86aa81a7)) (q (ReplayFast.packedGroup 6 0x46fc67b5363854a0d4a9b0c04502054d7e17f8a5e96372c6c2848b22a6bb2b1c2898ac8a6b71d9c57353598c624d529abc5012129036e06d80dd0c1d1c8e07a8722a6ab0a8c16c5353806e212a9a8c15302dd4d3e27e84d8a6772b1499d8ad2a69b4b3c556485d90ba14344295339a6720bd4309859b0b3a177c33082510a0605b425c934b96e20bbc99e53498c72183a583cb0326762c1a9a3c38f1f011b8e0d786e2a677109499d4bad939e07c45d6534580a6028418f82d6a68718744e15341888e136a96dc2ef25b54a9631f903d25494cfe30d8b96a67b342474f812d1bdd4cee1b2849d1eed4ce6309839aa66f14043304e6d9cda481a99ac07d04a14cce2808fb6941b289c24c8a0ca65f003400d8057070a0f5294dc1d32535123e99784a5091e2d0a998c49b095e282a50cca19094612345054a199432125c504532f96c2126459b532d89d21e4a995c36723e5479e0e991e6904700dc4114b958c422e52994ccd71c46049c7404fd18a263f42993c43913713f4621e8fd0a63f03a498f5325885a14f2991c4e909e62daa872c50121ca19ba945c43b25154c86281846ca63f01d40bb531d82222fd298dc0cf0d714c662498a848f671ecc2aa5039a072120a2acc5b50ab11eee30c87ba8ef3143492a455983a61e4c3bc8fd5055e0aa407485f50ab211c298bc05f19ad1a262498688a62b1b9c38b522d8c3e48b23a7c2ab0e9e120a989c08f0ec614628d2c29d234949ce0e99272a54f074495353118e6a1df27cec1cd05023e72119c281046544c625080f50f263ec43a291308ab30d7c2ac5121a24214aa3dbc7b70cd5406e284901aa59f1424967530f853a448a374c1d30dd208d23e4c5f70f91448e7f6912305554c36157930b8df21aba960c43d0a0e4b042664f7586b20e926c1c36507cb3ddc7ba83e51b054c260b98175260f00f40815305895612545975303894a123c59e46898c3a1a22980c0a908694bfe13b8674a5fb038c08d51fda3fa2c328bcc1a322f14bee009802302054be62fb92cc9d9707341408ecaa5ef0be471552f5887a141c7e94f99808e3e641bf52f38046009c224526381ea498a978c7870f7e199a977c3651f891f7e07a87dea4f7129c93d52ed83460cb2973c4f325cd4bae30f9044a00b128c1b290050ecd4ba6009802706fd4b9e27784e916c94b9686a85e922c9437686e8701230e0aa2856d0ad05514b8e30f861b14fd4b865b984a916714b7e54d849d14e5499e53d84a314d938665898b051fea2caa5b8cb711c3212b416f8b6096e32dc493392de96e32d745b8849716614b7e5a7848b17154b7630c861f0c362a8a96dc11905ad319601380150a86319296cc4c108d54b5e24a8a2ea5ab126c2578b3c94c7187c30e8a62a1bb1e9c86e51878be217ac86a47af8f5e461a969c425230d4b4624984a916894b3e2868b0aa59b073415452cb8a26481a964c0e922d14b1e28684930d7540c60e390308dd3421c37452c5839a494a391c4890e454b0e28690028e9f1be43a752c18eb61d447e951fd8ea21d6a8f3d03d1f3f3e7c3ce85f523f91ece2f591e68ebb1d742d987b29ef33de47c083ad1a494afe0748487257b409c32152bb8a7e022a95cc19b02bd44766a5911ca20f16d488352b783a628da8f5c50923d54ad60e981d112b94ace2ce84c0a20f074c88345498c6e152430752b183a607444b152af8a2614245c552ada55a2e742758944a55b1394278893ca557017c09d4b9f89de13a45cf52a989de13a458a4b878c322e1a953c1d312b52e1e30e8b86a54b186c30e8b96a04b067c81252a389f610fc23590ff069e4a860228380a53f283c24b8a28a53b07344e5529b9ab60aba94cc4f709de251294bc0bf19a54a5607490fea52713dc466529189de2eaa947c4fb087e4a36023804308e14a2e21e8b60a51313bc73452878ef62f32942c5b50f0d4a0e21c8b84a503074c0e88952a4ff1de438c522d853a48b287ec36d21f949f62898b88a4f703d48a252798b661e1a93bc79d01de48428b6d16d08b149d614e8521055148ee91d877ca4e707444b252718a1a199a937c7810f3549b629f861b1f3d18a614e86290d0949ae6a582aea4d318dc16e4e939d26329a933c48d09462cf2932c1d323ff47fc7c75263a2da317a930c62d0cdd497e21085b90bc5495e0e99253853a0aa28cbc35b232d492e0e9864f1b23364432c435d804e00541ae43fb80ee0fea883d1070cb13e6e7cd823486bb0d741a78c64a493158c2ce837ea48f127c922c0f72289490e01b8836924713cc27b84ef124548f627b8928921713dc485516f9a960ab2124c36d049145168b79144a4771d2422c52398c3618fa85ad0b50ff548de07b916f24013fbe20a8feea467074488e52318c9e18642d99044a45703dc92652218dfe1c043a486590bde115a90fc5b3048943c687884568e4714343918ca6a33346645d4521d8b6643523e2c50d22f11ede3db87c4a4333ecc2aa51ff853a47fa90bc5dd0cdd482637c82ab053a296a901c23b0bc548068138640a3df01cc7c6846b08da0d3c07c8028a3db12b42578b4ca3d714345c051dd833246ca8e8c76b200546f61789094a373036407e51b7806e222a8d9c2ff1d21365630e8d94a36309d48d7c191063d46ae01280150205469607a82aaa0bb4174320500781ea401a8ccc4891721) (ReplayFast.packedGroup 6 0x499c8774f2f814a0bcc1a884fd1e5e3ee4933c5411412418e009802724913ee605282f306a213f48778f2f86ba15043d4924907c2004c659c0ab044903460688dc51916049c6ce47a98a8216b42d885cb0a870d741f0435185260952068c31d01a232a218ec12102463332144c2eb23e9029605282f30c2642ec05282f30c260a245ce84e309fa140457f835f008244241bf8fc1004e006c2a18351165201f4149824d067643bc17c85b90b9644bc1868b71054a183c30b831d1e5e1d0c3d4431d863a4d6c3344aff8a82158a144c0a505e6184c57f8b9d09fa0a2414991f50676157c65982ea9e5f1e7431e8afc8f532b4c57487a915890a2601f81dd0a8a0a225cec2f324152bfe05282f30c26198427e90630c1216b484f85cb06b70d6c1f04289a0c600fc0ee80271e5e16c2125c2dd1f720b62052cb9d0512140c052861315fe11c412586090ac52bfe0b59336849700fc3098b9d0512140c1258aff0a71461e28192d8973b184c1448b9d2175459621f92d8973b0a2428180a502d613042394b85a55e2e142868b9ca2ab499c254934aa2373424792820b1dfd43ce280853685130a2428090bd897e14da5cac7c717293dae9b9916498cb098c98d4b0784f207fa144cc65251602942c786130a82158c78e8b71007e021404b915526fe031457f910f07ae071c27e807520c619840b584b9267a0b9c1588f631ed60a2485e90ed160d42f63ce8739217a2a9c1b28aa49ed712e4795912519f740f43d3871d1ed643cc2868cfb157143ce565911b0b6e13cc8c34cfb99f6143482a897e9ed727e428689f49ec712e499d4f338c4a43ca632cc65251602942a08563007e3c74797c08501320f8278ec54121de16c40da8a0898cb4a2c0528c648513349c78e8f3305123c4a795ceb31ed60c9c7994cfb8a4a33ec1938f631a220eb47b24cfb99f63cac1d68f2ea427484c660528b8a824da2941d28b25062daa9b4c0a50ac6090499c535f828e136a9a6c037163620329a5ca6914da127c53953178ada27628e5c9a7084a273a052c58f014946b69af8ab2a24b2bbc2868adca17b472c5564dbf8c821e743738ab5050217a62db8236814b02941138041224a17a23e0c1cd262d17a62f48501014a089c9b285388bd30294113861326f6158405282270bd20c6c17390bd012e080c58d898b0f823c5c6df47c180ea0d7c05291ad0bd20b9c11385030aba184c594866102d61fac31c87c10382116c589933ca35b17a4173831b0ac22dc425c8f251db2342479d820d1f3b262c78bd37512cd36fe78b8ecf04523c7a594ca0921dd2c6e9a58cd7237e3ada2f4d37d014a1fac1af80750bd2427c3e0c21721de16e43cc8dbf16362c445918b0316524da458087310f8136fe57787991b7e4da43e087311f3a27044d38b0113b13e763df86e7270d1e6659689dd1f3a2e922f4d37d014a089c85e87eb015e0ac41af8075254a1e743d186e70e6617a43c78799213d2c4e25692d48f33085c87785b916260c743cc8e6c96274e1c70c45e9a6fa029411385e91942427a3f5c43f269d17a60528227217a140c05782b10bd2184c87785b90cc20c7435d816909ba4d343cccdbf0602216c56b8ae110be1e622f4d2a50f361d343d187330f3a1b9c11390bd01261584020835f1c322c4c21b85ef0bd24d3c5cf87ea962701b403a9389087e3e3458991ad042e4e1a9c4d34f16264e1c10b909e9c334e244e84b13962638629c4c9c313522c044ed5387839a0a04118538589522ada9c1c2dd2703038c307537f812e025418f537d814a089c02090bd06fe025c0138225213d3c667928ed904523c62504c5b10b9a0892121ca0f093e2822052c0a50c26090c9bdd109217a02649bd919a9fbf285c4b28a4b1fbe28c29bdc43f0a06136c0b48660a6f31e8c39989f113fa27e458089f4a6ef0a849bb534580aa028c9a2536580822bfa121c55d014a184c87785b10b7217742e585cd2126090a9a3ca410a1228e280dce6d13fd090e112802700820dfc28186610486140c29c84dd14764d1c9b28e6d145e28542488a40947728ec80d89f89477290c51d850714614d969a386bb13fd4d1e5218a171462292c2129346a6974d2c9b25339a67216b29bbc2a300514dd617f8978a6df00dc406536b84f607fa9b4c6670c422be28e5c50d15721094069504b83462c962778b2496cb342c8e58e42964b10942984b1da0962d92589cb251626141c58e535d83260c7a83fc4350bc536fe284907e9167109456240a5808222cc17a86130a8243bc2d6886b266e442411085031b7e029426091eea69708341038ce49b7f442403e82f5008201b48cd93530a0602b48f7814708ce05ca459c2f50c26470c0b6c59d02d922ae45988ab0a0e228a44bc8970912228a0b6c59b02d9360e21a809502a644cc0b7416d8c260bd485d816c87cb140c7c6802901f211b20b6d3390b520bd430985dd0bbe19842808dbf02da09542b0933b16e216e41f28d8326e52c1e5838b229b071aec9b78d8326b94b869b5936925c14cee99d8af082db14040b6934a9b7f184c17a8dbf0cc14dce568836515852df65ac836516f94dc630682d8a6df2aec2898ab8a6db0bfc52a52dfa5be2a029b5cb5916fa12745d853698946127c5a8535b8f7e2b443a1935a96cb2d742898b64a60b128498253678a1a14244dc53659dda)))) (q (q (q (ReplayFast.packedGroup 6 0x215c3e4816d07b644fc0128d830bc5288e57f8fc126c2288c8cd87c8944702a49a84a179dea082467f48b38a8a418a42bc4fd26721f2489f92d88f8f1f1c99f47c982da43ba3d8c50d0f611ebe2578ac487df17349ce85e2828f0fbc0a38487271e14da1f7c14707de2bf43ccd2d115e1150e30d902a87df0fbc0a38487271e150c21f90ff0f32059c26d4799a71e482a377d2d71481150e5b8814687df0fbc2a08f7d0ac50fbe79781471efa4e1c78a90ef0b7217745898fb8828f163c0a34233a39e33048e98c7e828f150c797814704664e3c3d782ef0f320d7c1f78a4d13ba2d6437781cd0ac2335a3ccc43f0c261f2499b43ef8a863cbc0a385410f32158c78e835d07dd1e661ba83ef87421e642db86430f461ccc57d8ac51316186c0e68dbf21ba0fbc56f479985de3f7a2a1c1471e5e4da43cc8b7d0a8628023ccd37d0a8222cc7cc8f1d221e1e645968a4d13ba2d645da828110ae3ca2459c56321261e645968a4d13ba2d645da8281039a3b2442bc38f17311e663cc854395a6262c2db84f30a851e665128a4b142e13cc800879d0e863f1451841478f3208cc3099337271e3cbc3d7843f028e0d7c3e4c47102ce1b5a0a3c7991e5e4e3c11987af028e1f244ff928f0a8241842d68f1d221e2acc57c8ac313120a0456e838f0ac2177c79447c98a82158c1ba89ff07422be45618989039a1f2456e43ef87de3e1a0a3c7991e5e4e3c11987af0a82051c2b187a9251e4e7a0a3cf2f04664d4c3cc938f0f5e215c2a0837b11663c7483083dd0b5a173429c8433015a051c36b48b38f320dd479780a51446186432083a10f461ccc52181cd130e25ec2db8e0b116625fa521c61924020bbc66b812d1d0122ce7c3838f07de22ca511c6190c821e8c39989fd12a227c44fa838f00be0efa459c2ef1afd1f261c782ef1da51ebe2a08f7d0ac63c5487787a98bba14e23ccc5410f5e158c0e38f2f0f324dcc3d489f306ca27c23ccc7990f9227fa3ccc7990f531ea49c5903d0f4e1c743d186df0c32480467d828120aa04b410a47af86be3cbc9b48f991cde1ebc45987c98c9e2b444c485b709e607343c987c91ed522ce5118963142a0bbc02f80f518fd1ebe87687a70e3a1e643d4938b19f60a0482a81cd1b9604b466a47a9a71613cc5534799a1da1e743a189f309e6114421c89f48467163c1194543839a4372119c5430a8208cc78c8562846708cc2a1835f0f322bf43d48af10f5e190c3ce87390b6e13bc45983f28f5329345218a4b142e190c3d1873320351e66797823306be1ea45cf8217230245943cc8a4ca2cb190c3cf926722c946063288ae8a2cb1e8c3998a431496285c80dcb01146111061ba844108e108ce2c782329d9713bc2748ae08fd7171c2d647af87ae1faa119c5410a864e3c8b282331e5e2acc3d790ef1e3a177c2ee8aef1d9627fa7dccab315de3b2c9a3901a8f5f0d7c1eb89ff15de193c56184250b6e13bc3d74ecb958626242128eca846708cc7dc4cb3836a32ca7dcc5410ac6150c78cd38f1f7108ce9c785431e3246049448233213d4a26797938f0a864d4c78c918106f64aa41ee843f00e6150405282330b5a177c2ee85cd2722136a119c21704664a240e68982846743b43ce86e72512260c2db8232a51316dc94452a9a71a3c528c0c35f1e5e4e3c2a18f1921da1e743cf864f23020f5c3f592a924cf16dc3c951818e722ab455284ef25a53c662a08f1922cb158c7dcd1651efb1ea489f937e9e330d7c9bc90ec9e2b4e1c98d4ec19e2a46047604e6f8a823df47dc4543a6d2150479780a50a863e649be93a30bba12e417793748a874da42c785410a863cbc7dc8e6f00264df49cc85a926d612e41778f191636258a7bec563008a39ba7b1c073267539be933924893bf0bfc4ef4e19a42a0f0a67dc4f312f9150e2a18027002a0d740ee8fb88a874e3c30985430cc239bc7dc45438c861e8c399854126d23df42a18cfb1f324e8c2ee8f6299f73cbc2c785410ac649241af801327324dac70c82ef1635150e7be858f221e3cbc321879b1f2a15049b480a50c32150c0e38f99274616e42ee86bb0cd20be467d9340a7474e640da85ac8a87150c03985410ac64924009800d008a4e642ee85cd02de4e460a39390a743010c0bb5341955a14345544f7da6d23fba7bdcf7b0cca3df20a4c14926814e160559384a73f41842d6539d84d609c42d653698a824da47dc835d0bbe49242d6939b80264e561358224a71f140c27e8f2f271e4dfc9ca53998bc616b421a809704494e5e1768f3aa60302549805395a6fa150c7dc53939db236041178f24a72303240565021814e40829c7d369270d4e3683087a8a71716dc70553898bbe43ba9c3c5410ac6177c87785ad069e09ac1f0938581320a62797c61305e64cdc179861321760bcc3098f2f0cc14dfe78e854326fb172c9bdcfef21dd3cbe27e82f3014a184c797829323ea094419d854105d60b1415d830d0c1e4dec2e585dd019244bc00b801b08914dee86d90ef082a0d6a797cb711e5d4dd66c08f5707da3d1283fc097015641fa9b4d13f26b7150499ec5df0b5943360c881529e5f3cbc86691331e5e433427e80a502de054c0c784c301a1433601190cc9e5f0bcc3098f2f0cc14cee1a78028a6370d3c96ccfef07c14a2e9458abd09462b2a945c49f2709499e1a785629f73) (ReplayFast.packedGroup 6 0x1dbc0d2852f01860cb2085c87705fe20ea02cc02d0c76014c02c82e916c9016602c80a1005a18ec02a80170f760be496d40598c7600b402c810b05d220e402c810b0c2e03a485a883a821718d44514059805a205430b805700aa014c02c86370c6a22e443d87d1034600dc70e8e8f1d5e333c82e810b0722048c10580bb0cee4af2040c1a31d410166016863b05d2014c5b2402d810221cc0f987cf02720204016881500b218ec192861700920ad43e688990a16139426086410f761aec3d282690ede14ac29481970342101c04786ab0e1e1cb41c982b106090e4e1d386390aca0e6417591c6856b18ec19286171f261eec35d879b04d21d341c98637056a3f4434442b580a60ad441f43939f261e943b790030f761aec134863b064a185c2fd863905621a241c987f28d133e4c3d2876f20061e6c3a6843d0d12120c08586b883e71f3c0f9450b80ae01547898f830f7e227c31b883b0a161eea3e7c0590e5312b440a4139902a016425681388a1701540298f130566397215ac2eb22f904e60f980a109f604e42fd8fde83e700b402c863b00a6005c0068103097a397469381231c1104e602c863b005a181426d84fb09fa04e400b800d020a1fa425e8e08821b13bc3c3408180b220540f9802d0bf61814040810d09fa1f3a086c0810c0a02840498017001a052c26d865f09f6020c30b8813053a47fc8b481c70faa07341a8882501ee1f6a040c6350126003408682f105e6020441786170c821e943b7850b0a56028400b81530f361d3414e9169056a0be439487f30fda10f47e9472980aa014c0ab815d0fe1142e27284f10fe50ad614e86170c821e6c38182b70f3a1be481b410d8c2e18cc31a86410f4a1dbc3cd810d05f219b4277852b105e1c0c14e82b5056e219c093834980ae34842b68d28821b043433a41f38c6620542498349113d04362ef833a805b205402c802d03e60432242c0f70ff50d2601b887d0c2e1674408889d03a24aea0f9c6350c2e07cc1a4811110250d2641d87ed053a0d220f9c63505e607cc242883b0a0e20fa242c11110a507ce2fd91c2821b07cc0864349895a36fa0f9c349102900b640a802d03e60d26286887283e700b4086c85d114500b602c86170c6618d4016883b053a475c85482b8805b18d43198663102a016430b84930a1e141c285802d108222a414e88191b7a1e743cd86f90e060ae40868439110e224a086c325021a09943a68037090a1a141a483970e521c3c183410d84ca014c5dd82a9060e08240d5924f0e1900b640a850f00b2124c33183250c2e014c08686410f361e94381874d0ede12141c78813053a0ae46de856b03e207cc9168655177645a4183802d0e1a1a4c030812d017a14c2409c635105d043640a85070c6a18cc02b805500a610e423d8e2d1026221c086481380ae014c02a8e2d0c6a20fc0f88812910f17ec30288868f7f15b435d466780a60acc721405980b2164c3338635108622847cc889500a6005c0068103097a044407a8d9c8ccf205402c85931176406c44a84ed11423e6402b805500a6225c7898e5d1f06199c3df874318bd199e30b8fe70cce0acc2b688430c6e22da44bc059097a164e40a8017001a33bc2c9888d8c92040c41c488b902a22ac28685091131207601b81ee8b2718b43188fbd0c5e015400b800d0b2622348eb8103094203d46ed459380aa014c2868593112e22e4804881c80b3205402b805500a600dc02c8cef0c5a18c43178fbd03de12d4445850d0b2622e440e81f1115e38ba445c5fb0c0a228c2848899110f13ec3e7d00109b5164e02b80550a1a11fc23b88b9103a07c478641ef90fa1434445405980aa014c45088b500b222b47144059916a206c01b888700a6003400c8059193a38dc10488431c4607c40f18593116d016645087cf102a015c02481110216043c4218637236a22dc80d81eb03de342c02c8f50916b206c01b888711421f3c40a80570092003400c8e5f0b2e167445b88b503c6074475c81f103d607bc42186352036042c0878ee500b2338275cc05700aa3ae423f8ebc8727140c7e7405987220e4c02d80589cbf0bac71bc81500ae015402986370c6a22dc80d8e31195639642b6820b1cbe177c71b47ff902a014c00b800d0ffe03f40cd80ef1b11406e45d850d114140060508fdf802e1984179814a9f7b20ec2868844916313d422c48ad80ae015477c847f1e011a3e672856d1a0519de01786770d1d22061e98470902b205445688b1006e168444048af88ea38b2456c0371102167445788ac9f73172487748af9f7222bc29f861b0b6642127dcc0370b2e220201dc03b0ac53e6609c8895091222c236cc58b26d507d60d586d903e935360c28d4c829313f40a44f7d8c9e46027b5c4fb22290f3e1e791468f8714a43e18fe685170a4414580ac9e5f13e429c4f29808a3f0407f4f19897e30f278ac4b10a6d3a0627992ee9cdf01141bf4dbf81de45a22e8c5d121c5360e1898311015933ee0cf84f10a552ed66f78d09024639025cfc5090f152e5603e8fbc96fb16b4650858c94970b143074a43825a048464d487f893612bc43f4a318c322e52511c2f32185215e20a84348f93455496f414789de3652052c14705ea02941edc503241502960a382f50c260294330416d82ee05d406c9132814b3cbc0a380a509fa140451185412672)) (q (ReplayFast.packedGroup 6 0x89c3f982cf1b5a09941318da51942369a167c1931f76046416182cf05960b4c0088025270615741c0417d830205f46cf4309999202cc093819100960c940a784d9069e08bc6b08d8f1b16083435387db06110cbe0c88cc9009602cc03281271b3e053c26284d90a321d8c117808f1b1e0964184c25f1b1a16a46d0406f90260c24037815902ba1854198832f10211106262814c865f0cbc644433189fe14da184c4ff10690a1e0e08fcc845f0cc4330406f902601bc089c5e1067901be27f8615215e13fc29b86151026207423383a7073a20fc0aa815d064a33241d3839d08ce116c259851f0c2a01bc1178113108508be17585a3057a0b242bd860e82272104182830904ba01440bf80b300ca1dc408986ed18e2017c34c411380a205fc0478763024e323463c847f0566146408984c520bd01be664806f074e0e7401b84ff0c2a11041bd85610aba177417593770c1e0b24421817f108201441848305016601946ef8287045e362c0938c76908732040938d928613103c1848c8c9083365c642483f82b20574059807500ca36d46398d691b5e0604207804b00be20fc3b886ed215e1a646d4483f84ba42bc6d448378702009407e481d89fe207441ac4670a6d207627f8615103a1fdc2588fb700ee27c2414d0d5104b187c30e8a6a903b13fc22d8536902b12cc29b481389fe14e23f8c0110fe120461198cc91b550c161828a4318f91ffe03b89608fe7361c0938c728fe300941c047ed804e00949b147dd824234e23edc06904b208a480c47d5a2de47ca3e8c2f526ad1f3e4a181a3121d1f3647888cd03e2250a139c1bb04e607f23e5c3490406038c053811e8f7f080c053811c8f77106c1aa83a48f67068c0cd890c8f170e248ac85628e5f104c20385288e53104c2e2470f809a013c15c470d89f2136a383c27b04051b3607a91c48d731ae42f387b28d733e7c31f428581760a1403046a58a0e4402345c68b10311a2625692008d0b13fc78a46779f1a11aa28ac515011d19ae7f785cb0b55199e2e585ac8c93197c2364625861a0cf22c9c3df09b1159e27b8e688a470bc4835450b89ee37e223ec0471ec511de12d882887271894383878a8723012c3524349837a0802183c40f2351033e067817b0281070e11281c30b550c1609681271b1d0ade2a085ac834b17242d641a189f61b32085c7430e5d00b6016885281030c3c1754049824e3892016c059005a205402b80530092042c0d08cef0cde069467788150102149408880530bba396a0d0c8150092125408881a083e73bfc1598f3a8343042c02482b100a60bac720410b809201640858111005a19cc17c862b006e0a7415b87050df2212c25a884f0ff504e68b58ca6821701643318049097a042c09c81110ffe065e28186151f9d04e6024829d00b20444243802d21b236f2085c111090e0ac401b881500aa014c17488391c26327471480e908ce0a740d18197034238ec43c80311f2636f43ce82650df20c1c156870d04124232024c05903e62054085804900b204e4182847f20a24702182c04900b204e402990511c2504e609c81f3a2ce20ba09cc815092a0204085c1a3108d020602b80531c3611fc7564049902a014c24a808100924762040ccef00b212f44368615102a125440c861d0f4a1dbc801810b0fba140c7e78cef102a0ba4040883482171e7437c8815006e015c02a9167060a03a423388470f96068c09c82ab055e41746678e8f1d5e3aa414f820d068619da02cc349005a01640f988530216121c40a88190f363e5431d805700aa014c17588730a1a19ac35d82f90b720b84305858d10cd0d26016805903e6214c08588150c760bac439848710321e6c7ca879d0df2187402b805500a6193c286866b0d760be42dc82e105360e442b683491cb2048c155439180ae01540298f0f1c62159c23e86848217121c40a88190f363e541c8810b10e50e46243881510e620643cd8f95006e015c02a80530a1a19ac7a88f0105f21efc16b88410b2e20da085c0550a1a042c33542b5802e003425a810283e707cc02c8815056a406c182c05323920c146e34309824e367a182c123025a387215ac64b107107ce02c8815002e003408181f3203612d440e41f399de21b20f7c6230e0e19aa02cc05910e5069623b84750a46385a085c6671e01016642e885323b2014c0d28049a3be3972016c815005a012424381ef0c7633bc316863100b2222c7de81f321fe03a424a88a302164c3a0f9c59303df012439480491142069624a8814809300b402481a519de016440a81a305de3a820d2c02d0092016440a80a301420694450862d0c620c847de88a305fe00dc0f781f30c8e3cea0f9c017001a12d444641a583e6012440a901b0c6a00b431988b705ce210c05180a100ae015402982b51c7a3be4159831903490ad602a805308fe489c71441f3805a012402c8631102a1434316884500a6068c0888e130c92386a02cc81510f233bc316887b0a1a21da024c02d009221dc016804900b2205431d86170a1a21ec31a883505d20a749648838809301240d188148093016440a84ef0c2e205432087a50ede14c430b86410f4e1c7419582f92092185c32087a70e3a0cac196825d031a101406180490f96023c38781f3236621ca0f9c25d031a217418441a580ae014c71c847f1e6d04e63d3871d0f4a) (ReplayFast.packedGroup 6 0x1a769078d008d371a6c75f825d1d851a6e12c82631d8d06fe01381bf20c60e122c5c41f0db2162c01383a48163221c308829305de02c2349c89318a102c605885858cb60e662f08538816302c4647861505264c1c5d48873187a184430a84bc81631a6c05e80b10cba302401786110c2a0a4c11382ef17ba1b3c03c869d0e4e1a4c03082091836177c64f8585187e15942cb8c39080e32bc1cc849b1e311b3e308815519211a6e308829305de30ea058cc090c26184430a8227074e17842ef85a30aca32dc5f08c55016230942c28c4b075a311a058c0b1074e00bc3098615041206ac8d386d50d361b3c03c81d702aa03bc1b3837d02022fb265bc611074e185414983bb05de3c625eec61105de2f72604cc09047217f499e4c09852618446044c8f8c220a4c1778887191e035c5f98cb5824e2ff261dc5e11875323e44382930c22323a657c6130c222d4c0e889a6975318441778bea910f0a4c64c48778c2618444438877091a2ea40e889ce910f184c30886150912124c4434cab883e0e92651c48d167d327e8ad915904a5311e1be8c46993318441778bc8992318540808c8f85de2ff40968bea990f03d4493499585fe2962461c9950346066c4614995932a06644664c8581ca052a640c2ff14a131ee9408996846b16dc11a4481887a1202639c64f1589200600980270705114e21c848d08a50e76400839c986313fc25890f4977701b403890a2948712c43fb4a3d80ee0ff24f5ce97024e38e2494c1231bcd1fd63fa8da2921f358c730815b1b6d24360ad8d64865f357419748bb89e235ba04ec09d0136060c18c48b980e601c42d842ada4460ab245bc1d1204e40f245ac5c924060692457c027004a0a92456c503173922ae32b87da915322a457084f111fd22a627584e51201228e27784f7120122860388073213d227e1bd8e8a913b03140414899853e03b41554389a2b60e242d6489789e21e1a123c613048d224e1d88c4c911b16cc35c488b817a02ec618488796ee07444da487d8c3e40ac929487ba56a4a7451e4247848e077a43cc5f5055121de309861516de07444d74873826204bc5df486da08648e2433c5b51029217629f862890a714fc8af484f81ea24a21c9c2ff072521162a385ac908701f412a48418c2a20fe17a90ba906b0c5c08c481d85b20b740c99383023120560e986b8902333741d98ee08fe7004c84b47eb807a00a407c80888fb7074435c4761870a12c41c046f38c3216d48f346ed8c2a13ec33046d78a12481a365c62320723f9a0a6c4f90a020532364c65f04a119de28186768d8f27ec0e889508d8b0114235451d9f8610e47ed43058a8e1faa167c51d059e0c12353c0d901ba136a33ec50308e115ee2e390c48a3b0574182451982ba055c6ab440b8c0a4dc2000c4110001102620b83a287d3360c339432f865e34fa1e7c3091a650e766a28db302b23712197cdc102b236ba184cda502b236e2182cd6702ae3562167c15b1cc908660e881cd13d5069e1058e2e82fb069c36586f282f7475409981271c81044e0898133024e38d2089c17b193501260898133009105ee0948cfc8227337c0948c948213080c0ff82c90379033e06d80fc806713fc41a803281670bcc0ba406f83820892019c4ff0a6e116c2588113016601bc03a8a230066147c192812102fa06ec03284ff0c2a14e41ce817b1956328c119818100a2103c0d386c70d8a1ad434d87610ee201e40678c910212086464f825d215e0c1210cc19101cd042611381811f4e42bc2628a430a3609741158663193e326481a82c5050d033e655813d019e0f3c084417b896213fc29c839d08b6044c059806f0a3e0c940dd8cc9079e08640bd81a70d8e1ad4844421981663324089817d006601bc03283250a3e32e465a8cb7030201441a381a70d921b1c362869b22a201e412b822701d619f40d48219044a32ba0ddc4ff102905f6096811389fe14e403780751446044c27f8537096223e2089c421016601d4511806f064a0d7c27f851f0c2a06ec6648331090e12cc22d82cf02fa069c08986c518e232343b0840f08fe14744998619244a1902089c2cf0056014466480b300ca0c940d386c70d8a1a6c03c82270226049c6cf840f065e0fa43b8411380a233240598065071a0c243b883e908fe044c6fb43e98226364a167ccc9074e0e7442041bb874e0e740598075144601bc19284ff0a3e185428c817b034e1b1c362869b0ec206ec642802b00f216dc29b86d71c06121c2598fa71bfa102c1f441bb864a02cc037851f0c2a14640bd81a70d8e1ad40dd86d7191a3e9c64384c7028506ee0dd8325016601bc28f861509fe14640bd81a70d8a1d84363869b0d6a0e9c03a8a2300560ecc03c85370dae12cc7d3909d059e16dc0bd8d9f1b32103c1f441bb80de185428c8051064a02cc037851f02f6069c363869b0d8a01d4511806509fe185429b86d7090e12cc7d381bb191a37dc702802b081201e43b88227022506ee0288325016605ec0d386c500ca103c3b882570af63204132826904c631e46478c7b037623da2bdcfa7064a02cc0bd81a70d8a1d84363869b005601e411385b7022637d41f4c4c707d224f4705851a822709741328263022642bc6eb8ca11bc114661d3839d01660194192851f18e636bc025802b1b6a060420781a70d8e1b1434d877100f2))) (q (q (ReplayFast.packedGroup 6 0xd944d246d586da455a369c0ef190d1b4627a8e548d4310541f045ed8f2617b42a9469985e21bb234ac03d1f1104d6077813526161fea2e7c3590741161e28491208aef16dc2d98a348a3716dc51c440d8b62100620e919a87ff2e145d843a583a20e9415743d987b20ffc65f82091d0d0ffe106820719790f6673f8cbb041639f21e2c5cd0e250d165c383450c2e19ba1d2cd4b0aad0d1e32181350d621e921a2cb870c3a186c2e78b828633009400a80fc85bf03d4077892085b70b7c16984a7095a2d72169c2df17160b7c2508b6085831bc45da42838c0a183416d4271a6d616b2137c293066d09ae5f683b71a3d095e0bd8bdc843b0a746df41fd8b6e01dc27b8f9a83f307444c141d78df64b120dec08502dd067621c836d09e611420bfc60b0c060b620a0c1010465037e179833a815f01047b1401d803a34a2047c57f228100be10481ab005e30e40eb86d10d2902360de81fe803b0074200405b80be085200ecd29003a016c6a4827b1a66023413b8d3504e234dc141907b05620b02046c01d00b6352413d8d3304ee34d40d78257015e1b5202dc08f003a037c696806701c6038412b8bd7011a34dc136814100b605fc2bc8d3e82ff34cc02784110d463374667405b82821b5400e808d1a6e09b4699804f01be34b41358d35035e023c0338257081a1a8c0bf8d3f0072016c62d417f803a02ac01283a4828300740468d3704d634d41368d33035e095c057c6d3043902360468d331a720b1c160408d8506009404684070822350c3508d3e811b013c6ab808f003a037c696806701c6038412b802520761bd480e808d1a761a64697408d815609d469a81af0072023469f408f81be0674696408d97ae023200ec0e301c200945eb8141003a34fc046c579074900760478d4902fe007400b83c5028202b4057808d1a7607f469980df1a5a095c2b68411033a019c0fc82b11f75023e01280df01c2038c0a0801d002e0f140568bd703fa34cc2bb8319015e023469d804f1a5a019c12b80cb04de183c6a38187011e1adc67985a51a8109be33682d3064505fe0fe8d33011a34ec62d820b1a7209bc69b414182fe05020cec1871a8d05fe66e8d4319c234ba0a0c08d1a76050469c82c302fd05061ff81fd1a66013c06f8d2d00ce095c81d86ab0eca1cdc0a08d49033a106c69f856d0b7d067606f8d2d00ce095c1ff81fd1a66013c3558737028235041ff806704ae013c355873721de06742638d46833b0ffc012801107b20d1c1a28d3f1a7a0f1c1c0414187fe107c20e8d3f1a8e3504263834707b1023604680e301c22f5c2bb808d0282037c69681fd1a66009418c819d0d6e032c6a3851b19e6350228dcd2d009e16a43718d348633351c2078cab1a7d067601280e101c6023406f8d2d030a019c12b81fd1a66013c0a0808f1a8e2f5c202840f1a7e161c623919c8283005c00e83c5015e337405684191a85023606f8d2d030a07f469982570196005c00e83c51a920c640578cdd015a350c20b8d3f1a8e15b4332808d0f121ca2046ccdd1a86351c20a8d41098e023435b87630282146c0ce8d2e8633352418c80df1a5a019c12b818503fa34cc027840d20761d940128d470f4215b469f87bb07421a846a083c72276350a3d0c66504ae1ca2206c411081a323a18cc3c5063218dc08e431981c603845eb85470c1d07f661281fc85830f1408e41fd804607f212bc31904ae008c0fe83190f42352413482c08f430c6412b802311ed0c66699825b1a6e0f1400e82570fba316c1328d3b002e34bc05682611a6a099c6a4802317ae3f34148831921d60a8c3d080e319dd1f7669982611a6a096c69b82651a76099c6a48257078a2f5c62a8323063e0a8c69783330b4e4e0c16987dd1a55315613385d91a911e8633685a70c1d1a861e5909a880304641e2cc5b080235846a18c551a7e02a41dd83b7078a3512200cd611a861a8462a84008d43316c69786a100ce34b40c78cee8d4332e469987a11a9232dc3d08d491ac2350c66e8c91197234cc0bc86a1041632ba66ec0c11a5d324662d856518aa34fc6b08d43015232441cf910f069a44f46a04c9199ba31541e68d3e98ab35846a18cb91a66013c0bc8c911a56064c0c78d3b1a5a351c697826500ce030462d83b118a9358e1d490a09ac3316c3d085dd1a910f161e28d3c9abb0f242044d57817e34ba65ccd29014e32e469c42c1858234ea694cd2f18b633be0938d2a99c302fc2f08d368f431e8466ecd45026634ba3d0cd2f014e049c6958d390f4232e469947a1815233740938d2b017205e402581931a7609a40c78d2d00ce40ec3b28d470cca1ca42b2856d0f4234fa66ec4131a8d32e61638cb8999f17846a14cb983fa008c08d4cb784b632be2ef8d36993f03849c04c919a5e049c62d4c8f9a821eec69f4c55880a3eaa623c3cb1a8530fe0348263205d100620084071a7e35046a4857f0f7530ee1a9912a987302f40304c25858e34e2160c2c11a710a0e1058c5a82ff05e408e417d85060c9c0bf817c98130bd47e645778afa15da5f6cbed1a320ec47bb4bed87520eb46914be1894e12b45b74887a47249bc44342cf859e45d252ecab105fe2972500c9ef13bf277c5004bdd9d3e33040958e12975346b457e48939f1e2a82443c53f0ae921ce09581310266362236cc0ef01ea236a367c4fd26bd) (ReplayFast.packedGroup 6 0x15e088829d0e9d014e02b905100a5028e27c8660814313ec87d40538142014c40d812519be20bc0518cfc824b049440d820b01463782092c05323b5028600c80a1001a078c0a6805680a7028402b8053003204a40d38d63024904a6051881b00aa014c089c3d9022604cc0948049040e325a0d3d0c9029b167c17740a3805a02842f0859d0d0a4cba050c02d006e211c0508093002e003405181a7016217841cd87e50a7a066427f814d010603fc092839c834f069c64c80a3073620ea0d3c0a31036015c00b8299034e048c4118de11bca41b43e882ee9047028c40d8055002e20bc1058ebb184e376c92e933720d9069e02a8053034e38d214cc81b0532082c8f84299825604cc0298e108147206c42380a30126014c14c88230502044c65f8e1102563a526f0c81b00aa37840958ecd04123bca6f0c05500a638846a4c2091c4d225626283e091070664748481b9106225440d412580a621cc649812518e922562d0936e9077211c0298017001a20ea442c29d24c5220e82d80569077394c07e80ef1a920342417c055041a081c67648198ca24cb2406c49310311a2e29f83a482f7123434584f51bc101662d9885280af014c00b800d00ae112c406405780a6005c006880d00ae01649a9884700a6221416080e902f6187c926417b80a60b04074817b00aa005c41d82ab105e0a6c41a483b80aa014c38086f90f4e1c5c7c9832b10760be416b4057a6a6015c44a8883110b12c4016488380a6095a02cd35300a637f412b84b100b107ce0f98e40901b040c11942b588ce4d8202bc055006e0ad44068057001a00642ca859b110a078c4418e0503a2177c6fb48399bea3b4a15ace03268a3eb415a88389c07211c05180a10b42380c1908e170b2a387417f91b69c3b00dc02a8885223e203270bc5a12485384e317864c9c0b01549a64e03805a3eb42598dfda39a20e26fbced31d6e37d62b68edc8bab151c2ea914e9bc312347e14ddf841a33b26e1c61b0c3e25d26b8c5ab0b6209dc0374d6da4420aac2f885f7217d355632b8e4c921f140c23947b58f6a0ae23fac90f0fe9056e6aa815b02b2370a6aac01d02ae35b24a3c937125e144c4a3490f921e05740ab8d54889313e427f8448845308a46b84d4d8cde0c8a69fc61d1a7d1c2e25886b589fe11ca0c2c1851a9a1c2c35a81429b8f183c222c447088a00a224fc48d093e26ea6e2c03f03c5370627792929b7b10cc2f142618c9e2bf210dc4c1254506be0d78261043536e62a682210b5924a64948cfe990b13d407b8d90832306446424477876211da472c8e5120d36de93e8baa9b6b14242838b449b67128c24f8a0e9b5f13dc27989129b5b13cc91e4a4ba6ee292a6d5c193067240826d4c16f02ee13f4866425980d209648174da7962612545a74da5a4420aaa6d1c4f306da48ec1244b4396262d0c2558b8a877b16cc2db8a468217122c7e2810b0779368617a89049b3f0c142bd823b25b1366629f91129b2f17243374d938b9249826c7c4ab255536362d98554990332045624d8b8e2e43647f64d89a1b2463a6c3c0ef11f135be1af8afe9ad3427c15b8d67883a0f826b2c20b0da9358e439812f18e304a463844178cbe105c29a4d6183fe456c136824e9aaf16cc3d04d49833221cc63a4105804a00540824d47868a3cb26a2c28d0bc5213e077884e910f186c4434d438fb6262a6a0c0ef01ea23ea131c26504c63baa13dc9090346245a102cf8b040a09ec15b422b8456137a69fc61f0c322a3a69ecb851749316e2d98c5a9a77188c9384b9585e62e5269cc4f521bd34de27890d0990f13fc6434cb98bfa32e269ac4031ac505c61498170860f11d41834a318cc628c23e3c63b0f8d34ce27d90e69a5f031c8654d2d89ea48da695c6231fa131ae2da8c6a8dd316d43744d2986224bfa68ec50323dd2d2e91f9228863b049418e47c78c321f1a1a8c2f106a1123e597848e8a930a842a44b4789ea491a1a6c34d06ae11c259dcb3b169614345a34c6d8b5616c420f8c6c8d93077c0f181b50d91345e0218ff099e703f408080451ed50d66012811b059a0b541ac4189809a062481d4cef85ea4e52670c041069e0e0205ac0b524a12fb60c8912e8b87063433285c284d709ac5f683b3075e0eac68b426b84d633841dc83b51a3933867b683bb1a2909ae1358f6e99bb47ec7a64ccf89fe12cc29a4cb98c06182c2e74cb784f2080a657c4ad1f42400a648d31116011f0e28687c2868f04441a34819a07e206237dc2930df60d42647cbcd24fe4152004c1a309420022643c4b308d9318e8ca901f08d9316e27990fc98ab192c8fa4c478a7e16cc7d99112987313d40788c6308a5309630a911897bb14fc2b8426b84d63dfa137c2f104dd22c607b88b093d727ac67f4bd79d4639140938d0c81cf039c26e4bb5a1560fa241ac63505b220d416e4b5d897a10bc25f48978b6e225a597c4af0936129c5974b31a60a4c0c598849916b92e1e2338fbe970722bc1ac4135822204d24d2c04508ce3f0408148f79d1238a40938ce490f314fc12447dd8dba08423d0c1d10aab1e5c32c877b0e0215523c4c5b503a61ddc37c855590f21552344c6190d111d8e27691308e6f12a487647298fb625ea389c49310311bee0ef906703c51bc62c485b08dc71604383422b89b2054203ac07504563b0236ad1570daa)) (q (ReplayFast.packedGroup 6 0x246630c84e50a123f2a484c4f524f522ae24d84ad1719222612e901690ff13d4273893890970f7426c482581ae0e723bcc30d0159164e14e903087fb2b0c1fe859314a21de4425882521da1e6c7ca879d035a2afc43f8abd02564a144f8869915762e7c441c2f90a4521fe43f86991b0521fe27f90ed0f3a18540d68dcb250a3edc4f8484b8ef20ff4425883b157e21fc55b484b87fa29443bc884b21da1e7437c8485156d212e30f8913103624623bcca5107fa1de22c9c3fd0e5220a42c98a510ef22424528884b090e0cc23bcc72916aa247c30f81ad0b6613dc822459387fa1de42c988830b6636bc734488399462cca43fc4f52461164e3bc87290b262ce23bcc3fd14a21ca4414877910972a948ee88f88ef3247c4418b0487fb22ac0cb83fc88b3140c22c43fd87fa4a2c45583fd109621fc55f8abd11120be43bc48898a46360a43fc72916aa4b848ff81d11351212e1fe88ab0e5206b453a8a6f14d24d2c53690ed09da1e7442582f9250a148c4f0484b8e5221fc53a43fd91560bcc28083fd08b3185433043fd9156222455f8ab71096140417990ed0f3a1ce43a19185084216cc1b684f307fa4c7c22c4917967614242898b3c91572944455888892132af43bcc779157122ae55288251f1e1e6c3818ab902223cca444c729158921fe536877914d507be08881ee9097121c879928a9077345c489482999022a92411c84b21892056171830f17ee1ee62ef833c8e53364c5618709957e16cc3948abe89a346242d1427b84f613dc5618abf04f62a942d9870882c305842684709835a06643c387b90f3a0be47c992390e122d0213dc27b102a04ac40a827b104620a441d84ef169d20ee42081dd098227c455e8ab903a6139430e9201252a2aea414c81504f613bc5a6481584f6205448e88ab1231205655f8ac3104618541cd881513e1209624d8ab8902b195c40a427b904a20a448e89091bae09ec48b883b0c6a0ba42608e9e907743646b54829904621044148abf0b6a27c2414c82903ba208c42081ad107619643c387010f3a3e3c92b8a14907706b489c8b529053208c4208829157e16d450189e1142a283c2e4867105f235aa414c1dd1b3520960d68829056221fc48e8919122a209441d487f9046284443f85b31b3521fe30a839b10fe126c561487f835a441c5054829835a20a448e8919122a187441dc49b243920a650885b3107629cc535849b105120ee6cd883b10fe2222508c8230c2a0e6c6d38a110b6e2cfa414c1ad105229ca6cdc1ad1586366c55c4b3f835a2d4c6cd8b3e826b066c24a8134915722ac462485d887a21726ebc91d095a245a353c6a719e5372e47c84eb157504ae27b84ef122d01260248dcb1d0a04ac7064dcb809232ea19fce331c46083464e409d861e027464f408181be020419f4dc782a602ca6d3cb5309362cfa02bc62b00ad360e528926513e1358e94f8493141534ce9518d329a3b44a40b94d17923a123448a40c5818a021a006c00d1b8d1116006844499fb003468b4a4b801a292a636c00d18d92fb60068bec976b00345da46f1801a1bc21e2c00d078932fe006902c815f00340574c3b801a30ea23ec00d08f90fa600683e88fd700343f54677801a19da145c00d0515327e0068d828ba300342e84c99801a3d8a1f2c00d07c93216006937698fb003468e4c73801a44ba5e1c00d20f102b600680ac805300340144b7d801a3e325a5c19f0d492cde2da8b36968b13cc93d4b439c96317a59bc1d31909212e7d7858c905f0bcc27e882f0cc1211e2e490490cde1814301863509b6449c0d2483b801a18d4339831721c920be00691730bfe17ec36790e49057172433783852092181431a81a5224e1c32411cabf156e13cc2d981ad0f4225ea40dcc5b1ff1202e0e8853f053a18a482648058a8e2df23f4c00d06720c4c145833e8fcb030c811474f8c0a42ac1ad46fb85e20cfa32ac0890ff200f423845a581121fe401f8afe8b2712345a24589966e0db45a94525801a11142c98028870b13e4304860309b2169433743479fd20be482442998a8206920f0c00d0b1106761249153033907766d38b42835b06b45618d9318e506b63288abb0be2179431d81dd156e06b455e84ad22d203a426090fe83bb195493d41ad835a2b0c3288abb0caa17c42f2865324f62adc21f8d3315720f5c24d8f9322d21e740748d870e7219f41af83f3084246120d6c651157613e432a85f10a6e12cc55c9263156d05363288fa2806b00d411681ad00f2413c67140ff993e0462049c4ff097d020e24d8346801b003440240559e9e3bfc2b68f5e80a716cc40c403785e60cfa006c037001a212a016c2f12415006e7748d2704123c4a00cc2071785005e6608d0b0a4a341a006c02d00a610bc00b82f1052630940068299169601548c287e8801b014c2ce82f10126003428080830df5005e2ce81dd085e13fc280880b001a006c1c2801903c2005c07f87e91056373c6e883ed0039015602a814d0e9e31e41038c7c8e9f08241068dd683bb1d3c3f2800d002e03f400c81dd00a6167441586850fd22f948578dcc8fcb003400b874f01fa00640ee859d1056053434287e88e9f014c0498017001a1a14081808514450a6602982f1001a00648638660834f129c922414d80aa372463b820b1b9504a66eb8c7d0412372a092c4b71fe5) (ReplayFast.packedGroup 6 0x126c5144489893e273c4e0848913693c562e48541056e43bc78983dd012e0fbc2ce84349e2707ec45982249e23029c11248e79b023bfc6f78e9f1186057447381f10f9d3c3e189814a9a5334a40fd4ea782ee3a9c0b94ebf9906158a13ec6030c0a09f477245899d7e1622333c6671a79053e054814e9e1736dc1a7909e9e131a5429e4f0789862dc40684ef3814243fc1e984c09dd302540a545af802a004c2ed85d9044a0f842d8454b8b5a16bc2a583e099070d4c6414c4789ee311a773c3c50b5938e62d98e389dcb46bc26d4ec787c23aee33a80a90a4d09f613e82750b593ad630e861b171d3a9e0208ec69d2b13cc565415f8332057a746c5b30cb1265657889951559244675d89110346251271cc5b714912e9632786511749330e6668e951d6a3a347568ea719860eb400049119d7624420e2c541038a3aa2124c36d23060922708c6cf015905ee4728a5315be05ec5d4490b9c2238e44854ec3a21e422c2d541c3a21e070c0138ec2882f105c1d14ee189323d3a76ec11b05813b568bf844509b53b1e0bb8085012a054a761c54b1a792b7e56f936d1551246e32792f083fb06b450981fd12352db6327865116d93af62d98ebc9d7f0d9c1b28b769d7b16dc50f4a5395a62a9c17f8a529d77066c0cc8b229cfb182445c8b7c9c730bfc7024dd78c5e13020e1c39f233a443c05581c29a7b28242d54ba38ca22b9a5c2d05917450f7e1ef8dd687ff2e141ff8d3d0a0e2e62494c9291c712dbe1b28b6e99d715842d145e999d639f2107c79d0f461b9c36f820f1d7601dc2f44ebb942607c44f043cf879e47e275cd10f233a43ba63bcc77040e31e21c1c025070536a66d4833a9cb7396c89a8ca89d5f107c33749a98a060df2402c5c7100915162a285628feb269c462856713510f3e3fa8209079d3a467288e909cbb3ebc8a090ee8ccf199c1f04d1b84e61b8c15b4b8b9a3633920eecb8b03b939562578e5c97172c4c5c54d2389fe3eda637cd1918de0fb46914335866a3952673cce90756339a754caff1932427a675cea919d60ee47834ea987760ed46734ea3860a0adc2d14e919e9e48bc6844d1b9df20ec477e4c619a3631846904e8f922e3d720f0c5ad0b5e01cc0f04e8ba08e44b419d4ddf9bbe47a466f820b1d99377e7798ddf1d753a1e66f8ee707623b8a742d21504120edc76f4e7d9cfa33b273fced307623b5a73ecf09076e3c42732ce6519d60ebc6744e6587660eec7854b5196a233b2731cced1e1a0ec47884cf79e463c841d68cf69b6b43041058b519e120eb47864b3b9c1626da48bc917167636d45a84e5d8932270266eccdd1cba3d0c6834b8b895612645c54e519ca2341c1d78d029ca30ecc7284e6188fe3d4a72ace551e89397e02f81369cbb47941d48d009cb302ac8194e559a120eb47a74e5384123bf236ec6dd042939361b2810a9c9742e46664e4389fa482a71fc4f712052c3e30d861d161d38662548b251f923e422f6c63f0f3a1e7c3bb85ec8be7182423744578be6115a129c48d103501c6038806d04a52eee1af8e1890872eec5e18843015900ee32f803a9c77289496289b68c5310f431441918322183a535c59d14d538de37c8e3383a2494a717c0ef1c5e0aba718c6430f4e1c743d186df050241540e68215025a4af2717c20d027536ce47082030e0e41fa6cdc1c710f9347617a920a95f7082c57d4b5584163c7a59cc36908a923c63948b38837b04748949041012a06f2473c8f111cd0d5e1ab846a837f06cc0df41918c0e06422c3c4611b3510363948b5483eb10342d6404f809e07d2272c4e50b0d087630f821c80eb09fc03a41bf802606fa0bec0bf02f91fae03687ea8003099c0004a1da0823472478c1a311e1090e1218db3095228723b3c3651d021d9c5c041918c1a064438640b580ca02d2511caeb09ca2b8a059c501144603640594e2d8236410422187f6966713dc5994e2989ee13a44654e1789e6385a599c4f316652d3620c8d4c95f7096c1424a5da3d62d32486d25314b5146652e8afa879f0f3c28c890d1cc5389e27984e916cd388e2798acc9c3b13cc70e4df78c3637da70ec4f71249385e27b89269c1b13dc7064e1189ee13cc495490b89e6242a2e1c4130b85383627788f09c0b13cc27b88ea935f13cc4d74da5853a03dc1b68da49c07067c82a4dfd89ee23426fbc61d0c3e2a2a5cfcb9f049937d627a80f722d92cf659e90fe832306443394de589de2baa2f7c5ef25c9378637b87031f8d17be2f784509bb73c5c3344dd789f208aa6e5c323067537160e691fe894f187c14e80f5094e45a26dbc2b7213e17641f04daf807e4e822e9c0a701fd0c5618a85d30ce1369e2808fce9b3703749b049af89ee231a24fc49f135d360e2db89649ad70bdc6124d17886610b48594ca381ee2eba138d15b04e12096664882490d707fc9b5886a990306643e74bf7833e2c925d7c5b711b12e7e8478250971b141c5d7426d84da04221f2c49b15b10dce1b983e4821b16cc0864b5380220212141c28301192d366db8b9a96830f8401382248387070c2d74b3f9daa02ca59ec43f09f608ac06c84de966713a44904317862e0c542154b058c2a183a537c615087e183a215c42b086202b250ac4d90cb6183a4d7c9ab092626ba47cc8f9033e2af2508ce3f024e341a501c24d1b8a0942362c6c508d9))))) (q (q (q (q (ReplayFast.packedGroup 6 0x39624384970e0e179430d861f1c1a0392383c63f0f3a1be496292cd1c1a17c4822457d80760b0450087070a8a13bc21286430f461ccc01d82a5058215f486e470785820a9401d83f08db7186c30f8a9887e3190c7fd83f0858300ec16085b7095e358a2a1c543258917be32187a30e66109457f8d1b17750b062db89f1054a190c3d187330b6e15143d2876f0b1e00ec2128b250bde27b446b861b0b4a0b042be920102ba35ca2f7c643054a1e8c399879d0df216dc2a28425007615f492945c586be2c022becaff1a360b041af83c304123bc22a2c03b13f1125e24b84a9035a04ac97589e0892f237c4f484f70c3e493497580e90ca243fc51943f1839a4b1470690dc854b00ec2c78dc31b820a948228aff035a370c31f87a30e6600ec1af897f130e2c044c142e992b2225c46442a580760a94160d3010a822bfc3358fa10bba10d40d082b7012e052c0118224854b00ec15285e30b7245846c192c712fd0a962db895c8307268c4aa8897118900ee27f802f005a00ec27f83988077163c0c184ff0c760bac90585450076158c1008df701d2182458d846b090e18f43ce924112cd060e31d82eb005e184c0c1837b0aba0a9417482c087bf3b64684820d1e490b067168639019e0b02174c4ff0a7210b42198c9f06790a962ae84ff005e18ec17586130306121c7bb8df70c7a1e7437c82a516360ba4728829b055603bc46042e98a7210b42ee8433193e19d2152c3490c72080c38383110ce9090e2a0866b114217246de8c9f209105ee734898a81cb4bac54c84a914e100e68f0892a805f00bc01c8aff04860c6c113835f0a9e18ec07282e71a362cbc1e383d102f6380a072c02f090e00e457f82430636089c2a086130a9e18ec1bb849705ce346c07290ff167a3ebc2c7863914de036c1528db90bba380a072cd1b0c760b9c01c802f15fe090c1bb84970636089c2a0854f0b1e3e847618e02805f18ec121802f00722bfc18d835f1a7e039431e879d0e863e7c4858a531f862b7a102cfc125d20dfc22283de81cb00e469f82050c7615042c7863914de18ec31e879b1f2a346c1738aff06ea1504121889f040a00e445082e91b7200a407281a085d316e42ef8b1b0bdd081601c8aff04863df431d802f06360d7c2a086131a7e08149748fc1054a30e4584857d05ce43bc0bd8b331f4e44246bd8f3907e24352102caff06ea35a42a08243113e18ec01c831b0442081417482e71e763d7456f89950a0e41f2174c8a116fa18ec3fb904105d2095a102c2430c7600bc260824315fe00e469f863b05d218f43cd8f951f42309468d823b1636178c2dc85ee8073167401c41ab8cbe095201cc03911b618ec5128a088073090c31d8039005f089c57f854f074e0f4c1e882e71a3600ba01cd18911b62bfc97482050a823b0c50486630c76172441582e709723b6477f8f4f1ebe3e8c0d584110072099c2b686db0b8900be76c8eff1eae00bc6844a0984862bfc785821f0f9317243e4834f21dd236e46d84fb108d28060d6812b1bf1236e1218aff06ea36dc10f87c98b923b1c87742438b1e090a2f7cddb1315172e46d92c511d5090e57f859d0c760d7c30985cb0bde282451292dd14023efc12187c9039a21f2500c63b135e18fc3ce86f90e86280473487f5094626da512c82b16e128262f78aff11ce22cc2a08fab26362822500c6571d52128c65190f08bdf172c6b5859d1625176e2e48faa8b9718ec173859d15fe0d7c5008f290bb64b7431e879d0f4e1d0c38e85cb1f962cec7e489230bde382c5124b3b935e17bc59d4fcb8c762bfc1738a010b3a3ca42ed92dd0c7a1e743a1835f1f963ef425c8fa29f7b195c7de4fcb8b963f263098fbf85ee028a7decea91f8622c44644ea98b6e255a473c5df1f55172e2a08a0111662bfc7d585cb233634f22edc7f91a3617247d5882b0bb6239a500cd8114013a7e31c8a6e9ae33a7c7d188c294032bfc1ba85411142184c500860d0c0e35c41f080ab013202a40378ee6940318ec7548aff05ce15043098e5114013aa657f85c91f56360617b86ec8bb70f4c25c45af95fe15049748fc11d7e176c2d782251d510fee27b83fa94030c6c57f87f91b023cec500807711c9394622d93489c0733fc77a8f391d9e39440174b738b3a0292584c639190528965848a251256380c5b94fb38a824ba41388f8d097e377a7d5d0ef1f42178c9c2919a9f47342476c8209041a3bfc79285df07113e862ee8fa721dd199e11286669f3f12fc2479396995f14246574f9b8c32193c71f90451f3316dc4fd4f938c32193c8228f898b663e227c7c49525853e369ca935a9f1316dc4af4a17942e3b3a774c025004634f42d686a107de08926a7c0771a9d3afe15b90ef044a02ac8cd449795be125c4144cc3844207d261cc5411d7d26862ee826a8ddf230c661449f893e1bba395c089010e004477441afa0f61cac0d7499f933e23144d08c39134d14f6001853c9eef18242b1845b20c939960f88e6499f3106433a4ce991a601dc4b14b4b8d3e33a41038cf89047151c41148dd91b6237474088d884634c54118495392ba25644a9895b169622f27b7c8e101bd1d4e31587529ec722f4278895c887710ec9934f439f76148a791d19916ed01661b680588ea71d4c97a4f218a46172478cc31106263c5e21590da945301dc517449f895a) (ReplayFast.packedGroup 6 0xb0201dc63b0076090c10287c7007618fc3d1873315fe16741af8ac715962b3c5808ab6840b1f1c01d863f0f3a1d0c4918aff06be0ba201dc0330c762bfc2ce8e5d05de12fc2478f4f1f463424164899f00760ec47d08f5680771f1c31e879d0e86167457f835f007622cc2a082711cba22841028041049e08ec19c84f305d10ce63e3863d0f461ccc5638ab7159e25f41c7869f077d0ba67e182e8849f0adc2ef824e85d3491447e42c9916600cc309863b15fe15041af82ef04e2198427186430f3a1d0c8f081011a824af46ec8c7f041225f201dc0330c7600ec160c59d05de2dc42618d708077167401d42a58e9e16aa10bc0ab201500ee0198aff25d20bdc01d41ed8d3e2d2c66d41c58c7602920bbc50301f605da01ccb530071060e28082f3167d05ee25f853a816717cc2b140398a0202cc6e3403382f62bfc01983771626163c019863b15fe05ec1bb854106f6060c01c81c50526177c2d5919b01523ba426080fd023203420e2caff02f600bc0c1837b06ea15044508613038a330c37d8e7d1496148a0e2c02f0c762bfc8b380390a821f1c0c18fa10bc616e498d85b122b6060c7be817b15fe0ddc019863b0c7a22a4260879d0f36377c7ca8df91306360c69d82e8830718ec57f817b06f610fc27d803900663bcc07e80d909b505ee0bd8033054905ee2ce802f042e163c57f802f0c7600cc26192e90a8209c48b3863b03062bfc1af8f8d1bbe05ea019caff005e00cc0e286131a460ddc6d3933122ce07b427b822b895e126c48a41ed8b6e39a43d741c5806618ec2ce848e806707b401780330c26369c69185a50a82228427f83990cd6189419e830b015a10cc0644033805e459c57f81ed09fe00cc7d08538806700bc2a081ed15fe0dec4508375190a163c3e3863d0f461ccc3ce873906ee184c27f90af1b4e348c1af863b14de0b240e280231a7a0f5c0198538838b00bc2a081ed15fe0dec4508375190a29bc164843f0b1e1f1c31e87a30e661e7439c83770c2613fc8578da71a460d7c31d822b038a0f5c2d485e3006710841608657006637f43fa8f8709ee2322019c65706be0f6401983f685831f1c31e879d0e720d7c16083f500660f644b2807711a90b061af864f07ea00cc1ec88c110ca25420f6c02f03da085e2a08aff0c260d4402091f50a46492415d82c506a507d6187833883db00bc8b386131b4e2bfc1af863b03da05ee4d7864302f61e743a18fbc83db2bfc2ce858f1f6500ee309854101463e3498d8d3c805f00ec57f802f0a0618ec01c83db16e60bd40f6403b95fe085c31d802f007615040fa4217805e13f468e803b8c7600bc01d818283eb07d410f8aff00721f245b9420f8c762dca0fec0f5159100ee017863b00760bcc17a8aff16e620ac2ed41ed908e176a0c1caff00722dcc78a85da8077184c99b4039832e0bcc57f861316e616748e185c91f42436c2d7402f807600e40fe88eb12d638142c792e3116600bc57f859d03061fe453489e30b6e073403b8e6917b62a0c0f6820f14f507f62ce81fd00762cba0fec58f007600e4971863d0f3a1be40178aff030607f410b84f70b9626ba10bc35f0a821ce437c8e691c76172414c85ab07ae0fcc21083ef1e2507f62c7803b00724b8c31e879d0df200bc57f81830ff63aa46e286d8807307f424684a3007229aa0fec03b007238142c788b3040200bc31d8217052649140fe88be842f00ec01c8e050b1e085c2ce914501ee0d944744217842e1e7431e85eb0c3637d447a42178df21d0c4588451117e4be446b40398072195c93d418385e20a4c1a88171043e432c697809522c2372a01cc29d0c3e163c01d88b3040200bc31d803915fe16741af8b710c7a060c6fa879d0e86085a0c1c63b03060a4c25c8dde8307371430f863d0f3a1be424288d90306237a152c63b048716745b8403989e600e2107c29904860a4c9ca40398b1e00ec4598201005e083c2ce8e0b0072187c31e879d0df212143a18613042e371446e82f10526377c6449160842f232474088c48073187c31e879d0df212143a1891f06ca00e2107c63b0946083c2ce883a841f187c915418386ca060a01dc59d007507f61758b1a8307190c3d18733084a017c1e140e58c26336457f403b805e00ec069c63b051100ee0c1803b01a60a9413f858f058212a424980e5175e177c15b821703fa073450541fd841e48e40fe42c1854a163c470818301a600ec36d863f0f3a1be4072854115fe3b0c2f082c10b6e27a2160d2c5141e399451f41838076034c2c78dc30c7e1e744c184a9035a060a069c03b07e2034c4f489e111ae066c70c40d387e2034c152803b0582280424b85448583187c31e879d0df20fc406982a5007600bc2c788e10582125c3fe8bae892f163c470802f0c3e18f43ce86f924a61e8c39984250bde184c57f835f08c617841e190af1ca50b062c78613141e28fc0f8854115fe3b0c2f082c087e3034c01d85b707e1034e152803b1b82163c6e1863d0f3a1e9437c87390ede125c4aa88bd129e257421287fb0a62057457f835f0bbe034c2bec3d721dd125e2c78dc30c7a1e7439c803b1b82125c4b888bf12d216dc2128d6f1479125e01d858f1b8618f43ce85b70df21fec3d2876f0f461ccc5008aff06be260c2128b25025a0f0a160ce631716118c85742a580760a942c782c10afa)) (q (ReplayFast.packedGroup 6 0x7d220dc41b18d91b5e0ff92f301190f9631b83e48d733f5c0b246a78b6a492a341cca71fd63e3a33fcc5b0ed6412a33ec98f06d226322fcc64f13150a0e318861105060b5a2f9c64f0f890d3618c834c8bdb28c47f345eb81f60de433e45e789663fca1e1c3690785175e304860d1039172e25291e080b313cc02c45c386ce32446cc45af870211ba28ec5b50a39133624584cc8b27193c3d843c3871e189c7e187470f0a0f0c337451d83a64862266c4390c4e17e2242c49d0c420e3c286851c88ef0db42e1441182ae13321f2d26901ae092a1e1c5b917b90e16110814886e70f1478b435b908a16c42eb835a84eb10cc13a8d1686c70dcc33b43018c0a365a0a4c4fd029211da17ec3cd0b19060e2428c4c82a7009c8084039830600e40a942fb9e32168a01bc63b05f60a4c01b815e85f7153c153c1df01590a96328885c84f70bac137421d8a1a24b20f2c61f0b26002a0d3c04303ca03f20afc00b016b071c446400b801600bc71f802f001602d448180ef0b5d051630482a4816b00bc00581a7016a00ec57b40b5843a0514017800b0c3218fc481879d0d7a2b640af827b016a495213dc02f00160f920afc6570a262b8c0d0813d01de057a05ac3010606186431f87a50d621e6c3a6879d0df21af4736800b005e218432b85eb033203bc906905d02ca0abc2088e2f0169087600580ad005e2aba0d3c02f0016069c52d802f00160f9410e41a7805e002c48141918c9e2bda0a2c02f0016069a076c61d04a5002e2d9800b0fb603b40a284f709d226bc6e086351196185421f83850321051607685b30fb617941b6897d0bca0d7c2d780e901421f6c0a2865113010516822886d0c3a462456d40ed8b661f6c07685b30fb639a42f285af06be03a40a280a11efa0f0a0a2c5b30bca0db473489b680170b2400580ed89ee2302005c5b3028a1ae40e581d51cd217942d7835f06da0d9c1b1855101d20a9c17d800b0c3e4bac31f8651035a1e6c381870f01da25f4050870b1389002e07481d5015a00bc31d897712d609ec3859189001625d217dc8c7117e0284975865111950516056897881db187c31f87a70e3a1e7437c86bd113240948698fe90d0219fc17e82fb0dea1adc0a286831a6d002e07481cb0c3648e4436879d0f461e9c32886bd0f0a1c742e585e7033e03b48698fe9009e221c2b9805108221a0400587110e5a41cc40683948bcf23ac05088ee8b9719442e5427b84f629d22f2c5ed0bce17948af45ef89ee16cc6d24275814e09d477345eb9b7e240a2e5cae101422b2a2e1c367166916be88285e50be23cb22d2c46d0d8a20dc235456781ea2d0a17bc54f05ed151627e8ed48807082c20144eb85e21fa20b0c4eb02c114c613485c28a4b0c9464044778fce1492201c40308ed126e31187c2892f055416f448d89f61a9c87f424586ce0912242c3ad18910fd6302934e815b0fd40568485061f0c3c29144858c760a241fac3f508b30b24200c86712a10fde14e896687eb02b48b3802f130a27ec52d83e51b890f0e9a19044815b02b41e185b31a850f0e056802f15ed05ce3f1850110963842056c3c302e6210405640d389e649e2056c1730786034c1fa863b07ee05c410f8b951a620a4c0e285fd05b612f43358c3d015a0bac186852287ef4b9c91843f582e60f0c178845902e60f0c0698293207a1e6c7ca802f0c762f8457582e9130a2b8c0e284bd07e72f4c619820d18290f0e1e18173005e0fd42d983f287eb069c34c890315d632bc57143f39cd21f6c6e043c3878605cc19c85b30fb626bc73443c382e600bc19c81a79c3a240c0d38acc86731854691403785d600da174c6d724be2462069c17105260bc406980df04ea0c34421842d230905ce017817305d238e443387db12c90ba60b98339005e065c1e182c905d10f0e1e182f318490f0e37985b30592159c45e433982e600bc164833882e700bc57b802f0c9e18644fd8f9b1f3241146f2802f078640f43ce86f90d0a00bc4c2850305e6073415780e902e6332455f805f1976048464a43f18c6e0f662bd8faf10090f0e2db8e231cd10e6631d85a286733e24327903d0f3a0ce4379895709e61e1a19cc9b109e63e4a17bc36d06ce23c2174cdc11f250b562548fe4859316cc3ed42c18ffa49d2127c36716dd090e8c581d30db108ae0e98960838b0bcc8e1403385ea390a017c58f0b3a00bc01d81c5006503961c78d84806700bc019803b8c6a365a019c03b15fe0ddc0198b13006600ec57f83770f5e40f47cb824e806700ec57f8377006618ec07282ef04850396017803b0f8e18f43cd8f9501ca00cc31d8c2505de093c4c58aff06f615044508375190a184c7d1822b08ce116c15b860f0bbe2c6c16a8232849f00ec07284ff049e2bfc1bd863b00660bbc61284ff005e15044508375043e08848ad823b04562df4014866b12fe0b047d085e30b724b2c4c042c19dca0b5c66481152102137c2d48dbc849f1ea415b422ba2b608ec58d40e581ca1694019803b15fe1f1c1bb824f0c760bbc115933100ee13dc5ef9044849f2bfc1bb85b7266103962d2803b15fe00cc17b905b049e1bb447380e52725093e019803b15fe416c17b8c250f8e18f43d2876f1b02239c102895319422c6a102c5410409090e2608d70840b16c420082b6807700bc01d80330c762bfc18a87c91056) (ReplayFast.packedGroup 6 0x37346f1820d18fd01e621a84ff06f901b614e8de10ff501862d185e1116100160028e88806b040407e80dd08d500ae06b82b4800f1abc09d400599ca04b409988f71bb23bfc06b8007000a046c08c83e50152424c3dd83a31dee3bec1e483e31df9001600381331dfe04b46ec88f701ae00ac43080050202119c0d08ef701fa0c6401e8d7507ce0fb477d86a11df900160c980a901ae0ad477b87d9023620d4158840b05b21b3c30b800523564c1c6ba83e707c23bea002cef902aa064c77a80a9014e39c43c58f01030202e40258465000a35d40ba806d07ce0bd404d8b411df50016225815503263bd40538ef9030202e4025816b000a11ec04d817d068600c40c98ef50152019c0c080b9009606d401a839700f21a440308b1b047a36aa03cc1b51d6e06a401383431dea019c60e87210cf60dc406a855107c245343c18efb1dda0cf483440358e4e40bc12e914d1dd900162258ef9068600c477a81810172012c85080050e4a1cb40be87210d2e06d41b8806103a23ada015ccc911ed001e0998eff025a376447b80d70172306c30686070c16001c6ba818505620b2c1508ef5056a3bdc19380351df21e2c2e988731e02060405c815907ce3bec77a802b1e02012c081807901373bac131814280f3019411285a9044e3c0c03c82690d0d00d606b8c1b0232332404d8e7102b20f9c77d83550f763ebc67e82fd1d6e16a401a8eea864f035c15a8ef7074e21b20c2c12d1bb2410447b4103910e01b677a806500960f9c8508efb0e4e30fc8178eeb04d216a4781400782663bfc0968dd911ee02e402588bd00da4102002cef900ce3bac1318d51187e40ec00380050e4e1b946718395044e2e2c9b287d880db063c738806703263bd4053803d00da3c040c080d705620a8464280fd02060d040aa854508ce05f4775826302862b542638efb06aa3be43c587d90cf1050e033851100ce050c0c286b70a2905f677a8225044e08f41208eed067a2c6c193817d1326141c4c848bd91ee038408c48b18ac22c6a44cc3d320ed221e15a8ef6910313148cd4873999239c2436c7d91f5e0f9c77d486191ee04b43d58dd890bb366c017484b8fb6260a422c64b1e6120ee2778e94870b0bd412a824d00fe0e12414c0250fe202841f0482381de231a245c48b23ed1ae627880ef0ffa066c35c44578e92115a408c4f324c51f3e7b08e611c891f165ce85a28e4703d46aa910c8ddb03d407789128db715841be4207840e377a31cc4991fe9175615881110c96157c29290411a3e3ab40968e008abf0e9c80783a10812009408d8e5a8a4b192c72b44ed802642c2072cddf01c911f695889d5039a291a1fec1c7005d0fc614e82ff22450a160d1872284fb13b407a84a12286362a0fac2e303e909ce743881107760ebc66d426f99aa3b241d98ecc840b3e9c29a414f8b3616740a781c1805e2b0a0a7c1c70b3a41242cd80a50b1e2b0456192390f3a1be46c382ae80e718fc81e861b16ad000603980010abe053c80680b787c202ac04c80b6829f166c175822700021584824814f0b361674052858f221e09bc102908f0446070441488e51f3a1f6467b87c5041633040ac8cb08447177c11c82b6840b166c824858f0c2602641f088af0c72465a0e0cf351dea3cdc67f8f1f0062096c1d6820b050902de05486ec800341242cd859d014a163c887802f15fe466c7d38099083a432c102835105ce2ea40e08f3d1dea3cdc67f8d7b142e02dc1d88000840b2bfc824859b0b3a02948cd820501521b6c0098023023e0bac07e8232829f166c2ce80a5029e00940a8414f829e0f8210dd2fd09b5070676b8d071dfa3d347ad8209262d05de9408c7b039a281207dc7cf0a4a066c59040f98a0643fc990890f08863a9a014c0290b2e21041f84029806e151c45c85c70af60c1430a854f0c76165c139883b05ce208c0bb84670052009c11181c11f5e0ff46eb8cdd086610b470886a0805303ec07c85c7060a09cc41182e70a8e22e42bd854f0052078c1aa85d52082461c6128cef181221120bbc5c70b2e0c141398823006e153c2bd850308e21fc43f98ce1069e326410d919b01560c140bb8d9f0449086e2bd85c70c2a151c18282731046140c23887f10fe645ec319847d04fa18ec17382730436046c6128cef108b2c6c421cf9d13d5208e30288229077140c9518fa90b1a1814362846b0fe631f236dc6db1d7d20de6828d0b098e32c218ec31d14ba2e4a40ec5c70b4520160e68d908fef074c85347c98a8e16b434fc23903bd0c7652e8b84840f1f2418e869f040e2d2c23c8c968d3f336c23c8c94863b1a7c106820b1c3d034606888730fee0c740978c928fef21cc6388c748f931f2423c8e211a92326a089c1131bbd1fd608d92fd002200942d746ef881214ea206cddf0ddd0bde17b840c870700441c147e9a32e0f8233ec67d132d1f9e04b90a48fc709ac32385ce8f932d2c76447c59afe31a41d68d7c869b0d341d047c3a28219ba2ebc6050bad1ec6440846c8f173be42078f008e9f43ac82b82508e730e3c03b8d8481cb269c4ec89c119d239540724711896a3fca2e2c5c515fd056e0ad8e6b02b6357c6d8470f8e1e3de210ec50904391c3e63083b1076e3dc2385c609113e2df2383c319233d06fe3c581bf03fd1bd63188bfe8ddb07ec77346db8b4e16a459441f585e6))) (q (q (ReplayFast.packedGroup 6 0x13a44c043bf896613fc21f83bf0a9e0f0c2d085a48787444421f86cf09fe1854386918d0cc10efe000898486e349ac1b843978b4225ea1cac39513622b2c2ca85a11366170c4bd4395907618c48bb8ff30b2a16844bd84a500b60e54142867f13ad0e564bd898f0cfa265c4cc83c3090a26721bfc59f12f50dc62da87f6868716dc1fd410581520d0a070c0e102090dae0f48e8486c319443a9435585e636a21a1c0ab169909262798248864f03bc27892b885b3157c7a74275957e29d40008a6d0b362dcc53988e901de0ff434442158e323fda108cbad153505c64488f8b02e107e6231837c83eb39fc66b40b78a823c741ae80b683d716cc6b6408b9ed64afc050405b83d6016c577898315ae166c14881d115d5016e02d859715da186c31f879d0eee07ac565808b038e00bc13a408b8c7e1e7437c805b055217d404581f483d7016c2d08aef03d6084457581f900b648e42cb8aec8423167402d41eb80b607ac0fac59d15d507ae02d85a115de219c4fc80ef10822402066c1c70015016e4c1835515de016c9458abd06e22bb430d863d0f361d343d187330dbe1e743a181f510762b2c42d885f15ae114c1c7848b1f8a203c1b0836b019a062c02f82110782085412d81eb080a1f920fac1c703ea00bc16c405b83ea0d5457783fd157a260c1aa8aef06860dc4576861b0c7a1e8c36f805b06fe0d545778abd13060d0c1b88aed0c3618f43d187850f3a1be442082a90bea17c4193890106aa2bbc55e834306e22bb430d863d0f461ccc56b850b071e0f041f583be86ff0d545778abd13060d0c1b88aed0c3618f43ce86f903ea27e4157837f05022ab407788ad12010c9e10583270ae90dfe30d863d0f461b7c02d43718b1e07d21aac59b03e90d0e0fa92d505b3166c57741f98f3a07e490842b783a20a043c486dc83eb260c0fa8a59157a0d0457541f583ea0b645778abd15d60d9c2d9898303a2156c3be87350b2a2bb415b8ff3090e017c1df8327871e2b5a15bc5b306ce2bc40e8855b0ef6193c5568797056e228a0fac2d915de2af457583670b660c9c1a181f5155a260c15bc1d10ab61dfc3708701055e017c07a821515960a0428182b686872af45758a5913060d061b385b303a24964719432792022af457583670b66260c0e8855b0efe1c0417ec0ef055d0b6657585b310950ade1c389f885232b2c41d856684eb21e457541ed826631720edca29126500e627c8039108d0276427815f231500e679784330072076c04e904881cf2b740888a5e8073076c8b384f9015602640548f2f082a33e420c803901cd076e27c81db105e07b426c917305e219842fd866f176a16a41488f2f018e09420f6c605088e3c3c33941db89f21c342ff8fb683830c3c14441bfa3fa4bd20bdc7ed254103e617980f882d713cc75591531b3100d61bb84ff186212c40218034829f3eec19d410b8b362dca082c2bf023503968b891e106ca2ae2057c29d099901ce1b286d0800301cc0728001251e13e42cd859d217900060728001015e4dfa072c0af00e6166c00980010b3a163c2a0866b074600bc2b1827100820dec082916116e6123c25f80e4820b01cc2a08563008201142cd80010b1e00bc57c801304e202bc008859d0cd60e8c2ee8fa1056e13e408287c510562dca082c16b020a3c440a540af800201cc0ed85410ac60104017859b04aa36841af86130736227c6d6858f15f200542ce8e6f002621ac008866b074602bc2108add020a452c0a7838f03da042c4da4105879e098c19740af80e6150444f859b0b3a05ea049c4f724cd01ce2cd80730b3a204c0bd407380e6024c2a080010cd6167421985dd056e43bc830814f06ba49240df8c2480e7024c00085410cd616744508613073601cc21985dd056e43bc0a78275037e028c6128c8907c204140684073815e00042f185b922c2167455c859b0b1e2b0c039879b1f2a2b149658aba815f02bc0ec800122c215041f788a10c2613e42228fb71dca053a057c59d0b360702049c59b0b3a02bc04982d882d7234c0b581ec85b31ea43098661056e0b6411f906085b31504000859d0cd6166c2c783a3005e2be4017859b056e456c16c81ed071e2b7216cc02f0b3626220dfcbed194a158c98d834f03420dfa057c537000213e4057822321de4c6c2a0859b000216742c7866b07460bbc19a40af8cbe166c0009163067602bc0df82238bba14ea0dfc5410cd60adc6de8c72815f0c3417540018b3a000414985df015e4e6c15b40afa7120a4c1ae85410bc202bc409924880034e242a080010bc202bc2b1834f10260dfa057c5df056e088c830400180264e242a0939d0c2602bc2ef8f8d056e08ec00080a31d760b62057c5410ac6088c7c640018b1e166c0088013271215049ce8613015e0dec0df85df1f1a0adc11d80a305b202a43a792db00010b662a083e123360d74111856285a34e1433542cb8bba04ea15acb5519fd098e57c89c1071e269a11ec2091071086e10c894f03a625ca0d4d27313ae073452441778a4221ec0cf817683270b440464185965a2ec40cf894c82e73eec33940399a9a00e4302817282fb067c6c4417583e200120b5c933071e24720accdd51bba082464641439a1a082c793413b8d1e3432081d1290435038e3d5811901c611ba06ec3c7201d0356280800a817332ac4578f748137) (ReplayFast.packedGroup 6 0x232c26680f301d606c44668e2d01a106c6088862b0fae1f4c97a8361037e1d541a5868d0eae0ae413281b10d0240740fb85650a7e15ac46785d506fd133687f88cb117e04446ce8e2d1c12141c466443b907604d44428aca872f3fcc08d84cd104903e601080f909320e5a07cc0f9115a0fde4be80211fe60fdc408422b8c4e18ac4ba40f9887603e4285417b85b208ac4e940f99082184407c809b1fe6191c2d0817a887710ec7f981bd05e6184472790bb0b421b520dec11b1e8600440de443b9fe6008408889668493077c6ce8dd30222086a010c0210a8a26ac7f9896d049226f414e843b0b3e2ae221dc4f301ea0d94252916c849300842a289ab0c2216544df853f06da03d492d82491b46256421d84a105e2028c4dd45458a8a0cde28183368a8b15142d08ab88a8b00842cd89bd1fe625b42ca89bf119203bc3fd86fd0ef6366228ecd4b243514461b285ca804316542d08020899b046c0a7801111390c263648254803b00740ef83091ba20fb46e743098a4208640f8830888a703bc07a88ea855b0e84807919e80432ae422980211fe6017c15684cd03e203a47f9812f0402008c08d80d0825f33b40978cbc899b03bc47642ad9572017c229802101363fcc15684cd06320e8427682010a2207c44768a870956066c666451195721844288864701b5133602f8611191612ac3238a8703e231e43e580d0855b2ae402f8021055a040464584a5158d0ab62298ff3055a13344f281cd055e000437e92871511133627f91bc855b13fc22991bd053a2ae402f81f1055a00041b544c98336363a229cab91fe6114c54540219fe600842ca8a8b0b422ae4229c59b06822e3a1b5c1d10991021665b8f6e804316842b28453099a114c00a8ff30aca009c100802115720e8c8a0900f081243cc04c867721b617a42cd8b31010a077c1b58c6e899b2ae417986110cc23fcc01382010a06140459884cd09f3166c1be44cd84d6166c2f081531bbd114e19b84fd0b36026c2b28ab907420cdc281850116623fcc30889a904d6191c2f087e70dae14446da81f11a320d9c544433785e6425216cc111071e12642af8e572082380204dc5450c9a18147098fad1fe616842cd851d05b2026c598846f08d63dac8d087910632197c1d083371636114c2f08e91122d0b6616c851d03a2166c2d08545099a19343028e131f5a13e4879911723ea04040ef8dd289f3074427c8e8f1bde3b647b58551913644ca28ec5a10a8a19343028e1312f613e42528499095626ac88b89ba89f30cd4204901285b3166c2d084f91c263fcc55f851d12e626f41c7849902220b6228ec59b0b422afc2a284f9099a19343028e130a3a43cc88b91f50202154420490908a3b166c2d08abf1f5a3fcc28e8a8915422a5c28684991eb9147628e84f88a8b166c2a285a1157e384c80784f923ea15460ef8551137a1f045154551871e3b822a2d1f51c2616848078ff30a8a13e429f854f06be193430b81df0436155c3ba87810aa1154e35389e08aa329444b38a5504e60e3c2f08575237e336a2a2c29d09f214fc1af84cd05560e9437e877b0aa6153c8fa8f888a2b405419e451196a2339c1dc83b31e0913e62cd864d0c0a026c2888545099a384c7d68ff30a2a089c0ef84f915462ecc0d4829d0b6a302c7d844f98c9e089c3538a9d13a613e40eb454589c611ac41d45159c2614548fa89608a2b026c02d851503a2151424a8e1315b5151676c889b099a37bc02185110c9a18148d145158136384c7d68ba7171e2ecc2868f5d171e2e9c24885a1157d144604d84cd1c263fcc1af91f50b42166c28a81df0a2229145168a1312c207442488ed88a23166c1af84cd1c263fcc28891f50b36077c7f98e13099a026c1af85150b42073492d8abf1db212445c7451192ea14444e9451595322e9c51f8511853a074c3ea450b8b420df2229c0051db60824685409b8c9a181404d84ff21e616842cd85a4813747d487981010b36077c2d084cd1fe6026c2f0853a81370cf404d8fbb08a513e62d985b70b362912266c50b099a384c36990f30b42166c598837d01ea2dd423b8f44899b13347098ff301ea13e428585151355142e2cd85a10c9a03a43028ff30a1513e632680e90c0a3fcc288846f0b42166c27c45118a8a055407a84cd1c263fcc288800503e2208a2a2ce131fe614442a2859301ea133432680e90c0a384c7f9800503e2231c64390ff0f9a4d9c2a8459381ea1934074860521e64c84565850d0aa312547ae454581ea133432680e90c0a3eb42a293210a3a26da2a2c0f5099a193407486051c263eb47f9892b11aa11b40f8865f000a0cde65b88e1066d14767098ff30a2b07c40028511996e238419e44cd8b361684074864d0c0a3fcc266850b88de13e63f88edc899b166c7f980f514fa16845348e1314fe29dc2e18acb21e603bc47541719fe6165414981711bbd13260e68a2a89170d7c07486b4890b141c49f447ba1fe24f21b0d2c1037e13241b04129825231dc106820b1b91115e9028d0688a70df436a869c8897017c4e2444586d21c8a20cc0f51ad910462d9836d0ab61dfc38082a90be201621fdc4910b250f9e29f851c87cb193c1e143e388221a921e4c53f1c6607446ad43c783a20abc1d284570dfd0f0e2d984ef0f4103f607a882281b7011418c80fd2542157406d43bf877e)) (q (ReplayFast.packedGroup 6 0x3d437488628007000c437801b0966214400d848700421f841799356804313d401086bf1faa1d1407b8e0e8043019c0328d388007016c001886f10b2021c00d8089004212d4037402180d6019c0448b0d099e006c03284bb114a065c8b380210fdd0226033875b0ebe1d443618327011221a40628855087a141c31c884c818b006c25a88508113166400d84bb032e1f82043c06b00ce433c3ad87450fbd01be033806b219e2c34447400382e6000c43740218d7220f2001c5a1037a184400d864b0c8a071403380650006021c04480211ab2182481a84d70f7216aa010c06f051e1f9c010408980ca01a46bb4087818a14540434003838a019c0328069000635dc3958e72800707146508003014e0c34205806e80073284033806501124d540bf840b029601bc6ac800307dd02260338065050e3f342238013029602246ac41bd98aa006a0d8c59b10c505ce02d886f02e606c48b3883083631f8403286b882e718440e2414789fa0e1a076c1a32205020e041814702e600dc0768aa6832b13bc02d414780b616cc0af850302e6020c01b88670c76051c52789ef05ea0bb450e931c82e700dc554808382e6057c4338083108227d2041c5b310ce016c277871309261e943d3876f0e3a020c418882d034643a44068423084e1f6c7f6832d0a1e2222041c05b09de16cc0af8173006e219c041819502be00a44fe419580b6140c31d82f505da28740888bf51b29020e389879b0e9a057c90f835f03464bd404180e9014205ee42089f682e720ec2d985e506da1f6c4be414985ea13f41c28daf029105c6185833c82cb0c2c3bc41598246078a00fc00f003d053e17584ea8263419c12a412981d203bc990847a8247009c091401f803e228408941238a9a0884079411da51a078a089c1e300e103ce2d68d670b6103ae5618e6d158903664cd88d3033e273a05cc84f1b75026e008802320a502460948988810b08f409d402d812a025c048829708564582010c2770bc500765f58660803716542cd801b0a16006c0758ff3003a021405c8ff3004203ac00e80850b4210243f38203005a17841034085823a1684980401d81d6006c41d802d0042026c7f986110b420214894904101c2046c0de8f430fc6008c00880f301121bb4100801c810b168400d80850173226c89980d0810b026c323802101d6006c598802d1fe618440b8808504d62e0c1d04085966220ec55f81d11c4a3b7c66f811105ee048c2a9401b866e166c7f9801b0b421e443fa80d08037006c7f9808508de4bf406840858b3600847f99041005a0124042811301d60a4c06c408589da03ac01680211fe63a2c04282f10b22036200dc09b0c22053c00d8469215d006e7f9814f02e600b40b28379113a008424680b90b2a03ac068912920820f3c00d812f928e1434242401b8036056424a81310f9a04ba0b2cff3013605ec068864702c905ee18c859b254105ce47090470b2216643f9414f8136053c0b986470b2a3fcc30883490b0e03420b9c14f022600b20a7cff325fa4104324814e82cb4bf482080e10fea157458240f990f6066c29040b9805a008404d8ff30c2218b4715926102e60ccc37182071d5e15fc05c40eb866243cc04d80eb0d5a14dc29d865f0bc20cea079c1010da603cc59a888514e103ce02f8499191503ae08080d0810b0214276820081b3148410c813510f500b67f9802107ee00b424c897b0b3208ac2cf849501f203ac06c80f31c5a13fc19c81df058214f471486f702ca233c46882a51195059637f86c10dee0444077816500ee257c0bd896082cb07b40b2417b8a7e05ec9538d4f12b505ee328862881e70a7446689c5139a272c07787fb0ca210f429f907081b303ac1fb8021005a12644bd849501f213ec21f8f6b21fe06c41af80e919e603643fd84df0dfa0f5c39d8685119a0d0c4ae40eb87ee0084016849912f612547f9868512e100b61fb817b005a117c29b80ea805b03e40bd83f7005a167c3c880f301d613fc784835081d703ac0bd80f3036203a40108ff3032a259a016c17b01e606c407480eb00423fcc4bd802d032a25c44b7819b084a141c21e852f0eda1d442ca8ff512e9065614e81350ff6271437b87030e9a1d5c69582f91c562742016c3f701e603e427f802d0b4905ee07982f101d603e41cb80d081e703ac1fb80f900423fcc079817b032a03bc12485910b3e25d44bd82ad1d4906567f9802101f20fdc07580f302f604440778d9c82f74bf408d88250ff211ba079c0eb07ee03e40108ff301d2410427683190f1a03cc0df862b022238942d0897b02f632a42b2805d0392200c4af829d026a1fec43d81cb0dee13fc3818195057107267f9802107ee03ac82080f909da0c643c680f3037e044471280e90b4225ec0bd8ca900ba15943158e1b0336074c43d881709fe0a743fd81c90f6a065604d897b01d6008470d9325032a160c292838d03ce4a5c1328e35066639220dfcff301f200841fb80eb208213b418c878d01e6086c8f140f381d216442cf897b07421fac079894f0e7225d2079c11105b21ffc6a940eb81f200847f988bf022203ac074904109da03cc3c68e250a4216442cf88d105b225ea079c0f901e623340108ff3117e03ac07481b1119610f4283805683630fdc30884fb1f6d03ce19883f681d7026c07c8ff3117e0a7401083f721fe) (ReplayFast.packedGroup 6 0x1a8465f84150516005403e86c9172904160b981490102037c08282f3026218ec0918113029d037e0a481fb01be0a2c2ec8674810305240fd80810132174486d4211913602b20fdc2f31fc1044e007811281030a2c0a4863b01010526147800b029245747904149a3120e62040c2f3010104c610881fb043a098c153809522fe0bcc145807d02620522131c21d22fe327c1f486750c0a1b3c2e8421d87ba0fd485541fb9b2e180c108800b0c7622e48c485c92092069418882fb03f508461648116825f48d469040d9825e251c10e8934806700cc2ce80eb0002018c14c85c9209208e410f91612602149a031c0610b3603ac0198561038e16742c780010216018c57c8ac31566241457e80d90ed61db437c8751055217dc56e912509223fd206cc19f084a2fdc2968487093a2b9c7b58ad080c70004075810b00c2163c2ce92a50f4a1dbc0318aa51552099455a40639146018c55c8ac511f243da031c4a905aa2fdc47e850d120d0186000805a806716742cd858f000200bc030806305ea0f6c0528033116609bc5b884b90c6a0c543e1921703fe377c2ef86711586184c1358e910aba3f0415d8c8280c7000402d859b005e1674561859b005e2b74212806300c2036433885dd0c6a16742c787c30b3600bc57c8001071e12442608f7e81b316742c7859b005e2be40758001042225345d88b2d16b22e6424880d917ed0846000805b0b3600bc2ce826304222b0a131c02f0b362b72108c59b0b1e00bc57c84910a1a3f9406cc76d0e621712031c0eb0b3600bc2ce800125320be406c821100c625344a28933084a124424d4063800203ac2cd859d005e4a6417c80d90422098c031819f00b5098e5918b2d0f1e2c44212849a80c70004075859b0b3a00bc17c80d90422018c2c78af906561c547ca8263176245242f685b907fe3a8c8d881a084c72b7438d876f09222c92108cb03169e24745ac8ab9033e1eda06cc03b00c1018e000859b005e03ac03140618b3603ac17380010b1e16746d98aff005e16742cd858f00020014108806101b20bd41ed826e81b31674000802f0b36163c57f80050422018407580d9201e098c74d4061800a2be40f8806114e6109422b40eb85260b442f1859d054a166c1648001011e0a242dc84c11342245c0754289854a1504000810b0592184c17886610a0a227c69881230e160a241ba8c850c1e148c16291f485a30a4c2ee937b23ea177414482c90c26148c16282bb0fd243ba164c59d23ea00cc291869900020b2417182c302023c1a164c59b05d50a9615282898b360a220bec63502f90b064208116846b4644656841305fe0a7438e87010d1a0ca419592531f8e02fc0c08234854b0c3c08b41f783a607da14bc70325ee1d5a137c83b12f626d44e091cb04c63932117c28104dd06d61e7832f23f20e741d9897a822f150414c8297022e34a42b14117852e459c0da81971f720a6430990491f9a008c08b914b045e068498d422f866608bc2348232852f06d414b803b0bb60a64824912703410a5e0da8fb906ba0a642a0856305a2418494783e0836b0a642a082970ac606d47e69048852f00042cd859d0532163c675829722c222cc7c642978fce4ba411242658a1a0b5210ac03b042a000431f861d207a2e4c16489c2842b085431f861b0c3a190c81e91670f32165c5cb42158c860a5c589863f0c2e435c17c8e670c3618742ce8597062e26fc75a8b0f22c207441328214852f190c81e88aa851f077c0054277931210044c242659faa1e7c8564003800614c20c4c003031109260019312809f000c027423d80060e4211ac00319a508c600186aa845b000c351422b80061dc210dc003207508660019016840f14242898a8683ef16d42aa41ef8bba49820f6c46319b9079e71989ac83b3006c89b41cb8c96347a0e4c4a5088906fe259801a82ff2ba40b4817f0e5206c62d08ae682ff16742cd8b4882e702b418781de82d32aec0b4859d15c505a6433888d13ee071c2cb800b15ca210490f836d1591058607b8d46819f23fc0678ac8829722145484147892e20ec2298139110a24b209cca79124210ec5ad40cf81ee0abc1a2902a818b07c471b81d10fb902e607a914280eb3b0403a822d1d8901ae984810080d325d44ed89bf139a04440f7850d0bee1b2a033c139055d0196210873c80c70bbc08089110171000e00180630f3a18fc30e885480c7000c06786150eb21be4031806700d6019440f80690552494c14d8831111a21544318541005e227c0ec8b7d0c1e18d443a84d310b2158404540698006071c017886303a2201a032c6e7000601940348c6b018a0ff443140cf80062d1442840c580ca01a411a402182021854067400380422164062885500ce01ac21e800300ca05840cc88488043008443a803900b621bc31680c50006212486986bd1b1500860a3802102961f8486986c30ee63e3c42a414b800621220a3c64f10de00843f0805b00021684431884d0b2a311c43440c580421f82037c4b106c500864378003004201ba044c0f507e1021e843926680df2124037805b103e0194034880703460a040e6823120a901be0a381b1108220ec428885900ce01ac328875d219d00863e885a100424d5c037885509322132037c595109a2154033806510d2105c1c78d8502d239ea010c4b310a2207c000806500d2)))) (q (q (q (ReplayFast.packedGroup 6 0xb6c217848e803301ac026888b009600640b6865b0c2617ec30885ff00a230cc61e853518a2315c5fc86ad05d60b1c2028cc9188219cc61384db031a09741ff831d0416055a028c65b0c22185429c84bc809b01ac02683a7003205b43088615178e2f445ea8bb917a6030c20283cd179e014425e8cc91792147c5de86ad0852061c5e5873f04ba08aa026c16d00d6178c3088615011e035c08986110c2a12fc349401982da01ac2f186130c2200640e3915d03be226c0a99083044e063c0268131033a171c2d183a701ee17240d940f78c22184c5c8861516c2071c0358827126603dc3688bb717d22f9c1b78afa836701ac2f185fd0bf6180432e86110bfe46141ff86cf142a0f142d49334833b184c56c85b324da171c56d41318c2205b403586130c2a314c5ea8c35189e30a41058403137a27044d5856f1035013603585e30c2600640a9818f03be089c841816d0b72184430a804d18a62f5461a8c4f1852082c20181b3026215ac0f4819d136904c63098615015e187431e879d0eee39b44db887913ad0136026818b08fe04c20c7c41f213104c60358c4b185e2f3c61180c3080a096c1058218803305b403585e30b72184c32e86110c2a063c09880190b02456c2c5824d03f611f405781a90d7611fc617820d179d07ee60b847f182104c603585e30b72184430a81b303d207ec09889b483f701ac2f185b9036607a430a80af0f8e18f43d1878503f626cc4db853f0d7611fc2b841fb80d6185405781b30f8e178c2dc825303d3184c308861513aa26c44e98eb5015e18f44eb879d0f461aec3c2847f0ae217d436641b380d6171c2f1418f80d6178c2e3861102da184c30a818f137a27044d580af0f8e206a0c7c06b0c22184c2d1804d02da178c32e801922b6162c126817307a6063c5e08c13182e301c6028c11181e222c0c5840504b21c9c69a418f8c260daa0b9c06b07e5030e035888b01862f1a0b6c65b090e14d4308861505b5055e43382188033055c00c8bc10416300a00cc20d0031055e0358bc7180e082460c411580d6184c32e81b30229053e0c6840f035a0c1a093c06b178e0ee461641159406077a06bc4bf17a502c65f08f22813b184c3088615091221dc0e88be1172101ae035809d003a02c45e08bfb022a07ea058c06b0c22184c102809d0c22007405682ee813b196c32e8615048e05b200ec01d024d01ae03580d70c2a040430985fb0c02184404e8bc905620bbc192833305c233245db8bbf17962ef40ab8c65178a053c5e080b10a41035e30a81010c22035c4278bb681af02740f48615020209fc10a87a30dbe084c07e8bb6813b1844175809c80d7185408086110b0a12f416d8c01025a2fba00ecbc917fa196c32e861502e604b40c7801d01ae01aa093cbfd0cb619745e48173025a1eac00e411597f61844175865b0cba1854096812717ca063c08a806a840b02c423e41fb824e04b43d58be4839f184c30883ff01060c720d6c72d0461049e3098615025a049c5f1855117e105ce0b98bf2813b196c309865d0c221854080809c82e732d45e4414f8c261a7a04ec09d003903c607886828227044c0a78ac082271654089414f92f6044c2cd8abf029e06b46ab4169a03a086a0a7c14f0cae044c2cd8abf13e225ec91981d10efe1c041578d870226138c1c3414f8226166c55f897b179a1dfc38081cf09c60abc0a78aa5212a0bcc6c3414f856e04b4647414989e61062095c64b1da1044e5618709158606b408982150f3e05240918001014a04ac9334149806627c2089cac30a9e048c42e8274820b45dc00d40bd8b362d7a057cd97010302045a28104810302040008081015e10bc05e83d30a7502f62e486330c0616ac3dd8635034a3e2c089862d15f2041405e82eb01ea00142b68df320821f3a05ec081015e10bc8b085c9074e18cc30185ab0f7618d40d28f8b0c5a041405e82eb01ea3d346f5914d07da35fa05ec51f0cc63c147b68f73080e099c2e0871f0e7e10a405e8d14815f18b40408039264618cc30185c90b561eec31a81a51f16044c57c81050e5216241be838f1e0a31147b9856902d602ba089c62d010200e4941863315f218d45468b9102262702057ca9f015e2e42082c0810002020401c862d0c6a18cc0828af925062a045bb81131369041604080390c6a185c2fd81490c821e743cf86f9029e29f45b39253020a20620a7c617029219043ce80810c6617ec0af814f0a023e943948ebd0f1209145104149810217ec0a4815f0a023e940a788671431053e040815f0a0217ec7d28ebd0072185c33183a702fe18fc3cf8818829318d404080390bf6389c53e8b670ca221f49758105838e3af406a8fa50015020608280810c6a020c0918acc8103020408286350106052430b86410f3a1be43a1812302d2053c48641698ece05a20a7c1c7001618b42fd91c305ea27ec0e682768293185c8034105820a048e0198116820b04143168af4820b0414091862d136a2704040862d0c6604c657c853f0339048e316863315f216cc1e441139016194c1e441058c5a18cc57c853f010218d4540819d151902063168b710c6a0204041859d17c1020631682d280eb3b0403a82291af1007e00f80eb0101037e10291168103045c00fc01f0626148c153401f854e052417981310102037c18881050c063ff433685ab003e) (ReplayFast.packedGroup 6 0x35c2d0804d02264c1402f809d163a349a06bc17b0039034e0148503070d03362558112818702c40618029146a16840ef811312b6017c9538029141a027466f84b31435030e01487d1003902fe2d080288177019c014406d80da0bfc01483f11fda03d438b86f90b36079c5b3406d85fe20ec4538acb110a469407a86f70df201b47ca8717232232b4194832b04ce060420980bf049102c62cd8028812702ec014c01d01262ba405782c1018600a401d8a92805300a4049817f15ce186c31f879d0eee3662014c01d01262ba457380af108202c40148867146d030e05880c3003a024c5748ae7015e210401492b710f9030e00e809315d22b9c057884102fe0b040588577048902c600e809315d202bc1608ae281270074331809316e62b8a049c00315ce024c00e8083073627dc4338ae68127024c4fb8ae7003a198c5b980c28127000c049883f0039024e0198ae7042a1e743278ae301a62b22037c5eb00dd01ae2d9864f1f6900d61b3806a80630da4089401d8062007408980cd01b2024c00581c7006a02c449c92770429024e06c80310126036401880d7019903660af80cd803a06c4089401d803a2b9c47f80ef068a12bc066920081af00044848b668127000449c401d803a024c496849900620e9c2ca86ef12760e3c7a788cb00be072a049c01d00620cc408080ef003a166c049805f191616542528b6716d2364c5b68c468127166c08080ef003a0e9c4d689c7094a015e1b4837d1bf50076018801d090e12cc049805703322a9c4c980cf813a166c58b4057806212cc24388cb1242027402b4093806212cc08082df0c9636ea018c0cf126e00c4465859b1272024c1f28ae8819f016c01880bb019e044c4c080ef03a24c3426440cf8b4200c205bc5a10225024e6c98030809b166c1ca89b880630074555805b15ce00c405882150f4e1c743d2876f11fe22a40cf8ad509260d1c7778ae88063048c57488ff1152067c2ce811309521cdc3d2876f1dde2b5200ec0b7019e00740268ae7042a1e7c49b801f15d2193c01880931465033e018804d15ce007c5748001018627da018c04d15ce00c400581c70672033a018c0b7126e035c0268ae701d62e6c00f8ae9006203bc45b40b7816e00740268ae7042a1e7400f8ae90c9e036428680eb021a2e0206cc0b701af0134573801f15d2220c92a40b7809a2b9c06b88a1016e002a06bc9f7009a2b9c00f8ae901871bcc57140bb8b362b8a028c0b90ed50136028804d02090146026801d05c6006c388859b0b2a20540288ae9022603bc05d831d0062017c0e88c7f0f22335a05dc1131be21194233834d1e8e342c1d68f5080a3044c06c88cb00be342a026c01d024a044c00d84b305c62604080805f05be31fa00ec04d003a014405d893d152a2e842f78b6a81770144026815f152624e45b3829d02c1014602680510163057c0f28a9280a3013400e8a95174201445d089c91c661c0419c92ad17463a32028c01d152a01444e4834100d71a140894051803a28e454a92ad0b6a27240288663068205fa028cba503ad0136026801d00024ab40758a39152a146c5d181d71391013600f8ae90016071c075887d000222a454889e726324e2a00ec01b009a12cc00e8113090e0144542892d16b60a742cd8df506d22e02028c06b00360074089848700a2166c549896f013b074422240518b360142035c01b009a12cc00e8113090e248453c849702221ff437f806b1359014607a8439234a221437f887f0e922ce2026c051009a019a035c6b11cbd019e6c98ae880af166c49c4051803a044c5428b7f125a1ff40cd80ef0dfe1ac46c789b8809b0134327805101de232c2cd83c31271014600e81130036121c02888ef02221fec37f86b1026e017c4654051826a295a026c01d0226006c2438937152203bc3fe81110dfe1ac42258136803b006c25a84b7003a14148de401d803612d425b83a702fe121c00e8139028e013402880670872015c5484067828e04e47498067039a279a028c83b16fe24b45ad80b923a10136331864f10762c7406c804d144e2cdc2cd8b80809b03c40a5401d803a232a018d367138900764dc89c501e226b200cc3b50225000e309861500a2000c08980c300320df40c183b90766310a00cc01d0186000c0288019009a184c30a837d18921e546b28c26803b030c001811300d6184c30a8c3306fa049a001c0190c2218545ae8019085e014403586130bf6184430a80d7003a19cc00180b10062165c1e88489013a03dc05d8c2d185630bc61b836d08ea19945b140bb809602ec10581151846308460f825d029d0456035915b022a1a6c6078c0d029e304207bc06b186a305c1058c2922b60452018c5dd0031000e00c85dd18ae035c626840f003a31040c6806b1866097402880bb074e012c00c8c590b2e000c07b856d0062309c11e915b022a05ca00ec5fb01ae006421783a7003a0144025806b026217742cb866f02ae315c6198c4d18b2104c05d825f02da2fe423f818b035a42820b6c65b0bfe0b0c89484db039d055e30a86130c2202c404e836d0b662b2c0ab849305a5055e308861515b649b45b041318032007402880f7085e01ac308861507a2122404e8c2d0416303c8148c2081ef0f4462440d787960062061c0190c2218545ae40518032184430a804d16ba2f4a026c6110c2a)) (q (ReplayFast.packedGroup 6 0x151c0518305044a165c3f383ee816b054c11c86a10bc5028e2c78061060a028c2bd85c70c6e024c05a82bd018e0a543e4800b09fa165c7d4811310ae26a466e40c780c208543ce86f905360c14051857b0b8e178c7f78597086a031c87c8254816b15ec2e385470b1a165c7d7406180c218dc04dc59707b1018603085470c6e027405a835b014603c42bd80930016042404d8448816b022c18240a3847e0bd4005408b81e2028c11f800a80c3163c030808b00b6163c02980b50183143456c40b5815e163c0298af68117163c10a85470c6e027421b8061015e20ec0298be10f4a1dbc3ce87430aca064402d85291bf2022c5bc83eb08a1022e3d2876f0a5614a4060879b0e9a3e540298619240e3ffc134872f0b7e2b643b28189090501862a38637013a10dc10a879d0eb2014c537801d144615ec8c483d7063a132a017c05313f638c4557401f80a6261403080b5026200bc01488c10116262c00f817d12f1022e05a802f005208543ce806111821e943b781130262193c44b8bf712a203ac4bc402f816a00bc03088c1168e25f2017c131016a01841bb802f0c86071c3ce87a5257a022c3ac876f003a23041f1897e82630184254859d022502d609880af041d018603080b481ff048c08540b580a62612050c0e90107028400e405388b2014c04180f102bd014e05a80ff042a1e7c02940ff88b2002c17a80fe82db136400e416b834200720b0c013002a199a0abc4b70035052e0aa814a829f0bcc049414b9b4203fa053c6450c96029c2f08595011a2c6a0a3cf471e82131c73a408f828e12dc25984f9028e49840f784b70226192c0478cdc828f088c930413984d60f5408941378476024a09ac1d306e104c631d812785822dca001c003170504960018fa481b7000c06d41218006064a08bc0030bad0236001808c822b000c0e2410d80064cca084c003232d041600185ce8207000c2bc40a38006028a07fc003238503de00180fe81e3000c1cd400d8006003206cc0031495035e001835881ab000c61d40d3800609b2067c0030211031600182868187000c3e540bf8006152205dc003191102de00183528163000c0dc409d8006183a049c0030cc1019e24a85f280c71eac08c844308e100a60148067005e1b6c014858f005e019c0578063201a3ae431d8001022612e4175833480cf00a431d811300ce045c2c78541005e403475c809323261e3483081b71d3e03ca049c561201a028403982eb19b901ce2ee86a121dd019e0198029806e16cc089803700e600a481e879b1f2a1e9c0338367243e08d43ed896680e700dc2d98037010600e400e811306ce13a42f240298f5e00dc321879f0052014e029801c805300a401b815f01060c6c31d82ed00ce14043d7864302061e744f580030106057c3c4839b13bd019e01b8113005201cc2578a6300cd01ce001803702be0e6c04140678c7a16cc3ce877706ce4a042ad403794b6019c01b81e5108227ea033c113095e187c320879d0df24b144c2404d83ca296a01bc029022612bc02680af006e1e9c38e879b0e061e7437c8067154e29f4799880902421fea033c0af006e1e7427980b8809b02bc55084a716f100de876889280530a9c01b8113009a00a400581c700ce12a443e8a9680cf002c0e3801f006e019c8ff8aa080cf002c0e3803721da1e7437c80671a5a494c54b8a7d084a1a6448c801c80cf002c0e391ff11e500a602680370052044c00f8bab1f221e943b7879d0e8618ec03382d48053013401b863b05d647b442090ed0f363e5431d811306fa130c7a28029049d019e94881130a222de42608d3306390136001933300060bc401b801f02260ce433080a301aa00740e380670c3201348028924809b000c178866101aa071c19c80370226013443e8a7c80cf252c5bc804d894601ca014c00305e60a4c17491c3003b00a42cd801d009a2c5c026801d1326013400e80bf0226017c0338a65005203142ca8b18803b00a400d80bf012612ec0cb801c812702fc014801d0a020bcc033801b143a12cc089809314f226b45ad805f0222192c64e4093930202fc0898365005203d4279801b090e47843a586b300ce017c09b8ad50222295a036ccdd0225019e014859b0052019c57189811b2607442d98f7d00da2b242f38ecb0aa901b603680bf022605ac56a406d805216545724067809a02fc08980291326024c58a84ab00ce033c5534067817e044c0268093162a12ac033806d003a140c0268993017e044c02f8b1900522c2c1c7864b1a3e0e8406e8356812701344c980bf0226017c0368b190052024c2598b0b09320e3c68f8409199d024e014804d132602fc0898aa7094a033a033c04d132602fc089805f00da2c640148067162a1bd45538b0b01ea0e3c63f91ab0742340a033c04d132602fc089805f0052019c9678d0a80db1654014404d812601b40d1804d130241543c4871680db024c02d80290b2a01340e9802900da027405881c9016d02c65b48bcd135902763bf870103fa0aba036c029009a074c2a782270176193c25985950b42077c08981f726561dfc38082af01d20ab413985e1045e0efa026c04d018600744fb80bf01a612ea026c0c313ee02c40268b9b16fe27140e8809d0521013606189f7009a01b404ec0d3003901b605d806d14f20a14542404d8176198c06180290126) (ReplayFast.packedGroup 6 0x87c057807b018e06340ab8125015a0004327800b03a613cc7da421f8136087c07f836d0015087e04d818d815e064406c807b043e1e4c3a2818d194e062210fc0af0322036403d818d00b61e4c0008fd500fb002c03e82ae80f701ec2db80ac843b0bcc091809283d3077c04b8cc9059e14840f4421b813e051c0db8836842b392c66581c5198d084e04f8211906e06f4107cf511cee131c7a5420b95b6144c5c641c9839234040de8f3e839307240db8d02840b04746f441fd9e6a070479b4181833a06020fdc0cd10f507de0bb8d0282b70e748fc817702b507d6014815e83df1c7497641ed816e1c1a0abc157001616cc09184e3015e0644005879703da1dec1eb857b034248cc03941ed8a0202bc0c884e30f5a3f7428180c700b6208404d41e7883a22520abc0af16e5027e0f38f54813302a404c809f08350396279819b01c9053e64e8e41037238f2095cd0d1e9207047a940df8a7e037c1f3411d98fe07046f5407f829e01fc0ab811d029e01fc000818d0036090c0ef918b031a0df401d812a82af055c0c6414f8a02053a03fc4ff029e01fa0f4ced319ae06f476b407f81de06fc03f41e79eb2131c73c4129803e04a20a2c12102d904f609e814483cb21940af4181806e21940c041db8a1a0a74088839283af007c090846c8317062c05a85070181073e286815919f5044e1e0811283970e2c08941c98752044a0e2c3af022507061d68112837b0ec408941b98766044a0dbc3b70225017602e8112834b0ee4089405f80be044a0cdc4a50225064e1d5811282ef0eec08941658932044a0b0c38f02250566248811282a313140a8401d89b600720a5c4dd0039051626f801c826f138400e412787ba0072091c4fd0039048627d801c823b06f400640eb81d632da086c4f121c103f62cd812681d709e409040a5815e029206fc6572535036627b807e81932b6c4ac83e7137902c608981df03ea05dc90940af9b2e019631a8064813b3a6c3258eac812f2e1c1194091820203f46f4408181620472032cd930246002c032807d83a201ca032c00b0b6646240d0911d001601cc71980a280770d9c08940398072023c03280812156172401d814521ae152c00680c480cb023c000868509a100ee01c801d09d2000400585c9007646246cb807d0342180c04084b10b56309408983d700ca22d201dc0af1b2e00e401d85c9028a007427480010016180c31985ab03420f5c7d482ed012212c4089873d08420fbc66e834f02c21d82048c4ff01bd01f601c85c9028a365c3018081034a16ac27f9117026e4c6a03dc03300af16cc005403f82fe00a62128112801b148c01482930bc60034075881c805300a4698842d086601ea014c02d001a044c075800b09862dc401f818d0202322c02f8057005100fe178802d001a2dc42618093022603ac4d4819b1a32017c039402d8d3200340168339061e064c08984c103ba01cc02f8d26805b0bc4612800d05e20a4c075802d0bc6168c2bf809302260bac0f68e90805b003413d81c11cb2405421a400d8a4600b4006821f007e02a4698807ba3ea0594175403f9a620dca016c00d05e20a4c0758251049a00fc5cf814b02b10036016800d05260bc4128807b23ea148c12680931a6203ac501815302b2226c80a854d01b21354378400d812e0254016800d064609ea006c29305e2024c698859722b610c42f185a70442024406482f100fa01ec37d833b058a0aec04e800d1cfa1412048c29305e2024c08684ff031a04040648241012106ce1fd811283630f0c039406b83a60abc245806a8017002c57a414b8016052a048c00b012104a60058128835b002c0ed40e78016039a0c2c00b030906860058af8833f002c23e419d8016472a0cdc00b0b11064e00583fe8323002c130418f80160ef20c6c00b109d062e00592ae8313002c56e418780162aca0c1c00b1645060600588d282ff002c4a2417d8016238a0bdc00b139d05ce00589dc82bf002c52041318016281a08ac00b149903ce0058b2c818f002c57e40c180162e6205ac00b176102b600589fe8147002c52f409b80162b42045c00b10e101fe005890480e7002c4c4406180162532029c00b145d013600589c0806f002c4b1402f801624ca014c00b1369007e21f801c80170134005801f00520a4c08a80ad0422056403f804306a900a6029802915ee002c00f80f100a6016c6f280c100a62abc00f800b01e2016c0298ad90346203200fc04d006e014c579802f00c2150c00f402f809a00bc0298a5a80c3013402989fa809b18ec005802916e500be014800b021600a40298191005e08543cf89fb1c46499a017c00b0a06053c005863b00522dcc017863b006e168a017c00b0c7600a45b9801f0d0a016c256802e805300ec05780290016140c01b805301fe0c043d880e9009a48243ce400b801600cc030404d842a37dc31f400b809a08543ce86f900e6002c0e382fc80e7014c481404d80a60132030c28f0002007c03081cd0b3a00a410a879d0f3e1be415488a30be2499a030c0010016071c01b8123254a1e7437c82af0db2071c01b8123254a1e7437c82af01d2403431d859d1d72018495990fe80c316740898123201a15040798a3b20c20dec039870e806f01842c780530b2e00da030c637013601842c783050b8e15ec078808b016a002a030c0610542))) (q (q (ReplayFast.packedGroup 6 0x192c0028595032e06fc243859b0bc217748fa81df067a2c6c17c932900c22f5c07c856d0139002e000801b0c9612d42ca819706320e84036846509da06fc2cd85e123ea077c0b8862503fe018c0838b1b16ca05ac6e085f9041626140649329001649ca010c021028d019e1d0806c800f03d405c800680c32b6c4e6849500d1015e80784091e6a06dc79c4053993a340c09d847915b5013667f8f3b0372069479b900f1e690116400806c807b017c681403599fe3b3c1068f1e806725644b2849b12b900b627c8000804320dc0e0820e801f00042d080010b360004010800f0c9a181423786312082095a007c0210a061c1c00780330b0602a401a400f8002140c0108707001e13fc3de81a708be13b42ca83a1007a04e498085e10bba1eac01681fb009100ce010846f09fe00cc01ac0e301a100862348021006a038406840418b2a000201ac00108d211740108647016e16bc007850300361fcc3f884ff0242165401e80d119921ab408c9021260200d201ec4ff019e034c83a907e804300043f8864d0c62046c12b400f801e0004010845f008200f432f80710042140c01740418042140c8ae802f0002117c01ec5950559003e22e800f0a0611a402080d0804311ac23791a1001e008401f86950cbe17841844021800200dc23791a1004218bc09c83190741008601b81390042040c082402188de003c8d0860b004100de2d08000801f00042d080010d8a0054007846f007a16541d0400f80021654362800f006d010e7c08f850372349201bd00f0a0600dc23480d0807b0114021803d027217840d54037800200bc006803f009a0044362811b0232048498086310272036c01b404d808204e498080e2808300041c087f1023618c40f682bf0c9900fe2cd8000805f00042cd80010b2a00ba01ac0011c560104023815b007e059401a8ddf119900be006802f00261824302802101a203dc01987f308e500fe000801b1552016c066839d1e56142449a40378002006c01b805b019a1ecc04e8215037a3ac201bc165006a016a019c45d260204e2017c0010c0a0034326801f015e07645be865108861834304815109d200bc06882c701ee02549808139219603540da803302ca00d44a08087128500d62838e071d6604b46934033925e23241e18930805f000400d8461008600f409c8d610fce4c0418f87ab18cd00b6000801b081900360dd800080170584289812e80030004019800a80030034016813100f62aa400585b7015e03cc00080fd03060364033804c805b002c000807b005a048400f80570caa02bc0068067005e00d408a80c1016a06140308159005201dc5ec88ba805f00b402b806700160364057803f005e16dc029815f00de05643b6858f0e6206840b0811300be00da017c64f01b201ec00f81210f2e1e1c39d876b00de00bc09a817f06be01dc04183f901d20f5c09e8162805f036432786590d8601ec0d98157035a00bc1af80a1021900fe03381f50b6e193c016805700ce036403d87870ed601ac041835f00de015c06c86590e3a1e5c3758067030203fc6c8828120aa08dc0ae803e80df014c0be81cf02bd01ae02b80d90c9e19643808067001603a415781c715fe0d7c07f818080cf1674005405780f603f4005402d805a002c057810b0b3a00040c580350b6e014c0be815f0c46073c0ac876d0ea2163c0f381a0806b02bc2db8114805b029400584e90312188c21e8513123605342dc857c8017015c005802d09d2019c02d402d80de00b2005c00b0b6601ec00f80a50c9e00b401a80d90cb21c040358a4301d201f2035c05b006a0364033403580f6210401a4067814a022c0d18067031100d603d80a50c9e00b40458685006a127c0af80a3013645e201ac0ad00d60294327802d001600d40ca406b80f6007c016812101160294327800b0cb21c7403981a30d0a01aa039c08b20aa01ca056c07b003e0484052864f001603642ac80ac814b02bc06340a389de057a016c02d032a028a043c5b3010d00b6052807b09fe049401640a3814601ca052c0ad0116002c039805f056d028e05781911aae002a045c00d030d01be342807a80d701ec2ac815e809b00a40d9403580f6022c006818703a612c401a84e9003e0294094806f03420abc05f86f70146039c3818f32806b3a34380806a805b02bc0c880d9001616cc3d08072801b02bc006804d00fe00040cf802d055e0004005807b0dfa1dec01a855a82af036432781b3035a20ca09ac1e502fd02ce6848f4503823d3a026c04d0322002c0d8805a809b163c026402d80f600b4026858f031d029603d8121003e04a4235835f06ee04d400540878076214a026c00d02ae167405280d9016603a405781910002068401b804d00a60734043404d82c2077406c804d022a057c04d80290a521dac3b686f90ea24834155404d81b200dc2db80d9100900de01b8173009a05ec0ce85b7036502ce03d81570002167405984c103ad03fe0e681f4816706340ab807b043e02cc10f80af02ae00040c5859d01fe06441af818103ba017c693421f82ae000495941e782c212020c6c07b02ae1584041859d201a3c740f3889519663a8a0a2c01f0289055e0d0807b005a067c005853f00f600b40c7819701b202bc0c892190015026e0af850d00a5013e14f804e80f7055c41d821f00f6106404d41578136) (ReplayFast.packedGroup 6 0x16c004808701923f6405240098072000c02a805b0032034441d84870012068c295876b0e8600d44b68c5f12d500d600c8487034614ac3b48f95195a01d2004c0390006015402d801901a220ec0048051006a2b6c0ed806480a30064068848700f2193c0489178801300e4001805500b60064068883b090e014400440358072016c01a806680ab00e402d80190006034402b805500ea019e01c80190006034441d8067010e032403780af017901be14e862b0222317c36687410e0a045415c81f10169019e01c80190006034441d806700cb006400180d100de0194089827d1b1638dc566406f8072006400180d1107601bc56d888516f501be0ba88e1112201bc19f40678032034403c8067090e01aa03cc0af150501ae0d18cf50ace001c3a5820d03dd019e5478a7700ca09f202ac64f0a1a14240438adb0246015401a8a770ec616dc09289e4806b07c417f803500090156043896d011226aa001c00300ce02bc03f810300aa0132033c03f015e00641be846700fe040c4944003807200fc03580190006054c44c806700f202b6036919d0bc501e605780390fce4c0485b85dd018a02fa033c019007e22642f08066800700fc00c8097007200fc0358b1b0bc2006406c806d00060e82035c203040202ac3f380270fe601aa02bc0410032015c01c80d1007e08cc276831908ce1e4410083a100da0184038800501d603ec10482ca80af00dc01c8056806b32dc47088910069015e25d801880ab015c67f4039803202b401c8140809b07f467f4039809a006405680db0072461402a807901f2017c1198b65193a46ac23f909b1a0501e601c807f0032036c67f8f3503823cdc84d80d900050156119801901b62692026c04d00720472026c03900fd006601b8055009a00640208409007e10b421980b300f214da00cc04100c600dc00c40d3801e11b205fc005056a014c07940b3826202ca02ac0bf01a604f2029c005028604ec2b691ba809b0154073803f008202fc00c860501aa018c2ee8409026236cc3f3802d26021fcc3f88005018a003c362811f03c63264026816d029e014c58d82b3037200341038f5080ab010401b813d00aa177409a413d806e178409ac01900c5015601b801900c6102405980bf01aa04d40738db30fce00b49808055001e318c06281f312e904d688d889107bd006600c813501ba07dc7a74019827a00640bb8d00827b3d140db8d08826b07140de8d08826304c468181a51e7d04c60c981b91a0104a6098812902ee071468741319a223d940dc8f688253344c0de8f66800304a40bb81bd0001010e02181311a420714693413182ee06f47c1412f8a0e016a058c01b124d02764dd81a3010d000604e80008017002c0584129842a0002053c0a7000104760058842822b0a5c00040fb801603ea089c59f0001043672580008217002c10b4107908a0002081c00b1f3903fe37a800081fb0a0c00040f980162b7a079c00b0a3103ae00588c281cf3eb400040e380164082070c00b21d5036e25b800081b3191400040d58c620002069c62f0001034625a8000819f002c4cb40c980162a9a063c00b163d031600583208183192c00040bf8c9a000205ec00b14cd02de0058b26816b002c59540ad89660002052c00b149d028e00589788143002c557409f80162ac204dc0010b36249450f8123070d0246000859b0b6629f2047c01b1249022e00085a10199021e0058aa880ff002c18d407d8002002c15180230c6207fc16e935d26b101ee4de81d312b1018e74e80371a0e04cc0968a111eae37b4015806d1f5e33243d5809f015205ac8d5858280c30004243864b013a392c0e08e98805300dc02f400d8002168401f89d7001626742d98061136e270c0b2800d00b6068c27780290bf23312030c03b0b660522019c00b05c9006e4be800b154e066400085a10b36006c5668d4103a2059402f8fe3055d006e27b801b017a000200dc01b159600040478b630c9e26ac0e880ef0b66364200dc01b015e2d8a00dc3e51355002e000801b0c960004005801b006601fc8bb40338002002c03181010082006c01b806118fe37b401980dd1aba37a40db8dec80e33b441af8cd700e206dc6ae8ed680ef00c41e34061800202bc031800b0b3647d40ef85e1067a018458d86a90281018600085e1067a0be403091f50b2a166c21080630016102403b807f020204740484077800202bc2fc801b090e002c41d80c900ea126c02d4075815e262a039c021029501c67698ed10382335a037d06f14c101ae1cf806c80c700dc03580010b36002c1be91f503be3b440318cd680d700042cd800b006e02bc17991f503520874034850910f61404049406986fa3d1c685806380be1b52030c001001613e2019cc7f037a37aa005c0010036192c0058197006601843fc403380660186000801b0016118c8de403380820004005801b00c2108422d8197037e121c057859b03be19142f0833d05f203ac0628b1b00ea3d8c01940618002165400580dd003612d423381970b3607a2005c0010016020c2ca801b0c96065c25a806100da3ebc1d183a101520094220821a80c30004030801b0c96002c2f0862522c6018c11940618002006c32585951aba02bc2f0833d1f7632dc030400b815e000400d84b50b2a065c18c83a109da192c036800b20820804030c0010036)) (q (ReplayFast.packedGroup 6 0x400380411291001e001808f000a0004008804113a50016020809f0003001c000803f014100060018005001a002c00380af007e004c41d801700022b345d584a100d62e4a000c003044e1884000800f1596068c04584e50135003e0078003107602e43b5805b01da002200bc003002600fc0578005000e2504047894b050a24c2009c03f000a002c00380f112050016001815500360034007800302aa006c0148004801b001c0064011801e017c002400b800e002c006c03f1309002e01f800d01ea003400582af0dfe1d2401b80e4801b001c001803f1599001e003800d0c9e004c0088003000e00cc2d9800d0026193c3d0801589d20022009c007000625f2008c003019200944f9400d800e000c0578ad2800f001c0e88410800f03d4007800d0cae00dc018921b0efa1d2400385f708a9003e01b819a801b02bc006801d006e03d400086210a7e00c40cd91e10e8e1d043bd87851f2a155c2b8857303aa072c8b6804f0cd1001e0188455004245b2002c4f50332001a001c0af006e005400780030a6e016a001c015001e0334001801f03ae1b140b5809302ce46e2001c51f0006003402f8ccd1a4e068c0978086800714246938eb300be068c0514001800a159400080370006070c01f81df02ca0044009813303723a0a009c001000600dc01f8165002215940e181df002a008c00b804880230dac03d4003806e000400a803f03be000c02f8cdf001707343634003800200fc0ef80150aca25440e1898503a63b8c0b0897e800316e401b8db9044e004c00a801d0b7616f42b28663005605840b2802d004e012c02f805d0016182c00080ab015207fc78681af1e36038405182e11ece1eac66481190606380473d80cb045a03bc09f40018b7215942de85bb003a00ac01b8161002a00b4013804b00be01740b282270002178c1c48f0d035e33c40018f1a800300dc0b280150bc2000410c85171f05002e01b802d02ca00fc6dc82270026005433188b90b5a09c478680a30016000c2f08001043205e4087830301c203dc7234003807e000c2f1801917863b8c0bc81691bfd002e2d58415024e042c0948011001500b61d18cb9013100ae015803f15b100ae2dc8037002a1594327802b0b5622e4887802d00b22b1c420802e8067006c47d402d8a7e193c01d897f00b20e9456380e901a500ae30480370c9e00ec00a8059158e003c23680e90d1625fa013c16102ca347a012c2b7191e04b406f402399a215b466d40218cae113c226851d0555007615880048033011c70a4001820e000200bc2c7000100560608000802703540024011902604bc021400b86fa02bc00686d51ef6066c0b289aa800b00cc00040038002030409c4001815e000400c800301b603fc01f80410016001400b820500da040497d91ab0aa21774299842d017603c4038812b02ce06a40398069112a199400e804d160e0042002c0030032036c01f800101fe002c1be80048017000c00c80db00820e8c1d08cb90016035c00940058032000c000800501b600fc07f80610daa04b468040058002000c00c80db0082035400a8cc9002e00148ad82cd020a01b42ee8533085a01cc08488950b5a182400e4005800a005c00080030032036c020803f01fe2c6c0a981df074202b407885dd00a61b4a00bc0030002006406d80ff0059001600a80030002006406d8041007e03fc2f0800501c6070c0288118800b000400185e1002a006406d8041007e03fc06a80f1051a1b4c00282cd03fe041402240058006178403185df0032036c020800503920e8c65c8012800b000400280030032036c020803f01fe03748858084802b03a4119400b8006006406d804100160e8a009c00101aa02a4085801280070104001401381ee0b5a008c1170001002e00080ab021603f2001c03700164c0400180110032153c5c382330fe20462008c0190016357425d80030a9e0044664816b0042105400981190f5620a2009c019001635740088cc9097605ac010809510ad004600080d5002200640058d5d0976000c2a780130242020c00e80810126059c8c68061014e03aa009c0110002002c2f085dd0032357406a87e7011a01845b2820b025e014c04e4011802200043048271022d0046000800b0bba035400980230542092c8ad81e08017000400c84bb01aa002c0088023004e0a841d0824b00da116c046400b803212ec001854f01560e8c0368b8708b6005466480550b9a351400540158032153c04b806c8023018c000801101fa042c00b83a3039100460008011003212ec03e8cc9023202a40b583a300da32641094011803212ec0318011002a0e840368017199204640b582110152220200bc0190006153c04b4003807e00dc00180b700b6068c006805f1981000e00180cf010e031c02f850d1a15000e00c84bb15e6121c0018017137a2e2402f81a30219005e0b0812f0a1a05144e5910f0079000e75081a31396017c6854001806e000c0008041007e02bc8208fbb02361efc44d85e1163600e2000c00300820094001801900c644a497e8041007e072401580d9018600140008055006a338416781f90a7203ac3e6805f002d015603181c9135205bc00e8ce1042501461c1806c8073040c67f8de7025a3a5a01ac213026d00961d083a3004a02a408f400982460492001c0410072006400180d100aa) (ReplayFast.packedGroup 2 0x6e00fc020800500020024057800b0c9e003c003800d03a2017c15b8003002a3632004c0110062001c07a80130012000492d89fc802703d4008800109ce01dc4c3401180022bca001c0031441003e0018b74801b000c4d9400b80062dea003c003000e000402080b11c2e11dc36981ea800f))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28579 : (runProg 6 (evenMask 217) (s28579,get4 s28579 0) p28579).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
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
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h29 h30 h38 h64 h68 h76 h80 h84 h90 h93 h102 h107 h111 h116 h117 h120 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s28579 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4122 u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R (R Z5234 u29 29) u93 93),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u7 Z1981 7),(R Z6334 u80 80),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2953 121),Z7154,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z294,Z4486,Z294,Z294⟩,⟨Z1193,Z5471,Z1193,Z1193⟩,⟨Z2210,(R Z6739 u68 68),Z2210,Z2210⟩,⟨Z3325,(R (R Z7401 u28 28) u80 80),Z3325,Z3325⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4972 u29 29) u93 93),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1562,Z5591,Z1562,Z1562⟩,⟨(R u126 Z2390 126),(R (R Z6840 u28 28) u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3570,(R (R Z7594 u28 28) u111 111),Z3570,Z3570⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5107 u29 29) u84 84) u93 93),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1761 u102 102),(R Z5790 u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2646 116),(R Z6997 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3784,(R Z7824 u111 111),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4200 u29 29) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1056 117),Z5272,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2030,Z6418,Z2030,Z2030⟩,⟨(R u57 Z3029 57),Z7204,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4614 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),Z5498,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2255 12),(R Z6756 u68 68),(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3382,(R (R (R Z7450 u28 28) u80 80) u111 111),Z3382,Z3382⟩⟩,⟨⟨(R u12 Z547 12),Z5013,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨Z1604,Z5633,Z1604,Z1604⟩,⟨Z2459,(R (R Z6866 u68 68) u111 111),Z2459,Z2459⟩,⟨Z3633,(R Z7689 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u12 Z776 12),(R (R Z5129 u84 84) u107 107),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨(R Z1815 u107 107),Z5826,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 (R u116 Z2709 116) 120),Z7052,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4350,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1108,Z5296,Z1108,Z1108⟩,⟨(R u121 Z2117 121),Z6586,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7253 u28 28),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4907 u29 29) u84 84) u93 93),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1372,(R (R Z5527 u29 29) u93 93),Z1372,Z1372⟩,⟨(R (R Z2293 u76 76) u107 107),(R (R (R Z6783 u28 28) u68 68) u80 80),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3456,(R Z7502 u28 28),Z3456,Z3456⟩⟩,⟨⟨Z621,Z5036,Z621,Z621⟩,⟨Z1659,(R Z5675 u107 107),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6895,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3707,(R Z7742 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5163 u84 84) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1843 u52 52),(R Z5974 u68 68),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z7075 u80 80),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩,Z3883⟩⟩,⟨⟨⟨Z164,(R (R Z4397 u29 29) u93 93),Z164,Z164⟩,⟨(R u7 Z1141 7),(R (R Z5430 u29 29) u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2171,(R (R Z6716 u68 68) u80 80),Z2171,Z2171⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7293 u80 80),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z4931,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1393,(R (R Z5559 u29 29) u93 93),Z1393,Z1393⟩,⟨(R (R Z2347 u111 111) u125 125),(R (R Z6803 u68 68) u111 111),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨Z3515,Z7547,Z3515,Z3515⟩⟩,⟨⟨(R Z676 u30 30),(R Z5068 u84 84),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1714,(R Z5759 u107 107),Z1714,Z1714⟩,⟨(R u116 Z2602 116),Z6928,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3750,(R (R Z7767 u28 28) u111 111),Z3750,Z3750⟩⟩,⟨⟨(R Z913 u84 84),Z5210,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1919 u102 102),Z6082,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u120 (R u116 Z2923 116) 120),Z7107,(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩,(R (R Z4067 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4136 u29 29) u84 84) u93 93),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z973,Z5248,Z973,Z973⟩,⟨(R u7 Z1990 7),(R Z6362 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2961 121),(R Z7167 u111 111),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z298 u102 102),Z4508,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R Z1207 u56 56),(R Z5475 u107 107),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2243,(R Z6743 u68 68),Z2243,Z2243⟩,⟨Z3333,(R (R Z7413 u28 28) u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u12 Z496 12),Z4979,(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R Z1579 u29 29),Z5616,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2404,(R (R Z6844 u28 28) u68 68),Z2404,Z2404⟩,⟨Z3579,Z7608,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5113 u29 29) u84 84) u93 93),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1767,(R Z5796 u107 107),Z1767,Z1767⟩,⟨Z2656,(R Z7038 u80 80),Z2656,Z2656⟩,Z3822⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4226,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1077,(R Z5278 u107 107),Z1077,Z1077⟩,⟨(R Z2055 u56 56),(R Z6438 u111 111),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3033 57),(R Z7217 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4630,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R Z5512 u29 29) u93 93) u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2259,(R Z6760 u68 68),Z2259,Z2259⟩,⟨Z3388,(R (R Z7465 u80 80) u111 111),Z3388,Z3388⟩⟩,⟨⟨(R u12 Z553 12),Z5019,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5645,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2475 u64 64),(R (R Z6882 u68 68) u111 111),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3647,Z7705,Z3647,Z3647⟩⟩,⟨⟨Z811,(R Z5137 u84 84),Z811,Z811⟩,⟨Z1819,Z5841,Z1819,Z1819⟩,⟨(R u117 Z2761 117),Z7057,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3866⟩⟩,⟨⟨⟨Z88,(R (R Z4371 u29 29) u93 93),Z88,Z88⟩,⟨Z1116,Z5302,Z1116,Z1116⟩,⟨(R Z2131 u107 107),Z6614,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3107,Z7261,Z3107,Z3107⟩⟩,⟨⟨(R (R Z386 u68 68) u80 80),(R (R Z4912 u84 84) u107 107),(R (R Z386 u68 68) u80 80),(R (R Z386 u68 68) u80 80)⟩,⟨Z1376,(R (R Z5543 u29 29) u93 93),Z1376,Z1376⟩,⟨Z2313,(R (R Z6787 u68 68) u80 80),Z2313,Z2313⟩,⟨Z3471,Z7515,Z3471,Z3471⟩⟩,⟨⟨Z632,Z5042,Z632,Z632⟩,⟨(R u1 Z1675 1),Z5685,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u121 Z2548 121),Z6900,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3713,(R Z7747 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u26 Z869 26),(R Z5170 u84 84),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1849,(R (R Z5990 u28 28) u68 68),Z1849,Z1849⟩,⟨(R u120 (R u117 Z2853 117) 120),Z7082,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩,(R (R Z3918 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4403 u29 29) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1149 7),Z5444,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2180,(R (R Z6721 u28 28) u68 68),Z2180,Z2180⟩,⟨(R Z3233 u64 64),(R Z7300 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z440,Z4954,Z440,Z440⟩,⟨(R (R Z1443 u76 76) u90 90),(R (R Z5565 u29 29) u93 93),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6811 u68 68),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3530,(R Z7561 u111 111),Z3530,Z3530⟩⟩,⟨⟨Z686,(R Z5090 u84 84),Z686,Z686⟩,⟨Z1726,Z5763,Z1726,Z1726⟩,⟨Z2626,(R Z6937 u80 80),Z2626,Z2626⟩,⟨Z3758,Z7787,Z3758,Z3758⟩⟩,⟨⟨Z917,Z5215,Z917,Z917⟩,⟨(R u38 Z1933 38),Z6126,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u57 Z2940 57),(R Z7129 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4082⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4154 u84 84) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z5252,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1996 7),Z6374,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7191 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4562,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,Z5481,Z1222,Z1222⟩,⟨Z2247,(R Z6748 u68 68),Z2247,Z2247⟩,⟨Z3352,(R Z7427 u80 80),Z3352,Z3352⟩⟩,⟨⟨(R u12 Z503 12),Z4989,(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1588,(R Z5623 u107 107),Z1588,Z1588⟩,⟨Z2412,(R Z6851 u68 68),Z2412,Z2412⟩,⟨Z3611,Z7623,Z3611,Z3611⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5118 u84 84) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1779,(R Z5805 u107 107),Z1779,Z1779⟩,⟨(R u116 Z2694 116),(R Z7043 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4315 u29 29) u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1097 u30 30),(R Z5284 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u120 Z2075 120),Z6514,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z3048 121),(R Z7224 u111 111),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4666,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1341,(R (R Z5516 u29 29) u93 93),Z1341,Z1341⟩,⟨Z2279,(R (R Z6769 u28 28) u68 68),Z2279,Z2279⟩,⟨Z3437,(R Z7479 u80 80),Z3437,Z3437⟩⟩,⟨⟨(R u12 Z561 12),(R Z5023 u107 107),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1634,Z5665,Z1634,Z1634⟩,⟨(R Z2480 u64 64),Z6887,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3654,Z7714,Z3654,Z3654⟩⟩,⟨⟨(R u1 Z827 1),(R Z5151 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1825,Z5852,Z1825,Z1825⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7063,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4383 u29 29) u93 93),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u118 118),(R (R Z5419 u29 29) u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2157 u58 58),Z6674,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7269 u111 111),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4916 u84 84),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1385,(R (R Z5549 u29 29) u93 93),Z1385,Z1385⟩,⟨Z2320,(R Z6793 u68 68),Z2320,Z2320⟩,⟨Z3495,(R Z7523 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R Z650 u93 93),(R (R (R Z5059 u29 29) u84 84) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u65 Z1694 65),Z5692,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2570,Z6909,Z2570,Z2570⟩,⟨Z3719,(R (R Z7751 u28 28) u111 111),Z3719,Z3719⟩⟩,⟨⟨(R u26 Z879 26),(R Z5177 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R u116 Z1856 116),(R Z6010 u68 68),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u120 Z2859 120),Z7090,(R u120 Z2859 120),(R u120 Z2859 120)⟩,Z3971⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4416 u29 29) u93 93),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1165 71),Z5449,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2187,(R Z6731 u68 68),Z2187,Z2187⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7322 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z453 12),Z4959,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u126 Z1541 126),(R (R Z5571 u29 29) u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2364 62),(R Z6818 u68 68),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3547,Z7583,Z3547,Z3547⟩⟩,⟨⟨(R Z700 u80 80),(R Z5095 u84 84),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1736,Z5772,Z1736,Z1736⟩,⟨(R Z2634 u52 52),(R Z6949 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3763,(R Z7800 u111 111),Z3763,Z3763⟩⟩,⟨⟨Z926,(R (R Z5223 u29 29) u93 93),Z926,Z926⟩,⟨(R u38 Z1940 38),Z6178,(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R u57 Z2944 57),(R (R Z7134 u28 28) u111 111),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4170 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1024,(R Z5268 u107 107),Z1024,Z1024⟩,⟨(R u71 Z2013 71),Z6406,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3019 57),(R Z7197 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4590 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),Z5489,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2251 12),(R Z6752 u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3372,(R (R Z7445 u28 28) u80 80),Z3372,Z3372⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4996,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1600 u93 93),Z5627,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2423,(R Z6859 u68 68),Z2423,Z2423⟩,⟨Z3616,(R Z7648 u28 28),Z3616,Z3616⟩⟩,⟨⟨(R u12 Z770 12),(R Z5122 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1790,(R Z5816 u107 107),Z1790,Z1790⟩,⟨(R u116 Z2700 116),Z7047,(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4330,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,Z5290,Z1103,Z1103⟩,⟨(R u57 Z2086 57),(R Z6542 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3069 u107 107),(R Z7248 u28 28),(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u7 Z339 7),Z4706,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1365 u28 28),(R (R (R Z5523 u29 29) u93 93) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2289 u107 107),(R (R Z6776 u68 68) u111 111),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3447,Z7494,Z3447,Z3447⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5030,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨(R (R Z1655 u80 80) u128 128),Z5671,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R (R (R Z2504 u80 80) u111 111) u128 128),(R Z6891 u28 28),(R (R (R Z2504 u80 80) u111 111) u128 128),(R (R (R Z2504 u80 80) u111 111) u128 128)⟩,⟨Z3672,(R Z7736 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5157 u84 84) u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1833,(R Z5962 u68 68),Z1833,Z1833⟩,⟨Z2825,(R Z7069 u80 80),Z2825,Z2825⟩,Z3879⟩⟩,⟨⟨⟨(R u12 Z155 12),(R (R Z4391 u29 29) u93 93),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R u7 Z1132 7),(R (R Z5424 u29 29) u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2162 u58 58),Z6698,(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7275 u111 111),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),Z4925,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1389,(R (R (R Z5553 u29 29) u93 93) u107 107),Z1389,Z1389⟩,⟨(R (R Z2342 u111 111) u125 125),(R Z6798 u68 68),(R (R Z2342 u111 111) u125 125),(R (R Z2342 u111 111) u125 125)⟩,⟨Z3505,(R Z7527 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z654,(R (R Z5064 u84 84) u107 107),Z654,Z654⟩,⟨(R u65 Z1701 65),Z5707,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2585 u58 58),(R Z6922 u28 28),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3735,(R (R Z7760 u28 28) u111 111),Z3735,Z3735⟩⟩,⟨⟨Z897,(R Z5185 u84 84),Z897,Z897⟩,⟨(R Z1897 u53 53),(R Z6043 u80 80),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2865 117),(R Z7097 u28 28),(R u117 Z2865 117),(R u117 Z2865 117)⟩,(R Z4052 u84 84)⟩⟩,⟨⟨⟨Z268,Z4462,Z268,Z268⟩,⟨(R u71 Z1172 71),Z5465,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,(R Z6735 u68 68),Z2198,Z2198⟩,⟨Z3318,(R Z7357 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z473,(R (R Z4967 u29 29) u93 93),Z473,Z473⟩,⟨Z1553,(R (R Z5579 u29 29) u93 93),Z1553,Z1553⟩,⟨(R u126 Z2377 126),(R Z6832 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3564,(R Z7590 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z705,(R (R (R Z5102 u29 29) u84 84) u93 93),Z705,Z705⟩,⟨Z1753,Z5778,Z1753,Z1753⟩,⟨(R u116 Z2642 116),(R Z6982 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3778,(R Z7809 u111 111),Z3778,Z3778⟩⟩,⟨⟨Z942,(R (R Z5228 u29 29) u93 93),Z942,Z942⟩,⟨(R u38 Z1948 38),Z6218,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7145,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4123 u84 84),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z968 u84 84),Z5235,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u7 Z1984 7),Z6350,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z2955 121),(R Z7155 u111 111),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z295 u102 102),Z4490,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1203,Z5472,Z1203,Z1203⟩,⟨Z2212,(R Z6740 u68 68),Z2212,Z2212⟩,⟨Z3326,(R Z7404 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4973 u29 29) u93 93),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1563,Z5596,Z1563,Z1563⟩,⟨(R u126 Z2393 126),(R (R Z6841 u28 28) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3572,(R Z7596 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5108 u29 29) u84 84) u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1762,(R Z5791 u107 107),Z1762,Z1762⟩,⟨(R u116 Z2647 116),Z7012,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3786,(R Z7827 u111 111),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4206,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1062 117),Z5275,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u38 Z2032 38),Z6422,(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨(R u57 Z3030 57),(R Z7205 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4618 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),Z5502,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z6757 u68 68),Z2256,Z2256⟩,⟨Z3384,(R (R Z7452 u28 28) u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u12 Z548 12),Z5014,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R Z1605 u93 93),Z5636,(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨Z2461,(R Z6874 u68 68),Z2461,Z2461⟩,⟨Z3642,(R Z7690 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u12 Z777 12),(R Z5131 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1816 u107 107),Z5827,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z7054,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4362,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1110,Z5297,Z1110,Z1110⟩,⟨(R u121 Z2119 121),Z6602,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7254 u28 28) u111 111),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4908 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1373,(R (R Z5530 u29 29) u93 93),Z1373,Z1373⟩,⟨(R Z2294 u76 76),(R (R Z6784 u68 68) u80 80),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3458,Z7503,Z3458,Z3458⟩⟩,⟨⟨(R Z623 u29 29),Z5037,(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u1 Z1663 1),(R Z5678 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2541 121),Z6896,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3708,(R Z7743 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5164 u84 84) u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1844 u52 52),(R Z5978 u68 68),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2850 u56 56),(R Z7077 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3885⟩⟩,⟨⟨⟨Z194,(R (R Z4399 u29 29) u93 93),Z194,Z194⟩,⟨(R u7 Z1143 7),(R Z5434 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2173,(R Z6717 u68 68),Z2173,Z2173⟩,⟨Z3211,(R Z7294 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z428 65),Z4935,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1427,(R (R Z5560 u29 29) u93 93),Z1427,Z1427⟩,⟨Z2348,(R Z6807 u68 68),Z2348,Z2348⟩,⟨Z3519,Z7548,Z3519,Z3519⟩⟩,⟨⟨(R Z677 u30 30),(R Z5071 u84 84),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u38 Z1718 38),(R Z5760 u107 107),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2611 u118 118),(R Z6932 u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3754,Z7771,Z3754,Z3754⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5212,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u38 Z1925 38),Z6102,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),(R Z7118 u28 28),(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩,(R (R Z4068 u29 29) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4138 u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z976,(R Z5249 u107 107),Z976,Z976⟩,⟨(R u7 Z1992 7),(R Z6363 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2962 121),(R Z7173 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4510,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R Z5476 u107 107),Z1210,Z1210⟩,⟨Z2244,(R Z6744 u68 68),Z2244,Z2244⟩,⟨Z3337,(R Z7416 u80 80),Z3337,Z3337⟩⟩,⟨⟨(R u12 Z497 12),Z4981,(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1584,(R Z5617 u107 107),Z1584,Z1584⟩,⟨Z2406,(R (R (R Z6845 u28 28) u68 68) u111 111),Z2406,Z2406⟩,⟨Z3608,Z7613,Z3608,Z3608⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5114 u29 29) u84 84) u93 93),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1768,(R Z5800 u107 107),Z1768,Z1768⟩,⟨Z2658,Z7039,Z2658,Z2658⟩,Z3823⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4230,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1079,(R Z5279 u107 107),Z1079,Z1079⟩,⟨(R u120 Z2062 120),Z6498,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z3034 57),Z7219,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4646,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R Z5513 u29 29) u93 93),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2260 12),(R (R Z6761 u68 68) u111 111),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3390,(R Z7469 u80 80),Z3390,Z3390⟩⟩,⟨⟨(R u12 Z555 12),Z5020,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5646,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2477 u64 64),Z6884,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3649,Z7707,Z3649,Z3649⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5148 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1820,Z5842,Z1820,Z1820⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R Z7058 u28 28),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4374 u29 29) u93 93),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1119,Z5306,Z1119,Z1119⟩,⟨Z2136,Z6634,Z2136,Z2136⟩,⟨(R u116 Z3117 116),Z7265,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨Z387,(R Z4913 u84 84),Z387,Z387⟩,⟨Z1379,(R (R Z5544 u29 29) u93 93),Z1379,Z1379⟩,⟨Z2316,(R (R Z6788 u68 68) u80 80),Z2316,Z2316⟩,⟨Z3472,Z7517,Z3472,Z3472⟩⟩,⟨⟨(R Z646 u93 93),Z5046,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1678 1),Z5686,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6901,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3715,(R Z7748 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u26 Z873 26),(R Z5172 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u116 Z1850 116),(R Z5994 u68 68),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u120 (R u117 Z2854 117) 120),Z7084,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩,(R (R Z3919 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4404 u29 29) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5445 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2183,(R Z6723 u68 68),Z2183,Z2183⟩,⟨(R Z3234 u64 64),(R Z7302 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u26 (R u12 Z443 12) 26),Z4956,(R u26 (R u12 Z443 12) 26),(R u26 (R u12 Z443 12) 26)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5566 u29 29) u93 93),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2358 62),(R Z6813 u68 68),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3531,(R Z7568 u28 28),Z3531,Z3531⟩⟩,⟨⟨Z695,(R Z5092 u84 84),Z695,Z695⟩,⟨Z1727,Z5766,Z1727,Z1727⟩,⟨Z2629,(R Z6939 u80 80),Z2629,Z2629⟩,⟨Z3759,(R Z7791 u111 111),Z3759,Z3759⟩⟩,⟨⟨Z921,Z5216,Z921,Z921⟩,⟨(R u38 Z1936 38),(R Z6130 u28 28),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u57 Z2941 57),(R Z7130 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4084⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4158 u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z995 u28 28) u52 52),Z5253,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1997 7),Z6382,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7192 u28 28) u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4570,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u120 Z1223 120),Z5482,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2248,(R (R Z6749 u68 68) u80 80),Z2248,Z2248⟩,⟨Z3353,(R Z7437 u80 80),Z3353,Z3353⟩⟩,⟨⟨Z519,Z4992,Z519,Z519⟩,⟨Z1589,(R Z5624 u107 107),Z1589,Z1589⟩,⟨Z2413,(R Z6852 u68 68),Z2413,Z2413⟩,⟨Z3613,(R Z7627 u111 111),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z748 71),(R Z5119 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1782,(R Z5806 u107 107),Z1782,Z1782⟩,⟨(R u116 Z2695 116),Z7044,(R u116 Z2695 116),(R u116 Z2695 116)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4316 u29 29) u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1098 u30 30),Z5285,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u120 Z2076 120),Z6518,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z3055 121),(R Z7238 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4670,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1358,(R (R Z5519 u29 29) u93 93),Z1358,Z1358⟩,⟨Z2280,(R Z6771 u68 68),Z2280,Z2280⟩,⟨Z3439,(R (R Z7483 u80 80) u111 111),Z3439,Z3439⟩⟩,⟨⟨(R u12 Z564 12),(R Z5027 u107 107),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1637,Z5666,Z1637,Z1637⟩,⟨Z2491,Z6888,Z2491,Z2491⟩,⟨Z3656,(R Z7727 u111 111),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z840 65),(R Z5152 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1827,Z5856,Z1827,Z1827⟩,⟨(R u62 (R u38 Z2789 38) 62),Z7064,(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,Z3876⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4386 u29 29) u93 93) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1127 u118 118),(R (R Z5421 u29 29) u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2159 u58 58),(R Z6678 u111 111),(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u62 Z3181 62),Z7271,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4919 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,(R (R Z5550 u29 29) u93 93),Z1386,Z1386⟩,⟨Z2321,(R Z6794 u68 68),Z2321,Z2321⟩,⟨Z3498,(R Z7524 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z651 u93 93),(R Z5060 u84 84),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u65 Z1695 65),Z5696,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6913,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3722,(R Z7753 u28 28),Z3722,Z3722⟩⟩,⟨⟨(R u26 Z882 26),(R Z5178 u84 84),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R u116 Z1858 116),(R Z6014 u68 68),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R u120 Z2860 120),Z7091,(R u120 Z2860 120),(R u120 Z2860 120)⟩,(R Z4049 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4418 u29 29) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1167 71),Z5452,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2188,(R Z6732 u68 68),Z2188,Z2188⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),(R Z7333 u28 28),(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u26 (R u12 Z454 12) 26),Z4960,(R u26 (R u12 Z454 12) 26),(R u26 (R u12 Z454 12) 26)⟩,⟨(R u126 Z1542 126),(R (R Z5572 u29 29) u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6821 u68 68),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3548,Z7584,Z3548,Z3548⟩⟩,⟨⟨(R Z701 u80 80),(R Z5096 u84 84),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1740,Z5773,Z1740,Z1740⟩,⟨(R Z2635 u52 52),Z6954,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3764,Z7802,Z3764,Z3764⟩⟩,⟨⟨Z935,(R (R Z5225 u29 29) u93 93),Z935,Z935⟩,⟨(R u38 Z1945 38),(R Z6194 u28 28),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u57 Z2945 57),(R Z7136 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4090⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4182 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1044 u29 29),Z5269,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2016 71),(R Z6410 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3020 57),(R Z7198 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4594 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1235,Z5492,Z1235,Z1235⟩,⟨(R u12 Z2252 12),(R Z6753 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3373,(R (R Z7446 u28 28) u80 80),Z3373,Z3373⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4997,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1601 u93 93),Z5630,(R Z1601 u93 93),(R Z1601 u93 93)⟩,⟨Z2425,(R (R Z6860 u68 68) u111 111),Z2425,Z2425⟩,⟨Z3618,Z7669,Z3618,Z3618⟩⟩,⟨⟨(R u12 Z771 12),(R Z5125 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1791,Z5817,Z1791,Z1791⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7048,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4334 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1104,Z5291,Z1104,Z1104⟩,⟨(R u57 Z2089 57),(R Z6550 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3071,(R Z7249 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u7 Z340 7),Z4730,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1368,(R (R Z5524 u29 29) u93 93),Z1368,Z1368⟩,⟨(R (R Z2290 u76 76) u107 107),(R (R Z6779 u68 68) u80 80),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3451,Z7497,Z3451,Z3451⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z5031,(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨(R (R Z1656 u80 80) u128 128),(R Z5672 u107 107),(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨(R (R (R Z2505 u80 80) u111 111) u128 128),Z6892,(R (R (R Z2505 u80 80) u111 111) u128 128),(R (R (R Z2505 u80 80) u111 111) u128 128)⟩,⟨Z3675,(R Z7737 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5158 u84 84) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1836,(R Z5963 u68 68),Z1836,Z1836⟩,⟨Z2842,(R (R Z7072 u28 28) u80 80),Z2842,Z2842⟩,Z3880⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4393 u29 29) u93 93),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u7 Z1135 7),(R (R Z5425 u29 29) u93 93),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,(R Z6713 u68 68),Z2164,Z2164⟩,⟨(R u126 Z3205 126),Z7283,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4927,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1390,(R (R (R Z5554 u29 29) u93 93) u107 107),Z1390,Z1390⟩,⟨(R (R Z2344 u111 111) u125 125),(R Z6799 u68 68),(R (R Z2344 u111 111) u125 125),(R (R Z2344 u111 111) u125 125)⟩,⟨Z3506,(R (R Z7528 u28 28) u111 111),Z3506,Z3506⟩⟩,⟨⟨Z657,(R Z5065 u84 84),Z657,Z657⟩,⟨(R u65 Z1703 65),(R Z5753 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2586 u52 52) u58 58),Z6923,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3737,(R Z7762 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z909,(R Z5186 u84 84),Z909,Z909⟩,⟨(R u117 Z1909 117),Z6047,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2866 117),Z7103,(R u117 Z2866 117),(R u117 Z2866 117)⟩,Z4054⟩⟩,⟨⟨⟨Z285,Z4466,Z285,Z285⟩,⟨(R u71 Z1174 71),Z5466,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,(R Z6736 u68 68),Z2200,Z2200⟩,⟨Z3319,Z7379,Z3319,Z3319⟩⟩,⟨⟨Z484,(R (R Z4969 u29 29) u93 93),Z484,Z484⟩,⟨Z1558,(R (R Z5580 u29 29) u93 93),Z1558,Z1558⟩,⟨(R u126 Z2380 126),(R Z6834 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3566,(R Z7591 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R Z5103 u29 29) u84 84) u93 93),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1758,Z5782,Z1758,Z1758⟩,⟨(R u116 Z2643 116),(R Z6992 u28 28),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3780,(R Z7812 u111 111),Z3780,Z3780⟩⟩,⟨⟨Z943,(R (R Z5229 u29 29) u93 93),Z943,Z943⟩,⟨(R u38 Z1949 38),(R Z6294 u80 80),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u121 Z2949 121),Z7148,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4134 u29 29) u84 84) u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z969,Z5241,Z969,Z969⟩,⟨(R u7 Z1986 7),Z6354,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2956 121),(R Z7160 u111 111),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z296 u102 102),Z4494,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R Z1205 u56 56),(R Z5473 u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2213,(R Z6741 u68 68),Z2213,Z2213⟩,⟨Z3327,(R Z7407 u80 80),Z3327,Z3327⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4977 u29 29) u93 93),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R Z1574 u29 29),Z5597,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2396 u102 102),(R (R Z6842 u28 28) u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3574,Z7605,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5109 u29 29) u84 84) u93 93),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1763 u102 102),(R Z5794 u107 107),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u116 Z2649 116),Z7018,(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3789,(R Z7843 u111 111),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4214,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1070 u93 93),Z5276,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u38 Z2041 38),Z6430,(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R u57 Z3031 57),Z7211,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4619 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5509 u29 29) u93 93),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u12 Z2257 12),(R Z6758 u68 68),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3385,(R Z7461 u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u12 Z550 12),Z5015,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1606,Z5637,Z1606,Z1606⟩,⟨Z2463,(R (R Z6875 u68 68) u111 111),Z2463,Z2463⟩,⟨Z3644,(R Z7693 u28 28),Z3644,Z3644⟩⟩,⟨⟨Z778,(R Z5132 u84 84),Z778,Z778⟩,⟨(R Z1817 u107 107),Z5837,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2757 117),Z7055,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4366,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1113,Z5298,Z1113,Z1113⟩,⟨(R u121 Z2126 121),Z6603,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u116 Z3105 116),(R Z7256 u28 28),(R u116 Z3105 116),(R u116 Z3105 116)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4909 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1374,(R (R Z5531 u29 29) u93 93),Z1374,Z1374⟩,⟨Z2295,(R (R Z6785 u68 68) u80 80),Z2295,Z2295⟩,⟨Z3469,(R Z7512 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R Z625 u29 29),Z5040,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u1 Z1666 1),(R Z5679 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2542 121),Z6897,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3710,(R Z7744 u28 28),Z3710,Z3710⟩⟩,⟨⟨Z859,(R Z5165 u84 84),Z859,Z859⟩,⟨Z1846,(R Z5982 u68 68),Z1846,Z1846⟩,⟨(R Z2851 u53 53),(R Z7078 u80 80),(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z3886⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4400 u29 29) u93 93),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1146 7),Z5435,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2175,(R Z6719 u68 68),Z2175,Z2175⟩,⟨Z3231,(R (R Z7297 u28 28) u80 80),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4952 u29 29) u93 93),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5561 u29 29) u93 93),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2351 62),(R (R Z6808 u28 28) u68 68),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3524,(R Z7549 u111 111),Z3524,Z3524⟩⟩,⟨⟨(R Z678 u30 30),(R Z5072 u84 84),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u38 Z1723 38),Z5761,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2613,(R Z6933 u80 80),Z2613,Z2613⟩,⟨Z3756,Z7777,Z3756,Z3756⟩⟩,⟨⟨(R Z915 u90 90),(R Z5213 u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u38 Z1928 38),Z6114,(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u57 Z2938 57),Z7124,(R u57 Z2938 57),(R u57 Z2938 57)⟩,Z4074⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4142 u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z982,Z5250,Z982,Z982⟩,⟨(R u7 Z1993 7),Z6366,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2963 121),(R Z7188 u80 80),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4554 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u120 Z1212 120),(R Z5479 u107 107),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2245,(R (R Z6745 u68 68) u111 111),Z2245,Z2245⟩,⟨Z3339,(R Z7419 u80 80),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z499 12),(R Z4982 u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1585,(R Z5618 u107 107),Z1585,Z1585⟩,⟨Z2407,(R (R Z6847 u28 28) u68 68),Z2407,Z2407⟩,⟨Z3609,Z7614,Z3609,Z3609⟩⟩,⟨⟨(R u7 Z725 7),(R Z5115 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1770,(R Z5801 u107 107),Z1770,Z1770⟩,⟨Z2665,Z7041,Z2665,Z2665⟩,Z3824⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4313 u29 29) u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1082,(R Z5280 u107 107),Z1082,Z1082⟩,⟨(R u120 Z2064 120),Z6502,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u121 Z3045 121),Z7220,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4650,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5514 u29 29) u93 93),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u12 Z2261 12),(R (R Z6764 u68 68) u80 80),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3425,(R Z7470 u80 80),Z3425,Z3425⟩⟩,⟨⟨(R u12 Z557 12),(R Z5021 u107 107),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5652,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2478 u64 64),Z6885,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3651,Z7708,Z3651,Z3651⟩⟩,⟨⟨(R u1 Z817 1),(R Z5149 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z5845,Z1822,Z1822⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7059,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z3873⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4375 u29 29) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1124 u118 118),Z5312,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2141,Z6638,Z2141,Z2141⟩,⟨(R Z3120 u128 128),Z7267,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4914 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R (R Z5545 u29 29) u93 93),Z1381,Z1381⟩,⟨Z2318,(R (R Z6789 u68 68) u80 80),Z2318,Z2318⟩,⟨Z3488,Z7518,Z3488,Z3488⟩⟩,⟨⟨Z647,Z5056,Z647,Z647⟩,⟨(R u65 Z1689 65),Z5687,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6902 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3716,(R Z7749 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u26 Z875 26),(R Z5173 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u116 Z1852 116),(R Z5998 u68 68),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R u120 (R u117 Z2855 117) 120),(R Z7085 u28 28),(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4414 u29 29) u93 93),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1161 71),Z5447,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2185,(R Z6724 u68 68),Z2185,Z2185⟩,⟨Z3255,(R Z7303 u80 80),Z3255,Z3255⟩⟩,⟨⟨(R u26 Z446 26),(R Z4957 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5567 u29 29) u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 Z2360 62),(R Z6814 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3545,(R Z7578 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z696,(R (R Z5093 u84 84) u107 107),Z696,Z696⟩,⟨(R u38 Z1729 38),Z5767,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2632,(R Z6941 u80 80),Z2632,Z2632⟩,⟨Z3760,Z7798,Z3760,Z3760⟩⟩,⟨⟨Z922,Z5217,Z922,Z922⟩,⟨(R u38 Z1937 38),Z6138,(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u57 Z2942 57),(R Z7132 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4162 u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z5256,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2007 71),Z6386,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7194 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4582,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u120 Z1224 120),Z5486,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u12 Z2249 12),(R Z6750 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3357,(R Z7440 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z531,(R Z4993 u107 107),Z531,Z531⟩,⟨Z1597,Z5625,Z1597,Z1597⟩,⟨Z2418,(R Z6856 u68 68),Z2418,Z2418⟩,⟨Z3614,(R Z7633 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u12 Z759 12),(R Z5120 u84 84),(R u12 Z759 12),(R u12 Z759 12)⟩,⟨Z1787,(R Z5809 u107 107),Z1787,Z1787⟩,⟨(R u120 (R u116 Z2697 116) 120),Z7045,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4318,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1101 u30 30),Z5286,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2078 u102 102),(R Z6522 u111 111),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u121 Z3057 121),Z7244,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4686,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1363 u28 28),(R (R Z5520 u29 29) u93 93),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2282,(R Z6772 u68 68),Z2282,Z2282⟩,⟨Z3443,(R Z7485 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5028 u107 107),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1643,Z5667,Z1643,Z1643⟩,⟨(R (R Z2501 u111 111) u128 128),Z6889,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3658,(R Z7733 u28 28),Z3658,Z3658⟩⟩,⟨⟨(R u65 Z843 65),(R Z5155 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1829,Z5868,Z1829,Z1829⟩,⟨(R u62 Z2790 62),(R Z7065 u111 111),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3877⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4387 u29 29) u93 93) u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z5422 u29 29) u93 93) u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z2160 u58 58),Z6686,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨(R u62 Z3182 62),Z7273,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4920 u84 84),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1387,(R (R (R Z5551 u29 29) u93 93) u107 107),Z1387,Z1387⟩,⟨Z2326,(R Z6795 u68 68),Z2326,Z2326⟩,⟨Z3500,(R Z7525 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z652,(R Z5061 u84 84),Z652,Z652⟩,⟨(R u65 Z1698 65),Z5697,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6918,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3724,(R Z7754 u28 28),Z3724,Z3724⟩⟩,⟨⟨(R u26 Z884 26),(R Z5181 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨(R Z1866 u68 68),(R (R Z6018 u68 68) u111 111),(R Z1866 u68 68),(R Z1866 u68 68)⟩,⟨(R u117 Z2862 117),(R Z7092 u111 111),(R u117 Z2862 117),(R u117 Z2862 117)⟩,(R Z4050 u84 84)⟩⟩,⟨⟨⟨Z247,(R (R Z4419 u29 29) u93 93),Z247,Z247⟩,⟨(R u71 Z1169 71),Z5453,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2194,(R (R Z6733 u68 68) u80 80),Z2194,Z2194⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),(R Z7354 u28 28),(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u26 (R u12 Z456 12) 26),Z4961,(R u26 (R u12 Z456 12) 26),(R u26 (R u12 Z456 12) 26)⟩,⟨(R u126 Z1546 126),(R (R Z5575 u29 29) u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2367 62),(R Z6822 u68 68),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3550,(R Z7588 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R Z702 u80 80),(R Z5097 u84 84),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1746,Z5774,Z1746,Z1746⟩,⟨(R Z2637 u52 52),(R Z6961 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3775,Z7804,Z3775,Z3775⟩⟩,⟨⟨Z938,(R (R (R Z5226 u29 29) u93 93) u107 107),Z938,Z938⟩,⟨(R u38 Z1946 38),(R Z6195 u28 28),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u57 Z2946 57),Z7139,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4186 u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1049 u29 29) u53 53),Z5270,(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨(R u71 Z2019 71),(R Z6411 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3021 57),(R (R Z7199 u80 80) u111 111),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4598 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5494,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2253,(R (R Z6754 u28 28) u68 68),Z2253,Z2253⟩,⟨Z3375,(R (R Z7448 u28 28) u80 80),Z3375,Z3375⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z5000,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1602 u93 93),Z5631,(R Z1602 u93 93),(R Z1602 u93 93)⟩,⟨Z2426,(R Z6864 u68 68),Z2426,Z2426⟩,⟨Z3619,(R Z7682 u111 111),Z3619,Z3619⟩⟩,⟨⟨Z773,(R Z5126 u84 84),Z773,Z773⟩,⟨(R Z1813 u107 107),Z5821,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u120 (R u116 Z2704 116) 120),Z7049,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4335 u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,Z5292,Z1105,Z1105⟩,⟨(R u57 Z2095 57),(R Z6554 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z7250 u28 28),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4904 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1369,(R (R Z5525 u29 29) u93 93),Z1369,Z1369⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6780 u68 68) u80 80),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3452,(R Z7498 u111 111),Z3452,Z3452⟩⟩,⟨⟨Z599,Z5034,Z599,Z599⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z5673 u107 107),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨(R (R Z2506 u80 80) u128 128),Z6893,(R (R Z2506 u80 80) u128 128),(R (R Z2506 u80 80) u128 128)⟩,⟨Z3677,(R Z7740 u28 28),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5159 u84 84) u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1839 u52 52),(R Z5966 u68 68),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2843,(R Z7073 u80 80),Z2843,Z2843⟩,Z3881⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z4394 u29 29) u93 93),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u7 Z1137 7),(R (R Z5426 u29 29) u93 93),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2167,(R Z6714 u68 68),Z2167,Z2167⟩,⟨(R u126 Z3206 126),(R Z7287 u111 111),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4928 u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1391,(R (R (R Z5557 u29 29) u93 93) u107 107),Z1391,Z1391⟩,⟨(R (R Z2345 u111 111) u125 125),(R Z6801 u68 68),(R (R Z2345 u111 111) u125 125),(R (R Z2345 u111 111) u125 125)⟩,⟨Z3509,(R Z7530 u28 28),Z3509,Z3509⟩⟩,⟨⟨Z663,(R Z5066 u84 84),Z663,Z663⟩,⟨(R u65 Z1704 65),(R Z5754 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2589 116),Z6925,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3739,(R (R Z7763 u28 28) u111 111),Z3739,Z3739⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5192 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u117 Z1911 117),(R Z6062 u28 28),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z7104 u111 111),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩,Z4062⟩⟩,⟨⟨⟨Z287,(R Z4478 u107 107),Z287,Z287⟩,⟨(R u71 Z1175 71),Z5467,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2204,(R Z6737 u68 68),Z2204,Z2204⟩,⟨Z3321,(R Z7398 u80 80),Z3321,Z3321⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R (R Z4970 u29 29) u93 93) u107 107),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1559,(R (R Z5586 u29 29) u93 93),Z1559,Z1559⟩,⟨(R u126 Z2384 126),(R Z6835 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3568,(R Z7592 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5105 u29 29) u84 84) u93 93),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1759 u102 102),Z5788,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u116 Z2644 116),(R Z6993 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3782,Z7814,Z3782,Z3782⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z5230 u29 29) u93 93),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u38 Z1950 38),(R (R Z6310 u28 28) u80 80),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u121 Z2951 121),Z7152,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4135 u29 29) u84 84) u93 93),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z971,Z5245,Z971,Z971⟩,⟨(R u7 Z1987 7),Z6358,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2957 121),Z7163,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z297 u102 102),Z4506,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R Z1206 u56 56),(R Z5474 u107 107),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2242,(R Z6742 u68 68),Z2242,Z2242⟩,⟨Z3328,(R Z7412 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4978 u29 29) u93 93),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R Z1577 u29 29),Z5615,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2402,(R (R Z6843 u28 28) u68 68),Z2402,Z2402⟩,⟨Z3575,Z7607,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5110 u29 29) u84 84) u93 93),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1764 u102 102),(R Z5795 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2651,Z7037,Z2651,Z2651⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4218 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R Z5277 u107 107),Z1076,Z1076⟩,⟨(R u38 Z2045 38),Z6434,(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨(R u57 Z3032 57),Z7216,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z330 71),Z4621,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u26 Z1296 26),(R (R Z5511 u29 29) u93 93),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨(R u12 Z2258 12),(R Z6759 u68 68),(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3386,(R Z7464 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u12 Z551 12),Z5016,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1614,Z5642,Z1614,Z1614⟩,⟨Z2472,(R (R Z6878 u68 68) u111 111),Z2472,Z2472⟩,⟨Z3645,(R Z7696 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z782,(R Z5136 u84 84),Z782,Z782⟩,⟨Z1818,Z5838,Z1818,Z1818⟩,⟨(R u117 Z2758 117),Z7056,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4370 u29 29) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1114,Z5301,Z1114,Z1114⟩,⟨(R u121 Z2128 121),Z6610,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u116 Z3106 116),Z7258,(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4911 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1375,(R (R (R Z5542 u29 29) u93 93) u107 107),Z1375,Z1375⟩,⟨Z2310,(R (R Z6786 u68 68) u80 80),Z2310,Z2310⟩,⟨Z3470,Z7513,Z3470,Z3470⟩⟩,⟨⟨Z629,Z5041,Z629,Z629⟩,⟨(R u1 Z1672 1),Z5680,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6898 u111 111),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3712,(R (R Z7745 u28 28) u111 111),Z3712,Z3712⟩⟩,⟨⟨Z864,(R Z5166 u84 84),Z864,Z864⟩,⟨(R u116 Z1847 116),(R Z5986 u68 68),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z7079 u80 80) u111 111),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4402 u29 29) u93 93),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1148 7),Z5442,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2177,(R Z6720 u68 68),Z2177,Z2177⟩,⟨(R Z3232 u64 64),(R Z7298 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),Z4953,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5564 u29 29) u93 93),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2354 62),(R Z6810 u68 68),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3528,Z7557,Z3528,Z3528⟩⟩,⟨⟨Z684,(R (R (R Z5088 u29 29) u84 84) u93 93),Z684,Z684⟩,⟨(R u38 Z1724 38),Z5762,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2625,(R (R Z6936 u28 28) u80 80),Z2625,Z2625⟩,⟨Z3757,Z7778,Z3757,Z3757⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5214,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u38 Z1931 38),Z6118,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u57 Z2939 57),(R Z7128 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4150 u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z5251,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1995 7),Z6370,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7189 u80 80),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4555 u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u120 Z1217 120),(R Z5480 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u12 Z2246 12),(R Z6747 u68 68),(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3351,(R (R Z7420 u80 80) u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u12 Z500 12),Z4986,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1586,(R Z5620 u107 107),Z1586,Z1586⟩,⟨Z2408,(R Z6849 u68 68),Z2408,Z2408⟩,⟨Z3610,(R Z7615 u111 111),Z3610,Z3610⟩⟩,⟨⟨(R u71 Z742 71),(R Z5117 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1773,(R Z5802 u107 107),Z1773,Z1773⟩,⟨(R u120 (R u116 Z2693 116) 120),Z7042,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3825⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4314 u29 29) u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1088,(R Z5283 u107 107),Z1088,Z1088⟩,⟨(R u120 Z2073 120),Z6506,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u121 Z3046 121),Z7223,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,Z4654,Z334,Z334⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5515 u29 29) u93 93),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u12 Z2262 12),(R Z6767 u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3433,(R (R Z7471 u80 80) u111 111),Z3433,Z3433⟩⟩,⟨⟨(R u12 Z559 12),(R Z5022 u107 107),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨Z1633,(R Z5663 u107 107),Z1633,Z1633⟩,⟨(R Z2479 u64 64),(R Z6886 u80 80),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3653,Z7713,Z3653,Z3653⟩⟩,⟨⟨(R u1 Z823 1),(R Z5150 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,Z5846,Z1823,Z1823⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7061,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3874⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4382 u29 29) u93 93),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1125 u118 118),(R (R Z5418 u29 29) u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2143,(R Z6642 u111 111),Z2143,Z2143⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7268,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4915 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R (R Z5546 u29 29) u93 93),Z1384,Z1384⟩,⟨Z2319,(R (R (R Z6790 u68 68) u80 80) u111 111),Z2319,Z2319⟩,⟨Z3489,(R Z7522 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z649 u93 93),(R Z5058 u84 84),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨(R u65 Z1692 65),Z5691,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,Z6903,Z2560,Z2560⟩,⟨Z3718,(R Z7750 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z877,(R Z5176 u84 84),Z877,Z877⟩,⟨Z1855,(R Z6002 u68 68),Z1855,Z1855⟩,⟨(R u120 Z2856 120),Z7087,(R u120 Z2856 120),(R u120 Z2856 120)⟩,Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4415 u29 29) u93 93),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1163 71),Z5448,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2186,(R Z6727 u68 68),Z2186,Z2186⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R Z7310 u28 28),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u26 (R u12 Z452 12) 26),Z4958,(R u26 (R u12 Z452 12) 26),(R u26 (R u12 Z452 12) 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5570 u29 29) u93 93),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2362 38) 62),(R (R Z6815 u68 68) u111 111),(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3546,Z7581,Z3546,Z3546⟩⟩,⟨⟨(R Z699 u80 80),(R Z5094 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1732,Z5768,Z1732,Z1732⟩,⟨Z2633,(R Z6942 u80 80),Z2633,Z2633⟩,⟨Z3762,Z7799,Z3762,Z3762⟩⟩,⟨⟨Z924,(R (R Z5222 u29 29) u93 93),Z924,Z924⟩,⟨(R u38 Z1939 38),Z6154,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u57 Z2943 57),(R Z7133 u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4087 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4167 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1023,Z5257,Z1023,Z1023⟩,⟨(R u71 Z2010 71),(R Z6390 u111 111),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3018,(R Z7195 u80 80),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z321 71),Z4586,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1228 120),Z5488,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2250,(R Z6751 u68 68),Z2250,Z2250⟩,⟨Z3359,(R (R Z7444 u28 28) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z540 u76 76),Z4995,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1598,Z5626,Z1598,Z1598⟩,⟨Z2420,(R Z6858 u68 68),Z2420,Z2420⟩,⟨Z3615,(R Z7643 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u12 Z765 12),(R Z5121 u84 84),(R u12 Z765 12),(R u12 Z765 12)⟩,⟨Z1788,(R Z5810 u107 107),Z1788,Z1788⟩,⟨(R u120 (R u116 Z2698 116) 120),Z7046,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3840⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4322,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1102 u30 30),Z5287,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2083,Z6530,Z2083,Z2083⟩,⟨(R u121 Z3059 121),(R Z7245 u111 111),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4702,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1364 u28 28),(R (R Z5522 u29 29) u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2285,(R Z6773 u68 68),Z2285,Z2285⟩,⟨Z3446,(R Z7491 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),Z5029,(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨(R Z1654 u128 128),Z5670,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2503 u80 80) u111 111) u128 128),Z6890,(R (R (R Z2503 u80 80) u111 111) u128 128),(R (R (R Z2503 u80 80) u111 111) u128 128)⟩,⟨Z3670,(R Z7734 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R u65 Z845 65),(R Z5156 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1831,(R Z5958 u68 68),Z1831,Z1831⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z7068 u80 80),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,Z3878⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4388 u29 29) u93 93) u107 107),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1129,(R (R Z5423 u29 29) u93 93),Z1129,Z1129⟩,⟨(R Z2161 u58 58),(R Z6690 u111 111),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u62 Z3191 62),Z7274,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4922,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1388,(R (R (R Z5552 u29 29) u93 93) u107 107),Z1388,Z1388⟩,⟨Z2339,(R (R Z6796 u28 28) u68 68),Z2339,Z2339⟩,⟨Z3501,(R Z7526 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z653,(R Z5063 u84 84),Z653,Z653⟩,⟨(R u65 Z1700 65),Z5701,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6919,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3733,(R Z7759 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z887,(R Z5182 u84 84),Z887,Z887⟩,⟨Z1871,Z6030,Z1871,Z1871⟩,⟨(R u117 Z2863 117),Z7096,(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z4434 u107 107),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1171 71),(R Z5464 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,(R Z6734 u68 68),Z2196,Z2196⟩,⟨Z3317,(R Z7355 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u26 Z459 26),(R (R Z4966 u29 29) u93 93),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1547 u90 90) u93 93),(R (R Z5576 u29 29) u93 93),(R (R Z1547 u90 90) u93 93),(R (R Z1547 u90 90) u93 93)⟩,⟨(R u62 (R u38 Z2368 38) 62),(R (R Z6829 u28 28) u68 68),(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3563,(R Z7589 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z704 u80 80),(R Z5101 u84 84),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1752,Z5777,Z1752,Z1752⟩,⟨(R u116 Z2640 116),(R Z6972 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3776,Z7808,Z3776,Z3776⟩⟩,⟨⟨Z940,(R (R Z5227 u29 29) u93 93),Z940,Z940⟩,⟨(R u38 Z1947 38),Z6202,(R u38 Z1947 38),(R u38 Z1947 38)⟩,⟨(R u57 Z2947 57),(R Z7142 u111 111),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4199 u29 29) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1053 117),Z5271,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u71 Z2022 71),Z6414,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3022 57),Z7202,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4602 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5497,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2254,(R Z6755 u68 68),Z2254,Z2254⟩,⟨Z3378,(R (R Z7449 u28 28) u80 80),Z3378,Z3378⟩⟩,⟨⟨(R Z545 u107 107),Z5001,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1603 u93 93),Z5632,(R Z1603 u93 93),(R Z1603 u93 93)⟩,⟨Z2454,(R Z6865 u68 68),Z2454,Z2454⟩,⟨Z3620,(R Z7688 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z774,(R Z5128 u84 84),Z774,Z774⟩,⟨Z1814,Z5822,Z1814,Z1814⟩,⟨(R u116 Z2706 116),(R Z7050 u111 111),(R u116 Z2706 116),(R u116 Z2706 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4338,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,Z5293,Z1107,Z1107⟩,⟨(R u121 Z2115 121),(R Z6566 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7252 u28 28),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4906 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1370,(R (R Z5526 u29 29) u93 93),Z1370,Z1370⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6782 u68 68) u80 80),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3454,Z7501,Z3454,Z3454⟩⟩,⟨⟨(R Z620 u29 29),Z5035,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5674 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨(R u57 Z2509 57),Z6894,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3689,(R Z7741 u28 28),Z3689,Z3689⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z5160 u84 84) u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1842 u52 52),(R (R Z5970 u68 68) u80 80),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7074 u80 80),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4395 u29 29) u93 93),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u7 Z1139 7),(R (R Z5429 u29 29) u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2169,(R Z6715 u68 68),Z2169,Z2169⟩,⟨(R u126 Z3209 126),(R Z7291 u111 111),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4930,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1392,(R (R (R Z5558 u29 29) u93 93) u107 107),Z1392,Z1392⟩,⟨(R Z2346 u125 125),(R Z6802 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3512,Z7542,Z3512,Z3512⟩⟩,⟨⟨(R Z675 u30 30),(R Z5067 u84 84),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1712,(R Z5755 u107 107),Z1712,Z1712⟩,⟨(R u116 Z2590 116),Z6927,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3741,(R Z7765 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5208 u29 29) u93 93),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u117 Z1914 117),(R Z6063 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u120 (R u116 Z2911 116) 120),Z7106,(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩,Z4064⟩⟩,⟨⟨⟨Z290,(R Z4480 u107 107),Z290,Z290⟩,⟨Z1182,Z5468,Z1182,Z1182⟩,⟨Z2207,(R (R Z6738 u28 28) u68 68),Z2207,Z2207⟩,⟨Z3323,(R Z7400 u80 80),Z3323,Z3323⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4971 u29 29) u93 93),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1560,(R Z5589 u107 107),Z1560,Z1560⟩,⟨(R u126 Z2386 126),(R (R Z6839 u28 28) u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3569,(R Z7593 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R (R Z5106 u29 29) u84 84) u93 93) u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1760 u102 102),(R Z5789 u107 107),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u116 Z2645 116),(R Z6994 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3783,Z7823,Z3783,Z3783⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5233 u29 29) u93 93),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1977,(R Z6322 u80 80),Z1977,Z1977⟩,⟨(R u121 Z2952 121),Z7153,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4114⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28579 ok28579)
