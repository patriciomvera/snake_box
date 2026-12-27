import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1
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
private def s30000 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 126452897726550) (lf 57349) (lf 57349)) (node (lf 1482925) (lf 8855491107652069310536) (lf 1482925) (lf 1482925)) (node (lf 114912455598217) (lf 6493920523659648335884) (lf 114912455598217) (lf 114912455598217)) (node (lf 132507192058031) (lf 7453277330577507614758) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1663115) (lf 119857237147676) (lf 1663115) (lf 1663115)) (node (lf 7449600047) (lf 15704342614) (lf 7449600047) (lf 7449600047)) (node (lf 8781650092566125297862) (lf 7453160227091591118868) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 136905708208312) (lf 104465953521726) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 10403094675) (lf 12080300084) (lf 10403094675) (lf 10403094675)) (node (lf 32438948806682) (lf 6272523563778688778248) (lf 32438948806682) (lf 32438948806682)) (node (lf 8120901705) (lf 7969714098252183502870) (lf 8120901705) (lf 8120901705)) (node (lf 3195205) (lf 8191291226307494019142) (lf 3195205) (lf 3195205))) (node (node (lf 1286173) (lf 8412670166292385923136) (lf 1286173) (lf 1286173)) (node (lf 97926090784102505085681668) (lf 7010510420318724866056) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61029942616135) (lf 828759098794573850) (lf 61029942616135) (lf 61029942616135)) (lf 1144008872681259052))) (node (node (node (lf 1138823) (lf 16107266160) (lf 1138823) (lf 1138823)) (node (lf 12416589991) (lf 119860458373196) (lf 12416589991) (lf 12416589991)) (node (lf 129207314784459) (lf 7453160222693544607756) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856913457) (lf 7674755353052736733222) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7527046286980775231620) (lf 7084387488397454164012) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11215908654132681342992) (lf 1144046255204073558) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080978823360118984) (lf 6493974571253223391252) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 3195139) (lf 1071967774337515594) (lf 3195139) (lf 3195139))) (node (node (lf 117110136348821) (lf 7527172404258653405242) (lf 117110136348821) (lf 117110136348821)) (node (lf 106115691405487) (lf 7231790284410349322248) (lf 106115691405487) (lf 106115691405487)) (node (lf 14967070923) (lf 792716004769005590) (lf 14967070923) (lf 14967070923)) (node (lf 3244369) (lf 8781650096957661364312) (lf 3244369) (lf 3244369))) (node (node (lf 1302559) (lf 139650862661696) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 7231916385199915925512) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108016365720617126) (lf 7010510433512864399392) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 1116991672963498036))) (node (node (node (lf 4630683653) (lf 1144050654123114616) (lf 4630683653) (lf 4630683653)) (node (lf 90068884532267570048622602) (lf 9372026965513663807564) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 42336164282380) (lf 7453205258689818394636) (lf 42336164282380) (lf 42336164282380)) (node (lf 811059) (lf 7969849217236121141290) (lf 811059) (lf 811059))) (node (node (lf 1695879) (lf 9150539918246993887276) (lf 1695879) (lf 1695879)) (node (lf 132504104607889) (lf 139653278580836) (lf 132504104607889) (lf 132504104607889)) (node (lf 46734814781461) (lf 972878684514615316) (lf 46734814781461) (lf 46734814781461)) (node (lf 3211535) (lf 8781532989073698357310) (lf 3211535) (lf 3211535))) (node (node (lf 10604437638) (lf 8855392020763685584954) (lf 10604437638) (lf 10604437638)) (node (lf 4362584096) (lf 7453160220494521352200) (lf 4362584096) (lf 4362584096)) (node (lf 12913288357382577569822) (lf 882787997316579350) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3309935)) (node (node (lf 12819095707) (lf 9150503904843137646664) (lf 12819095707) (lf 12819095707)) (node (lf 8486430125394151096454) (lf 7969849198544423469064) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 61030076604459) (lf 101165808025632) (lf 61030076604459) (lf 61030076604459)) (lf 12886040640))) (node (node (node (lf 1237127) (lf 105563585773596) (lf 1237127) (lf 1237127)) (node (lf 3221594124) (lf 8634112170965712289876) (lf 3221594124) (lf 3221594124)) (node (lf 5302214727) (lf 999900281742016524) (lf 5302214727) (lf 5302214727)) (node (lf 1040503) (lf 7305766433879904206896) (lf 1040503) (lf 1040503))) (node (node (lf 9731940489) (lf 9150666019036560490540) (lf 9731940489) (lf 9731940489)) (node (lf 12148170901) (lf 9150639028225121796196) (lf 12148170901) (lf 12148170901)) (node (lf 52232775721031) (lf 8781559987581718446100) (lf 52232775721031) (lf 52232775721031)) (node (lf 3211559) (lf 972881980096708670) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 9150639005135377612858) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 8191047997842755108872) (lf 13624713411) (lf 13624713411)) (node (lf 15369789635) (lf 8781650060673777647638) (lf 15369789635) (lf 15369789635)) (lf 1026906486276390940)) (node (node (lf 864779649745649808) (lf 8855419050058031251528) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 57729796874309) (lf 7969903241739952013320) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826572574823) (lf 7674755349754201849888) (lf 69826572574823) (lf 69826572574823)) (lf 13691347020)))) (node (node (node (node (lf 548869) (lf 1026940571136852058) (lf 548869) (lf 548869)) (node (lf 1876149) (lf 9372026963314640552008) (lf 1876149) (lf 1876149)) (node (lf 936859236700815496) (lf 7305577262904345001996) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 131407411994831) (lf 909828290939273254) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 42333143932933) (lf 136349911810076) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040468655) (lf 1035953265466703958) (lf 16040468655) (lf 16040468655)) (node (lf 62127843418185) (lf 675621314945531924) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826438225983) (lf 972885284000301124) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 12013723795) (lf 128654940913716) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 7231754255613330292744) (lf 102816351084699) (lf 102816351084699)) (node (lf 16644776148) (lf 7231871356900223533078) (lf 16644776148) (lf 16644776148)) (node (lf 3211591) (lf 999907975907491910) (lf 3211591) (lf 3211591))) (node (node (lf 18143888187405) (lf 9371900858127027437632) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907571876035) (lf 7674593206973476683784) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 891813891624452122) (lf 61029808136231) (lf 61029808136231)) (lf 918833289358835764))) (node (node (node (lf 1335435) (lf 1035953267949748324) (lf 1335435) (lf 1335435)) (node (lf 1450121) (lf 136353133035596) (lf 1450121) (lf 1450121)) (node (lf 129207314768067) (lf 6272586616372495335436) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129789796400) (lf 8781559997477323096102) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 647215) (lf 9150449846254446313516) (lf 647215) (lf 647215)) (node (lf 132503030849709) (lf 128657491050586) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080978823360086160) (lf 7453205263087864905748) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3178761) (lf 999917876880851032) (lf 3178761) (lf 3178761))) (node (node (lf 954862087519248530) (lf 109963645616186) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 140200686117023) (lf 7969660047360073564168) (lf 140200686117023) (lf 140200686117023)) (node (lf 999919527894007962) (lf 909828289865531414) (lf 999919527894007962) (lf 999919527894007962)) (lf 3162463)) (node (node (lf 6375612447) (lf 8855473088855513284672) (lf 6375612447) (lf 6375612447)) (node (lf 43435608825923) (lf 855785093397463048) (lf 43435608825923) (lf 43435608825923)) (node (lf 57731273498697) (lf 7010528447911373914144) (lf 57731273498697) (lf 57731273498697)) (lf 954865384912748602))) (node (node (node (lf 13221568645) (lf 98966515908636) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 119860995244116) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912724082829) (lf 7453232280287582666764) (lf 114912724082829) (lf 114912724082829)) (node (lf 2023603) (lf 8781541985277836836906) (lf 2023603) (lf 2023603))) (node (node (lf 7600842271574581133446) (lf 1144008871808516140) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959857203) (lf 139653412798566) (lf 3959857203) (lf 3959857203)) (node (lf 396363501956268052) (lf 7453367392674450538516) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3326223) (lf 8191246185913173721150) (lf 3326223) (lf 3326223))) (node (node (lf 2214780937) (lf 1144016568389910586) (lf 2214780937) (lf 2214780937)) (node (lf 106115691323553) (lf 675614717875765256) (lf 106115691323553) (lf 106115691323553)) (node (lf 139652943790286) (lf 8191246163922941165590) (lf 139652943790286) (lf 139652943790286)) (lf 3219847)) (node (node (lf 14966841503) (lf 8486457146985404858440) (lf 14966841503) (lf 14966841503)) (node (lf 1646665) (lf 7453367386077380771848) (lf 1646665) (lf 1646665)) (node (lf 131407411962059) (lf 7674701306558673305632) (lf 131407411962059) (lf 131407411962059)) (lf 1080969473014235200))) (node (node (node (lf 9740205138888510980100) (lf 9371810766343270563868) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11879686285) (lf 8855491114249139077204) (lf 11879686285) (lf 11879686285)) (node (lf 7449731143) (lf 8191210129628363997196) (lf 7449731143) (lf 7449731143)) (node (lf 17114800375) (lf 7969930285327948841008) (lf 17114800375) (lf 17114800375))) (node (node (lf 10805715081) (lf 102266661453876) (lf 10805715081) (lf 10805715081)) (node (lf 64875347197990) (lf 9150639029324633423974) (lf 64875347197990) (lf 64875347197990)) (node (lf 4353854988144777773078) (lf 8781650059574266019860) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3162411) (lf 1071961172301643838) (lf 3162411) (lf 3162411))) (node (node (lf 102814874558611) (lf 109964048269376) (lf 102814874558611) (lf 102814874558611)) (node (lf 14161600707) (lf 828750301493461000) (lf 14161600707) (lf 14161600707)) (node (lf 15504007331) (lf 7010483408616565243930) (lf 15504007331) (lf 15504007331)) (lf 1116978478823964700)) (node (node (lf 2886000675) (lf 131954818023496) (lf 2886000675) (lf 2886000675)) (node (lf 57729259970569) (lf 8191291192222633558024) (lf 57729259970569) (lf 57729259970569)) (node (lf 69826438324327) (lf 8781559994178788212768) (lf 69826438324327) (lf 69826438324327)) (lf 1117004867103031372)))) (node (node (node (node (lf 286739) (lf 1144034161448697946) (lf 286739) (lf 286739)) (node (lf 1026919682631024772) (lf 9150539935839179931724) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1663051) (lf 8191020978444014092300) (lf 1663051) (lf 1663051)) (node (lf 9372026984762366017742) (lf 101166210678822) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 81000834017446539126980612) (lf 9150611967044938924060) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226791) (lf 1144039658134208598) (lf 12819226791) (lf 12819226791)) (node (lf 12396716465226405969936) (lf 6493947549655459119124) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 140204310388959) (lf 936857586492899398) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 7748434236364146507923) (lf 9371981916323250487348) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 102816283967642) (lf 7969624018563054534664) (lf 102816283967642) (lf 102816283967642)) (node (lf 1794139) (lf 8191102048734865047574) (lf 1794139) (lf 1794139)) (node (lf 3162443) (lf 8781587038866296668234) (lf 3162443) (lf 3162443))) (node (node (lf 10805813403) (lf 1116998268757917760) (lf 10805813403) (lf 10805813403)) (node (lf 125907840344261) (lf 828755799051681800) (lf 125907840344261) (lf 125907840344261)) (node (lf 135805726941383) (lf 7305766421785276301338) (lf 135805726941383) (lf 135805726941383)) (lf 12080021511))) (node (node (node (lf 1597603) (lf 1080990363735162982) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 8855464088253328293964) (lf 1400875) (lf 1400875)) (node (lf 8634058123378647646346) (lf 7453178237092054122508) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16175186096) (lf 7010555475006696325162) (lf 16175186096) (lf 16175186096))) (node (node (lf 1302673) (lf 8412616112101741101100) (lf 1302673) (lf 1302673)) (node (lf 12953460909) (lf 9150612001129799385178) (lf 12953460909) (lf 12953460909)) (node (lf 6107603027) (lf 8781370836397368541204) (lf 6107603027) (lf 6107603027)) (node (lf 3326217) (lf 1071978769453793374) (lf 3326217) (lf 3326217))) (node (node (lf 188435) (lf 9371846811632964010042) (lf 188435) (lf 188435)) (node (lf 1144019871287689390) (lf 5903633718300100444168) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 1745101) (lf 101165136936982) (lf 1745101) (lf 1745101)) (lf 3318163)) (node (node (lf 4228112407) (lf 9150666030031676768320) (lf 4228112407) (lf 4228112407)) (node (lf 98531217785703672605851654) (lf 936849886690279432) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642341) (lf 7674638256163890004000) (lf 66528037642341) (lf 66528037642341)) (lf 1035930178205564986))) (node (node (node (lf 1220741) (lf 7084387479601361141788) (lf 1220741) (lf 1220741)) (node (lf 8633859947400709554314) (lf 128657088397396) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 114912724033677) (lf 7010555458514021908492) (lf 114912724033677) (lf 114912724033677)) (node (lf 135255098540210) (lf 909820590197129258) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 3288473613) (lf 136350985551916) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 136355548954736) (lf 12148170899) (lf 12148170899)) (node (lf 119311307530437) (lf 7453376399873705295892) (lf 119311307530437) (lf 119311307530437)) (node (lf 3277083) (lf 7969903271426765963326) (lf 3277083) (lf 3277083))) (node (node (lf 5972959253) (lf 139650460008506) (lf 5972959253) (lf 5972959253)) (node (lf 106115624206496) (lf 6272586614173472079880) (lf 106115624206496) (lf 106115624206496)) (node (lf 139652943691934) (lf 8191264178321450680342) (lf 139652943691934) (lf 139652943691934)) (lf 837755301926486044)) (node (node (lf 4362346525) (lf 13422477384) (lf 4362346525) (lf 4362346525)) (node (lf 40136939708425) (lf 882780300735184904) (lf 40136939708425) (lf 40136939708425)) (node (lf 130857656139978) (lf 7453367399271520305184) (lf 130857656139978) (lf 130857656139978)) (lf 981894679258415176))) (node (node (node (lf 1138699) (lf 8855337961075482624028) (lf 1138699) (lf 1138699)) (node (lf 3288719399) (lf 9372026969911710318676) (lf 3288719399) (lf 3288719399)) (node (lf 14966989007) (lf 972854492306014220) (lf 14966989007) (lf 14966989007)) (node (lf 2039929) (lf 8781623053369664536624) (lf 2039929) (lf 2039929))) (node (node (lf 14027071633) (lf 8855301945472603127860) (lf 14027071633) (lf 14027071633)) (node (lf 136902151184565) (lf 9150666053121420951658) (lf 136902151184565) (lf 136902151184565)) (node (lf 66526426882133) (lf 7453178242589612261398) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309867) (lf 7969930296323065118788) (lf 3309867) (lf 3309867))) (node (node (lf 120407194820755) (lf 9371846814931498893376) (lf 120407194820755) (lf 120407194820755)) (node (lf 8338874188302428700867) (lf 7453205256490795139080) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 8191075029336124031002) (lf 1876069) (lf 1876069)) (lf 864785695783780396)) (node (node (lf 1859747) (lf 8634103157169387765832) (lf 1859747) (lf 1859747)) (node (lf 57730333745161) (lf 8781623031379431981064) (lf 57730333745161) (lf 57730333745161)) (node (lf 110621361578709332299202606) (lf 972865487422292000) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 14228217940)))) (node (node (node (node (lf 1138821) (lf 15436144742) (lf 1138821) (lf 1138821)) (node (lf 1035923583015338118) (lf 1053954470104973388) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 99740291179273090748661770) (lf 5903633720499123699724) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9372026984762097385646) (lf 8191210143922015158310) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 6346382602072256233604) (lf 9150666010240467468316) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1450033) (lf 1144040757645852758) (lf 1450033) (lf 1450033)) (node (lf 132505178579145) (lf 7969687075554907602964) (lf 132505178579145) (lf 132505178579145)) (node (lf 140204243271870) (lf 1071965575314260038) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 5704687637) (lf 105565599039546) (lf 5704687637) (lf 5704687637)) (node (lf 69823350956091) (lf 5903624711100845686792) (lf 69823350956091) (lf 69823350956091)) (node (lf 51683154083866) (lf 7453250300183650320406) (lf 51683154083866) (lf 51683154083866)) (node (lf 3293515) (lf 8781623070961850581072) (lf 3293515) (lf 3293515))) (node (node (lf 10805813397) (lf 125357211287616) (lf 10805813397) (lf 10805813397)) (node (lf 125908377247941) (lf 7674611221371986198536) (lf 125908377247941) (lf 125908377247941)) (node (lf 1108016365720846534) (lf 7969903251635556663322) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 1026919680415924276))) (node (node (node (lf 1409359877) (lf 1117021359777448042) (lf 1409359877) (lf 1409359877)) (node (lf 58827831894059) (lf 9150621000632472748108) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921869) (lf 6493974566855176880140) (lf 44535388921869) (lf 44535388921869)) (node (lf 974947) (lf 972878685991010346) (lf 974947) (lf 974947))) (node (node (lf 1433739) (lf 954857684774584364) (lf 1433739) (lf 1433739)) (node (lf 132503030833297) (lf 126459138850916) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569923) (lf 8191102047635353419796) (lf 14698569923) (lf 14698569923)) (node (lf 3260685) (lf 7674728344649111994430) (lf 3260685) (lf 3260685))) (node (node (lf 5838659603) (lf 9371864826031473524794) (lf 5838659603) (lf 5838659603)) (node (lf 1144019321196232862) (lf 828744803935240200) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1826911) (lf 855766399552307222) (lf 1826911) (lf 1826911)) (lf 3228009)) (node (node (lf 10805829783) (lf 8412634141893413404744) (lf 10805829783) (lf 10805829783)) (node (lf 127007083520195) (lf 1071957875511640072) (lf 127007083520195) (lf 127007083520195)) (node (lf 13282196226605860044900) (lf 855785095008075808) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 1144016569262653498))) (node (node (node (lf 188423) (lf 9150422815860589019164) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 8486529211176512684116) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 891813890684928012) (lf 5436465227) (lf 5436465227)) (node (lf 8121147479) (lf 855785096081817648) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 9150611975841031946284) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 8855473108646722584676) (lf 1482805) (lf 1482805)) (node (lf 14564368533) (lf 891794097059708948) (lf 14564368533) (lf 14564368533)) (node (lf 3211553) (lf 8191291221909447508030) (lf 3211553) (lf 3211553))) (node (node (lf 1269787) (lf 9371972912422530613306) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 7305604282303086018568) (lf 4765294659) (lf 4765294659)) (node (lf 7181475939) (lf 936831192845123606) (lf 7181475939) (lf 7181475939)) (lf 85771235803164)) (node (node (lf 106113677893777) (lf 1117002666804428872) (lf 106113677893777) (lf 106113677893777)) (node (lf 57730333745223) (lf 8191246156226359771144) (lf 57730333745223) (lf 57730333745223)) (node (lf 1071985919098699946) (lf 7674737335355692335136) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 1080973871060746312))) (node (node (node (lf 614411) (lf 9150539909450900865052) (lf 614411) (lf 614411)) (node (lf 4228243499) (lf 1117012562409111638) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 828744804740546580) (lf 16040714443) (lf 16040714443)) (node (lf 8121024600) (lf 909831590682116158) (lf 8121024600) (lf 8121024600))) (node (node (lf 1812111379) (lf 8412616116499787612212) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 5534653800828964536328) (lf 1531963) (lf 1531963)) (node (lf 8120901719) (lf 828750302432985110) (lf 8120901719) (lf 8120901719)) (node (lf 3309873) (lf 7969903275824812474438) (lf 3309873) (lf 3309873))) (node (node (lf 8043492070650799079562) (lf 9371864829330008408128) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 46734412161093) (lf 720650714149552136) (lf 46734412161093) (lf 46734412161093)) (node (lf 6980149316) (lf 7453232287984164061210) (lf 6980149316) (lf 6980149316)) (lf 11543863340)) (node (node (lf 1417379) (lf 8634112164368642523208) (lf 1417379) (lf 1417379)) (node (lf 119311039013063) (lf 5682263784414951669772) (lf 119311039013063) (lf 119311039013063)) (node (lf 132507192090831) (lf 7305676356389798494246) (lf 132507192090831) (lf 132507192090831)) (lf 1080980468130512980))))) (node (node (node (node (node (lf 90117) (lf 126453166162006) (lf 90117) (lf 90117)) (node (lf 1417349) (lf 9150639012831959007304) (lf 1417349) (lf 1417349)) (node (lf 119310502109321) (lf 828743704692031500) (lf 119310502109321) (lf 119310502109321)) (node (lf 140203907735759) (lf 855785095410728998) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1155085) (lf 125354795368476) (lf 1155085) (lf 1155085)) (node (lf 11879702699) (lf 16107044950) (lf 11879702699) (lf 11879702699)) (node (lf 1712209) (lf 7674521155976508391444) (lf 1712209) (lf 1712209)) (node (lf 136905708208312) (lf 1071961177267748926) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 12013707411) (lf 119858847760436) (lf 12013707411) (lf 12013707411)) (node (lf 105015911276715) (lf 6493884492663606050824) (lf 105015911276715) (lf 105015911276715)) (node (lf 136903762026697) (lf 8191075027137100775446) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227973) (lf 936857581124190278) (lf 3227973) (lf 3227973))) (node (node (lf 18143888236565) (lf 8486457142587358347328) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115943860034904068) (lf 7231871349203642138632) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 61029942616103) (lf 7010555466210603302938) (lf 61029942616103) (lf 61029942616103)) (lf 837768496066019380))) (node (node (node (lf 1204359) (lf 16644104312) (lf 1204359) (lf 1204359)) (node (lf 11879637129) (lf 9150566957436944203852) (lf 11879637129) (lf 11879637129)) (node (lf 120410416439491) (lf 7674521151578461880332) (lf 120410416439491) (lf 120410416439491)) (node (lf 62129856716849) (lf 7969903258232626429990) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 253969) (lf 9150422824656682041388) (lf 253969) (lf 253969)) (node (lf 11216124826914795126800) (lf 1144050653250650198) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 941365585509941392) (lf 828750302298767380) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3227907) (lf 972891881070067792) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283269) (lf 7822320309438543102010) (lf 117110136283269) (lf 117110136283269)) (node (lf 106115691405471) (lf 7305577260705321746440) (lf 106115691405471) (lf 106115691405471)) (node (lf 122610245066955) (lf 855785094336987158) (lf 122610245066955) (lf 122610245066955)) (node (lf 3260753) (lf 1071975465952804952) (lf 3260753) (lf 3260753))) (node (node (lf 2214846491) (lf 8486529200181396406336) (lf 2214846491) (lf 2214846491)) (node (lf 8412670172895966150788) (lf 7305703361494888349704) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870067985174806694) (lf 7453232291282698944544) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1144013270727770164))) (node (node (node (lf 9463472261) (lf 9150359765465805717532) (lf 9463472261) (lf 9463472261)) (node (lf 90068884532267569981440010) (lf 9372062994310682837068) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 43985633050636) (lf 7969714092754625363980) (lf 43985633050636) (lf 43985633050636)) (node (lf 64877763379250) (lf 8191210146121038413866) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 1433759) (lf 9371900847131911159852) (lf 1433759) (lf 1433759)) (node (lf 8855301943827497320592) (lf 128658296356966) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 48933972254741) (lf 7453340371076686266388) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244303) (lf 7453376422963449479230) (lf 3244303) (lf 3244303))) (node (node (lf 2214780949) (lf 9150539925943575281722) (lf 2214780949) (lf 2214780949)) (node (lf 4362469408) (lf 7674521149379438624776) (lf 4362469408) (lf 4362469408)) (node (lf 12913288357382309134366) (lf 7453376400973216923670) (lf 12913288357382309134366) (lf 12913288357382309134366)) (lf 3342703)) (node (node (lf 14966579355) (lf 954873077937373256) (lf 14966579355) (lf 14966579355)) (node (lf 1035937878814244998) (lf 8191210127429340741640) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 60480320979018) (lf 1071957877122252832) (lf 60480320979018) (lf 60480320979018)) (lf 1026926277485690944))) (node (node (node (lf 1368199) (lf 8486367050803601473564) (lf 1368199) (lf 1368199)) (node (lf 11879686315) (lf 8855473099850629562452) (lf 11879686315) (lf 11879686315)) (node (lf 6375989323) (lf 7305766414088694906892) (lf 6375989323) (lf 6375989323)) (node (lf 7986798679) (lf 7453340386469849055280) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805715085) (lf 9372026947921477763116) (lf 10805715085) (lf 10805715085)) (node (lf 12416622741) (lf 9150666049822886068324) (lf 12416622741) (lf 12416622741)) (node (lf 52232775720983) (lf 7969930269934786052116) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227943) (lf 8781623061066245931070) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897477251082) (lf 9150666026733141884986) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 14161584323) (lf 693629116385280008) (lf 14161584323) (lf 14161584323)) (node (lf 15369789603) (lf 6125039693076896153626) (lf 15369789603) (lf 15369789603)) (lf 1035913685262712860)) (node (node (lf 105563922088080) (lf 9150566955237920948296) (lf 105563922088080) (lf 105563922088080)) (node (lf 44535120437257) (lf 8191264170624869285896) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856897103) (lf 7969903254934091546656) (lf 62129856897103) (lf 62129856897103)) (lf 1026932874555457612)))) (node (node (node (node (lf 548871) (lf 1035947770391609434) (lf 548871) (lf 548871)) (node (lf 1876101) (lf 9372062992111659581512) (lf 1876101) (lf 1876101)) (node (lf 972888033719779464) (lf 7453151215494289850380) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 131407411994799) (lf 936849888703545382) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 42334217805837) (lf 139648446742556) (lf 42334217805837) (lf 42334217805837)) (node (lf 11745452199) (lf 1053967664244621398) (lf 11745452199) (lf 11745452199)) (node (lf 12396576851988690042896) (lf 5903651739295679725588) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 69826908110942) (lf 107764488405060) (lf 69826908110942) (lf 69826908110942))) (node (node (lf 14161207443) (lf 131953475846196) (lf 14161207443) (lf 14161207443)) (node (lf 104466155454634) (lf 7305541231908302716936) (lf 104466155454634) (lf 104466155454634)) (node (lf 136354006204616) (lf 7305658333195195957270) (lf 136354006204616) (lf 136354006204616)) (node (lf 3227975) (lf 8781650087062056714310) (lf 3227975) (lf 3227975))) (node (node (lf 17594132414484) (lf 981890277923536960) (lf 17594132414484) (lf 17594132414484)) (node (lf 117111747289283) (lf 8191102041038283653128) (lf 117111747289283) (lf 117111747289283)) (node (lf 131407143526599) (lf 909828290133966874) (lf 131407143526599) (lf 131407143526599)) (lf 954862086377865268))) (node (node (node (lf 1597579) (lf 1117018061242564708) (lf 1597579) (lf 1597579)) (node (lf 1515657) (lf 139651667968076) (lf 1515657) (lf 1515657)) (node (lf 8043708269824413548682) (lf 828747003226963980) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 62129386946608) (lf 8191291208715307974694) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 81605370723245044590002182) (lf 9371810775139363586092) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12953460911) (lf 131956025983066) (lf 12953460911) (lf 12953460911)) (node (lf 1080978823225868432) (lf 7969714097152671875092) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3211529) (lf 118759604682840) (lf 3211529) (lf 3211529))) (node (node (lf 954862087049461892) (lf 8412616119798322495546) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 140200551866543) (lf 8191020976244990836744) (lf 140200551866543) (lf 140200551866543)) (node (lf 1794261) (lf 936849887629803542) (lf 1794261) (lf 1794261)) (lf 3211615)) (node (node (lf 2080595991) (lf 9150620994035402981440) (lf 2080595991) (lf 2080595991)) (node (lf 56629748359235) (lf 882806691161735176) (lf 56629748359235) (lf 56629748359235)) (node (lf 66528037642343) (lf 7453250305681208459296) (lf 66528037642343) (lf 66528037642343)) (lf 981886982677020730))) (node (node (node (lf 10000375941) (lf 8486313007608072929308) (lf 10000375941) (lf 10000375941)) (node (lf 129205167055019) (lf 9150566961834990714964) (lf 129205167055019) (lf 129205167055019)) (node (lf 13758980293) (lf 828755799320117260) (lf 13758980293) (lf 13758980293)) (node (lf 1859795) (lf 7674755355251759988778) (lf 1859795) (lf 1859795))) (node (node (lf 1187857) (lf 9150566939844758159404) (lf 1187857) (lf 1187857)) (node (lf 483379) (lf 131957099724906) (lf 483379) (lf 483379)) (node (lf 46734747664404) (lf 7674728321559367811092) (lf 46734747664404) (lf 46734747664404)) (node (lf 3162395) (lf 891817186803892286) (lf 3162395) (lf 3162395))) (node (node (lf 5972959255) (lf 125356808634426) (lf 5972959255) (lf 5972959255)) (node (lf 106115288670369) (lf 8781325793804024987656) (lf 106115288670369) (lf 106115288670369)) (node (lf 122610177917086) (lf 891795196571336726) (lf 122610177917086) (lf 122610177917086)) (lf 136348770959367)) (node (node (lf 8191210140627843104918) (lf 8855392028460266979400) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453701) (lf 7674728314962298044424) (lf 44535120453701) (lf 44535120453701)) (node (lf 131407411962027) (lf 7969849211738563002400) (lf 131407411962027) (lf 131407411962027)) (lf 1116998270033264704))) (node (node (node (lf 13490004101) (lf 900805693153017884) (lf 13490004101) (lf 13490004101)) (node (lf 96768634470540) (lf 9150639019429028773972) (lf 96768634470540) (lf 96768634470540)) (node (lf 7449862223) (lf 855760901994168332) (lf 7449862223) (lf 7449862223)) (node (lf 16712130791) (lf 8191291214212866113584) (lf 16712130791) (lf 16712130791))) (node (node (lf 11879456905) (lf 7379562419573154644020) (lf 11879456905) (lf 11879456905)) (node (lf 64875347197974) (lf 9150666050922397696102) (lf 64875347197974) (lf 64875347197974)) (node (lf 4353827965996922093590) (lf 5903651740395191353366) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3195179) (lf 7674737355146901635140) (lf 3195179) (lf 3195179))) (node (node (lf 120407060603027) (lf 8412616123096857378880) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 7010483398720960593928) (lf 15235342531) (lf 15235342531)) (node (lf 15772442819) (lf 7305631313796454940698) (lf 15772442819) (lf 15772442819)) (lf 1144000076588236828)) (node (node (lf 1368227) (lf 136352864600136) (lf 1368227) (lf 1368227)) (node (lf 57730333810761) (lf 936823496263729160) (lf 57730333810761) (lf 57730333810761)) (node (lf 110621361578709332567834670) (lf 936836690403262496) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 116557292945492)))) (node (node (node (node (lf 548899) (lf 15301927012) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 981896874993303628) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 666609717644263436) (lf 58829979623499) (lf 58829979623499)) (node (lf 9372026984762366017710) (lf 1071957877524906022) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 81000834017453136398098442) (lf 8855473069064303984668) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452263) (lf 1053968763756265558) (lf 16040452263) (lf 16040452263)) (node (lf 114912858317001) (lf 7010456383720266088468) (lf 114912858317001) (lf 114912858317001)) (node (lf 140204310388927) (lf 972886383511928902) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 1220629) (lf 7379562422871689527354) (lf 1220629) (lf 1220629)) (node (lf 855786745484361882) (lf 8190984947447971807240) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 52232909840411) (lf 747680008495218710) (lf 52232909840411) (lf 52232909840411)) (node (lf 3195211) (lf 8191327257303536304202) (lf 3195211) (lf 3195211))) (node (node (lf 86322065875085) (lf 1144019866924793920) (lf 86322065875085) (lf 86322065875085)) (node (lf 125908377215173) (lf 7010528434717234380808) (lf 125908377215173) (lf 125908377215173)) (node (lf 135805726941351) (lf 7453340374375221149722) (lf 135805726941351) (lf 135805726941351)) (lf 12080701492))) (node (node (node (lf 7158066364012550996100) (lf 1117019160754192486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 32438747504683) (lf 9150611993433217990732) (lf 32438747504683) (lf 32438747504683)) (node (lf 8634058124478159274122) (lf 7969687071156861091852) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507124760752) (lf 7453277332776530870314) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1433745) (lf 112161729380396) (lf 1433745) (lf 1433745)) (node (lf 16174686381) (lf 9371981937213971415130) (lf 16174686381) (lf 16174686381)) (node (lf 6107619411) (lf 828753600833699860) (lf 6107619411) (lf 6107619411)) (node (lf 3178765) (lf 130854232637544) (lf 3178765) (lf 3178765))) (node (node (lf 253975) (lf 7822338323837052616762) (lf 253975) (lf 253975)) (node (lf 1144019871287689374) (lf 6124994647185017716744) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 1745053) (lf 1071957876451164182) (lf 1745053) (lf 1745053)) (lf 3342687)) (node (node (lf 6375596055) (lf 9372062987713613070400) (lf 6375596055) (lf 6375596055)) (node (lf 98531217821735768226848774) (lf 972878683709308936) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 62129454227529) (lf 7969786161343779700768) (lf 62129454227529) (lf 62129454227529)) (lf 1053944576715079738))) (node (node (node (lf 13221666949) (lf 7379535384781250838556) (lf 13221666949) (lf 13221666949)) (node (lf 8633913991695816810634) (lf 131955623329876) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14027432077) (lf 7453277316283856453644) (lf 14027432077) (lf 14027432077)) (node (lf 2023543) (lf 8781559999676346351658) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 139649520484396) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 139654083887216) (lf 12550824099) (lf 12550824099)) (node (lf 119311307530389) (lf 7674737328758622568468) (lf 119311307530389) (lf 119311307530389)) (node (lf 3293467) (lf 8191264200311683235902) (lf 3293467) (lf 3293467))) (node (node (lf 5972860937) (lf 8486529196882861523002) (lf 5972860937) (lf 5972860937)) (node (lf 869299194036617376) (lf 6493947543058389352456) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1144036915530023070) (lf 909809595080851478) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 864776899690758172)) (node (node (lf 35736342732817) (lf 1026930672914841672) (lf 35736342732817) (lf 35736342732817)) (node (lf 48933703852103) (lf 7453376393276635529224) (lf 48933703852103) (lf 48933703852103)) (node (lf 130857656139946) (lf 7969876233336327274528) (lf 130857656139946) (lf 130857656139946)) (lf 13422878792))) (node (node (node (lf 106507) (lf 9150485866255372320796) (lf 106507) (lf 106507)) (node (lf 4228259887) (lf 9372062998708729348180) (lf 4228259887) (lf 4228259887)) (node (lf 16040730831) (lf 5682272796012252938260) (lf 16040730831) (lf 16040730831)) (node (lf 66528373178456) (lf 999895881279586352) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 14027202705) (lf 9371810779537410097204) (lf 14027202705) (lf 14027202705)) (node (lf 16711622837) (lf 9372063010803357253738) (lf 16711622837) (lf 16711622837)) (node (lf 5973401685) (lf 7969687076654419230742) (lf 5973401685) (lf 5973401685)) (node (lf 3178801) (lf 936856481612562500) (lf 3178801) (lf 3178801))) (node (node (lf 120409073901723) (lf 7822338327135587500096) (lf 120409073901723) (lf 120409073901723)) (node (lf 1613893) (lf 7674566185375712411656) (lf 1613893) (lf 1613893)) (node (lf 57181383442500) (lf 720660609754202138) (lf 57181383442500) (lf 57181383442500)) (lf 954857688331354156)) (node (node (lf 11476983971) (lf 8855464086054305038408) (lf 11476983971) (lf 11476983971)) (node (lf 114912455614661) (lf 999873891047030792) (lf 114912455614661) (lf 114912455614661)) (node (lf 110621361574202983892762670) (lf 999887085186564128) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 1026937272601968724)))) (node (node (node (node (lf 1204357) (lf 15435874315) (lf 1204357) (lf 1204357)) (node (lf 1450151) (lf 1080976068271849548) (lf 1450151) (lf 1450151)) (node (lf 99740291233317385855918090) (lf 6493929530858903093260) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 9372022478413690945710) (lf 855775195645329446) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7526974222789667537028) (lf 9372026939125384740892) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 35737416622125) (lf 1117021358502264918) (lf 35737416622125) (lf 35737416622125)) (node (lf 114912724066449) (lf 8781343814799604269076) (lf 114912724066449) (lf 114912724066449)) (node (lf 140204243140798) (lf 936859785516154954) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 99516339626131) (lf 8412580091001303466042) (lf 99516339626131) (lf 99516339626131)) (node (lf 8523358271) (lf 6272559592575707807752) (lf 8523358271) (lf 8523358271)) (node (lf 51683154018330) (lf 8191120063133374562326) (lf 51683154018330) (lf 51683154018330)) (node (lf 3342667) (lf 999913473465630800) (lf 3342667) (lf 3342667))) (node (node (lf 10805813389) (lf 126456722931776) (lf 10805813389) (lf 10805813389)) (node (lf 8412670172896167502018) (lf 7969759126551875895304) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1108016365720846502) (lf 972862188887408666) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1035926879670681652))) (node (node (node (lf 4630585349) (lf 1144042957541720170) (lf 4630585349) (lf 4630585349)) (node (lf 58827831861283) (lf 9371981929517390020684) (lf 58827831861283) (lf 58827831861283)) (node (lf 42336231399437) (lf 828750301761896460) (lf 42336231399437) (lf 42336231399437)) (node (lf 974931) (lf 101166479114282) (lf 974931) (lf 974931))) (node (node (lf 1695883) (lf 8412670155297269645356) (lf 1695883) (lf 1695883)) (node (lf 12953460881) (lf 128658162139236) (lf 12953460881) (lf 12953460881)) (node (lf 14698569875) (lf 7453250299084138692628) (lf 14698569875) (lf 14698569875)) (node (lf 3293453) (lf 7969876249829001691198) (lf 3293453) (lf 3293453))) (node (node (lf 86871553228934) (lf 954865381355978810) (lf 86871553228934) (lf 86871553228934)) (node (lf 1581121) (lf 7010438362724686807048) (lf 1581121) (lf 1581121)) (node (lf 69825364451415) (lf 7305793441184017317910) (lf 69825364451415) (lf 69825364451415)) (lf 3342697)) (node (node (lf 12819112095) (lf 8486421118188385828936) (lf 12819112095) (lf 12819112095)) (node (lf 127007486189767) (lf 7305766411889671651336) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044872) (lf 909828290536620064) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 900825483422728203))) (node (node (node (lf 319495) (lf 9371783744745506291740) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 8634103163766457532500) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436465223) (lf 909828289194442764) (lf 5436465223) (lf 5436465223)) (node (lf 991351) (lf 891813893100847152) (lf 991351) (lf 991351))) (node (node (lf 3288604689) (lf 8855473077860397006892) (lf 3288604689) (lf 3288604689)) (node (lf 434226) (lf 9150621013826612281444) (lf 434226) (lf 434226)) (node (lf 119311307415701) (lf 7674755343157132083220) (lf 119311307415701) (lf 119311307415701)) (node (lf 3277089) (lf 936853183077679166) (lf 3277089) (lf 3277089))) (node (node (lf 50031738724379) (lf 8855473085556978401338) (lf 50031738724379) (lf 50031738724379)) (node (lf 5033730115) (lf 7453178234893030866952) (lf 5033730115) (lf 5033730115)) (node (lf 7181492323) (lf 8191327228716233981974) (lf 7181492323) (lf 7181492323)) (lf 981870490002604060)) (node (node (lf 864779649745649808) (lf 1144024264971305032) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933166964745) (lf 891787499989942280) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 7969885240535582031904) (lf 1957999) (lf 1957999)) (lf 1117002668079775816))) (node (node (node (lf 1155211) (lf 10469687324) (lf 1155211) (lf 1155211)) (node (lf 7449468971) (lf 1144034160575987798) (lf 7449468971) (lf 7449468971)) (node (lf 14966972615) (lf 7010438369321756573716) (lf 14966972615) (lf 14966972615)) (node (lf 136905775325369) (lf 936853188446388286) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1812127763) (lf 9150485879449511854132) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 5682227753418909384712) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426865737) (lf 7010483406417541988374) (lf 66526426865737) (lf 66526426865737)) (node (lf 3211583) (lf 909835983359918150) (lf 3211583) (lf 3211583))) (node (node (lf 8043618172539944263818) (lf 954868679890862144) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 55530505183301) (lf 6272640657369000624136) (lf 55530505183301) (lf 55530505183301)) (node (lf 15369789637) (lf 828755800259641370) (lf 15369789637) (lf 15369789637)) (lf 1035922481624170540)) (node (node (lf 1482915) (lf 8855473093253559795784) (lf 1482915) (lf 1482915)) (node (lf 114912455614601) (lf 5903624713299868942348) (lf 114912455614601) (lf 114912455614601)) (node (lf 132507192090799) (lf 7453250308979743342630) (lf 132507192090799) (lf 132507192090799)) (lf 1106006))))) (node (node (node (node (node (lf 155653) (lf 136348770959446) (lf 155653) (lf 155653)) (node (lf 1876141) (lf 9371999941716876279880) (lf 1876141) (lf 1876141)) (node (lf 119311039013001) (lf 7010429357724455305228) (lf 119311039013001) (lf 119311039013001)) (node (lf 140203907735727) (lf 882806693175001126) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 24740957921293) (lf 126454307012636) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879702695) (lf 16643981398) (lf 11879702695) (lf 11879702695)) (node (lf 62127843434573) (lf 7969669061156398088212) (lf 62127843434573) (lf 62127843434573)) (node (lf 16711876792) (lf 909834889216999492) (lf 16711876792) (lf 16711876792))) (node (node (lf 14161191059) (lf 125356405981236) (lf 14161191059) (lf 14161191059)) (node (lf 105015911276699) (lf 828739306377019400) (lf 105015911276699) (lf 105015911276699)) (node (lf 136354006204616) (lf 720658410730946582) (lf 136354006204616) (lf 136354006204616)) (node (lf 3342661) (lf 8191327255104513048646) (lf 3342661) (lf 3342661))) (node (node (lf 18143888236557) (lf 8855392024062220468288) (lf 18143888236557) (lf 18143888236557)) (node (lf 112713432342723) (lf 7305658325498614562824) (lf 112713432342723) (lf 112713432342723)) (node (lf 65427989127239) (lf 7453277323980437848090) (lf 65427989127239) (lf 65427989127239)) (lf 864790093830291508))) (node (node (node (lf 1597575) (lf 16644137080) (lf 1597575) (lf 1597575)) (node (lf 12416508041) (lf 125358016593996) (lf 12416508041) (lf 12416508041)) (node (lf 129206509461699) (lf 5903651734897633214476) (lf 129206509461699) (lf 129206509461699)) (node (lf 62129454063665) (lf 8191264187117543702566) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 385055) (lf 9371783753541599313964) (lf 385055) (lf 385055)) (node (lf 91882494649641645491191824) (lf 125358956118106) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 8855378520966094717072) (lf 7010483405318030360596) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 3252619) (lf 999913478834339920) (lf 3252619) (lf 3252619))) (node (node (lf 810733704834072708) (lf 900822185827434554) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 140200686117051) (lf 7453151213295266594824) (lf 140200686117051) (lf 140200686117051)) (node (lf 122610245066907) (lf 882806692101259286) (lf 122610245066907) (lf 122610245066907)) (node (lf 3293521) (lf 1071978764487688286) (lf 3293521) (lf 3293521))) (node (node (lf 2214846487) (lf 9150611986836148224064) (lf 2214846487) (lf 2214846487)) (node (lf 8412670172896167501956) (lf 7453277314084833198088) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454243941) (lf 8191102054232423186464) (lf 62129454243941) (lf 62129454243941)) (lf 864793392365174842))) (node (node (node (lf 10000343173) (lf 7084360458003596869660) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 14227783764) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724082885) (lf 828753600296828940) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023651) (lf 855777394668585002) (lf 2023651) (lf 2023651))) (node (node (lf 1695903) (lf 1080958476085805100) (lf 1695903) (lf 1695903)) (node (lf 1466419) (lf 131956831289446) (lf 1466419) (lf 1466419)) (node (lf 48384216547396) (lf 7969849205141493235732) (lf 48384216547396) (lf 48384216547396)) (node (lf 3260687) (lf 7674737351848366751806) (lf 3260687) (lf 3260687))) (node (node (lf 1543675913) (lf 9371900854828492554298) (lf 1543675913) (lf 1543675913)) (node (lf 106115691389105) (lf 7969669054559328321544) (lf 106115691389105) (lf 106115691389105)) (node (lf 105785658223678075989245982) (lf 7674737329858134196246) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3252619)) (node (node (lf 12819095703) (lf 116561655005256) (lf 12819095703) (lf 12819095703)) (node (lf 1035941177416278150) (lf 8781505937789120135176) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 60480320978986) (lf 7305766425083811184672) (lf 60480320978986) (lf 60480320978986)) (lf 1035933476740448320))) (node (node (node (lf 1630343) (lf 8855301932278463594524) (lf 1630343) (lf 1630343)) (node (lf 97318390292621) (lf 9150621005030519259220) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 7453340366678639755276) (lf 7449731147) (lf 7449731147)) (node (lf 974951) (lf 7969849220534656024624) (lf 974951) (lf 974951))) (node (node (lf 11879456909) (lf 9372062976718496792620) (lf 11879456909) (lf 11879456909)) (node (lf 101167217918100) (lf 9372026978707803340900) (lf 101167217918100) (lf 101167217918100)) (node (lf 48934106488855) (lf 936830093333495828) (lf 48934106488855) (lf 48934106488855)) (node (lf 3309863) (lf 999903577860980798) (lf 3309863) (lf 3309863))) (node (node (lf 85232590957989897410068490) (lf 9372062984415078187066) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 15235326147) (lf 6125039683181291503624) (lf 15235326147) (lf 15235326147)) (node (lf 15772475619) (lf 6272613645666841002010) (lf 15772475619) (lf 15772475619)) (lf 1053928084040663068)) (node (node (lf 105563922071696) (lf 125357748158536) (lf 105563922071696) (lf 105563922071696)) (node (lf 57730333745221) (lf 8781559980984648679432) (lf 57730333745221) (lf 57730333745221)) (node (lf 62129856897071) (lf 8191264183819008819232) (lf 62129856897071) (lf 62129856897071)) (lf 1053954472319729740)))) (node (node (node (node (lf 286731) (lf 1053962168901124186) (lf 286731) (lf 286731)) (node (lf 15369412781) (lf 8043735291414593568844) (lf 15369412781) (lf 15369412781)) (node (lf 972891882211819656) (lf 7674512144379207122956) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 140203773485263) (lf 972878685722574886) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 80999653353768227677749252) (lf 8486529180390187106332) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12819226795) (lf 1080989262411497558) (lf 12819226795) (lf 12819226795)) (node (lf 101553901283135817486237712) (lf 6125012668180596998164) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 69826908110910) (lf 1071964475802632260) (lf 69826908110910) (lf 69826908110910))) (node (node (lf 12013756563) (lf 136351522422836) (lf 12013756563) (lf 12013756563)) (node (lf 104466155454618) (lf 7453115184498247565320) (lf 104466155454618) (lf 104466155454618)) (node (lf 16644776136) (lf 7453232285785140805654) (lf 16644776136) (lf 16644776136)) (node (lf 3293511) (lf 7969930299621600002122) (lf 3293511) (lf 3293511))) (node (node (lf 17594132365324) (lf 12885606464) (lf 17594132365324) (lf 17594132365324)) (node (lf 125907840311491) (lf 8781397851398063046664) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143526567) (lf 972878684917268506) (lf 131407143526567) (lf 131407143526567)) (lf 98965106901044))) (node (node (node (lf 1335443) (lf 1144039659006836836) (lf 1335443) (lf 1335443)) (node (lf 12416589961) (lf 8486529206778466173004) (lf 12416589961) (lf 12416589961)) (node (lf 8634004080183119200394) (lf 7010456379322219577356) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507191877809) (lf 999890383721447462) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1187979) (lf 7527172396562072010796) (lf 1187979) (lf 1187979)) (node (lf 16174686383) (lf 136354072559706) (lf 16174686383) (lf 16174686383)) (node (lf 1728595) (lf 8191075026037589147668) (lf 1728595) (lf 1728595)) (node (lf 3227913) (lf 1071975470918910040) (lf 3227913) (lf 3227913))) (node (node (lf 7822230220957683957892) (lf 8855337977568157040698) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 140200551866527) (lf 666607518621007880) (lf 140200551866527) (lf 140200551866527)) (node (lf 1794253) (lf 972878684648833046) (lf 1794253) (lf 1794253)) (lf 3244383)) (node (node (lf 4228112411) (lf 9371981922920320254016) (lf 4228112411) (lf 4228112411)) (node (lf 56630687899719) (lf 891813890416492552) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454243913) (lf 7010555469509138186272) (lf 62129454243913) (lf 62129454243913)) (lf 12483387450))) (node (node (node (lf 1155205) (lf 8855247889082935050268) (lf 1155205) (lf 1155205)) (node (lf 129205167022243) (lf 125358553464916) (lf 129205167022243) (lf 129205167022243)) (node (lf 112713566560397) (lf 7010528436916257636364) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 7969903260431649685546) (lf 1859763) (lf 1859763))) (node (node (lf 1140957193) (lf 125355869110316) (lf 1140957193) (lf 1140957193)) (node (lf 12550840499) (lf 136355146301546) (lf 12550840499) (lf 12550840499)) (node (lf 48384216432660) (lf 7969876226739257507860) (lf 48384216432660) (lf 48384216432660)) (node (lf 3195163) (lf 8781541996272953114686) (lf 3195163) (lf 3195163))) (node (node (lf 5972877321) (lf 131953878499386) (lf 5972877321) (lf 5972877321)) (node (lf 106115624272048) (lf 5903651732698609958920) (lf 106115624272048) (lf 106115624272048)) (node (lf 139652943790238) (lf 7674755344256643710998) (lf 139652943790238) (lf 139652943790238)) (lf 774704907143184412)) (node (node (lf 1318945) (lf 9150539933640156676168) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 7969876220142187741192) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411765419) (lf 855771897110446112) (lf 131407411765419) (lf 131407411765419)) (lf 1144019867797536832))) (node (node (node (lf 13490069641) (lf 109961632350236) (lf 13490069641) (lf 13490069641)) (node (lf 1433647) (lf 9371999948313946046548) (lf 1433647) (lf 1433647)) (node (lf 14027448523) (lf 7969903243938975268876) (lf 14027448523) (lf 14027448523)) (node (lf 17114783975) (lf 8191327243009885143088) (lf 17114783975) (lf 17114783975))) (node (node (lf 14026940553) (lf 105565196386356) (lf 14026940553) (lf 14026940553)) (node (lf 64874541793302) (lf 9372026979807314968678) (lf 64874541793302) (lf 64874541793302)) (node (lf 1777753) (lf 828747003898052630) (lf 1777753) (lf 1777753)) (node (lf 3244331) (lf 7969885260326791331908) (lf 3244331) (lf 3244331))) (node (node (lf 120409073885339) (lf 8855337980866691924032) (lf 120409073885339) (lf 120409073885339)) (node (lf 14161633475) (lf 7231844327605877866504) (lf 14161633475) (lf 14161633475)) (node (lf 15772442787) (lf 7453205266386399789082) (lf 15772442787) (lf 15772442787)) (lf 810742500255236140)) (node (node (lf 1400995) (lf 139651399532616) (lf 1400995) (lf 1400995)) (node (lf 48933703852041) (lf 8191327221019652587528) (lf 48933703852041) (lf 48933703852041)) (node (lf 110620845065368920025317422) (lf 8781587015776552484896) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 116557561380948)))) (node (node (node (node (lf 77978150488493595035746308) (lf 15301959780) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144907794593103878) (lf 13690912844) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 58829979639883) (lf 8781316788803793485836) (lf 58829979639883) (lf 58829979639883)) (node (lf 8855513644349823500462) (lf 7453340380972290916390) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 112711552868493) (lf 9371981903129110954012) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040583343) (lf 1080990361923141718) (lf 16040583343) (lf 16040583343)) (node (lf 132505178595533) (lf 7305604288900155785236) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773386943) (lf 999907981276201030) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 3557007381) (lf 7822284280641524072506) (lf 3557007381) (lf 3557007381)) (node (lf 1564735) (lf 5534689829625983565832) (lf 1564735) (lf 1564735)) (node (lf 50033349713947) (lf 828755799991205910) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244363) (lf 1071967769371410506) (lf 3244363) (lf 3244363))) (node (node (lf 10537361557) (lf 119859653066816) (lf 10537361557) (lf 10537361557)) (node (lf 117111478853765) (lf 7305676339897124077576) (lf 117111478853765) (lf 117111478853765)) (node (lf 131407143297191) (lf 8191210137324945391642) (lf 131407143297191) (lf 131407143297191)) (lf 12080021515))) (node (node (node (lf 1089541) (lf 1144040758518464614) (lf 1089541) (lf 1089541)) (node (lf 32438613270563) (lf 8634112166567665778764) (lf 32438613270563) (lf 32438613270563)) (node (lf 1679437) (lf 6125039685380314759180) (lf 1679437) (lf 1679437)) (node (lf 132507124760752) (lf 891813892698193962) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1695889) (lf 8486421102795223040044) (lf 1695889) (lf 1695889)) (node (lf 106114751766673) (lf 9150639022727563657306) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916739) (lf 7453232284685629177876) (lf 14295916739) (lf 14295916739)) (node (lf 3195149) (lf 7305793463174249873470) (lf 3195149) (lf 3195149))) (node (node (lf 5838725143) (lf 8486421110491804434490) (lf 5838725143) (lf 5838725143)) (node (lf 9371810785588751483038) (lf 6272568599774962565128) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1679517) (lf 7453340372176197894166) (lf 1679517) (lf 1679517)) (lf 3178857)) (node (node (lf 6375858207) (lf 8043699260418551283784) (lf 6375858207) (lf 6375858207)) (node (lf 98531217821735768159698950) (lf 999900281473581064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66527500738633) (lf 792721502327144480) (lf 66527500738633) (lf 66527500738633)) (lf 1080966174479351866))) (node (node (node (lf 1613957) (lf 102265050841116) (lf 1613957) (lf 1613957)) (node (lf 8633913990596238000266) (lf 136353669906516) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 936861435992506508) (lf 792710507210866700) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523817079) (lf 8191327239711350259754) (lf 8523817079) (lf 8523817079))) (node (node (lf 2214731785) (lf 8486529189186280128556) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 139654620758136) (lf 12550824083) (lf 12550824083)) (node (lf 14295916693) (lf 7969885233938512265236) (lf 14295916693) (lf 14295916693)) (node (lf 3326235) (lf 909831585313407038) (lf 3326235) (lf 3326235))) (node (node (lf 5972959241) (lf 8855464078357723643962) (lf 5972959241) (lf 5972959241)) (node (lf 106115221553312) (lf 828747002958528520) (lf 106115221553312) (lf 106115221553312)) (node (lf 1859683) (lf 8781559988681230073878) (lf 1859683) (lf 1859683)) (lf 918820095219302428)) (node (node (lf 10625612834976808796176) (lf 1035937872303800392) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 57729796874311) (lf 7674737322161552801800) (lf 57729796874311) (lf 57729796874311)) (node (lf 130857655943338) (lf 882793494874718240) (lf 130857655943338) (lf 130857655943338)) (lf 13422911560))) (node (node (node (lf 221195) (lf 9150503880653881835548) (lf 221195) (lf 221195)) (node (lf 7449485359) (lf 14630469718) (lf 7449485359) (lf 7449485359)) (node (lf 13893198023) (lf 5903633724897170210836) (lf 13893198023) (lf 13893198023)) (node (lf 8121139304) (lf 8781650074967428808752) (lf 8121139304) (lf 8121139304))) (node (node (lf 7674638256168252833928) (lf 900818887292551220) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 16711688377) (lf 9372063014101892137072) (lf 16711688377) (lf 16711688377)) (node (lf 66526426882121) (lf 8191048005539336503318) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211569) (lf 972885278631592004) (lf 3211569) (lf 3211569))) (node (node (lf 120409073868947) (lf 112163071557696) (lf 120409073868947) (lf 120409073868947)) (node (lf 42336097181763) (lf 7969714090555602108424) (lf 42336097181763) (lf 42336097181763)) (node (lf 6980149346) (lf 828753601236353050) (lf 6980149346) (lf 6980149346)) (lf 94567328825388)) (node (node (lf 12013887651) (lf 9150611991234194735176) (lf 12013887651) (lf 12013887651)) (node (lf 119310502125765) (lf 8781650052977196253192) (lf 119310502125765) (lf 119310502125765)) (node (lf 132507192090855) (lf 1071944679627227168) (lf 132507192090855) (lf 132507192090855)) (lf 1035944471588290644)))) (node (node (node (node (lf 1335429) (lf 15436177510) (lf 1335429) (lf 1335429)) (node (lf 1515687) (lf 1117004865827684428) (lf 1515687) (lf 1515687)) (node (lf 99740291233317385788735498) (lf 828744804203675660) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 7453376409769309945894) (lf 1974385) (lf 1974385))) (node (node (lf 7527046280383705464964) (lf 9372062967922403770396) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 62126769446959) (lf 1144042956669141078) (lf 62126769446959) (lf 62126769446959)) (node (lf 132505178579089) (lf 6125039689778361270292) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203706269886) (lf 972888582535184458) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 117110136283283) (lf 8486367067296275890234) (lf 117110136283283) (lf 117110136283283)) (node (lf 8523341883) (lf 828743704423596040) (lf 8523341883) (lf 8523341883)) (node (lf 50033282596890) (lf 7010555464011580047382) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178833) (lf 8781650092559614853200) (lf 3178833) (lf 3178833))) (node (node (lf 10537312397) (lf 128655746220096) (lf 10537312397) (lf 10537312397)) (node (lf 7822338331541218279556) (lf 8191120055436793167880) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1071983720075411622) (lf 6272640670563140157472) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 1053941278180196404))) (node (node (node (lf 1409392645) (lf 1117024658312331376) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 9150639015030982262860) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388872717) (lf 7010483400919983849484) (lf 44535388872717) (lf 44535388872717)) (node (lf 974899) (lf 7305766430581369323562) (lf 974899) (lf 974899))) (node (node (lf 1302663) (lf 8486457131592242069548) (lf 1302663) (lf 1302663)) (node (lf 16174817457) (lf 131956697071716) (lf 16174817457) (lf 16174817457)) (node (lf 981901281160872082) (lf 7453277320681902964756) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3326221) (lf 8191237178713918963774) (lf 3326221) (lf 3326221))) (node (node (lf 86871553228934) (lf 8043735281518988918842) (lf 86871553228934) (lf 86871553228934)) (node (lf 35738356162593) (lf 7231799291609604079624) (lf 35738356162593) (lf 35738356162593)) (node (lf 69825364451407) (lf 7453367393773962166294) (lf 69825364451407) (lf 69825364451407)) (lf 3244399)) (node (node (lf 14966595743) (lf 8633995070778330677320) (lf 14966595743) (lf 14966595743)) (node (lf 127007486173379) (lf 7453340364479616499720) (lf 127007486173379) (lf 127007486173379)) (node (lf 13282196226605860028488) (lf 972878685319921696) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 918839886428602432))) (node (node (node (lf 581639) (lf 7379562406379015110684) (lf 581639) (lf 581639)) (node (lf 3221594154) (lf 8855464092651374805076) (lf 3221594154) (lf 3221594154)) (node (lf 6376005711) (lf 936849886958714892) (lf 6376005711) (lf 6376005711)) (node (lf 8523800679) (lf 909828291610361904) (lf 8523800679) (lf 8523800679))) (node (node (lf 5436088337) (lf 9150620983040286703660) (lf 5436088337) (lf 5436088337)) (node (lf 3557179412) (lf 9371981942711529554020) (lf 3557179412) (lf 3557179412)) (node (lf 14295802005) (lf 7969903248337021779988) (lf 14295802005) (lf 14295802005)) (node (lf 3326241) (lf 8781587032269226901566) (lf 3326241) (lf 3326241))) (node (node (lf 50031738740763) (lf 9150620990736868098106) (lf 50031738740763) (lf 50031738740763)) (node (lf 5033746499) (lf 7674539163777948139528) (lf 5033746499) (lf 5033746499)) (node (lf 15504023779) (lf 972859989864153110) (lf 15504023779) (lf 15504023779)) (lf 10470088732)) (node (node (lf 88521290514576) (lf 119860189937736) (lf 88521290514576) (lf 88521290514576)) (node (lf 57729259986953) (lf 8781541966586139164680) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129856929895) (lf 8191246169420499304480) (lf 62129856929895) (lf 62129856929895)) (lf 112159514869836))) (node (node (node (lf 1269899) (lf 1080949679992782876) (lf 1269899) (lf 1269899)) (node (lf 4228243495) (lf 15301640278) (lf 4228243495) (lf 4228243495)) (node (lf 16040714439) (lf 7231799298206673846292) (lf 16040714439) (lf 16040714439)) (node (lf 16712122584) (lf 972881985465417790) (lf 16712122584) (lf 16712122584))) (node (node (lf 5570256915) (lf 112162266251316) (lf 5570256915) (lf 5570256915)) (node (lf 34088820293674) (lf 5903588682303826657288) (lf 34088820293674) (lf 34088820293674)) (node (lf 5973385289) (lf 7305631311597431685142) (lf 5973385289) (lf 5973385289)) (node (lf 3277119) (lf 8781560015069509140550) (lf 3277119) (lf 3277119))) (node (node (lf 8043618171440365453450) (lf 8043735284817523802176) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 55531042054213) (lf 6494001586253917896712) (lf 55531042054213) (lf 55531042054213)) (node (lf 15369781444) (lf 7010528444612839030810) (lf 15369781444) (lf 15369781444)) (lf 1053936880133685292)) (node (node (lf 1876131) (lf 9150620998433449492552) (lf 1876131) (lf 1876131)) (node (lf 119310502125705) (lf 6124985642184786214924) (lf 119310502125705) (lf 119310502125705)) (node (lf 140203907735783) (lf 8781415882289246978086) (lf 140203907735783) (lf 140203907735783)) (lf 1138774))))) (node (node (node (node (node (lf 286725) (lf 14630871130) (lf 286725) (lf 286725)) (node (lf 1482885) (lf 9150666034429723279432) (lf 1482885) (lf 1482885)) (node (lf 972891882211819716) (lf 7231790286609372577804) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 140203773485287) (lf 891813892429758502) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 42333143965709) (lf 131951865233436) (lf 42333143965709) (lf 42333143965709)) (node (lf 12819243183) (lf 17046683734) (lf 12819243183) (lf 12819243183)) (node (lf 62127843434569) (lf 8191029990041315360788) (lf 62127843434569) (lf 62127843434569)) (node (lf 2089087) (lf 936856486981271620) (lf 2089087) (lf 2089087))) (node (node (lf 10403111059) (lf 126455917625396) (lf 10403111059) (lf 10403111059)) (node (lf 105015911211163) (lf 7010393326728413020168) (lf 105015911211163) (lf 105015911211163)) (node (lf 14564360392) (lf 828753600967917590) (lf 14564360392) (lf 14564360392)) (node (lf 3162439) (lf 972886378143219782) (lf 3162439) (lf 3162439))) (node (node (lf 15944730714125) (lf 9150539929242110165056) (lf 15944730714125) (lf 15944730714125)) (node (lf 117111478853827) (lf 7453232278088559411208) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273252903) (lf 792718203792261146) (lf 57731273252903) (lf 57731273252903)) (lf 900818890849321012))) (node (node (node (lf 1204363) (lf 17046790270) (lf 1204363) (lf 1204363)) (node (lf 1515697) (lf 128656551526476) (lf 1515697) (lf 1515697)) (node (lf 129207314800843) (lf 6125012663782550487052) (lf 129207314800843) (lf 129207314800843)) (node (lf 62129789796432) (lf 909818391173873702) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 647199) (lf 7822284272944942678060) (lf 647199) (lf 647199)) (node (lf 11216124835161333678096) (lf 126458467762266) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1080978823360118928) (lf 7305631310497920057364) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3318163) (lf 114361558171728) (lf 3318163) (lf 3318163))) (node (node (lf 954848892909928580) (lf 8043681238323460374586) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 140200686117039) (lf 7674512142180183867400) (lf 140200686117039) (lf 140200686117039)) (node (lf 122610245001371) (lf 891813891356016662) (lf 122610245001371) (lf 122610245001371)) (lf 3342673)) (node (node (lf 4228128799) (lf 9371972915721065496640) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 7674638242969750470664) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 747685506053357600) (lf 66527500755045) (lf 66527500755045)) (lf 918836587893719098))) (node (node (node (lf 1122437) (lf 7379508363183486566428) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 1117009263874195540) (lf 129204361732267) (lf 129204361732267)) (node (lf 14027432139) (lf 7010510422517748121612) (lf 14027432139) (lf 14027432139)) (node (lf 2023635) (lf 8781505956480817807402) (lf 2023635) (lf 2023635))) (node (node (lf 1695919) (lf 1116987273641639980) (lf 1695919) (lf 1695919)) (node (lf 434227) (lf 136354877866086) (lf 434227) (lf 434227)) (node (lf 48384216547348) (lf 7305793440084505690132) (lf 48384216547348) (lf 48384216547348)) (node (lf 3293455) (lf 7969885257028256448574) (lf 3293455) (lf 3293455))) (node (node (lf 5972877333) (lf 1080966172667199546) (lf 5972877333) (lf 5972877333)) (node (lf 106115691389089) (lf 8191029983444245594120) (lf 106115691389089) (lf 106115691389089)) (node (lf 140202699612319) (lf 7969885235038023893014) (lf 140202699612319) (lf 140202699612319)) (lf 3187075)) (node (node (lf 14966579351) (lf 8412670170690432434248) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 7305793433487435923464) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 58830449360938) (lf 7453340377673756033056) (lf 58830449360938) (lf 58830449360938)) (lf 1053947875249963072))) (node (node (node (lf 1122313) (lf 9150449837458353291292) (lf 1122313) (lf 1122313)) (node (lf 11611234445) (lf 9371981933915436531796) (lf 11611234445) (lf 11611234445)) (node (lf 6375989319) (lf 7969849200743446724620) (lf 6375989319) (lf 6375989319)) (node (lf 974935) (lf 855780693203468336) (lf 974935) (lf 974935))) (node (node (lf 14026940557) (lf 7379535397975390371892) (lf 14026940557) (lf 14026940557)) (node (lf 4228177943) (lf 9372063007504822370404) (lf 4228177943) (lf 4228177943)) (node (lf 52232641372183) (lf 972858890352525332) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326247) (lf 8781650082664010203198) (lf 3326247) (lf 3326247))) (node (node (lf 102815008792731) (lf 7822320312737077985344) (lf 102815008792731) (lf 102815008792731)) (node (lf 13624729795) (lf 6493974564656153624584) (lf 13624729795) (lf 13624729795)) (node (lf 15504007363) (lf 6493974574551758274586) (lf 15504007363) (lf 15504007363)) (lf 1080949681804935196)) (node (node (lf 1335331) (lf 128656283091016) (lf 1335331) (lf 1335331)) (node (lf 48933166948361) (lf 7969930263337716285448) (lf 48933166948361) (lf 48933166948361)) (node (lf 69826572574799) (lf 909815092638990368) (lf 69826572574799) (lf 69826572574799)) (lf 1080976070084001868)))) (node (node (node (node (lf 548875) (lf 1117012563684425818) (lf 548875) (lf 548875)) (node (lf 15369412741) (lf 116561923440716) (lf 15369412741) (lf 15369412741)) (node (lf 972891882211803272) (lf 7969660049559096819724) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 140203773452495) (lf 999900283486847014) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 81000833945388945089052676) (lf 8855464061865049227292) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 16040452267) (lf 1117018059967332438) (lf 16040452267) (lf 16040452267)) (node (lf 12396716465226540187664) (lf 6272586620770541846548) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 69826907979838) (lf 909835988728627270) (lf 69826907979838) (lf 69826907979838))) (node (node (lf 14161240211) (lf 139650057355316) (lf 14161240211) (lf 14161240211)) (node (lf 104466155389082) (lf 7674476113383164837896) (lf 104466155389082) (lf 104466155389082)) (node (lf 136354006204616) (lf 7969741119849947774998) (lf 136354006204616) (lf 136354006204616)) (node (lf 3342663) (lf 936859780147445834) (lf 3342663) (lf 3342663))) (node (node (lf 88521223397525) (lf 1080969471202082880) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377182403) (lf 6494019600652427411464) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008828350631) (lf 999900282681540634) (lf 127008828350631) (lf 127008828350631)) (lf 981883684142137396))) (node (node (node (lf 1597587) (lf 1053968765970890854) (lf 1597587) (lf 1597587)) (node (lf 101166882275464) (lf 8634103159368411021388) (lf 101166882275464) (lf 101166882275464)) (node (lf 8634058124478226456714) (lf 7305604284502109274124) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175186128) (lf 8781650069469870669862) (lf 16175186128) (lf 16175186128))) (node (node (lf 1187975) (lf 109962706092076) (lf 1187975) (lf 1187975)) (node (lf 132504104607919) (lf 139652607492186) (lf 132504104607919) (lf 132504104607919)) (node (lf 5839167571) (lf 720657311219318804) (lf 5839167571) (lf 5839167571)) (node (lf 3293449) (lf 122058139566174) (lf 3293449) (lf 3293449))) (node (node (lf 954862087519248516) (lf 9150485882748046737466) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 864796144299262110) (lf 5682272789415183171592) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1794205) (lf 999900282413105174) (lf 1794205) (lf 1794205)) (lf 3277151)) (node (node (lf 6375596059) (lf 9150639008433912496192) (lf 6375596059) (lf 6375596059)) (node (lf 98530627489893313900199942) (lf 909828288926007304) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500755017) (lf 7453277327278972731424) (lf 66527500755017) (lf 66527500755017)) (lf 1026922978950807610))) (node (node (node (lf 13221601413) (lf 9371756723147742019612) (lf 13221601413) (lf 13221601413)) (node (lf 6862972516324592599178) (lf 126458065109076) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14027432133) (lf 7453250294686092181516) (lf 14027432133) (lf 14027432133)) (node (lf 1728691) (lf 8191264189316566958122) (lf 1728691) (lf 1728691))) (node (node (lf 2214731789) (lf 131952938975276) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 139653681234026) (lf 12148170915) (lf 12148170915)) (node (lf 14564368595) (lf 882786897804951572) (lf 14564368595) (lf 14564368595)) (node (lf 3244315) (lf 7674755366246876266558) (lf 3244315) (lf 3244315))) (node (node (lf 2214764553) (lf 136351925076026) (lf 2214764553) (lf 2214764553)) (node (lf 106115624272032) (lf 6125012661583527231496) (lf 106115624272032) (lf 106115624272032)) (node (lf 1144036915530023070) (lf 7969903249436533407766) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 810733704162213916)) (node (node (lf 35736342749213) (lf 9371900862525073948744) (lf 35736342749213) (lf 35736342749213)) (node (lf 57729259987013) (lf 8191237149027105013768) (lf 57729259987013) (lf 57729259987013)) (node (lf 129207851638955) (lf 8781505950983259668512) (lf 129207851638955) (lf 129207851638955)) (lf 109960223178824))) (node (node (node (lf 900799099506311300) (lf 8412616103305648078876) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3288719403) (lf 9150666041026793046100) (lf 3288719403) (lf 3288719403)) (node (lf 14027448519) (lf 8191327223218675843084) (lf 14027448519) (lf 14027448519)) (node (lf 139654621749478) (lf 972874283515314224) (lf 139654621749478) (lf 139654621749478))) (node (node (lf 11879587985) (lf 8486367063997741006900) (lf 11879587985) (lf 11879587985)) (node (lf 12953526453) (lf 9372063008604333998182) (lf 12953526453) (lf 12953526453)) (node (lf 48934106603593) (lf 7010456384819777716246) (lf 48934106603593) (lf 48934106603593)) (node (lf 3260715) (lf 891820485338775620) (lf 3260715) (lf 3260715))) (node (node (lf 102815008776339) (lf 9150485886046581620800) (lf 102815008776339) (lf 102815008776339)) (node (lf 15235375299) (lf 7305631303900850290696) (lf 15235375299) (lf 15235375299)) (node (lf 8634112179769926238370) (lf 7969714100451206758426) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 837764098019508268)) (node (node (lf 1466531) (lf 8486529204579442917448) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 972852293282758664) (lf 57729796874249) (lf 57729796874249)) (node (lf 110621361578709332567638062) (lf 8191327234213792120864) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 14228185172)))) (node (node (node (node (lf 1106053) (lf 15435874311) (lf 1106053) (lf 1106053)) (node (lf 15503581351) (lf 1035940071327055948) (lf 15503581351) (lf 15503581351)) (node (lf 99739700883462732043010058) (lf 5682272791614206427148) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 9372026984762365821102) (lf 7969849215037097885734) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 112711552835717) (lf 9150638988642703196188) (lf 112711552835717) (lf 112711552835717)) (node (lf 8781505959783715651750) (lf 1117019159478976598) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178595529) (lf 7453178241490100633620) (lf 132505178595529) (lf 132505178595529)) (node (lf 140204243271902) (lf 108864000032838) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 5704491029) (lf 864793388808405050) (lf 5704491029) (lf 5704491029)) (node (lf 4362592315) (lf 5682263782215928414216) (lf 4362592315) (lf 4362592315)) (node (lf 51683154083914) (lf 7305676347593705472022) (lf 51683154083914) (lf 51683154083914)) (node (lf 3260747) (lf 972891875701358672) (lf 3260747) (lf 3260747))) (node (node (lf 88521223348365) (lf 9150566950839874437184) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907571875973) (lf 7453250292487068925960) (lf 125907571875973) (lf 125907571875973)) (node (lf 135805189808295) (lf 7674755346455666966554) (lf 135805189808295) (lf 135805189808295)) (lf 12080734260))) (node (node (node (lf 872488965) (lf 1080992562758418538) (lf 872488965) (lf 872488965)) (node (lf 58827831877675) (lf 8855473095452583051340) (lf 58827831877675) (lf 58827831877675)) (node (lf 44535388921925) (lf 6272613637970259607564) (lf 44535388921925) (lf 44535388921925)) (node (lf 16174940336) (lf 909828291207708714) (lf 16174940336) (lf 16174940336))) (node (node (lf 1302667) (lf 9150503889449974857772) (lf 1302667) (lf 1302667)) (node (lf 132504104607917) (lf 9150666044325327929434) (lf 132504104607917) (lf 132504104607917)) (node (lf 14295916691) (lf 7969741118750436147220) (lf 14295916691) (lf 14295916691)) (node (lf 3244301) (lf 7453367415764194721854) (lf 3244301) (lf 3244301))) (node (node (lf 712727) (lf 9150503897146556252218) (lf 712727) (lf 712727)) (node (lf 1144019871287591070) (lf 6493929528659879837704) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 119860996178076) (lf 8191210135125922136086) (lf 119860996178076) (lf 119860996178076)) (lf 3211625)) (node (node (lf 10805829787) (lf 112163608428616) (lf 10805829787) (lf 10805829787)) (node (lf 113812943986883) (lf 101164197412872) (lf 113812943986883) (lf 113812943986883)) (node (lf 66528037642313) (lf 8781442900588476366880) (lf 66528037642313) (lf 66528037642313)) (lf 1116994971498381370))) (node (node (node (lf 73735) (lf 8855274910680699322396) (lf 73735) (lf 73735)) (node (lf 8633913991695749628042) (lf 139652204838996) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1695823) (lf 882806691430170636) (lf 1695823) (lf 1695823)) (node (lf 8121147495) (lf 972870984980430890) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 8855464070661142249516) (lf 3288473609) (lf 3288473609)) (node (lf 837768498751226002) (lf 8634112179761805312100) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14564368581) (lf 8191246162823429537812) (lf 14564368581) (lf 14564368581)) (node (lf 3178785) (lf 7969930293024530235454) (lf 3178785) (lf 3178785))) (node (node (lf 48380659286036) (lf 9150611983537613340730) (lf 48380659286036) (lf 48380659286036)) (node (lf 1597507) (lf 7010456377123196321800) (lf 1597507) (lf 1597507)) (node (lf 6913040483) (lf 8191291199919214952470) (lf 6913040483) (lf 6913040483)) (lf 954848892238331932)) (node (node (lf 106113677910173) (lf 1080973869248593992) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120453641) (lf 7969885227341442498568) (lf 44535120453641) (lf 44535120453641)) (node (lf 129207784521898) (lf 7453376406470775062560) (lf 129207784521898) (lf 129207784521898)) (lf 1035937874518523976))) (node (node (node (lf 352267) (lf 8855392004271011168284) (lf 352267) (lf 352267)) (node (lf 3154468903) (lf 1035947767908483158) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 6124994653782087483412) (lf 14966972619) (lf 14966972619)) (node (lf 8121139288) (lf 891817192172601406) (lf 8121139288) (lf 8121139288))) (node (node (lf 1204243) (lf 109963242962996) (lf 1204243) (lf 1204243)) (node (lf 136352328261812) (lf 5460866824533992112136) (lf 136352328261812) (lf 136352328261812)) (node (lf 5973401673) (lf 6493974572352735019030) (lf 5973401673) (lf 5973401673)) (node (lf 3244337) (lf 7674755370644922777670) (lf 3244337) (lf 3244337))) (node (node (lf 6862900449933387776138) (lf 9150503900445091135552) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 55530505150531) (lf 8191075019440519381000) (lf 55530505150531) (lf 55530505150531)) (node (lf 6778798148) (lf 7010510430214329516058) (lf 6778798148) (lf 6778798148)) (lf 981879286095626284)) (node (node (lf 15235113123) (lf 9371972920119112007752) (lf 15235113123) (lf 15235113123)) (node (lf 110514274869385) (lf 5534689831825006821388) (lf 110514274869385) (lf 110514274869385)) (node (lf 140203907735787) (lf 828755801064947750) (lf 140203907735787) (lf 140203907735787)) (lf 1035944471856726100)))) (node (node (node (node (lf 1597573) (lf 15704612970) (lf 1597573) (lf 1597573)) (node (lf 1368201) (lf 1144026463994560588) (lf 1368201) (lf 1368201)) (node (lf 129206375243971) (lf 7231799293808627335180) (lf 129206375243971) (lf 129206375243971)) (node (lf 62129856913489) (lf 8191246172719034187814) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 7527046286980976582794) (lf 98967589650476) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 62126769446957) (lf 1117024657037197398) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178546321) (lf 6272613642368306118676) (lf 132505178546321) (lf 132505178546321)) (node (lf 3187075) (lf 111063023288394) (lf 3187075) (lf 3187075))) (node (node (lf 99516339626117) (lf 9150449853951027707962) (lf 99516339626117) (lf 99516339626117)) (node (lf 96114251527134608856825886) (lf 7010429355525432049672) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 423388398255423514) (lf 7453277321781414592534) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3211601) (lf 999917871512141912) (lf 3211601) (lf 3211601))) (node (node (lf 720662262378037388) (lf 136352327729216) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8412634141899923931268) (lf 7010555456314998652936) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1108012517094375590) (lf 828753601639006240) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 1080962875944468532))) (node (node (node (lf 4630618117) (lf 1144046256076603504) (lf 4630618117) (lf 4630618117)) (node (lf 90068884478223274941366282) (lf 9150666036628746534988) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 43985633099844) (lf 7305631306099873546252) (lf 43985633099844) (lf 43985633099844)) (node (lf 811091) (lf 7453340383171314171946) (lf 811091) (lf 811091))) (node (node (lf 1433735) (lf 8855392013067104190508) (lf 1433735) (lf 1433735)) (node (lf 16174686353) (lf 136354743648356) (lf 16174686353) (lf 16174686353)) (node (lf 1744981) (lf 909828289731313684) (lf 1744981) (lf 1744981)) (node (lf 3162383) (lf 882809987549134910) (lf 3162383) (lf 3162383))) (node (node (lf 10134634630) (lf 8412670162993851039802) (lf 10134634630) (lf 10134634630)) (node (lf 4362584112) (lf 7305586267904576503816) (lf 4362584112) (lf 4362584112)) (node (lf 12913148743045081579550) (lf 7674728322658879438870) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3285391)) (node (node (lf 10671579287) (lf 8855355999663247949896) (lf 10671579287) (lf 10671579287)) (node (lf 927851487757353094) (lf 7674701293364533772296) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1925227) (lf 999900283084193824) (lf 1925227) (lf 1925227)) (lf 981890281211904064))) (node (node (node (lf 1122439) (lf 864776896133988380) (lf 1122439) (lf 1122439)) (node (lf 3020242956) (lf 9150611997831264501844) (lf 3020242956) (lf 3020242956)) (node (lf 7449747535) (lf 972878683977744396) (lf 7449747535) (lf 7449747535)) (node (lf 8523800663) (lf 972878686393663536) (lf 8523800663) (lf 8523800663))) (node (node (lf 5436219409) (lf 9371981911925203976236) (lf 5436219409) (lf 5436219409)) (node (lf 12416622771) (lf 8855491123045232099428) (lf 12416622771) (lf 12416622771)) (node (lf 972894631594852500) (lf 8191264177221939052564) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3162407) (lf 8191327250706466537534) (lf 3162407) (lf 3162407))) (node (node (lf 85231410240267290920763402) (lf 9371981919621785370682) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13356277955) (lf 7969687068957837836296) (lf 13356277955) (lf 13356277955)) (node (lf 15772459235) (lf 999881587628425238) (lf 15772459235) (lf 15772459235)) (lf 10470121500)) (node (node (lf 105563922088092) (lf 8412697192288196706376) (lf 105563922088092) (lf 105563922088092)) (node (lf 48933703852101) (lf 7674755336560062316552) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574827) (lf 891800694129475616) (lf 69826572574827) (lf 69826572574827)) (lf 981896878281670732))) (node (node (node (lf 1400971) (lf 1116978477548617756) (lf 1400971) (lf 1400971)) (node (lf 7449468967) (lf 15435874390) (lf 7449468967) (lf 7449468967)) (node (lf 16040845519) (lf 7305586274501646270484) (lf 16040845519) (lf 16040845519)) (node (lf 16712122552) (lf 999903583229689918) (lf 16712122552) (lf 16712122552))) (node (node (lf 10134659219) (lf 116560312827956) (lf 10134659219) (lf 10134659219)) (node (lf 34088820293658) (lf 6124949611188743929864) (lf 34088820293658) (lf 34088820293658)) (node (lf 8120901717) (lf 7453205264187376533526) (lf 8120901717) (lf 8120901717)) (node (lf 3350935) (lf 7969930297422576746566) (lf 3350935) (lf 3350935))) (node (node (lf 8043618172539877081226) (lf 116561118134336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55531042086981) (lf 828753600028393480) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 7453250302382673575962) (lf 1892455) (lf 1892455)) (lf 1116987274916986924)) (node (node (lf 15369412771) (lf 9371981927318366765128) (lf 15369412771) (lf 15369412771)) (node (lf 119311039013061) (lf 6272559594774731063308) (lf 119311039013061) (lf 119311039013061)) (node (lf 132507192058063) (lf 828759099599880230) (lf 132507192058063) (lf 132507192058063)) (lf 125353654517846))))))
set_option maxRecDepth 524288 in
private def p30000 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19142eb42a586ea41a428883c71c0237ec5c38d79189209cc03b82fb00ae035c0d6803704b6090437586f10e921cc436086f50df61aec055902b011a06040c28da30a7a38942438273063e0a9434384851e7e388229ec0d700ae09cc055853d063e121e19d81de878f0b9c8338cf0875301941e343759c2a398c6c98e3f177a34d4632805b04e201d40f480d7035603ec01b825b047e3f1437686eb0de215fc3a287490e621a8c35686c10dea1aec00a806901560a8c04883750752121c75b8ec30a9a3b3a839c16520e3401c121506f837a1542836cf6b0aa141ae2fb869ca0d341a46bc82e719e141a603a81ad20ce38046fd8d0d189209cc17d80fb04b605941209007a00e1b42833c1ad00ea016c13e82e71a3e2d0468c8c2101ae0bec0f4803704b6090c37686eb0de21d143a487310d5a1b0437a86bb00d202ac15182a1011a02440e883c908ae1874243843519fe353407884a4a0cb3824831c2e71a511c6e37f871a8d971d1c3655061805e0e8a82fc07d0386413a82ec1b90275416e0dc80c89fbb0f547ee4fef9fde090a79cc07f1e713cf60248f3ca0b30a3c30d46f38156188c37945158a2a190a82bc05b0429415606f845d01551b1636280aaa0a703cc23780c8a0a312cc79d504f81e6413623880c890a30c6c428504b855a0322824c0c70671411e1438338a08b188c24650438e0e1aa2820c6cd0e1140fe0c081daa07b0964150501f86ba407a81dc0f3206d40e638487138e921c4a81bc07f05060322217c081085d40d607280c88d7f015c05586bf0e8e1aa403480071f610ae615c80c8a06703bc0ee4433810210ca818c063050a0322817c33d10b940b63338642a05700dc04850299fce1bb2813c0d708c21a92812c0d708ce161c35250238e3a1232364c6c90155408605586bf0e8e1aa4034501f8b82107280cc0b1016e406280ecfe70e411a961ee80570d4922ae35f80aa9143228418e88aa8de71bcc1534fb19f62085280dc0511ebd1bde7f386f6a033114404d5017867a0a9a37ec73f0df93eee00a80ab1f761a8280ac7310de1404e07f900ea0230a2430d500f80c2071c09e47038e8a1c0a806c0ff1fe51c3e37f870ea0171b040554fbd85f602ac7de815e9e8f02ac2478f470d7d08f617d823ca01301dc11e50078e7e1bba802c7270dfe1af2801c08d20031bc439886ba9fff01ec07282691fbd3dbe25884ff098d1b1e36380aa8dd31ba47b782a09ffb169c33a4ffb85960c7417f4ff981c63f0a7fbc47301913fd607086a69f5302c405b8fa89fe701840e2813a9fe30b2416d4fef81563eec3754fed8e8e1ba27f5c33b054d3fa63a286e29fcf1d143564fe581e2078a7f1c0c506712a4e2c484e715253f263758fc905453f860228f668d6b1d2435a4fab9f560a8a7efc04d01313f1603b805b03d23f5c11f86e10e171d2437546e580b63f5a36fc1a3030a02ac04786bf0e8e1aca353c07b0086026234fc6df0dca1a7c35386a90e1a3f12361c6c301551a9605586bf0d861a7c35286a90e163f167e280689fbb02ac1d886c31fb71d143854fd98dca1cc43864fd783d208527eac1c51fa701840a04fd1846e256a7e7c35d09ce0ed27e6c0c9004e04f27e5c08d05421ad47e4c7490de93f1e040846d01911be635386f89f8b00241d84fc380f6065c7d44fc18e7e1b427dbcfb70dbd3efe3a386de8d9b1d2436647078e8e1c1a7dec6cd1f771d24360417b80fa05ea7dcc0ff02753ede3a386a89f5f01fc7d74fb58d4e1b927d9c5590b853ec637280ab0d4e1b1a7d7c28d04a505fe03e810702fd3eb61508fab81561bce37987470d7d3ea602580989f4f02cc19c4fa58cba1a327d1c07d02fd0cce32a867486630ccc06183309f4317f434c4f9f8b6e19ca7cec2f50cfd3e6e281867c9f3301b42044f9782b6062a7cac6550d1d3e4e25784c69f2319843474f8f826e0baa7c6c14b05d53e2e33486989f1303c41aa4f87861a0c3c16982509f0b0b0415780c88adf00b4017856e9f0704dc2744f81851a093a255c28b04a1128625080b509553dfe25784c49efb006c017839c9ef70c34188807f03da0a341284f79864a0c327bbc1df03ba06ec1a64f7585c2040c0924f4988b618947a44f4386ce3d0a518c08108ea0d9c2194a2d945a28c42d285b1147128c651f85a7146d28b65198a310b5628b27b9cf7317ce0f545eb4f739ed22fac1ec8bd49ee30a8c36f8f6f8e8e1bca7b6c0b1016a152a341cf610d053dae05a80c503b93da61f583d317b50efe03283be9ecf017c074806e9ecb02ec060803283e307bc0f886509ec7019423a83be9ec319a42a44f5f85c604927aec47f01913d6e2388f59837a152a7a4c00900020f541d78f4909193d5e33586829eab03a40dc81dc9ea703a402f840300dd3d46171812e8e531d1c39441e581fe049a0efc1e50162077a7a7c6690d013d3623884a89e97122c7a4c7071e8f1d1c38e4f45851218627a1c08108ea10aa7a0c1bd03b91536237806507e60d7c1e045498a9a03142a44f3f837a11c42a74f3d80be03b4200806e83ff083c0ff80329e77104c28b4f39851e094a79bc1f3049d3cd6209851c9e67196427c867694a7294c2788a829e63196c33b4f2f896a12dc019462b853e18aa796c2cb062e0bf270ccee71d92162470c4f2b83e60a2c10c4f29853e0972793c4891451) (ReplayFast.packedGroup 6 0x310480cc25b1ee9405e14a847d0191400e0dd81e29faf126431b4fc984de3f2411f4fcf8a6a02727e5c71d09153f1634a85509d4309640cd8ff49b4700b408482e50421343614a80c8996b038c1e3c1bb068e078a10ace9f0c4a188474d82151d4109061208da301560f1c5c3814f196a40340a48d0c9f73039c228809c9f63012c097853101413e0612d826f00ee3b3c003813e9eef0234800823e9ebf06047fa424181563d7c1208e089c4303c40ee4c4981720cba120cc4901a2096c0dd826f068e08ac5c3803703c602cc0788e211c4e0cbc17c83ef048240a40344f75868204fa7b4c36506c619427b1c1af0e613d7e1e38b87015606ec7af82a119693d7e0dd81451fa634327a9c1871e553d4607884a29e93122421f4f3787920f12795c0f90da104fe137813e9d9f01cc7e54e3380b63ec236fc0cf0dbd380603c90269b0b09c4812469f80ba1a7a368c2790da108f603b823c9af311742474c5380f2407a455c4631f9d1d2606f8f488e8f14d47bb47458a663dda3a1c06520a51d06039902a8e7f09dc7e2473b87da3da239cc0511ea101a602b806882bf01d40af409180e6024211fc077047d058603a816082cb01d40b243b180ba0ec2046c0730119106603c8418875f01741d743b580ba0ed21d9c05d0765058e03a8162882f01e420b441b80f2106a047c073011d024e0398092848701dc121441d80f21072120c07704811cce3a287388e631d1c45547118e8e1c4237fc6ff0e851cbe37f873a8e4f1bfc39947058dfe1c9a380c6ff0e091bee39887408deb1cfc39746db8e7e1b6a00ac74900291a863a48700802b1a8400a46f1809e4062375c66b1f3512ae03f84aa8dd301fc7c046e380a23dd236cc0f11e9910ae040842a814301ec050409d80f60272216c081085910c604084308433018c10c425780fe095a127c07f049d094603f825084a701fc12946ad80fe3cda12ac07f04a90f0603283c080df017c037409b80f6026a04cc07b0131027e03d809e827b018409e417980fa05e20bbc07d02ed05f603e817c878701941e143c580ca0f12351c66b0cf9179e1b38f62890f01247a942a580c63caa150c1971e7d085614a8ff681570a9405581411b8e179c5de814f0756330a09fc6e9047d02ae1528215015604fc6c28e011c66314c03a81ad04fa0bec0f482430de21cc436986d91d861ab209fc273028204fc6bc8c311afe35b4039825b03d20a8209fc487027e1a8c5cb413f84e601840f48e25027d121e03a82731bf62e1c6d18c4905f6035c0c2803704b6121a360c1b9027701847dc40ab854a02ac6c28e011c6601d40d682fb04fa07a412186f10e621b4c09d86ad9b5e1ab41d58cbc8d5b01d407c818302bd04ee03081b9027603dc7ef40ab842a0a940558b9702821a8e6d5814f075632ea2f1c56b00650eae07f835780c204fa055c215054a3d7c030903d01562d6c6b6814f2006325a055c0610156400c2f140ab84e601dc0f482fb04861bac3a486c10dda1d1437186ad0d4606b402d80f90da2060c5b880d7007202ac7eb801500d2115c2bf835707560f241e08dd68bc709cc03b81e905f6090c37587490df61bd436086ed0e8a1b8c0d6805b00c22c9465480d7067a02ac7eb9017063e115c2bf861d0bc61a1c67086190166030c767813aa07b01845c38da3029e32d4801c0ff027d3f7e07186d11f8706040ee4f5f82820a9279fc0e303b93b3e07b801b05f601dc139807b04861b4437581810e92026437a903c842b08541158e5c9d87018482e46d980ea03dc07f815f030e32f210ac2a5078e08541158e36842b09cc03b81e90282085436c8c311ada096c150c23f0dd61d2437a82a08db307a4139822b18b636ec068825b030a1b6275bc25b18b5389607b80ff0da2385670a81850306302a70acc41030e32a236cc07705f6090c37887310d761b44002808c854309cc1504215842a08ac6c5421583d201dc13981ad05f6090c37587490db208541158dbb01b61a9e19e81d4842b03840f481810d4e096410a42a181b60cf415042158dd61d2437a86ed0e8a1b8c02180e100b609cc030806f042a385406f80db1bc2379c1fd85871bad385613982a105460cf46f385870c4a375c1fd8de09b2708fc37586f10e921cc437a86bb0542023419d903e828301840dc81408da301dc0d682fb20e2057a243d00304810a9615284870bcf08ac73c4487845641921e3c22b1c110a9615283c71c2a398c6c98e3f177a34d4138807503d2035c0a481451b8e330c07181971f86096411f86eb0e921bd424382a08a7b01d483943c7854a0f1c7008dfb170e35e4686807705f606b407d85e702ca057c368818100ee09cc0718eb70a7a3d04712453d8dd61d2437d86c10a793ade03b807b048209647ef45e785f601dc13985e68da305246d145e78da21cfc37782410292051412c8da31ff232d21e3c2a500b609f483282e719e2347c5a08d1900ea06b406b82fb03d2090c37686eb0de21d143a487310d5a1b8c36086f50df61b4c10a80ab0afe115c1e385111d6e35447618cff067a405c18f861d0bce1a1c6aa86190186153a761c1ad01c606f4761833b03b601d40c0819702be03e46404ec3837a09f418f86870a9d3ade06b80ab20aa119c6a68d430a9a34f401d806907d2354a1e3c07502ca058c07b80f9030232040258f5e86eb)) (q (ReplayFast.packedGroup 6 0xd40558e3697cb415c00983b0890b11ec1d4445384e2160c31085ec85430a547ae424188f60f1209fc55f0bad02ae01a8d8b048207a413880ab04b608fc80a86bb01a201dc02d8035027e068c0c28d970d8e2f94049803f175e3a1479e8e9b090a3f22055c0351b1600d462d813f006a02ac1508baf029e05242298cbe854304fc0d180db048209c401a80ab01c2010c0378ea10542114e8068d28854307a403b814b1d3a0ff42028f0f1d1e40ac74d4035815600d41508daf0456114c5d242a1868e0a845d28d1f197a06640ef4d1f837605147e98d1e97cb00dc0668f7685430d1c0dd80e903c500d615080ab048209c45f280351afe30c40f48d93192e4034678822b02922d6a6c9c0db031200f46c94035806a39440a781491976403468c4e5184e207a472880371b2d39460a78c0b201a05246104e4f88de41c201ac03504562e5a725c43d011d00d672780350456392a01ace4f006a07a40d1807501b60734138805b0286052c1158b0d164a2f8412d8185007e08fc5e4870b202a0b8c26d900b0d7604ac0498027005e10d41ce83ff01ea40645ef4e4f83d209c46cb822b1619392e5868b41007a40345924d9781b606146c9c25b1eed2f961208271054202ac5f28d7f186235b40f4825b01a206ec11f86ed202a3f9c35d822b16b600dc03487411f9212246c980f11b2d2f96120827100b60a84055813f189e36ac06881bb04562e5c5f28347037601d40d58fe5189e00dc7258e4f0e621aa472880689c9f06ec22b845f08ba394c7e28e4e97cb3f4c68c4241848237ea150c0ab04562f945d282a108a636ba686c46f077d114e0a78149197a403468f42a188a60a8468f814519792f9611580ab17ca2e5c6868cbb05423ec46d5419d809606727d8d00d02923462728c3ef1ca10a860dd82a09a1b34340a78daa9a1b114c0a28d1888a706ec7e9419d81ce0674229809a97cb08ac055902320ce343481180db048202ac5f29055201a05246a9900d0096039c80f81e904de08fc39f8fc90dda15fc2c385ad1fce350c034854d007634f2686cd0d01c608ac05590691f62419a83bc2cb05fd3ec668680e320d209040558fb117c941c61af83be9f63032c838900d0292353483b82591f6141de0f48fc90c4a354a83ac35f07393ec6171819d1f6141ce018839ea0e302c40a781491fa63202834c13f1ad9343611580ab20463434833cb5b029e325c806814919e13436811824101562f94686801b00963fcc0a781491901417600483ae9a1b41548068d0d0292354a686d00d0346036c0f4805b04de01dc03d81491a9a0fbc3128fc904b2027421a8fed08ae116c22f845d1a8635546868d50a0ab053c0a48fd51901408e11580ab027e2d6c6b681bb0542325c7e9814519e13dc613885830c423dc482b4fed8e62408a7e7c2950c313dd608d81fb00653a86120804300de3f3c1fd8f751d413f3e021813f01b6068c12081e900b609bc03b8fcf0d8e40547ba823e9f9f010c037805f00f604fc0558fed02a23a6c74e845b07fa3a3a7bac259078d2f9609f824101563f3c7ba80b3016203840738bdf0096036c0d181e900b609bc03b8be50d8e1cc480a86d7047e090c12c82f9065e0b8c19d8fb1030207525f2d00d168203ec0d181e904de117422f8be317ca1a5419c82f90622401c16682d5030204927bac0ab027e3f3c0ce80ab027e3dd47e7501f84b2067404c501988ae117422d845f17c62f4c5f28d0d839201946864fed88ae336c22e845f19be33840e48d0c9f9f08ac59281431faa2d021e3cfcf013108561af83a8827f09040f4807701560c5410a80d7027e407c09f8215048202ac1e380b301e2035c0f4826f1fda3a6c62d825b006e08fc7e486ed202a3f9c35d806909121d027f6cfed01ae07a41378077062a0d1c8069019037607a461081ab01f63adc12186ef1f82057c81fc18103bd3fb60f4826f20aa316c12d903f1fda08fa82ac1bb03d209bc1a38f11207e302c0a28fd3184140fe35486b301ae096c01b8741011a3f2403481870912336a788c1e91fda3bde1218eb785f20cba1e3c24103d2085405581bb1b2604fc1e38c5a9b27035c137807704b600dc6c9413f842a035c12080ab1d6e41546548dbb20ba02cc05880e71bc2403467f80fb035607a402d826f00ee04fc12c82e31f62060477b824305f20ce4197833b1e221b1c37c903f054d3bde377870b1f82402c0af845d08be0be46f28de90d2a0ce209fc1e900b609bc03b823f027e3f24385833b0c46402c77b8336a0bb3adc055821520aa32a40ce8f74a0ab05147ea8cfea0a71a542a9500782be401c121503f8c4a379a81ec2f902bd3dd6171804d013614c40974f3f9bc23c4622f8ef788ba37a434a8de49d6f02ac0dd819b1e7d32d67f38068842b09040f4807701560c5410a8cb51882096c0688f74996b32d40688b0d0456316a65ac1e900ee0c5465a9019161932d6074822b008e01bc65a8e9b07f63adc750cf0f0e7d32d675b81e91f92189474f4215842a2dc41158dba842b09040558215196a037c07180ab00f6010c1158ea100de017c0dd873f1dee0fec787ce9f0b0e3a3a77bcf0f0b0e160c77b90171e2108560558215196b32d45d7421581c602ac0dd807b0482017c1158ea1042940ae22d8e32842b07a410a8fc8a053161c813c3590761409623783a8a03f) (ReplayFast.packedGroup 6 0x8b45b880cf033a2c32378c27703d2401c11686f1080a42b2378c0cb00de010c84446bb863e03f401a90870d7608b406e8bde8ddb429c5d7431f806a1bc401a8b5b0dda1b0401a80fd21361bb40dc8fd5063d1bb607e80a30196426c13b81e9006a0d2c8538b4101f61bb414381bb1eba076a378c229175d1bb61738bbc8d7708b45b8431f819607a41a581db0302421207ed0a919be03f46b6814f192e05241d58cf081fb337c854909b006a1bc407e831f0d76403413b81e900ee3ec437680c519a205540a48d4f1aa2354c6708e330b0e160c6614ce188d6119c661cd551986350a668c6ed018a3ec413b81e900ee33fc6f2814d1bc6379c68f8cc31bd211ac2c18e3299870fe407986fd8c5a12a2376cfb1050e03cc13b86ed02aa05246a78d291aa20d147888ef70d66115c23584671aaa350c316874307f20b0c252807b04b210d43a08c208ddb3ec414380f304ee07a403b8cff1bca36ec0a683451bc63bdc68f845708d61d0c1fc8de9005618b41e0909305851aee80981c9050e3ec437681550292353c69483451dee14f434a8d5508d21aec6a146ed839233fc79b814d1bc611c40e485510d2a37a42348dd70d770fe426c8506863f00d484d90a919be03f4378831f0d760eac0e546bb82763a3c079827703d2016c66182fb1fde090c22b90150d7633440aa81491a9e354423584671aaa350c144862d0e860fe403d84a5184210d401b8185011d0c7e66f8035213642a407e86f1063e071c6618cd10292071c0aa8d4f03d209dc17d82430dda3fa42388d530dca15fc2c3908b1a85178e2b685e2863f04ec2388e8f04ee07a466182fb04861bbc7e086fd19a214f4343831f03a2058c288854a8a7b11c42a840fd84ee07a402d807701fa0a1c29e80b1034207140e48ce10292353469490831aa20d143638731202a1c7411f8259058618746a983ef1af133861138dba8a7b03f4378853d02760a1c7d88e25029234a48418ce09c4b0a1c7128e788a7b1bc480980fd050e09dc0f48fb10a7a3cdc0a48ce11a513cde1438e799b7633861a28ef68a7b0a1c29e81491a5239e41a28695066d14f622b8fb1050e33fc79f80fb1b760d1419a855305f214f207ec6f107561bc407e80c51d1e09dc0f4805b19860bec7f782430dda3f9c7f48cd10292353422d8d430dca33842bf803b07520d7c69e4ce184ee1b94034857f1e6d33760178103020a0ea465ec58b0b22194207ec13b1d1e07a402d8cc31fde40fc0f4827719860bec12186ef1f823a3c29c8cbd19a20744368816301fa145a668c2e719fd330e6e381491a6932f613b81e900b60bec7f7824308ae1bbc37e831f0d0e1542378cfdf19c23f547ef827703d2016c66182fb04861bb47f38cbd0186071c66880f9029e00e47a986d11bce31040c086f100d133460f4827719860bec12186ed1fd23a3c02d8fef08ae32a4668815519ba1b941fc857f078932f67478cc31fde115c17d80f31fbe018465e814f1ea63104801807b1bca032423582891bd132f67478cc31fde115c17d8fdf1952055466e900319a20fe465e5003a01e152c07b853d8a2214f2670c05b03d209dc7ef8fd51fbe3a3c6618fef19c2071c801814f1c4b378422e8de499c3115c7ef806119c2053c7a98de11882117c03d80e51bd20a240644ce188ae3f7c0308cdb2006117c670900f0512009c81a8e24a00742bc66d4cc39986053c6e34fdf9fbe33fc0a78c809fbf05140a48ca899bf00d466f82271b15394e25984ea99bf00d407790a921363f7c7299003006a426c8548fdf1ca6089c66f81b920c9394e1a48e52a07f0b9c8414e799a9a117c6aa4e538696394c73c4fdf81de40fc65fcfdf0372429481f8e7903d232fc82a503f81de0d2c801834b19be07a40dc90b101f2051469a903f0da142c666182e71901337e07781e299a3330c66f8cd1035a119c7f750638186078a7efd0b11a5132fe0f4827720c632fc0dc80f91fbd42c60a28cbea15f117466f50839a9a11746a8508181f605143688cc2a00f2dc40d18b252102050c80390829a3f379c6eb8de50b0e06bc68f50ad997e36ec0a88e9ca1570a1c16150a9806a429c1138baea14f08a401a50a58692078a5adc22d16b5428e1b583690ca142861a5909f8372078a84dd09b1c11427603b82791fde1b24009870f075d426e1138034832f0d2c0cb81de9f7b01dc13c8fbc9fdf01dc13c82fb1fdd42667fc8197212f0ac40ef4fb79f6e415a84ac6c11841424e12c857f0e7d41968328e788de301ec1f483dd1ba2375c37887429ebb06047ae50919ed20e72847c46f07814236299812aa1170fe41e2508998b6033c6dd50879b76037474d5085845a420e5de8f2b16494206592818316e141fe3018696a0fb12c428b507b8c8a19fa83cc3fd00dd41a61168e36a0cf1174398505b80c20714064505598b63d4c65f502b8c1a1a5a803cb41175e403480f8b2505f203e480350238abe15f280fc1c5050e40661a2832e9f9317dc2ea4fb1834606ac67f4f7782120c4277bc27703d201dc02d86c7202a3bda7aeceb7200d3c3e5ad822d1b153a86030905a9d1f06b40d18dc69cbb155c2bb4e5386961b048324e5183920cba6d7c3230191365e14381c9209d0a860e482a09b27186430b8d7f8aca175a055c5f9019100d601a80ab1cb9347e2338e32997b04f401783be8157))) (q (q (ReplayFast.packedGroup 6 0x195c339502588164094207510786fa44162ac85728c7718ec263510383763ffa880c6550ce5130631f84c10aed43fe2ae857c9baf15f402a8dd68887022c22150fd87120e5c01950618036418287dc31b068143e602780a09aff020403f8d7e9d1b3a345dc83d11d31434e869876a9f6f08043b5c76b0f593e862d586749b033edc0344375810201fc1ba4c2b822e37ea611c66d1f41209e165831d21811dae61588250ed61ff2313c4890c4d20462ab86428ed720243b588110a5e35ec4134c1f9b02308c21b8c1e9b0310e421d8d3e902320244088d7b8cd219fa408c809219a02ec05c80b7067215444084d1b8cd619fa408c07f00fa363c73f82fb026e346a3b5c809017602e405b807d1af6152c6c086690672209c6c78e7f063a20440ad876a904f201c29d8826a1e704dc6974d81901219fa6bdc8090cfe312e05d80b7010201f432386690aa214a2615d0cd10121de48798c4b0a561d7c403807b00fe01f40ad82cb1af630ac676825b1b020bfc173821b1ae943de2d88674a1eb0c747474c4b8ef243cc62550c786fe15ca625c2cb0cb6020403f875f0fe2312c29688070962056c180881f218e175a180c2cb0601312e404875f0fc2022c3f8808100f600ac00c807f189608dc40f813f102a0e8c1bf8c56a1e714cc3f890f189fe3cc2877c2bd0c6d43b62fa8630901320248698778a1d7046416e50db991e432c17d90daa1d33ccc3ff50e780f601fc15b826a90170b1c40550e5858e0b72404c8090f59202e08a82dc901343344058808a1c717c4648c6fb0d8d202e177808100fe096400c8029042204fc10e908d068e14d429790e30fc1202605b80ad03ba0bbc4048ff10e9d202617a882505de009c00c8125191e08dc86680b9016e020403d807f00fa324417d881f02b635a409f85d50bae0ce434a864b0aca14a432d880b1ffa2022648c02700320494647807b00fa32448728c1702863092872c25b0312089c6b34c9180f601f45fc825b044e324286dc07b00fa436c8654301846e0c0264fc5590ae9323e03f8c8f21ca06140c38c9ea1cb323c03d807f17fe060c61b50e3810201fc4038d19103d43868708117022a1e2a870c74f02321d5a65bc2e7196d437e6398bf7030a31d27c7c6671f1d37ee25784f3098d346611b84131c7e34641738dfa8b8f156411b84130b8d423603d8027003201f4846819ea1bb01ec03f826aa1b7436c1738c7319d6062460b50db80f601f46b18c8d0312309a647c07b00fe01f46148d650312323a86cc317063a1f32408c31d1021435e01b8b7188c22dc2869c07f00f6434a86ac08100fe3f22869c2b104d5432e03d807d185b30b46b4d0cb194a061c61e4c2d985a35a2868c22906a9433e18b8340a19b009c05b813c992712c42634c2d9926062461650cb8306061460250c9830e310a863c5550c854316027809ca18717a47d250c1846e0bf20fac1f503ee194285fc65103ee0c4285ec07704de1b1a85dc46106ba0ed481c841ca17303cc25350b78b120eca85ac0d101b62bf2859c0e504ca0272858c0ef215f06ec06450ad81de42a60de80c8a14f3a241f18ea2a14311f41e2509b8506098c84ac1ed049d424e023806e93f716d42d889faa11716ac2d785a713e542262d88578a10f15642bb50859ffe032403e8310a10710e421b8c06a1030a7c19f5069981e05345fb505581e2038c606503f8a26105a800c25b200140d6028812aa00302348009008a03f165410c501d9f821ae40475007835603ec0af5003a03a12327ffc07f051a03227f7c5d314613f7e00a86aa9f632d2c2e08b409eef01540194095856a02541354f5d88d216041d84f53837e3cfe083813c874b11d41d24f3783820c1c146832e9e570c1c3744f118b8a0c54118830a9e1f039404e4e8f846e177c7234e7983320d3a71bc5570ae938960a78bc0825f0bd43424129825e006c0944de98bbe1a326f3c3910af93796325857c9bc70a3419b43a586ce0f021cdc39b003e0e926f0c0e70139375e1b0839c9ba30b1c16d4dc7859a0c4228fc53b0a3d36ee15e86309b57157c2e84d95872615f26c5c6550ced355615e83548d431a8438f42b9898e18ec33b42a985520ae26a9c605019134d612485d29a3f09241854cf58bee18ba678c1ed04a13386158834c99bf15642e34cd189621472661c05b0e1a3f6c7da86c3001a415a65fc07b01c6032265dc35f07ea0efa654c04f0135319665481ab18c932a66548cef03663652654c1b1035a06d467a4c65835e06b469b4b7186ba0f745adc3b1208601a2378c1bd01e24132376c03b01ae0fa403446d18aca174235dcc41087a37421a5c04301350c7e144862d08e618520cbc0b501663f3c2b2861681fb04341668176806b00d407e8dfb20d22e5c0cb8dab029e052465d83ab1a31065e71b8197063e1b0468c431f832e0d2c07782e71c7e06ec0cec19903b5065e8348b971976051468c80ef214103f601a909b01fa032c18f80d501b203340cb8de1188236ec0f4819d1ada3f7c65486bb1b8e3fcc7bb901e8d7703e436881811ffd065e0cb8d8b032e1aec84c8c5a8d7732fc0cbc34b0d7630c40cb8c97028a427c67846bb869607a435d8197212a03ec0f181df037606043688c648d7707a484f81e303be06ec0c0908119023cac69a431f806a3c3c18f80fd213600d435d86f10dda) (ReplayFast.packedGroup 6 0x204c2da8f0719af02fc66b88229c5f0f2406080af00ca017c012801709460e7426d8ea51c5e376c5ea4ea58792030405784a3004a005c1ce84db00ca017c74acddb17ad38be032805f0e75376e6ed83ed07de3c1a6edceff07e23c0a2d0c06500be376c59185a119a638b61f78cd88b43376c2d04cd789ea1fea2d0c06519ae0f2406080bd015e336405f8823095216bc2d088189bb70f2406080af1c5a0f5c6ed4e2d80be0f2405f8d5b0a1a2ca2715cb2907a62c9a70fc3cf179537ce06080af094614c46f5c023002e387a36fc0750dbd35ae1e480c1015e0f6c78b8f1f1ad612a26eec0c1017a02bc0328f051dfe16842544ddb87a20f746728ccf1bb3113c2514d6b818202f42d0ccad0aa116762d086450b3930fe05e80af03c530be6178d6b030e30fa617c189030630ba6afc06500c233f40a28ca6884310842e84d57879202fc2864d2b879202fc2824cad8cda37aa63fc3c90a092d6e1ae8416969b2d3458c8af7030a2c5a5a6cb5b15fa061c5a64b5b8312060c57d47cf80ca017c5d683d5176d132625784c889d3004c0038b5a817f02fc65684ed19021f4c3fd85030fde12bc33384e8817f02f43e780af03c602fc63f87fb026e32e6032806100be2d241ea8b3e98ff019403083ef07ae352c0a48dde97e7019402f8b7907aa2dba400c2b706a904c609981311f751f3e65687cf0a060bd465684ed0cfe194c3358d2b18fe32e46ab87f5100212bc7c147cf8f9e0bd405f805f0cfe34ac63f83d707aa2fca3e7c7cf00c23e7417a8d2b1a5d32b66af80bf195a3764032805f17da0f5c7824dd99a5619f26a3c06500c20f5c6a381491bb532b605f8483195a1f4a6afc0bf0906356c656c06500be103237bc7d309de1fea151c6f7054502fe6568d2b017e19f26adc7fb09ee1f4a695c0c1017a34aa656ccad05ea02fc6af80611ab61fec5ec80bd015e078c0a48dee9abf02fc3fd8d5f1bb22f6403080bd015e078c0aa8d029bb30bd46564d5f8ff602fc0a68bd980ca018402f8bed168e13945ec4cad817e32b26abc5871d5d32b606080bd00c232b46af814d1aae34ba6afc0c1017a3aa46abc6811a5719a42a84cad818202f402f86810cd215445da44499766052c59c40bf818202f42248551017d321e0a18b389907320c0a4814f18f1320e651814519f11d8e29a87628f1b051469540bf817a02bc6ab8c87017e32b464184d90f19320e6418065029237cc6ee83dd0f9f04dc3e74d57995a02fc06080af22663a92688c1491b7d32b605f8506990701940308d5f1a920f743e9478d80c2017c5a38cad16ed02fe22480c1017a02bc28185510f1a02fc6418c8785ea078a05fc0bd018215440118017190e04ac17880be990f018402f8c87168e32b60a18b2a990f0184656814f190d02fe05e80c10aa232e405f80610046005c19b8d57195a053c6888c869aaf018402f8b4705ce2f0a641c06100be2ddc6568d028f1b1e3428180bd089203042a88cb900ca018c02f8d1b1aae320c652862d045d355e05e80c10aa201846ab478d817a1124060855100c237643c68d1b1aaf43cc400478d889202f406085510a06017c05780610046005c3c68b471aae129c17a81e31a06053c6438e1f8a6a049a3c6c449017a03042a8850300be008c00b8cad1c3e0bc4095813716561fac08c878c9c3f02f40608551015e017c011801703c62ddc0a18d11165532b605e80af0046005c0a2814905ea078c6568d1185e604aa65cc0bd015e018c030805f0046005c5c58d11028a05247078cb91b4a04ac17881e29bb3030405f806500c615fc30c8ca51c5a387c2c08e2e994b329478485831e1532962c385891e49320e03280631e363c042c38e2a98ff019474a4c7d86363e42224c4491af619a4179806500c6017c01180170f26320c652812b0fde31fc63e811910322cac34a85a0994b19a406080af00ca018402f85030ff61f4c09b8b43167e12a41d68deb1031320e031806100be2ccc640c1370ff531fe032805f0046005c09587ef02322c8c2c38b2c98fb018402f8023002e04ac3f78119162a0b9c58f44499af60bcc3348f9d1bb211243f78023002e04ac05e80af03c6019403187930232329c6578c9d0b0e20642d0806300c232b463a8c9d0d2a0b9c6524449a26a008c00b8d7b05e6376409580bd015e19a47ce81e30182019403080d50fa644dc40c8deb0292053c6418c7f190e32241ff84a70a9631f421a803b16e201a464086ab0a4e112435a8bf721be023a89bc06500c601840a4814f18ee31fc2c38c88a26b37641e48506990705240a78c829bb302bc3348f9d0182140c6ec91338a62128a6f5c06500c617f42d04dd9817a02bc0f18deb1bb21f4a6f5c0611ab205246f54dd9817a02bc0f1806500c20f746a281491bb144c60328063225f15742cf512d822a437a895c2711c651a7e34f9056a2530d641e683aea24f09fc82b5125891632d665a8720a247010c070806ea24311f41e0511f8aca176288ec0c5016a078a88dc0b501661a5430d500186c210aa369c0f9030e0582002c2fb04b61b4c0af800500224002369c6d31f82405435c823d000e023288cc51302c940061379000a22f01640d986c6a22b0dbc3285113821604f2648cc910bd9444623c85c906de10b27e6c0611f990636045818ca21f19a433e510d8bfa442e3368696a213)) (q (ReplayFast.packedGroup 6 0x422e14390b08a3f12cc28f423d84f208f26bcc0dd1af1314e2308c52915701744554b6588b22d92591c1c31645414e0e18c3e964f00f4593501f81ae42d27b9c5a51c6d3c2e149901e8e8303343a046ad859a0c2a145c28b0d593c06128828f050618d274fc58909d13a5614780c89c7711ec65d4e2d8cfe08742cd4e1f823237ea6f9c65f0d1537ae3358f9c9bb719342cf4dd9859a0c3204fc0e7013d1a7e23c828f0b9a1852274c4e90d3d375623f81c920a5357e74f8eb30b8238ea6a2c37f210d204e40990c91add34fe71b85750ab228d2672c5b30b5a16dc56d4a0587ae331a4fcc9f913fe177450249f98bc2177c4fc4cd78aba1662669ccb91ee5333e18882631ef51cee65c8beb0e762fba65ccf011bb52fce532837f147127f62d285b30b6227f25ecc9f5211627ba1a5c0e106952dbe02281e496db15a40194b6586b610dc20b44ab86220ce20f9c1f309552c8e23b85270a9d1fd60838ff28f9f15ac20f85d08c2707ac10c46118c22031c309478d84e6037c3128f468d430f7c21e80d308b60d643508f4b22511a861ef843d007e034c27983810d42122a3b1c07501f606ac7dd475d89e613e452a46f78cae19d22d0c2c70c8503062c49126817b018437b80bd018216841ed83dd1ab91686030805f168a0f645a440c180c2017c05e86f7079203042d08b3116461f3a2d0c3c907ba01843c68b231a09030605e86f70b420f441eb83dd018201843ae844f1a811d760308d5881830f241ee83d700c2030405784a31ab1168605e86f7079203040578025002e16842518bd90ec516862d080bd00c2017c3fa8af9031214d43ae47f580be02f403086f70f9e017c03083c916de333a3e7ccb916851e3603083d707ba35623b1c06119ca0f441eb8d3e817b16840a280bd0b421bdc0a183c900be37642418b2319a60f3c5b6467b8962131205ec0bd07921f3c3c686f70b422fcc0a284d7004a005c1d0839d0ec644c433d850a8ec7018c02f8cd30ec6161c5c48b2316c91d8e3fa81170ec5334e02f8beb16462de25f9c1430b4102f62d081430f9e1bdc26b83d70792009400b839d017a02bc29a81dd17e533362fa859c987f149c0bc4c33a012405485e48138312060c61947cf8b4205142d0814700be1bdc2d083c902862dd43e78bcd07962c8c5f347cf8dee0f246668e948f1b168402f86f7079201843e78b3907a20f5c6928ccd0f191f3e2d081451026017c2d08145079233343e78bb096df0304057845109451bde1e485a10dee2dbc591814500ca018461f4343853e0d0a591c0c1017a02bc59181dc998f335c1f183e91e052dbe2d08b6f0226357c37b4c3f9a8a0fbc6a54b6f8dee053c2d046f780ca017c2d08bad0dee2dbc02f806500c2050c59f4ba184e21b12593c189019e023a591c53509451bde61f805f00ca018459f83471776018c1738b848b430f2406080af00ca017c2d086f7164e331c6ea84a31742334c5914ba18792030405784a900ca018c030805f08ce37ac5908b83167a2f4487981b309ce161c5b68df3174218b42ce88189be7161c13880db19860ed40078013225537ae1e480c1015e128c02f83cf19a62cb2409c06500be204a6eacb27198e019402f8dd91baa2f1a6ecccd517a20f2c5f54dd597aa0f845ed4d2b80e609c406886c89027204c5d64ce580c2017c59e83cb168533561ea8e1e999f2cf41e78b48998f33941e48cc707d2333c37b806519aa3362672ccc707d20f8c66780651e05331e6678b2700ca331c66bccd71dd5331e0328b27199e1bdc66383c919ab030405784a319a713646f54ccf87ba0f445938061199e334c0a48d4099a743cc6ea4b278dee2c9c1e48025002e2f6626b839c964f1bdc6958cd317b22c9c1ee844f19c92c9e02f844f164d334e5ec805f07ae0f545964bd980ca017c66a8bd919a638b45914bd98dee0f245ec4d5b846e3cb26a3c5e119c70c6c7d24bd989b62f6266ac3c9199b03040578dd88fd7196433b46f78dee0f2406080af0946113c3f58d5b00ca017c5948cd507a233323f5c3c91be61bde2d0806519c643cc74a8f0b0dee351c77f46f78792019403086f707ce0fb47758d4509ba138c3f550f3817a02bc0cc81dc9c570f641f28bc699c701947158ce319aa0fb46694ce387b60f5c6714e2b80ca017c7158b229d2b019402f8f011d2931fe63f8eed07e23bba63fc3e718fd437e1e883dd07b63bd2785c06500c2017c5eb8b3f09c61fea784c1e91c653c061ed83dd07ae3c5a372c2770dc93a961188f2c9d2b3dcc5f7806500be3dcc1e98bea9c5f2f6c1e68bd09bbb2f5c5e683cf17dd35ae1978bba9aaf181c34c4d2b89b637aa5efcbdf08762c3a66bc3ef1ddd2f6601280171bd60e722d0cd570b41204e5db83cf175516862d08bd907ae0f744098d6b10312f6605f882300be2f6440c85af19ae2fba5ecc0bf10460f2406080bd015e019402f87fb17b213d42a88bef195a12a47b94813875a1fea2d0c0bf1046019402f85a110261fbc27d8d2b17ae3bb463fc3e91e0d204e6ab806500be204c66b8bd6902716841e480c1015e019466b8eed07c644cc77f45a1817e208c2d080651c5e37744098483017e208c032805f0fde13ec63f8e949bbb02fc41183c91d4a1fbc27d8505079202fc41180651e0e37742d788189d4b168405f88231c5e0194409c4db0732) (ReplayFast.packedGroup 6 0x25fe53a8a49144212bc279917292eb25d44bf451b8a7631f225ec52f097a056429a918d0a3525d64c684f312e9146e6e889030a3623f28d0d12723e2152a816cdd111fd25d64ca91a112e912f629986690a5e156425e82c5059a3744481890111fe12c48165145a28a4894569522f858e40b2916c12105c9486e18a9080a42f0bcc34050bfa17e4742906c5590b8947c67c5847f224d126e23b854a8927124c24d51a7858e12cc81651a186fe19ea8c6c2f31af512f68e88311005a12f28c3c637045210228bfd0a3075112f601884bd03e944161bf9104a2bf0b347bd4f6f8afa0ffc8d340bd8a5e02f227ec4fd09e62742668c6470cfd02f629a80bc931712bc4c540bd817a082490d910f09da37442998909120623f466888fe9e2303142514cd1882619ec1b98cd1234138b62ae8e2c94f70bc46bd4a778caa294c33b42d382263dba05ecdd1017a082448140bd8a6a14cc05e8dd1041223fc25882d28ac70b3417882e50a3f06547bd451988da10ba05ec535017a486c16685330a32294452b8a49141e104c7bd81590a3d146605e8a770ac614645668a2713ce457c90b456393ba158c5564a77a3e22b5228cc0bd24360b3428c8f7b02b2485451485638caa45fa28cc9b71ef6056490a40bd8a6a02f46e8853311fa283c5158a21059a12c47bd8a1502b214ec28c40bd9ba214cc8c380bd148a294452b9207149102f62b189dd15520de427e80bc8ac712c42b1837909fa13122b1c9e713da274429d8f3a817b0b3490684c5095a12bc10780bd0ac619443358a771e2229ea8c3c90f11ee242447f890306f2104c33d918d230d43ae178914a9e6b141c88745c3858e43aa28dc4131e6a146c31f85390b8548ae2ef9164a453192433f4de38622378c18652278bba18a614f8628a44b177456452238a762852910ca2b242a2aba90fc0b50aa1487623b842ca43737444868dd10a6623fc8fed13b12010b4e3c9879723fa05647bd91a105a60b5487e42b989fe0ae290cc3790989485e1bc867aa42b12c479a51f193da2abc8f884fb0cf547c6515837913d9158e2b1856123e1484e330868ca423243447b84fb11fd483e2c4912aa33b47b418544efa41e4674277520f948a295427a89c4a41b01f401491d089df27ac2778a84a39719548e551db8cd20c948f28f8b08fe152c05b91daa417156c2ee85c4a413167c2cc82170c2d481e2098516a40b0ee42ce520382b23dea900c4f9120147fe1a7822706a147f648188fd1e6a24228fdc4a7081147e647b85b7121547de186830f00fe47b28fac07d00fe0c3a8f9c0ad016e078c84651f1a3da00cc0b491d0a3df13e428089d0a3db0b4c16a8032a2f745ec8f251eb864a0d3a8edc1c323b547a67998a7ea3cf031c2a551e5864a1a6a8f1c21d0cfd3c462ad85e91e223e928f0c503025d477e29d8df2a34346842be51dd88fa0efa8edc0c303923e1a28fc51f1489280610f859c8a2f12cc28b49f1940216c42db89f094032b7c2da8a00a3b3063c0bc4cb188da32c28ebc137183147562b48650a3a714ec54251d186220c341468250a39f13b433b51cd8c920c328e5c6570cb22a621ecc3eb07ca0f6477551c98c9a0c2a8e3c5e70b39471614c831b067d470e324859ea31f463c19f51c1866e0c2a8dfc4b1095e29e28dec6fb0e1946ee1bf837d137946e60ac82310621461e8c38906a36f14ec53e42138426167a8dacdd1121d46ce162830aa36313c454342b982320ae28d7c37f0995232609b88c8a35b094418551ab888e18ba8d4c6490c9a16628d3c2270c6d469633a8657120d468e15e834c8e671ccc36150118c5e404431b51a18c9a3dea8cfc2270cfd467627884fb13a1466e15e8fd6a3330a3c185504b857e412a8cbc4990c5d46562788900a32719a434b45c38cd21a5c2ed85c2a3230134050518f853218d28c6c4ed0d45462e2ed9164a22b0db488a51898b3a086c31a51878ab617a42e151858cfe0884318518389da1a12899d13304a1097e045825ea303022c220409b809a026a8bfc4fb0ced44262d39108a2fb11e43174cb1a2aa10b264dcc9b1962061460a514188da45028bdc6491ef145e6236842ca2ef0c6c5735175895e45ce1bf84c4a2e30d9c23a842ca2df0b1c25986428fa702f43e94097812e09aa8b6c59d0cdd145e29d8516a2d7197c29d868ea2d3031419b4a038b6216cc5015167805a3e8a24dc49b019133460ac8cd0a2cb198418d868ca2c700bc00f812aa2c319b42d1515586de4552899c2832265457e27d89e6a2bb0c54346515b872243fa8acc4c506e615f28abc0f1095145561b0857ca2a711e430b51518b6219e28a7c55d229145362ab85a50ae5451e8a38a68a297141c34251498cd616628a3c5e114c145162ef85e91589334e27789008e77334c39d51438a7629fa853d0a71765450623c8632a27f1774533513d8632251a89dc4f10fd544e62f08fa4a26f16c4199487190e616c443851358b66441a899c28f0c6144c61fc859ca24f19a434d5125820204b20f0c1b703c144661478616a1e70364892400584e600127bac2071ee93ef60d68fbc9b4703fc6d14ecf81a23b3a86fc5a70ded432622e854299bb11f466e4f8181a23e0285bc64d061928162418a049a57016c6954cd587ba335263fd0df18fd42d60d79118a16311a485b49fb8b4e27ea725c0d31c95)))) (q (q (q (ReplayFast.packedGroup 6 0xec4007c00f255b004c71952ab9342074444552a987a6122a953c3210d5a40dc1a6465f8cbe19d2151c0d7054601a2952c4ed1e614a8e22c848ca5430154108529f8b3a0fec117529d859a19427c1c477085522e645c8f82a53715942cd5141a28217e42e8529990c24a6c442929f110e4a6444490df25394a6615e9298a53b4a74441529fa536221494e8f7311054a761048dd110914a6e6f588891e6621ea94cc75f002e37ac17a8885069a0d5418a81bb2272221c31b8631052a4a0294bc2b706a14a5602a9252a52716242c18e968497092c12280bca5230d74230805d00f206ac364900b0e361c2c35a84172012056c049504581be4112810c057204144a622d84e522514136076805f039241327f7c36714623fbc2b283a8a23311841ae83ae83ef094c12781f70ba13f7e1ac83cd09860e02688c5cd2231343e2af85d29a1717dc3184d038bee174a640ce0d05ce39f263bc5651a69208e0a2814f1a0520666978d1117691fee20885d08fdf173421642ff85920bfa3e9c3d11de5005e00b87fa8f2705140a18b78802f005c799882280c714ac2a540619fbe01a200bc06500c601840118017017e20643e987fb1902342c2708d0f0a061fbc94882f30f2604ac08c8c76a523320403180611a0e20666408dd10f260bcc03280611a62349c2c38d1b10314a3e165831705d14a3615b8630a51734d412491c8a5130e4c87f413180b204c284ec1ad213938b63358e2ca50f011403752858cb213e4339528392ea308a940c0f11fed354e3018d52896312c493fc117098d49f614490aca4f70ca419380c89e0b02cc05a8616809f082429a804e9bbb31fc6ee4bed9e3e3c141ee8beca4f30ab43008634a4ef191c3248110809f081402751d381c202721c7c561071e15f286bc0d10009424606690d6809f14cc027439d8a021f52027c39d21fe013c93a9090a16702dc2a85091a122472c8e945938b261942848c67723a50e760278f7d04160e7401882d72122194c93a90b31b16374448652759ba24842859c67715a9013e29980bd0abe082c2be8dd70bae49d402790b30c6d49d605e855f1bae36ac2fc857d041602f42eb839d004a3df4287927109de49d491d8637016203c4076813d165149d611382bf045240dc0b3819f037213bc660cd2d198205145d952738bea180412b527180a604aa937c47f0c35493e92789b2a4db06ec0cf526b894618d2934c03302d247da925c8ff0cf6240a107c20f2495499e16282e4990f320c5b48c87163949962fa85d2a4c70a2c8e3526180fa01fc1885167a2ce093a71cce391cbe096c62f52538102494a2a7c54f1646497e0e4830ca4bb0a0c14485d2a4b7426c2e952598506093a831d0630c353c460588f109c9700fc725525783da095292ac2cd05c946d60e08fa294f329e48da8a9aa4a70d840194b29968a32ac594814919092d165ba8b45029e34025bac143028a2dd28e9c90d1fe2253a1b6c36d08552ab68e98aac9e7702c479d5251852a186a6f8cdf117de05246ae5247a48e2392927c31712c9493618c8340a47718dc91d8630a49707fc91f924aa46b0c6c91a524b82360b92924c255248636aa085c10b0ca1491e579823712c949161ea83ef1759490e2eb85fb049d490608d8032a47f0b3c16880329f73472c33b404f809e3ee291ec0b3016a186a91dc473094548e6061861aa46f0a4c10c5235863a247a919ca2b08262aba912c9610bd22572910d225244124ee18c893a9493291429d8a48a46319bc328522f863a245249ec31905f924ee49d853b127936be08181050ca10c861908daea44348844c3522589fe13e44bd522394de13cc54f522189e6264245cc4ff09f222e290accf10d593e0e46084f3118d199e3338f82a40702cc0588336a3fb0d7c1e151dba12608ba8dcc5a915d546d62098a1c9f0714ec7c151b185de35528b7c6770caa1964550498b8962262a7c1c4b31f0527061bf89c0a2bf23944d9908115e943c6178834e9e7702d42a94cdf86364202619c32d02ce0c324e0c37d138126d61bf89b496db0cac3028698936b0df44da4aa98b4a327a53ac4f914f929466c58f331521289e2b38b6c82db05b41864a1589fe13e45224995a362295a05ec533017912f60fd820700650b1e19b82950522167205ec4bd017a0b1c526913b14f90b1e25e82c7017a2afa4bfd005091525d62fe910d0c62365c317465f8c7215d22d0c26f186512f66e884bd205a47f41638acd150a24342578559245d158e15f849f0c6912f616384bd0a6a43c45668d45145112f629782cd14a2291452484b30a6a25d450742c7858e02f425e8533149912f616380bd0a6a289455d852f154a48540ac915f1ba22412163c2c7097a374448444bd858e0b3425e82f122be2a04172816d031e2aa48ed834f159e0c548b544bd858e26748c68acf0a6a289c2978aa9097a14cc52844bd89620dfc33d84cb02a243ea163c52f097a476c29a8563236a0b1c2d08a151a8a14cc52245a18ab2197c259853b1e76168447e42c78ab2240c53a865f058e14cc4bf86428ac7158c25e497f895e29224bac413132912f629789750ab212f44bf851ba36a3744481851b1201288628188f6932b14748dc8cde92ff26844ca898d11da197c8b74975897a14bc29a853312ea25fc16692031442488490a922318f92886522851b14ad) (ReplayFast.packedGroup 6 0x1c4c1d7841707920f3c21a839f1705021605c8029043202dc01380850cd220cc09e88050b0e16045998b8d09ce1a445c540858c8a192405c8029043202dc03f807d09560c4c00880850263020403f85d6810b20bc41d87b30b0e0c745c04011a19a02e40148219017601fc2df861b002202140438587106a0c743d8408796f617045c64085972617045e24011817200a410c8081177a2d041738b86800b02e405b807f00fa001400880850c9212aa042c011000a02e405b807f00fa02140438598810b001404280bb0172020403f8d92810f193425540858022001405c80b7003200a4163833921ce371c1084011800a15fc6b5805d010201ec038802b003201fc03e870d219a021c0988c650dbe2cbc57c8b35168e2d04289827908ce0d743848b430022314c20e8417169616fc21a843b25fe2cf41ff839e802309e428982fb0e321c5c38d90151f821b2485a8163010a004411e470980ba034c7ee46df9a364334043857f00f6009c03f807d0ffa2c4c5b08b9d05f609e436f87090d9a401c0c0818720362caa36fc08117c60d74230807d16c201ec589805d017602dc056802b00320ed41d884e507920f3c1ea8bed179e2fa41cf83a1086a136c2548b2b16ba00f40f186df16ed1ff627387fc810f15fc040807b00e201fc03e8b07177a2d5c5c981311676021c5e14131817642ca043c1ab01f60d7423084e70a2622ac85d87090d9a1c4c85a8161082e08e411d8087011204c2386cb55000a21042bf870d1ad52d768fa92988e1b20243e5831b01022ef41ae846100fe2e4c8668b3b026e0ed43868fb50dca08745c04b55800a210458780150f952c3e18d8ba8802b47d4670876a800b15fc6b5807f00fa4b7c5aa8c23172200144158839107a16cc587801519c20c3c3b54015802a20aa587d2df107220ac2bf8809002b1f2c8fa87b700ba020403d807100fe01f48668317160e2ef45ab8b3b172611841ae80fb04760ec43848015007e421a404c07f00fa2022002c07f00fa35ec0028809861e2022002d1271af6308c16c8227016e009c09e857f00ba0204038807d16ce2e640028b9f174a2d4c59b8279035a11841ae86c31fb61f6609b83b4800b15fc5b38b99016e009c09e80ad00f6006403e8b5d0fb21bac0f1812b033e438458a8b1716322bdc58f81ab00091f663ec8625161d2d761e483d5161f02ec05b80ad00f601f40f184a9177e2c3c5ae8b73035a00160c2800497330174056808100e201fc03e8b51172e2e4c5c7846106ba06b413986c31fb60ec41e483d51e9a2e625c8cb911af60bcc3cb4b9180fa20e43d08dd91f6e1f2c03e8dd90f6e01fc18b8b93046e08043bf4b55a5be41046bd8839010201fc5c88baf16aa17045dc4b55a08202045d7807d16aa35ec41586950bfa20f42d987db26022ed44074dc780fe01f46e35041a6160c944044ba79156410485a4b67816e01ec5b38b03203e037c7f28b0e96cf034406980cf174e3f945b3530b8cda08742cf864d261302e405b807f00fa0c4419752df8cda159496f5301817602b401580190a5614b425383a3081135ae9808d6b10494c1e05d80b70aa54c0e17d8bba9ad719ac33f866b1bd60bcc10e857f00fa2d6403f8b95017202dc00c8029170a167c0f486e50c9a1b84385821104b20c4411e8d6aa6034c04412930300f6006403f802905e6089c982c26b04214c0e6bd867f017602e401483750c3608645eecbdd0b062e12980c0b7004e04f44018137167d4bfe05d80b9221e1a8c30d514fa5fa01fc5ca808117a62f742e08839229e20ba8eac66d23a94bf603f8081027d4bee1328ff4a5f311e47e752f781d2424a94cd0e70ed53d2e94c888a99533d2c88c445188a232a297ac1ed25294bce21c90f2a5e3196c33a4fdf94de169453246058c0a18c252eca5d0b4e298a020c0411fbd1bce06f86f2a5df198418e868ca5db15942e952eb8bee474e31791d30c614ba617791a2a2f706f40db917aa5cf159430385d2a5cb36bc01952e38c0e1594336859aa5c30c941a652df8c0e1662839c01d20e54b7602580a0a4fb11fc93e52db879247ba92fc1c324bd4b6602b805900ba2cfa446c5b11119474e8c98d971f15010e02191d2a5af01346f05281863a0b2c17e505384920c3c185864d021a414c2eb52658aca499289ec5f50da13f6603f828f2501309e0c48183184d3c5673b85871c053a7e2c392ae935b3f64372491d935a0c7448e492788d23a7a490c2371242104c4934efd819a01a277dc28f04ad38a623783c49c4f49ec34d4e1d86f615ca4c7c98f227a2a82653cca71c4e3bec2c48f14994f329c70e85811c51329e2c385831df9325664a8c08991b32345fe4c99981e32640c28caa992b329c0c28c94991b32340c28c9ca5ab0b8c1aa4ecf806e3b3a969c2950c2d11262248155029234b2968c02b073d413e2af904ea59f03ec0b0504fa4ba413a966c1f5049d2ed62898bb4a59711dc8004c8982923222961c365073d33ce0fa86e896bf4b0c5af814919e54b2607984a4a58f0bc434252c587e6393a961c15502962cba960c0b1018a129295cc01b25714afe0e38fd298e731cc0a48b16a57b01dc03a8c288de709d437952bb826e287295cc02f073d4ade1738bfc9f0317047c052b58e021af284fc0e9213d4ace7e983570162006c03752b188ea0d9c1d452af9986)) (q (ReplayFast.packedGroup 6 0x8140438089010a086c11d40898aba4bf405d80b9016e01fc03e91f5064a12ac32482bd2411021e04382050ed5021e05c80b7065e0814042c0b9015a0b0c611822705f61f2c5878840802301c411c808501121c24002807104524bf405d80b90c36021c008914e811301c4044822900fe01f413d823d062619248cf427b817201c404480b7066e08e61138071045202e401482191af620cc5bf8587175902260388085045201fc03e80150ed60ac41cf8310810b08140024071800a4bf405c80b700fe01f40428315047215ec0388089064a12ac3248f9d107221048618832811315ec6e380b9016e0cdc13d8088882b30bc64a4071800a081404282390af6110c19284d105f202e4014821925fa02dc0408071004e01fc03e813d16ce16843bd86df082a2e8c5d28b8f16a62df459b846104ee07a40d58e32882b4b6400292fd0ae20204038807f00fa0a6c12d829f082a2d445cb8b350b7206ac23087328dbf020403d807100fe01f45808b0d16162bec5818aff15f207a423081ab2255168603d86df0b422c2c2c38afe8dbf2e8c2c38b7c8b434b6405d80b9010201c403f807d082a16042c38b7b170e2d3c5998b8d04b609bc23081ab0c2a18747d54415a5b2020403f807d17a62e545ac8b85167e09dc0f4825b035603ec3be90090b421bbc20a8fc102c915ee102870889a302146e38443064a37443c244438472021405c80b700fe01f419b84ab073f021c3248f9d106508e6042800525fa02ec05c80b700fe01f42ae823904760814384839f09560bec324877f241243fc05e83730c6e1da4241844f08861fa21cfc709064a1f2c163c21d1af508ee05c80b700fe01f489785f30cda12aa11cc005010a02e405b833b065e371c17d80899ba21e82042c00525fa020403d807100fe01f436f8085058e1d2c41c87cb23ea43343db839f062e2d5c5c98b07177a2e7c59d8239046e08ec068846106ba06ac07d92910d8a3eec2098fc10112058211ec7cb017201fc014807d1066086411e839f062e161c5c042c7858e01fc03e830f0f59021e05c800525fa02ec30d80290432021c5ee42c7800a021417c82c7073e0bec008c00525fa0044043882e873f01fc03e8b9526062d62043c587010d0bee2ae866b23c6167a163cf8b1af6443c33482f90dbe4bf405d80b9016e02b4040807b004e0064014807d04120b5c10e912f0c2a18dc0f1839f0af60bec25185030256067c87082c7164a2bdc21d8b2085f7009c00c807f00fa14c429a812b21c22c6c58b82fb163d0e7e3288f6f0afa13442834085873e09ec042870d219a4bf4040807f00fa1c5c18c871905961984104822b043e3fc433f90650f3a19ac62582370f1e1e6c6be855b0a291c66042870d0e2e0c648668209040a1db438c852b0ee6387c3ba4719a60e1ddc3ba81370a7634da38bc717040a1e0238bd2fd1ab620ea386c08523ea02e4014822b1af619fc3dc866b0636086478a87b0810b47d436f87a50dbe081497e87c70ee208dc11587c7017602e403f8d7b0cfe1f34335831d010a1f1236fc07b00fe47d4135876a873f087c102877f002a1f2c97e88390e2e20cc2ae839f0b3e1edc33682cb046e24f4420423d861e1eda00ac8090029001605c8029000a08f441586df106608642d2883d04521c345ae87178f961c5c18b91f50f6d1c5e1158f148e1b20f405c80b70e1a0cbc87387088e1b01ec00c807f0052371c98246df845208f438686df107a1c5c8fa87b704023fc43d047178efe47d43db876b0f960c5c14f822b1cb11c3605c80b700fe01f438684ab043e17ca158c32505621daa386c21f0be64c2419290d28e1302e405b876b065d1b7e5ae8c230f96210410f918b0b3917ce3248dda873f01fc03e8313216e470a18fc07b00fa067c3b090db0f5d08f611e8019015a01bc05d822b1af619fc342866b06ea101480842c78032009c09280b7027a01ec03e87dd0eaa1e2409b912c84f708ac6bd423d847a19ac0b1423d845619fa0b1c81d1042169440a40858c3617a4723403588761fa2002c0051ad602e405b808502c6021c2c38833006a08f4417827b23ea3e7419b427b817202dc19c8010847b020403f85d4806b20d405c8029043202ec05b808100f601c403f807d0c32186c2df8131006a193423084ab16ba0c4c3e287b1063649345838b571726068c06782771e11021e05c8029043202ec05b807f00fa2dec5a780870c32186c098864d09562e045ae831305f61e9418d87b8810f02e4014821901022e1c03f8087171a16042ea882e82c702e40148219010201fc3438163047a2dec5c38087171a11841ae858104f617cc414882f0e7a3f247ed88310b660ec211ec687016e0204013807f0b0e20a411e813d058e04dc59a8b41169609dc230835d0b8217cc8de8f5c858f020403f85b31062435441781371f622cd211ec5871005058e0b185871052200c2c380b70102009c03f813d047a04dc59a8b4108c20d744d683b0847b0f3c2d9883121aa421c4174163804e02dc05c80290432058c09e8b3282c702e4014821901022e1c1ae846100f62bfc03e8b4f00fe2dec343805d017602dc03880fb0356058c5c58695170209e417d854b0a22059436a8fc10e361b1420e80d101a616fc5be831f1711058e03e8b4f035602045c3835d08c200ac00c84e70a261514396872b1fb6) (ReplayFast.packedGroup 6 0x8343e382370ee10b666e387a500fe080436f858b24ca08dc3e3408782620b642bd85b90b42021c1008dc70b1646c43e387bf0f7a1f0c2e387a48b1746c43b8408782620b642bd85b90b42371c040807d04021c5c04388b30efa1ddc386876e810f021c03f807d0fbe1e9c2c5815b03a23592043c07b00fa022c04387190f6607440ad8c24810f01ec03f808703a230da38cc08b010201ec20981d118811c5e3ad87510ec21d543b285c70e991c360ad81d1082635b236fc0050f86169c3e245a19b8e0014040807f1f9249942ea85a10bb619548d8868d000a1b7c2d387af06321f0a36fc7b106321f122dcc57b05b208d40988005004e006403f81250f320e742d392650f3515ee16c82350262009c00c92fd0af604941ce457ba5fa0b6410688070ebe1de46e3857b0f5a08dc386458b8f4e08dc3f2457b9b8e1f84040807b00fe01f40458c4f1852104c0ad87b2873b1e3c3a787890f3a104c36f42d985b208d43cb42d9800a020403d82d908aa14c41b9839d0722162c2bd800500fe169c2dc9265210e207a2c5c07b05b214c400c8027024e04c4002867100fa162c377875a8b17020403d84550032009c298812706e604c4002867100fa162c377c50909a10e7600c8027024e0dcc09880050ce201ec03e839d0a1e13443ad858b8cf61d5a16cc49905b113464098c9885b300143ea85b50412205211ac4d1000a08d42c58019004e0b640c0812502621b7c3778f308e1b001403f881f25fa499440a85a710391bbe29580050a6213e440386ef08261f82377c00500fe1bbc3ff85a7103e499440e46efa5fa207a36fc08100f601f470a85151ada062461844d185b204c400284d1211a13e43ac45b989fe1fda2d0c005106a169c416458b82620b6400c8027025601ec03e819f21c2439228ac08100f601f470a8c96846b13440028515046915ee27f87f28a2b001441085b10a2a13e43ff451589da0e741c980bb015a00ac29884a721fe0ea420344d19e6200121cfc0050f3e16c42db85ab0f321e1c8ad879a84c300143f385b10fc504c60028261026216c440a413182622082130c2050262001405b80ad03ba078c040807f073e49848fa80bd064a193418a92fd0bb209842ed84438caa1a321cfc0b7015a1dac0f14131816e02b40f181dd21ce1dac8739261017a193409842fb8ce20bda163c0050f8616c43e4427b800a1ebc2d887b484c3001441f85b1105908d627c84ff0fd90016002882480e314ac01380190a5e049a010cdc70ed5001600280bb00560ea400280bb00560efc6f582b10dd6008403887ad05921e5a038c0b7015a078c03d807d0032009c095819f21c20b743cb4021804214446e38005017602dc056808100f6009c00c807d0d460fe42818cbb03c604ac22a819f0a6d008633580b9016e01fc03e802123ea08d41884021804201c405d80b9010201fc03e8d7f23ea0c4430b86950c9e14a4403407180e21de2010cdc7000a02ec00c802904b200842c586a3197615f410840218cd602e405b80210056006403f807d062247dc11ac64d066e0b1c2cd4233856618c2038c2b321b9005601b90431df9001611980151b8e02e405b8029043200d419780050f6e1e943d882f31af61ee418d8f14800b005401a8233000a1f2c03887c4806b371c7db4005846602e40148219002a371c05b807d06760cbc11a807105960c5c13d8005002a02dc056807b00fa0b8c0f1819f1ad21da2002c665017202dc00a8dc706760cbc1198029043243340028067010208bc832820904020a64415877f0aae145440782610aee14b401a4071817202dc6e3832f0052086405d808100fe01f41798d7b21b2080413d867f06ea312c2a9861b194e01c470c8513010e1dda11ac0b9016e00546e3833b065e08cc002883305e60c5c11a82010ef608dc41783750cfd08ce00a823305630bcc68d423580f601fc11a42338afe00546e3800500f601fc3db823304021dac3bf87090f960c5c11e8839046e08d611a8c4c847b020403f911e846b00dc066808100fe38fc5b88e3c8467001400a8dc7040243343db8057017202b4040807b00fe01f43b5877f0e121f2c18b823d107a0b0c14f8d831c6239846288e631a3a08d4119846106ba033401b8762847b01fc93285fd1072209c4204063806e16f477e872f0d61005600280630f4200544058768802b00548f942399b72052469140158302001405b8027027a019c05c807b00fe00a419d8015211a0d1c1a4822f043215fc11c8e351cb63164137825b1d9d08e60028063010201ec11c8d292122307211cc1371009018e11c8063047a02dc013813d015a006403e812503b6019c1588145029e33aa158cc73191509ee6c885871aed018e031823da11a08e405b80ad03c508ee1ee8cc680c708e405b80ad03b6018a11cc0b9016e01fc03e8f9d002a192433484aa80c702ec05c80b7015a08ec8708fcd0a5608f42818063010205140a7882319fe33f42898238847b019c0a98b44847700640138125010201ec03e823d082a385411d87c1017201ec01481d117f6033401b8b710afe161c10c8c9c847b43943a7423b816e009c17a813d190508e61ee87d08113328461c81871acd018e05d80b700c5021e3d58237101901c603885830b0237e2042cf3d0c6d01c672485871bf900460c38c34800b001403880110452))) (q (q (ReplayFast.packedGroup 6 0x2ff41388c010f8a2fec116c14904591f263ad878317f91f1e3ad92b68f8b1d6c3e48bfc845b08b457b40d58eea304c3ad8bfd0f8a03545fd81b90f922fda3e2c7c70eb62ff40d087c51812161c1ee92af0f5709f43d58c048f8b1d6c5fe87e10f8a30543d58c0505ce2fdc8ee87e3805e0d5a3f0c3f90f95162e13f858a8fbf07d412b47dd8aca17342cd47c78eee30442338c0908c6302c3e387ca8eef071c0de87768fa34ac460540d781ae1dd2153c275054d1f360dc8bfb180605541158af68f97303c834815503722fea3e2c7cb0f8a304a3e5c46b08ca30440e390688f8b1d6c5fe87c517ee05245fd87c983761ea23e2c27f034206e45fd80d50f8a162a232c46908be11946048c0d18161f1e1fc85e68f8b0f241ee83e907de30246038e4f18191f0e27383b28f672fec0a487b315ed1f060a48bfa8443088460142a78c420a9a3d5c1bb038a1dde3d38bfa88a7303c65d8c068147019400280c91ffe09b4148828717fe2ff4600807703d21eac82b80d722561b9c05186ff07de114c60685c10eee302a3dfc0d920411ef623e83a88f7303bc750476388b20d6c20c422384461d8c60047b3844a300a3d8c3fd21251ebe31285a08ee3030c14a8c0505ce1dc23d5c0050b0e160c604901718291ea61738c048f4f05245fb410b827a042408547a388ba3d1a3d0c1c91f891e7e80c8c028f3b017c07580c88f37069c13987308f3301dc13c86c28f1f09c413b8c0120762ffa3c5d05508b6116422e845f1812302c6088c150ed64ac23c3cf691eed1e161ea8c1287630ec43c1c58718251d5e0d981af0eae2fda3c0c0d900d108b61168c028efb037c312848e8ec71d8c609477b8bce30222f5c3030d0e02d41468263199e0b0c2df860d0c3a17ac60a477980ee3c22392cbff1e6e2fe2357c0df04fe0f5c49340a38146160c37286e70dfe1abc2df85c118161c9451846af862a18842c1800504e2114c2f5845f08d61a1c6068c1103921de400381e917fe0a348268af700d21abc37c8feb066d1de6310858304e2415c373872f1f2a16ea006c6210b0609c43b9807700ea00345ff8bf91ee2415c183828d04b21b9c12986ff0b7e17b23b9c27100b638cc3638fab03ce07a437d825917fe17b479586e90b7e0c0c8e8458b8b06000c2c547258342029c39284830eee41545fd81a303521dca3bbc47500ca18842c182711ffe2ffc37286e71f7e1bfc35485ed0b7e45c42228c070dda1dd657b876f8456300a392c0a7181a1d8c60487250eea1dbc6024775836a06b43b9cc110a4e2fe2392c36708ea18847a18433086a16fc24684530df61c923b7c1a10ede2fe40d587719fa62fda3b7c527182206cc3fa8bf68ecf30342bf827100061afc22d845f08ba302460a8c110ed62fec0a48bf7038e1d9a001c003001a36023b5c59517fa06f43b58c050ece1db61738bf68ed711ec3b4c69520dd1d9e09e9113021232f23b2c13d17ed1d8e2c083d50c46037c22d876307623f6c3b247638c46037c1ea845b0ec61d96390848e8ec7004c004827501be16041ea8fe71fd201a482b8af7043e2ff23b0cc0104ea037c1eb89270ebf2ff43adc21d1805065e22d8469181a30541508695222212740cb475983423f4a3abcf5317f11d56002861f0c42303460082870e8518ce0648d5320fe11c431947538ea62f341eb8ef08ea70f2c1e88be68ea313fc526474f859643023a6c91d062e257a3a5c9a7062e256239ec31b063a246a399c31b12391cb6450831b062e2292395cdbd16d2053467c4719a46a493a38bc14d02a6055463a470da106332a377c6ef19b610ec60646ef887a10dc60546df81b232d42d045c797e62b6a2dcc45b07a6123a2dbc04b0259168621b92a28b1709fc35f457b86fe285a28ad00509190e7e0b98dd8873b19ac2fa929a85b30c440e0830a85a704340bb42c781da4a1a13dc945062e2622130c949062e264a11ad25d02c717ec318413187ae0f2c5e840bf87c23bfa043cdd7073501ee2258521259501c686a85f725d6464c29c80be800b01ec03e8131046a058c97e8261000a09ec3c7879d00e2067c3a78c8f040a08dc3b6400584c200146e387ab0a5e00d43a885a10f490016130816325fa021c11a8131000a02ec05c807b00fa1e3c3c1879d0a5601c429790e10e9e1454647857b0b821e1464d91f5064a185a130c51104c209ec098807b00fa067c0b192fd010e08d41cf839c84c3021c4108163046a001401380190b6e16ac130812b04f708240b1426184121e6c944878682c7021c16c8dc704f600142c585b102c61d9c01a82c703a2433a0b1c0870b1600142d882d902c604c403d807d033e35fc0908535106e0b4c6a282608b1743a400242d9810e08d4002879f0b621e62169c0050ff216c43f94087810e04c416c800500f601f40cf8071100e01ec03e819f02420b4c3f842d982624234043c131046a001403f80870a5601c416c874f21c2323c2bd878521ce1db42c58783046e1e7497e92650f32169c3cd458b846a0014295878b09fe47d41928d8b0f4515ee03886710676074417b8ca285b304c40438071000a371c01a82d90b1615ea2d0c0050262371c01a858b80e214ac338807b00fa16842c587a88b4301c405c80b7065e0c5c865458b89fe1bba2bdc0870a561d5c002913b0eb10b6601a8753191e371c3d282d925fa) (ReplayFast.packedGroup 6 0x10ca15ac0d5247a0ce42e682f905690ec63c78bf7044a2ff41738c050182004c60a8159054e3024017801b0046009c06a845708ce11840648c1118161a5488d85cd050b0ce48f684aa8183004c60a82250ee22ff2009c22517fa1e3c5fb81ab054e3024052858908d2004c17387e11809004e1538c09044a2ff42c4878f17ee03dc011802701aa004c06580d901ae03246068c0105ce11c42368c051806304460583451d6e2e9a009c2a7181211a41128bfd0b121e3c5fb81ab00ea016405286c70d923ed438780c100261f62112c02d0762089406b8c01050a0862112c3b10bd61e3c5fb81ab00ea0a9c60480a50be23054601822518262bdc2c086a48be30ec401692368bd70a9c604802d08d248dc60a458b8d2a3cea20ec0ed08390ec66098159054e30243c78bf70046009c06a83b10526162c22b845b0e3603222c5c78f054e05641d882930f6215fc3c78bf7035601d41538c09014a300c11286a515ed0ec693b91a90b32192c08842a78f1e2fdc02c80a50b1615fc3ba85eb17fa165460a8c130d7e2fe403a81ab0f921b1c37c86fb076230141108c010c420a9c18d85f087631e3c5fb80590eea162c2f58bfd0d7e2fe40d580a500ea1f2436386fb20161b346098595182a085c2cb857f01ee00bc00d8023004e03543aa874305f247b42c784bb02ca17c42f687cb0b7e28c4343855307611f262c585eb17fa085c011802701aa032c06c80c908de30323a1c3390d0e1a5c2f8847b0dfe032406586c88d7f0434087858e8bd71e3c5fb8133005e009c3c78bf705ce3014052858b0afe1dd43b78af70fc2035460187c918020d141978743181a036419b80590ef22ffc79b8bf900ea1afc36383c90df617ac1df47c98ede2bdc3ba858b0afe029401780d70f9211f41df83c900061afa3e4c0d70eea1e3c5fb82e7180a1f2460a47e1850e0a346008bff01ae1de23bac77508ae1e3c5fb8023004e00b406a9069029211945fd8c151e162ff41738c05052a1e2c06447d1980a3ffc5ff47cd8f1e2fdc011802701aa1f322c5c02f0b160ea23e6cd9701e6301481892b68b171e3c5fb802f005a031c22b847b08de11f410c8c11181a30545fe81b301b20f0c1e4876f0b162bda051c0a318291f2e23d84751822144c605458b8b16304a3e4c00d1825028e0518c128f8f302c2bf92b08f8b10cc296842c8f63008c01380d501960364064847318191e9e95683b48f47160c609478f81aa3f4a3bbc30d04ad163e2c785970ca11c6e606905501da164e5fd841d82922bda1d8cc11056b42d460540a58eb60292136c219015316342c940a5805e006c011802717fa09f41388277180a30045ff82b523da0c1c6678bfd04fa3014052827f182a02a43d08c1081532ff413b8bff04fe30542e68c0b0b7e09f460282b5060e2fe417c827118020354013826d014a1e7457b802321162fec3bb8c0d015203dc28990b50daa1c6c20e841b06ba420c6048cbb02aa303a15acbfd04e2300406a802704da029413e8c050046032413b8bff005a1ba415a832e814b2ff413e8c0504da0354052833904fe305423c8c0b08fa30241ae847f1822008c3bb8c0d04ee2ffc13e8c05015203dc17c830717f242d43678fdb0f0a0ec2052c27f182a11e4605847f182209dc5ff827d180a02a4052826d01ee00b4343860d04ae0be41838bf90a2642d436a87270a811dde13f8c1501aa11cc3c746f58d2e19142e844e183521e8a229c79d01922bdc07787c084c7117c14086c2838f0a247fb40d581aa2bdc0e383c909c21f1460440d5838e035460684e1181203141f683e308a5071e06a8c0d04c6117460881c70eee2bda0e3c0d5181a098c22c8c0b09c230240e38c0f07fa179a0e3c0d5181a098c22e8c11038e2fdc0de814b17f5098e37a8bfb04c62bdc3d38c05038a1ec45fb47c5818a02c43e247b189c23024058814b0f62303a3d3c26315ee138460480c501621f1c5fb87a707fa1f161df87ab803e01ba3d3c7cd181d098e37a8bfb04c601d45fc81bf0f4d098e06a8c0d01b2098c3ad8bfd03421eac35f46f581aa303406c82630eb62ff40d0876f036e06ec57b8bf9180a01d413e86be81b303643ba42638afe138460486f515ee1f241fb8c070f8a138460492b101aa30343ad8bfd00b606840618c0b0dde0d6c245871f0e3a1c4c398841904ee09c42df8bff180207b413182508f93138460480c507891bd62bf84e11812068406287cb0f920f041d2835f1816301c03c86f48f971d6c3d58bfc8f9315fc3e584e1181206841fa8c07007640843e2c0790fa11bd601d902089c31d6c5fe87c517ee0714602827d01aa30340dc8bfb01ba138457b83d708b613a42c48c1501aa30343e28bf703722fec06e845b037e2fe403a81a10eb62ff402d81c5180a09f4398871d038e30442708af707ae122c21a87a30c3a1b1437a80c5018615fc30c86870a8214442898c0b2042400401d8c0689c31f145fb92b301aa303422d87c517ee06fc5fc807503421d6c5fe805b03722fec06e81c5180a09f436286f50d863f6c0e38c11018a030c1e487a30c3a1f2460784e121920ecc85886870afe186460a47c58eb62ff43e284e7182207243d447c98792100c6099029180d1f1606a8c0d0f8a2fec06e845b0eb62ff402d81a10f8e30140e08bf900ea1f243f086c31fb61e141d947e18eb6)) (q (ReplayFast.packedGroup 6 0x29c0078c0904da1d6c5fe82710ede2bdc06b80c1180e00ec1f19021000601e43e340c1826a2ffc03f80a7001e3024032826d0eb62ff4138876f15ee035c02b80d506be03043618079181611d4064828f182a05742bf80030792179a0aec75b17fa1e8c40d40c1801e302406083bf0182029460680a7001e3024136875b17fa035c23e8475182a302c3118079078615fc0ed8773180904d60528c0d014e003c604826d0eb62ff4138876f15ee035c02b80d500ee07a43bc90bd0d8615fc80a86fb1fce0364603835f01820e9489083c11816305406385c10c461bcc12185ef06760c6477b8c0481831dbc57b80a5181a3f9c06c8c07001e30241fa80c081b300ec1f18780814b029c0078c0900ca09b43ad8bfd04e21dbc57b80d700ae035423780a518260014064828f17fe01dc06c86c30ef23f9c2bf86ed0a9a301a06cc0a5001e3024032846f01aa304c00280c9052a05ac60240a581b2003c604822d014a302c60a800f181211bc06a806501b20ad409a8fff17fe17043ad8bfd03d2029c136827100261b9437086e70e161c4c37f82430bda0be430e84a5086a106c288815d038d0ad60078c0908de029c032826d0eb62ff413880d701aa0ad43bc81db0fa10ad60078c0901b208b62bf8e2883b71d6c2294135980a11bc06a81b5034e30445fd82410db2308c2a840d9801e30243b780d8814b003c60492b10eb603543b78af7002604d489880a4826b003c3bd40a78ede2bdc3c7906908ae003c604806501aa119460a80a7182211742318c0d18160fe47e383a50c0212a2053c465182a1e3c5fb800f18121dbc71d8c07014e30341fc85930ed64282053c76f15ee029c0078c0904da1d6c5fe845907c6302c0ed92b0801f004c06a8135014e04f40074133802603540998764826b1dbc57b826d01ae1d6c5fe82710f0608b460940258026035409a8764801f09b43ad8bfd04e21dbc57b80d717ee003c2bf8c13045a38042338c0b1822164c15a8c0d0a423d6a007cbf704da1d6c5fe827101ae009460a8469026e003a012cbf7056a3034136875b17fa09c43b78af70532035460984730b0e0f7440d8e011b0a302c6088593004a2ffc3728fbf0d521bb48348c0707fe111425140259fb21a7c2e680250fae3f5c90e42b584da1d6c5fe82710ede2bdc06b83d708b61e0c27442a780760f8c36f426d84da3002142c3d70f0109b61138c02845b0f74274422586be0d9c6038c0b07c21682111c27108b60f542c3877d0e423f6c7f48be4844311e4144879c83c3116c1e5902683b7120c06b8766838f3e8c5fc416b83621d645fb40d995ee0fe4060c01301aa029609e9068804703cc0e34013805e0a9c604801317f20434087802308ae11a42338461182a304460585270866172432886911645008e0ed8c110046036406b8225181a300406387cc80470a9c604878f17ee08845fe81db1822004c5fc8023004e02940d281b117f630143b7828515ee305406086f1181a1abc60090ad06924472060c0b3018e41bc7ac832702d60782052c22117fa0a9c604822d180a0294143828d052a30045ff8c1500ee07a490740a5814a03041118c14814b08845fe822d180a0a9c604878304422ff40098bf90f1e2fdc02c80a5005a1de45ff83071e563cdc84d825906763eb4600422d8f1e2fdc11092b684470a9c604822117fa16242ed81db1822004c5fc802f0046009c06a807700f2206c5ff8c0b08ee149c21980c91e76173c8b042218f1e2fdc3d98221018e02cc0ed8c1100262fe406a8f4102d6152a110c01317f2043c086802d04da08b41118af7054e3024110876084db09b460a4223854e088c604428588fe1da2116c1db18221e3c5fb8023004e035460686f108e22fec20e80c8844b008c01380d50196036406484711819076e3af81db045a2fea0edc22518020a143c78bf701aa076c173879f18090a163c7828517ed076e0098bf902d2076a142c2870f51076e1128c0101de1e3c5fb80d505ce3014601834503b503060098bf9005e00b403b807917fe0304605422d844a30043c7822d17ed095e2e68efa801f1624007422581ae1e3c5fb81b3054e302427380a5032f1e0c00740c188f2173412b81750865003e661800f0769004e1538c090f1e2fdc02c80a500ea06ac1128bfd0762300414280d70afe004c60884e708ce1b2438787a6802712ac60280270762008c14282250f1e056493b82a71812004c2308c0b032e167a009c013182a12ac6028695004e0ec460080c10046035406b82b501921e3c5fb81ab00ea016405280f720161b3419c82f902ca144479d44ab844a114e5fe878f0ed90ec60098c150f1e2fdc011802701aa0a243d88453056b004c60a878f17ee06ac03a82a718120164052845708f211fc23986c918163044606870f05690a160098c150f1e2fdc0d58075054e302402c80a51802035c1d886c90e1e0a1423c847f08e6302c6088c0d056b0d742738785075d0a1660080d70f1e2fdc0d580a500ea01641d886c90e4e08945fe82e7180a03040098c1502b200bc00d8023004e03543d08c11056a0a141538c090f1e2fdc27381ab0d0e150a15ac2a718121e3c5fb80d50026305460080c1044a2ff41738c050f42304427380270046032406b81ab014a01d402c83b10d921c9c80586cd01ee00bc15a86870a8a14442898c0b0b9a) (ReplayFast.packedGroup 6 0xd7c1fb80b5077d02fe1e780be90533bd478383cb1e2d01e603980791861208e291847706d920866df8c61030a363a19ac0b71b8e0cd240fcdb518aa06146c343b388d20eca40ec4590872122c8028090902b0ee48d440cf819e33dc0688c18819f036c0678c1a88c311846a184631a91118623384611aa1204e259897c8977194425cc4bb097200ca406c9b1062e258a2f7cc1f0bde308421e8d4c891f117c311848e901303bc1a482c2900f37d46ef85891b4d201652992228fdf4514565417588f21fba088c175097604423d7c0df07c21eba401c0751ec50c160e0830505a51ffe06689268f8702c406284a88f631f0c3d8885a8ffb243c29d89008ff346dc56047f7864a0c2a02dc05900b6344a02fc05f008a4b923fac04907451fce92a83308fe33c643108e688fdb2bbc57a85a515cd1f9e2d288d88fcb067c29791b48d8701dc13786c28e1f47bc4f546ff8e1e1bfa3f0c783207244623efc6490c9a166a3ecc47920011f5e18d89308fa3006496847cd822a214a3e5c15b1ff51f260a58b148f8f182c36847c38f6221423e0c00d1d551ece0fc820300651ec618b831d10d11cfe70d873f1c891ea618b90768f4f32bc3c98d048f471e8c6d886211bd91e8e312861f1b6d09f627f8a0e84f309f413c8df68e970a9410c82931a1d1cf639e874a8f43192432787de8f3f04247f9479da3ea3e1a3abc0f10ead110629984408f1f119c3e145b981ba16e2098c3d502611e2e22f90448f0b11d47f747738ee6308a0d6c1ad21ad1e0e2308b5a8df703cc37d45c980be1722110c0810441004e07980128f0300dc77e477b88f234423bcc405058d12ae0c784aa837f01cc95e417f837e05fa228c0e708a11dd602e909c8a9f11dc2a74773995a25d23b8c01b1b451dbe0a38b748edb17442eb847d1d291dae309822e8487149c1214753851e173467843db836a1a2487141c7838e1d4c1ed83d3079a2f2a0e3c1c70ed60f9c1ef8bd48ed73bac1f68bc6838f071c77644898c8a193424447699ae6366c0aa8b628ecf0c5c3ad4765822e32aa3b0c2bb03b20d5204bc309012e47b23afc66b043a44ba10ac40f042a10323aec1bd20d91d6e1658f8e8eb312bc93f475788e601923aac5a90aae38723a1c293045d1cae11386308e4b045c0c641c7838e3bfa38dc291054a0c2a387c70f15d617a4578470f8bbe178457446ff95de2bd42ee8af2847308e45d446fd9b8634cc0a48bb88df711cc37e46f98c0e1b4216bc10905ad1bce179849a8de3157c6f3804e8ddb175c2e8828f0c3113f627e89c509ee29120abc13702ad1b9e6cf8d0702922dfa148c29104311b960e083368dc307447cb46df83be321a36cc557218d17fe2ff869a8d8f0c942ff91e48d7f116c24646bb807e0e0495a808e8d5f3e141a846a588060e6a34fc5b30b62282a34ac2bb06a918162978dd48bff0d3c1a6927d0d3117c65e58439179117be60f8d3c8bdb428c1df401d803a00b409345eb852239422e4c0e9220516be13c827d1b39164e18b831d12e11536236842a8a8b118c81f4543846e482a274d05924a20c2a26bc10102f112ae08081b702f111062208a86893748a417244418a6228ac952844115aa140c4f644418a5613b4220849b155d055e08a8156893712cc56483ad0cc604dc2754489a1460f0a220cacf1116135c298852b21fe48cc560837b087e110424184890106022c56988d3068a18bc0ef85ff085e4aac35d4465897612e40ff4453a556077c6de4449a47e1942219caad15a9107651c8d47148500360068ce5083a16d42d78ad8883b3394571857119ca46e220dc031049e095414787ce878300fc0678185203a05821dac05520450ec62fb8698868f0ab43024345856e18da055c5fb01550bae0e88340856b045c08c884884e31d7413884ff14890a8627f8a4e850b020423b90a884e31d74542426d84da3c6c3108e6a84db187c3118e728487070c24d422d998208b463c8153167108b60a68147163908966b08bf5028a33a20edc2b70699071e3a983e317ad065e039826f04b63eaa0b5cdab258617420aec4490e5504d61c98de509bd04ce17584e31f21035e27c8d8a81ab3f4c93b40c183921542057c2490bad029e0db916724aa04048ec40a5955a1a2a051c45d036a1cc2032c295215d00ee0229078804b07049364013851218b4161400f81ba419a006cbd913f627f450340078c22186423c85d680071e3c5fb876f15ee1f0400180ef1802001c138875e800f000c003878b0f1e2fdc3b78592800f1d7c3c78bf7000602bc3b78af7002605245fd905500ca1aa406c8c07000e1b9c7f48fb50e1e003403b807917fe4bd4605400d8ede2bdc001878f17ee05245fd905501b2301c83480cb00ae1b0c88b8025182238ec60483d720ba0a12003c0030f1e2fdc3b78af702922fec82a80650d5203646038055000e1c740778c01007641a406590570afe04cc09b800f182630240068625044a0fd48908c14800f1dbc57b80d9180e000c05780ad0026079c0038033050a0d7c604406580761dbc57b878f17ee300c0a48bfb068e000c065805700ca04cc398406580ee01d4392403b83b63012007c0030196065a001c00f1812000c01d847b0eae304201dc00f18121dbc57b80030f1e2fdc0d88c05014e03540d58bf900fa01940d98c110542028a001c0a5181a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23ee0fe80328c7b19dc6c5863c91f302cc06384a691eb42e47c484a6863323a418c88ec89a33d4c268463d8c7a195c16d891091d71ef4317449d83a222121c6c09b04d50d161c6857c83b74a341a2875703b5125624e84950191239e87c8043081d22c625c85288ff31fe4552487193fa1942437c0b1243d21ae295854890bb125c24f80c8815302a431a485ba0c210223edc1230fb5214e08e8a26908f13e4543417d820205f23f5c4f915051f6e08e8032814709cc05144d181fe13423ebc2cd05de147610384cf9ef649541b6c101024d0ae626782b912d60db419942b9899e0ae43f5851d10e21f560e890fa85730ae4267852f066616c41b689e1063645ac4eb42b98faa23e415c89c70fae14ac4ef47d7899e25ac18d916b13a51f56267896b063627cc8408201116104ce09989ea8fa717d46dd47cda5d246c42c9c1bb09e33e9c0ee41338f9a04cc27889290a561f2c4ee44f18b261f3406b886a82671f3479884f105960c7432d84ff0266270a3e6c0e713d91a7e4ee853b13a1164e29989f08a3b0ccc267d2f101ce27dc34f8a0885bb182430580c885930b242c9891285930c5c3eb40e78a3a19a47ce80e682af3d4c6ec40e78fa614ac07382dd0a3a0b248c68071017a1f5488784ed13a221b40ab88f681cf0b2416e851d0cd21f4c298918d0566443c91d8637099e02c407391a104d60c0c32885550f991f56475885c8f9b27744e891a711ed07de2fb81f707611ea6886892b184518ce33483470c6618da16ec7d30a3a14ac8c685330f9a0b7447589dd02b61ea216ec2dd10b9090e2fb83b120d619243228243061914764f5865b0e1e19da259c4130966056c28e4633893a18ca17fc9eb12d20b244f28a0703a20d0418a8f3321be308c4ea41f783ee248a164c9b50fb60b2417f884710a61f34334885b062a1f5417a85fe90b71d6c40588f490a70b2442d82fe8f9b1f3447348478fb60b2417f89b5108e216c7f8885290b719a417a86c68fb70b2453d82ff9676279443782ff114a216a17fc9e711f624bc16482ff062a0bbc16487db0bfe0d3c324866d05ca2764360800d026e34c24f3c8a513c923ee16489b5014d23ae40588ea85930b2488788af9676279438788fa90df26d443988af10dd1f363e690e4938b279459b85b10cea19644e848af90e24a1443542c992d20b244f289c5136a281c4f481d106820c541a18f8b224e22bc2ed905313ce483411886ad101623da503c9b510d927164f284ed138a23ee8a889ea90b7202c47d42c9859235ec42d49c59e62281a17fc75b13b10b763b3886a859326d442d82f312d224a447b831705920d0416e886d03060bfa495c1c923ce0cba42dc9b509da2ce449589c51e62216a4e2c96b062e27123f0c5130fc12d0e2f185d8961b2d0c5868439086e315a586ce85087a316a2f8c5f117be10dc21e8b0c9687317474d843b1d0d2d061378df68fd71fac59fc9f509f2274a59ec12124a92cee59b8a068f531ea44944b398cf227aa495c92b125d26d629987d28e870a243a1462b8b6218aa1cfc9b513bd0c960ee80f10c6d029e19282ef014e4b848f5839f0576077259bcf3313ad2cd6192816d014f0c946ec87f705de4b848f582010556029a0abc1d102ad27ee0458c428fa73cd44fd4017802e1f4a25dc017097512e600b84b88d8f005c36347b3802e1eca3b6c0170ed91d5e00b87568bff005c2ff4097802e025a599c0172095119600b8464850b005c1424a27802e289a224c01708911abe00b86ae8157005c0554b2f802e3f1a3c3c0170f0d2cae00b92948047005c0114065802e0192319c0170c652c9600b8e269647005c8e94b21802e413a58ec0171fb12c6e00b919c962f005c93d4b15802e4a9a589c0171aa52c3e00b927c9617005c9344b09802e494a107c017041d0c8600b83209607005c91f4493802e124a580c01723d92bfe00b91f695f7005c87e4af9802e440a57bc017206d2abe00b90ac955b005c8424a45802e422a154c017055128e600b8cbe942f005c7ba4a0f802e365a502c01720bd280e00b8f8483ff005c0ff40c9802e0322019c017006527f600b8f2e93f727ac4f8c4ef1e612716175886e938308dc2e249ad802e4a0c61180b7189125b6324864d059e0ec43748d02925b17dc8d586f4925724ac2d8892c8fd71fac4e9436d92da16c44b741f7851a07dc1b68cf292473f244918d028deb005c2fb862f1a16435437a85d11b2e19141d849a78566342a411d2df1e861be21b6c64706da208c81549938cda355a4bec37f229902be12491c9015d25d64e689c113e925c616a82cd0249178e00b85e292bf181c63b44bd802e12f2121c2430ba1248e2b58f8289e32494278892292b3181c8854949860e05ea08fc017023e49022f8c5f116111ffe276812e84ff09fc3ff493d86b20e023fbc2cd0fed24c62998508924f03ec2888160923b02740cf491b990234b20b6c2cd02d922ae32782e4914b16c497848a18a1a0572440c65106124b32363c32523ea1b1a42dc9eb0b662b423e9d27b0bfd04c60988beb0fa63c0a3d0c28d0f4121462088370826328140988bda907f4afc7ea9126907719146ca48379dd23b542e08e44906b10e43a041499b8234c40a48bb69067220443d853b111520c630f86251ce120be4f88ae114062bc23fec7fd120520b634b83389057) (ReplayFast.packedGroup 6 0x2a044a3ceb1078a139c74c425385e21a1453d894704a52a565db8ea707ae3a5a4a3ca7b1bd618444fb82f1119e37ac4a390f11ed60f1433f864905ca4bdc26d8a9893ef0bc45a249479bd60bc44678a81078a19fc32482e5040e136c54c8f6721a11ab66e382cd24aa15a44fb42539bd60824100825315422a5454688c50bd248348618231046e0c54356894684a708046f582f1167643c41a68f6b01de0aac1e281dd242a094c0dc8b20967708046f582f116762d1626c925496773ebc4678a81078a2c8259cc64d06e115a632685670ad22cde3ed82e4964304dc68a8d27075a236e7e888da963704dc5474b15826e291a34dcfd5257e1a6a1e8c3d11d112a667468b150bba177c09b8a98962b34c469283cf1a4d2c4e10480e695ff0bbc57f4acf959e276257fd14b09fa222452a875915092b3e439875913992aae11b88c0950f2a0c569853b15552a060638fe293bf072482480c0933b277c4ce41e585ca01440f24a7d851218524efcacd15960bc468d918d0c22233c4ef4a519d32384c2c38eb293bf2b3c54089df15852856530913914d90f465d983d11d2528267b59156940f136417249f789a619424efc1370bc234ca31dc63b0ce52776149869893a70c7489c49d1826a0cca4c5c63f0995204e4c58812939f0c4416c84d6868b0d140ff491583a2221a453d1cb0ce5150e45389851306150c48a43198632243a3bbc3571fa63d4c7ea8109005a030c3bb499981ce273a48ecfd31ea60eac05881b9123926360e8884892f736f44a6c88303a22662247c0df091d252606e897a901303744a641c183822522143c2871011158607389f6868b15841a2407980ea01e23d0c3030f4126260cc84d902510c7e866831e80c3015c030419781a2065a3cdcdc71629036e06d879a801f06a4007497b88b64aa24a6c1a903a9251697e8b2092673a2c74b83cb1d4d233e1d5835705a20b922cfc3710c8e167a461c2d9238121c63368870917f183c00b40a983ba03a407880a9045d062e8d182bd03162742458c37d06f624ca449c27b063648ba447c8cf15962b4c413894c90e3289c438487d828a357219ac0b90669204e409897a90a709c433c44b78cda12d417782e50ca2081c42944b5896e12d425e4877826a4bc2418c1350cf11fc628c8406874f20c43f8438d90ee37ec43e4213874e084a09ac65b0cee04d41c6820913bd0a861508f30911b29b44a289891ab6230a43dca6914e222fc4138940908f2b942d38aec905b44ec416426984d23c3a416ca8d0b4e2a52399c7330b5622323eaca531e611ece55e85a7158904d609a8f308e67224c2d3888e88e3465447f4395998a32dc642438d8b6229d209ac1350fd50bee2d88a5085ef11c4239882c8553348c0a68ba8848b101411741f988e6185a09ac135040207e2101ca0f0d2d07e609a82b30c6e277409a824503e6126424f8497040614cc94682b3000a0e541c681f9162e22c4154420383e614cc0f9813513ba0914159849905ee080c00281f913fa127c24b838d054a416477d82a90e661ecc1c382fb045e101409284de85ef08cc09a426b8662077c0e5424583e614c409a82b30c6e07cc2998245026a277424f809b056609ac318424593ba125c24f813503e6001417b832103f2091217bc135040207cc29981f313a60bdc42384f910f61f544c642f78ce20bdc6c5844108a5091610189fd048a1ecc51383b9070e0dc429585189403169c0ac49f19bb21ab40b3824b019127861fd8a00927f03ec5d348bb881a103c1dc83a291634a5c8bd8efa8e9b09c4798417382e622c2135c2b304d607e49394733865a0916017801b16362bfc122816f01910aa600282a9162618c21cac005072a4a320acc7330e9904d60f989dd02b2082432d91cf026a044c33b90e5240105660ac88bb0b4e47a245dcf3314f9222e24b86030c6900466468c270022358a430c15905aa3cc2419c93f14b622ec6ad89808dcb450c55342cf8c9a0b3c1688afb0af90e5630d925101860e52357c49d0681158e91e856285ab0a842d3875082230b5408844f1857a08bc30982930c610e560ee86ae82b3056429981f286170e541c38b02842f081c0fd811e83e72854798411f823e2c0c172418b857a468c1aa81bb0672180410b929f24f10566002877302b2222c0c5867102b2362c1388c7d0a5620ca0c5c4f110c2056627889df13ba27c437289e102b21f54423415983be0b346c592ab06820c54185830d03e605647a9818b022607ec678822b1e0218048988b2893e313c44f087d525560d0418b895087b711ac1ed49e189e2196c33b84f913191b9600282cd24aa17f47bd81010c02085c90284bc8bfb0b3490a86e51ef513c64ef89dd000a17f48d882ef25d20af40dd81fb040e13c44fe81dd0166127c03689e089e34ba48d881bb0fae13c24f3c0c304a2279619186ac93c30ce411782cd0151277e6e8865b240219da473c631069a18dc3ab83548bfb17f46118329000a0af4193885d0c69027e04f88e693af022c4eb49dda3de3cc211dc23b19aa2f1c1f08bd487bb49145d883dd1d21275e08b800293ab030c191921493a700143b949d18672271e059821723b525564138954938702d416149b58f7a121434b4969851208ba497cdaf024d24ae0ef8b289253180c31749239ea218da489c4950c6d244615085ab14a5)) (q (ReplayFast.packedGroup 6 0x2a1a052c66101491f2e537917515c509de7118e4d1b3231b477c8d4f1e1a09dc0d580d31d3d001e12780068f4f4ac41b08425094e101a3c9d2b10fe11dee4708af112c6209c57a47578c9a1924306869708ee176239dc19924a90e861d0820c8b83170446b470d92962aec46690f515811bbe52d8379145d1706572895515bd16564488ab10f96255a1f8ca811ed643c21d0cb2107410fbe0ca830c87db339c43e8bee87cf1e9c0a78c8887cb1cec83a820d841a0f8c1f883e507d62f2a1d2cddd18fe38ac53d438b91222ac42588a5e838f071c5a4434589420e6c1f74325874a44846d5420f8dde1c34664420d87c608341f383df17d508365e883ed1de504c61778325026208342998506841b4b1c1068131041215a2106c595204604c429984ef07160bbc1068021041e00bc1a283e3106227aa2cac1310a6a04c429984ef071612841f7c8af07c70fbc2ca83e107c62fba2cacbe707d23c5a2b4c5330a6a0e6a28bc63106aa1d5c1a644b79e263c842e08e54871704c429a91b1057a076491d413185de04c2129c793169107d612981f5217e279426b4253859a47444f384d681af2b9406b8a8c838f35641f18d4082630c940e38569006a071c09881fb07ba0e2c103820104a61a842b5823b138e129426e9254894b42542eb43dd840e02041b086a08717086c0fd8131040e22ac0e380350d4200bc1af84a507160b34053866f0f0d0e2e10488ab038e094c09882ab057600d40fd82070d420d7c1c5802f0266426c1ee92c1168512962f984dd05c904c60fd84a50476129411781fb040e094c81182011156071c4e38035096a1a8425b84110bce107c21492df094204c44e289d913c6145c50544b78aca0dc42c785970b2a0b3496685d8894b07ec1038253204622ac0e3821b05560aec40080810bce12d4350856b084a107c25280c90262039c25b80e7238e04cc3bd89e4900307ec10382011156094c0e38035096a1a842b58371124a200492c82cd014e48c2492c56b06e21b442eb8b45059a4962455c82f038d225e7548d2d1d263ab474e893f1b1920062f38b5483b7076c400482f8cfe26e4342479b95e6225c4b087cb15690f5e1eb8b7e8e1f094412a80b30186031c3cd461795263842129c1c704a615a629891b1057a3dac49144b782660ef6337929c84a7071c1de899d04a612241048925001a26fc5f789f923fa32e21dec1c7133a3d5c10381fb10ee24941de80350d420d7c39d89ea877b071c100899d1eae122449283bd03f6081c1df82e1045e00d425a85690d4222ac2c78370877b07ec10382091eae0aec155821b04a200d425a86a11d56185c17284b709ba20bc55085e7168a0ef454c80c913aa04cc1f483ee89131224387499d8a1a094e33881c70676094c4ce4aff89520d4a4fcc0e70e1e18444a38f22937f14ac4df8489167526fe073870f0d3e152478f49b98c92281a455c52b0a6210bc37dcf6b06a91a865818b36891347bc4fc43bf9156137a0e3c1c705de0c9611492f706a909fe3238370838f0efc0e391b125d206ec19241c7937e0efc17788cf15fe082410381fb0402122450481c701ce1bec5ab8b5101420d3414889b9161a4be413f8b1117622eb45d586a116092c465e68b11087a2f9a5a8cb570412080457f82ef040e07ec50481c701ce14b427e854916a109fe5678b59029a349c60e827f1a652d6662f8e9304fe3ab2567ce0d029a341a504c39b07420d843e7802f0ad6175c1478a08838f2bfc4df8489159e2d5c0e344898bce428424485d096af07ec1df82ef16ae142a567c9bf1c52141c27e8ddc937f37ac2778aff04120bbc10381fb04022d644df89c5159d2d662b283a106c2175c01787c71413093c0939254937f1bec1038deb0a162bfc2b283bf05de233c0e3822f0b2e24bc11646fb877e0bbc5048354819b1efc81080cd18b90efe15e82ef041243ac28584ef0f8243ac10482ab05760af41778aff137e0d24277850b03ba1bec7b581b71bb204cc39d83bf06be429a4dfd0eb0a160bbc467815c8df71f0c37d8b2f0da126ee4dd85830b0e3a624ddce070b02384a4dcc9bf13763dcc4dc46fd8dfa4a4c3734b579bd608ea5a1c4a508e62cbc05d8b42927f162449f4b55a14217625a9cf2715a10f5e70383d71c152d165a290a0800f001c2e941579faa055a5a8c69f1d512d3e147824e9697174c2ea80810bc50bc6178835487df3bd477883ef17992d1e02983a08b2b165485041dba1ce076a5a2d1dd0b22428a549cd5f1d2e34c47598a931d5d111e223917885cf39fc69782e71c1d2bfe57f867109de142c09a82ef1d552cee77a8bef1bba0f8c7148f1696430d7c39d4b13805e007c09344a98166030c0ee4345894212a41a24ab79b8e0b3425d46178c921f7c2f988bf077a185a550c5670b3a454c1b849ed877e071a34fc69f13d900e601c803700052a665cd8bf10b822f8211dc22f05220d32098c23b02612a561aa85930699254e2d685b311aa2b74413895294f731fc717453b953e2adc29d8af487bb0f7454a46959ff21a5404c49f989ee2a12254c0ad017612a24fbc3a71e4639bc3118f1693b71cec492c5310941094e178918305e2094c49286811e9e19ac3088ead128f27e44f449259bd62c4c30889f713d227e44a389db25de24924a3c2f1119e34cc53d90f11ed61d744a34a7b93be) (ReplayFast.packedGroup 6 0x15ac17d86510eae14ac58b882305761daa0fac20103f600d401082ef03ea19241728673042e1d7659a87611cf21a4c374875d162d19ce339802105de07d4104803506724634568866d0e9919ce01081f50ca646343cd82710ce51e6e100802105de081c0fa864905ca029c0fd8131006a0ce408e85310cda194c3cd86930dd22d2a3cdc34f069a3dac11490b9042a13b433941f5840207ec01a802105de1b1c2ff86e903ea085c3b080170f0b18343aec4250b9107d601082ef006a17fc1948327040207ec36386e9040e233c098918d0cce1e6c138850903ea124c37282e5125e15943c2821483eb04c4010918d0f361424138875d05de00d433385ff119e1e1458b82bb00424634177803504021b1c2ff81fb0dd2081c050850904e207d2011c02311c11e6e17780210d8e08048c6875d006a17fc19481fb0dd2081c10483390d4212d42b586510eae14ac2a589590e9a2b423aec021231a1d7442947859ed637c23aec2ef006a07ec10381310d4212d41c3856b0ca20b8426f84ed0cf11d365638f73157d1b9632682fb1605199e03682290df6005a325c6610bbd185e8438fb306e621422efcde91599176657385df15c1164e5788c9f15c5110664f85791a7e38dc1bf8a6086730af447342dd908e16ac2d88adc83af290c12f889c8317229c54340a585ba1672011ca3f14de1c9444c402182620bbc0fd82010412081c01182e524aa0084324864d0cfe02948cd82bd1aaa468c3e681d703b21ba4540853303160ce404e806509e208d431a840504e23aac43081f59c722342052c13105de008c17286490cfe0b441008021040e2c0c92a81fb119e02943748a8113be17647e785930a66142413884410a5e06045a5833b06aa14d40cd88f5085e07d44fb8a868b270294177802324aa233c2c98a950452321a2ecca810c9a19241dc91a9241217cc30582fb043e0ce425280b106c247ea052c2ef0046233c17286490cfe029429985090bb102961778023119e02942ecc34d088308a411640a585de008c92a81fb04021764127813105ca192433f8021040e2c0c32684ed0a1214c4185852b069a47fc15d82291ed6129c20483670772175c6c98441106204d437f80a48bb30aac57f441f95e6290c5398d4515cd0bee20f85d681530bec568402385de008c6aa819905de008c8d18d5503760af4100802105c2081c0fd81310152191c32589fd125d02a60ee84a9015201b43b541f59cda3c4c6378f211f023952011c2ef03ea008c0cc83548b9315ac2ec45978fde2a0c09b8d60896f1fe43474427949a2a943fc907c86470c8c52b8a2b12fa2b22191d139154e293c372907c85f729545148abf12fa2b1a178c403045d0a3632383b908e60dc4203806d100107d6011803505c207ec104820705de07d4093810502020a34178866f05f612ec54a856f0622173c294875d25a90bee2a481f5051a0b840118207024e040417882710a120bbc3a684b685e307ec17782f1069a2a5411d8f6b0b920c42146c20703ea049c0808023006a0b84104820105de04c468d850905f62a546ec83231ef60404188828d0aca14b46d79061084d0bee0fa82ef1a3609c4284854905f612de2198ea8884f11cc0368427155a0eec2034473845e165c205442780da0b744f043f1950e3aa217dc1f504120bbc68d82710a123aac17d916e83eb008c01a82e104020bbc25a811d097a0fc426c812f0a5619bc54a86510ad607d21f8c11d006a12f426c813107720e1c25a82070a62102c203806d043e23e4239432186fe29ba011c03505c207ec098822905560aec10d83210236285c1f88427027a03241db84b7025e102c2068787004645b225bc5330452082417785091a3619fc2978f61096e066433344b784520bbc0cc8148884f059c19143f1864208a417788cf07e206640ae43f1864214bc1778321119e0fc421382ef0a66142433f8f610412346c11481d70ccd0fc61778321119e08a41f88427a08e39e21f8c2ef03ae0522190c2bb045200d4104820105de04c445584bd0ee20414080842707e237641a4832108ea0eec23d852912490fc621388ab05de12dc68d83f1075112de84d8427006a22ac25e8101020a0bbc10481fb040e1a8415d8229022604c428482711d56337425b8617256212142944617877614b42cac4a7117512de13885090f0a12dc976902506e6165225bc549026a1e6c21984b686470c8c6ec4427806a22ac177820903f6081c35082290262109c205840d089e0e8a213c035115612f40fd82ef040e1a8411482090262109c3ae854923fe283c296885a884f07ec1778207006a22ac3508509097a0404082820104121dc415d82290c2e1f5c6ec8349064224fc2138528927f346c492c1490ccf199c40c88a791ae16943fc4667950e206230bc2ef03f6081c01a88ab0d42142433f86451a3613b425e8101020a0804104877107e23d1484d821b0ba61f142948617114e0d24447870d0b4a29fc5648667154d235e3728ac8914f086c114881913761b945338ab3096222522cac8a71f721fb42668fdf0b29229e45384cd0af2297a455c229006a0b841038131005e049c25a8387115604bc43ec87d081522ae1038891805e1364093487d87720dac91848318a9219e437f84331e4911ce0178a270b3a2a842cf84731003107c25347f19d563a8c7548e5f0c4a))) (q (q (ReplayFast.packedGroup 6 0x15e418f459388a600cc00b858f05ca04740ef835702b9163e16682e105760c2c1df445388a6281a052c7db0ad602949184453802e0b34198803305a20d5c170850309da077c104886b0a56321c1fe821f0be60ef439e871908a616c43d94573800a147628e8e808a9715245428433026e34da28ed2f10e310aee19882ba8a330f2c75f43cf87aa0f3c75c44b5859a49541b68de2892704dc54f446f947e22dc5218cdf12ed114e33c871887d7030c13b876a87d33aec5e083e91dc10d3e0be8f4303961db219ac27b127648ba193c73d02b20bdc2ab85730eaa0df4458831712e50bbe19388748067005c01980ad1b8e0cd484982bba19a077c11c90d90f5900ce100803305760bbc166851c85df0aec01982ef002e21dc34284ef066239f491a845285df0aec28340c98662077c4a685c10e7a03246e642bb802e00cc0ef82bb069e0b3492a85fd045a02cc849815d002e0b342fe80b321260ab40fd82ef0e3608ba1a7c01703be0cc4237868507d60b94168835709120d3a1f5c46f002e077c1f582c7023a14c4788813d02b90fae091811d002e0aec2378685066200cc43b81df03f6082417089fd02660d5c38c815d1cf6424c11486351d0248f41f583d5197a3b1a237c4d908dd11ee076909288df0b94324867f0a190c9e49b8a230dc225da15dc033002e0aec16692550bfa0474061832685df0bbc35642bb8066005c0fd8209040e1a8401782bb2126087c07680b1027a11ec29884930d0a11ba249c3311eae122448d447b8576424c0198f0501da087c10484d905ca14c43ef86f308df21dc099800d1d4e3c9c2c943bd9d02062c73f42bb83f6081c35082bb002e077c3f1815c857707ec103801703be0aec26c8c8685df19ac28642bb8fc61a82019c2010576141c34282bb002e081c01983bd03ca077c17788a0877b0b34581841b0dc900ce15d914b00650d561648e7c844736b46e48dc50446368217bc1590b521cf2019c207014208240fd82bb1412005c0ef850f09de0ef41738355160600cc172810105ee317c6de8d8d030a21b217bc4ef0a1e0bdc6f180b1018a3c4484989ec85ef0cc41ee83c305ee112e16383d087bb499489e85f524c50d560ef802f024e0d5217bc2f707410ef61048017077a0ae615c89ea877b082415d820709420b9c28783a105df005c849821f24060bba1c2c4ef0a1e0d563f9834f990e0bde10f891a85cf1dc41ab42bb840e08240fd801713fa1a842b582bb0a6220bc1739093045203b490186350bea0ef431a85f5005e15ac1a482f702660d9c1a78e811cee0f5473d434f82b21cf42d4893285cf20bc0fd82070d4200bc00b81df05cd0d2692185d085ef2c24921816a857707ec10386a10ad600bc4fe801705760b3432882f7212602c4193c52b04750bde295802f03be08ec061827705ee19ac3b542f7805e0b9e1ab88a0857700bc1ab820903f6005c198852b0576424c891821f01da02cc05a82ef056215ac12782fb005e0d5c30c83c50b920f742a4833105ce0b2434f89b71db231a421e8ebc85cf1524499818b05cd0bbe244850d12350aee017835703be321c01783570ad6077c170852b0ca22284155c66b0a92249213bc0c301620b0a11dc1791bc508b67a9900d0619047e54382e6819336b43128dc8814f21e44a188c11422292c58a808b02b6305a01ad1bf098d00862798a5e802f029c01a80210262463417781fb040e005c33688cf045a1a8408f85090cce13c411d82ab057603247b5815c845b00848c6801705de08b42998509119e1924172819906aa08a40ae422d805e0bbc01080170c920b943368207006a04c4333812709e20e1c4488531081e08b420540c9962e032453e834f037a1a7200bc02105de029c0fd8207041200d4098918d0bfe0c9c194801700661a8408f8b030a12199c172892f020a15bc13b8493081a0eec2c78b17057608ba13bd0611176102c42e822d88de23d200bc02105de00d42ff8329064e080405381fb0e1e1fdc1038131231a00bc11685330ec2142400b8457076e0bdc203838506ca2c243c390c505c21f941a4844b0522222c17780210ec20804098918d0a66142420390c504e2233c05381fb0e1e08241e4852f03223aac09a8a2d04ee29e471c87cb0fce2372225c8bf0b3108b61778207005e112c09388cf026200848c68509006a199c116444b85de04c40108035014e199c2ff8329064e12d41c3844b05ca14c4295864d0a3211ec37d854b0d2e13c430a447b8576005c1db847a8a330ee423dc4090a320dc2225c131070e0b8485184d9081507d630684250ba1029e01a802105de07ec10080a7042e1d840fa86490eba0b920fac6c70bfe005c3748784814f081c10481fb006a0084098918d05de029c23d86490c8a19b417281f50a12049c01786670476409484d83a30896175a333c06d04521bec58b834c83eb080401082ef040e11ec32482e50d2a029c0fa820903f604c401a8339231a1a841c385310cda199c34986e90b924ac42128b1711ea3e62333ca2d069e0d347b5822911ea10241b38b0c88f700840538207041208040fd82ef026200d419c918d0bfe199c37486730a1211ec49782e50eae1b9447a88bb042911ee2ff8329064e15ac2b290250ed60e8c15d8493002e1034306847b0d2d19ce10081fb05de008401a85ff0dd20c9c10386a1096a) (ReplayFast.packedGroup 6 0x152421785fb015617d410c81a100b60efc73e405b9e3e016c7838c711cde395c2b0c467032d152e253806d081514f60198081042e0d8420345398066020410b81cb06c214cc23c801709fa0d5405f84a301da0e92294c5cd04a90d56198835483971924019853303950c7618e831b122d14764ff8a0b0b4e158227dca71227e29b21f2d165133d0f662ce8013045d0f361f292c9045d02fe05f83d9079a3bcc1e98eee899f27bc4f985611a8e25aa25bc4ef017f02fc414439f8ad6131c2668c93095a0dc4214839e896b17d430085fc817f02fc77883d51dd90f361ef83cd1e05126e4e489cb1332351c4b3448581e60b0a23fc367076e1bb21bcc50509de15242198ede85771cf4449837906fa1332156c2ad0576297a223d087063d103e50a8a68866b21dc37f8719066a3e945798a73014a4414521438d94ba29ba1bcc71909f6224a1a7c0f104290c9e19382c8866b21dc37f8aef22ca26aa18fca6b147a45d454d42dd886615247218f91248d0a5e4ab8ae105960a5a15dc37906fa28ca156c37b06fa2842154c82715c10a5e4ab90c111b109ee884815883af075c472427794a618ac3a8426b8452103a111d081244505ce54f8a6f0eb222620b2caa314e61d6444e40c98f621cf438c80c9020b488418d89948193454428e40a585ba1fb202fc2a91cf900ce1038201014a059401982cd099d00ce0b282bb00be00cc052849b040207ec12a80170662081c0ef8113024e2c4c1d5836d020a0324342867f0ac6194c04c8173047208a420286350bb61a349558dad19f630f46d4825b119105ce0ef815902e6121411186310c6e11fc91c853c844708a410d82ad24de1bf20b9c1730a52111c8be87c482e71ec434284ed03be20843d8833504f6131c18d88128193082410381270ade0414013836d07562c4c1708113040207ec12a80170662077c30881730976194c111823900da08a410f8297019214e4242833104463a04308868f03be4aac5648dc50b02373a064c33104463a04308826b0a522cbc29692b1019239ec34284b709da0e34346861f159617a446d42238a960c7c4c784f310f505ce30883ab066215241de834f063e062c2cb41658576017c0198671040e082410081fb002e077c05283c904460be46e382cd24aa12d4116871b0226049c589836d018a068492f80f7061a0c441d4823104ee187434285f30a2205cc2e6862f080a052440c86fd0b761cdc39a86cd0e0e0594676878f1b1117ce34284ed03be14dc24c8fd7230e0a6411483730b9f20642bd859384ba234a2bdc4cd149109de13b868485a33aac0c58ea884ef03147e7801707d609dc118831524aa2c4c1d4811303be13b420282d10a5a0e344a68ab9100e1e8c55e44b783be4aac25b88070f462904471889b0e4a29c225bc89511be28ec3928a66871b0e344dd8e36871b0e342668dfb0af50e3653188bd1e52260a168c40509da2c4c1d4811303be0b444a684b715ca2b743d1880685a3077c2c982d1255615d40c587a3071a36922c9c63f0aae131c52744b78cc212da1c6cca515d90b462ba818b1f21088e02f849b0576017c0198207040207ec0528017024e0db401382230cfe19141a48235049e174c2fc82d110ba2ccc31b42d1875609ac29082d08447005c104820104461a1218fc73d1ee60562111c3310756077c276854b1d0208e4114821f080a0ff473d85930a5a19fc32286530662044c0ef831f0d1a4aac111431f8bb6187c2e9838d04620c7c462825f1435164e2a483bc8a971ec439e81590aae15d42d2851c85770ac402f416f863a0c6c48c405f85760b34052820724aa0db40b782011ef60c4400b84b524be03141168dc705f200cc0fd81df0a961c6c284827103be05741b68b130cde0ea402f85cb0b9e225c706454b8bea14240ae822913c218d20b7c2bb059a081c0529255024e005c25a816f061a0c541008fa9041209c428481df1d56152c5688dbd0b1e219c84088428b1f07444cf454b83be152c2d8897a8a97077c6de8c5f1b1a061444342bb8576152a2b9c719112613fc3d88719077e224c08b863a8577087c10080170662082405282bb05ce09c448d454b802e082410081df05760b9c0ae427b84c21d6413d451d931e0c7e3ac89410ece2612168c3ab02fa152413542bb814a14220e5c67f0a110296103820103f600cc00b81cb05a21a1415d8229063e0b9408e80a51b8e27f429586310476030c18585fc814b00cc0e582d1002e07ec1038685057608a418f82e5043e01b405280050a3902964fe80a48a3b0cc428e44539c8a399c12d8c6a877f1cf45008718869f0cc4740873d1c6e056218fc2e1077e100431b42bb8b1e0b9418f8dc705750c7e3ed89fd070e21f2185c5e30bea48c2168c0330396005c26c82e505a210141fe8403230d0b4616883570dbd072e00b81df040e082410081fb0066114c2c9806d043e0c2c172811d0396371c3ed89fd0a620e1c295823b0186031434285fd094e178c2038651077219ba0e5c01708a6081c0fd83310396191c4fe92170ae5072e00b83310066080410481df08a6164c10f830b05ca08a40368ff5040e07ec052807d000a3a043d8872d21b2207c3da829f0f49029608e83570a620cc40ef852b0a921a1405288770e32152a052c17d0396047405285e3069d0c2e16682e106620efc1b9830b000a)) (q (ReplayFast.packedGroup 6 0x95416480170662001c1b5835f041200ac05c803300520aa41db85d103f214cc43b827f023e062c90b865305260b741bf888f0b4a28d46f48a3a85bb103c2a1887b245622320c5c3fd07f20fac2a8852f03163b4c76c8ee717863af430f82a684ff14cc22041f98066005c299889304c213cc0ac82610cc614cc44984af0e7a0c74408811324cd02e6015800706be08240198533002e0aa40188029017209fc100833104aa0b7429781f885bb0b7417b85c10b5a254c56b42f78b6616a456242dd9d7e3ba441b86ef2376451c27d427f802e0c9a05cc00706d600cc15480290ba100ae003836b041200cc29982a90052005c19883b90942174443b805b026613bc282802a80b70ee41bc402b8e322d4c76b40078402016c0148007017209fc017803100562bec1b980170662095414982c98e1a1702149c577210e155c561427f800e00bc018805b005602e457d8365006614cc00b8877005245242cc87190402194c3bd85df083d02e601985330172001c014820904fe0b2414982dd242d0a4e01980b90526005c100802904fe001c299820905920b9408984ed05ee41ec1b84335881223e4242876a85ef12b42638a4f10663dcc43d427f8ace09fc2cc405b841200cc2b480b9000e00a401985330412016c16485070d020b76323864506e1016e2b3914900b50b2600b88770dfe1c6401883311d8208042e382550ef6391c89c92468527193c59c41f9866212844a381f91dba3b04723849b099e46ec21b8921115902e6003802906de0d8405c914905260b2403682f704020b7217bc3610f26101c21184a685bb0d84014836f0172452414982c9041200bc1ab80330a6613b4202852f059d0b26204846d217223e43b5429380520dbc05c9149041200cc1b08533000e005c2508411066207e4149873d1126056417b837d1dde0eb413041f985920cc44a3849b099e3ecc760837f137902e60198533002e001c01480b904120a5c10081f8852f0d84299836f0b3a1664284821f043611ca0fcc877023f1c6419a8296800f00a42b585d10ad600a408f914903f2001c03687a7006600a42b5811f229207e4003842906c20824299802f09da0d5c2028201059f152400b83310302010c3798113063a0b3c0c58ec91db23af47738c690b02187c21e8a36859f15247748ecb1db63afc6358ee51a720174234807301a6392c46b8a8703661acc2f28730800f0d842048201000d07e6019853309fa00a42b5811f229200cc1b085330942082400b8331064e07e4149c293079e3ad41f08ec485273b2c28c8eda83f307e408986f283f30e7c24d411f86c20824212803303f2047c2a58406800f15ac01888f9000d07e629984a10266141405f40b98a66082402dc50503f100a601985350066016c154801706620b3c10b802900fe006401390cd1e1614bc10080b910ee0a4c1588839101e1fa43bf8d190f6d02e603f80b908fa364c89e87bc859f00cc02d82a908fa00c41b58f0b059e0d2416e86850cfe192433582e5247a186c01d896885bb00c477d8201002e21dc19887190a5e0b721a4c20106910b3e02d80311e1600cc167847d070a0ee47a2822f07fa1a121c2c47d078a0de629985071ead0b3e019805b0a66005c19882cf10ee184438c83b90a5e0de2167c20900b60dac16783b908fd0b3e019805b0a6600c47858369003e005c23e81330a1e13bc1e687e325ee1f041c282e119790aa60408367042d09164ab8ae70552236211cc4cd09821312090c41b05f5016e02d806b8a6a00ca02dc017066200cc02d806b04120914342867f09da191c32486450cd6080417282e703f6081c089811b02420d24283923d05260dc41b98403059e08e488e9062859f224c26482608527085c7b280b90c350916035801700b600cc14982cf04020ac412284030d090ef6089831c86eb254418b89a0859f48a4172811b20f6334410381fb06e2194410b8f650cd602e41ba8614852701ac019828d8a66452a0fcc4a10ad210ba035c201002e00cc08f853300b607e4146829300d6010c1de840103f6082411483a306aa21dc12a871904e20cc41678e6518ce096c72043bd852600cc08f81f900b614cc0fd821f04e2082400b8533077a085c0028eaa877b0cc4161835510ee1c647638ebb1dc2385c2c385c686ab15ac1a442c38ace167a149c0170066047c0fc833100b60a342068207002608bc149876b227a21dc38c891d00bd0a3629984ef009e0d541cd83a508f602fa0fcc033023e14cc14681f900d6087c138801700660cc448e891a85130a2416142cf86621cb47688ed718ce10e445941f9802e016c206824511f20f640fc90950b1a175a146c0170066047c29984ef09420d5405f8209073509163a1861913861daa08fc9310065016e10080330102085c1b0853308f2444400b805b05ca08240899115023e1a1432985db0cde10bc16780130bea0a34250411f803e2474329803106c210442ed84ed0a0e1424335811f048a0c7434683bd1f2622321deca9d1f662a4218ec8931f26098618e8260848b17ec8c382190026091208fc4790662186430880c3052610a42a883bd06621cf40ac8f73023d10be20380bf02650b3e43b841f03971c64346405b8066020410b80310a520d84299801f08f2005c19886490396247429c9217059e09c429e8de10026152c30e849f0a5e) (ReplayFast.packedGroup 6 0x182c65e88c3046214ac06484ed0cee0352064c40b06e624ac06480d588661a2c0eb40c98fd6422453a40338aca371c13f40298192005c144800705e6176c08280290066094a064c00705e614242b2828901aa030400b8331000e0bcc103822b044e087406488bb0b36120c32982231dc2399477186770c4205ca06ac23d051208b42b2812108421b442e9828b0fba425425e80c302f60352144c22d000e0bcc00b822b02ae09da13fc59d077212f40888f430ba1083e10785f1028a17ba13bc1df04d7142412ac2711651094e9098aa30eb6259210fc21f0e310916909915e845b0b8c00342239172488413b8222843f13e413041f98fd6229453a4195870e1f6a0c5c8d9031645dc4d2405f818e017c8d6418b95c642044d241658bb22b8a060c00704560304299816482db0f9c1298b2c82cb001c179850d002e001c0ef82f302da0304298816520e61f4495c81330912276c1af83570fb62ca20b6c0c10a66001c179850d0182001c17980170a62059495c816d06be276c457416d9b8e12f20b2c4a1041a0592060c00705e6005c277850f068a05b429a84ef0a1e04cc19881df01820fa45e08dcb0292053c662416d800e0bcc277850f068a005c1668535040e05b422783a102c905b6277850f068a14d42968165074a0f8c3e18d0d005e08ea0b2c9c510e625bc505858f21f504160828f3124260592082c7b111261c6413081050eb105265898b468237114c39f40c18f62224c08b82ba817f15943e384a481771d9c50e40b9859224da055ceab1b82052c698406b818e4b4c8cc405b858e02fa019ca530ea244dc4ca4029820a1c62003c033000e371c1668b3d24aa085c10081fb017a08b42b580290f9e14bc02d85d106ce10942a7806b0e3618c439d82290dfa235c40c406b86ce45248c4859d0a120a5c7a8821f02b9016e01980070a5e082459e805b00d614bc2a482d10d0a09c2035c033000e2cf402d8f5704e2080405e8dc7042e00a43e780170a9201ac901805f2156129c4fb83f080d700cc00382cd07de495202dc00700660b3410080bd1b8e085c014856b04122cf400b850900b601ac29787cf00be030490184a721560c5405c8411015602ec7578ad304da39d43128f1c81772a1c1918426817315ac2e840ab81564454329868e81572a1c89c88d680d7001c16680331b8e085c10080bd0ad600a459e850900b6141c92a822d041205b4186818f00d60ff415590a280d705b42a482cd167a141c2848201017a371c10b87cf041201ac036840513e21094240406b8402005c19a82ab1ed1016e02d914880bf031c8b440298066001c6e38217059a080405e856b24aa08b40898207041207ec59e8017005201ac02f84b50bf614d4342867f0e3614bc05c873b078e191c7b08195062208c43a980ab01760bc414c859281770dc41fc8b0d145502ae27680ab06e61a942bd8818815713b41b883fd07f220645248b0d192637ec509405f8066001c1669255002e02ac02f83ee81570ac4035c007059a080401980bd1b8e01ac0149255002e12d42fd80b90156059c1888753042e046c0898207167a142405d8363061502ee2fd85db0ad6047c316876b07f60dc425682711e62131c05d411f84d618da05dc98722ca29ca05cc06d057e1daa035c033000e4954166801707de017c00b820124060a2429a80bd167a182428482710a5e152425387f0805300cc0038b3d229600a202fcfcf052a45a2014c00700660b3410080bd002e2cf46e3821704124954116850f09de00a42fc84b500be480c032909302b9017e00381fb059a1c6c0198b3d09de143c92a822d123500a629a839b0572128425b8369197a1f02003c033002e00a4003821700fe006401380b7000a43345a5887700be01ac31780b90d0a10147f2814881730014040807f066220e438c883680d7005c01480070066085c2998535040201fc00c8027169621dc02f852f219a02ec05684a700d60824158868507460ea419a84ed059d01ae03f833110721dfc3db8841107a1c64747405f8066001c10b807f0032009c0148b4b10ee14cc8a58824800f0804003806b041200cc014811f0a66005c198827f00be465c342867f09da1924329866b05ca044c74180b9031607e41bf823883f33e4c5448a8b21862a420c5c18b03f217a44bc8a1f0ece24e20fccf931431062e51a88b5126a209c51d40b9911a1a3c2978a4880bf00cc00b8331005201ac003811f0062095413f805f10ee09140c5837306be0a4c05c8e5d03f10a4e1988ee91c8e3b3492382930b0a1a320c5c033002e00a4003806b023e21dc299833104fe00c412a805f0a6a0cc412282a90172062c0fc855705920dfc2bb42c992ee22dc6ad8a3c85533b047238bf31f4a491a02fc533005e0ee42ce821f06ae142402f427f806600a4003811f002e21dc29987190d0a19fc2768649077a0b9208fc01f005e00c45a5820124b218c2035c2010066001c13f804f005201ac2b4811e852707e44ae427f8cfe452c324922c823f00c412a801710ee0cc42998209229604cc38c824509de141475d811f1c8101ae100806a83f32374574882715dd062e5358a650bd229ca08fc37d005502e6912896480d7007c01780310f9e0d545a58425049e4964059926a805729ac5558942800f01ac1008031000e0dac1048017006600a415485d10662)))) (q (q (q (ReplayFast.packedGroup 6 0x17542b5842a8183080410480c0802707ec3ed856b002e0654009822f0c6218dc3a983fb06e1004e11484d9023e102c00992b10ba105be01485f702de340c7e486450a421a5a0b7c347212905b62f08628819300a400b866d0c0e159411e80c9042e168c01883670b921ba44c940c98c0e19b44ac85eb0d31030643b80c103e619c406481658a5600a429881598bee05643228d030ba217dc685862f24b200c42a641598bee07dc34b40c99b8e00a406085f704861dcc195832d01924954317885d01ce04cc26c84dd058e38a424483d0826700a4121832d1b8e0cac2fb862f10ba495424a877301ce17dc31785051c5213bc1cd844a819300a406080c7844e342a060c65b02f502fe10e92e280530824014409983a22222014c017000e0bcc04c802910ee1c64566894f0e9e080446840298402001c179801701320324014403382de0dd2014c00705e600cc00b8099005202fc56a894f133e2afc56385570cc21a34063928e817f4994118894f1e5a267a04fc8a30ece231a035c9570ece2a3a019c033000e0bcc035853304e101ae7dc806b006602640149265227a17d4145859d0a5e3d0a035c5350067001c179801701320cc401480bf013e1c64035803305960bf41189265158e155c33282e901820d04955868d018f160c2ba40c183be26cc08d868d0b06373204fc0c1018e472c04f83bf0ce9027e8e583311f7213b404f81330cea169c357899a8267077c4a68c3d119a220c0458a24818f44f42fa9265051616747a187dd0ca619dc2958270818304cc1ee80c1145201ac3aa8ac68183472c09980c702e619da05fc00705e602fc01480c10a62056400b80990ae6126456a81650bb6463c4cf4159817e14c40ac40c1800e0bcc24480c082cb2b1c32e81ca8183005c04c800705e604cc0608abf017e0cc438c850d03be372c770811b0b521272063c5b50ce9030604c800705e604cc06092db0b6a026405f8017000e0bcc198827b0a1a3b82060c1731e6102fe01480990bea465c1ee40998402026400b80bf018e082406040c7859a13a40638164818302fc1668029002e17ec46185cb018205b20b9c501167d030600b82cd1186093404c8dc7000e0bcc10380c082db001c1798017017e176c0b683e515a905b604c81599f720b549784121a3a2035c26b411b8b1e219a04cc201002e0b3404c8029017e18040b2410f847219ec55840d78186094416c40bf80521cac00340a584562ca204cc029000e17d439540298412005c00382f30052026410088770dfe029457589b119c62bd2052c0bf10ee035c0528af315de239491389b281af21dc0878d47155226ba04cc029002e001c179809901ae080408d40d7840200a48e58099002e001c179816d0242056406b85a7066505b600b800705e600a404c815923963e820acc159239605cc0b6895b13520d046c582cb1f1905ce8e5812082db44dc0b9411b8e32457c38c818b021e197434691391362258c94785831c6d041627f8d8a8133080408285330052001c179811b013202945778e3715cd02661008105002e14bc08d800705e600a40c58099021e169432e89b1063614ec347410f93562bac66f88dc8133005c00382f30402046c0c582cd021e00a40e28099045605b40e68e3721f626aa04cc017000e0bcc10081050236062c01481130a6a02620e2c8c114de337c4c3411b8052472c00382f30242080400b800705e600a4199811b0b6220b41c6411b823605cc2d5882c82e7235456c8cdf1345046e1c68a591a8e2602082c017000e0b34087802905e604142958173038a08ac0ef816d014a046c56d8ae31a8e26920e2c029239605ee0fc867682e70b346e3811d024608ec2f182d9049a0302082c017000e0b34087802905e608b411581048243029433a410583be04140b6818b02372b442d28ac6821f3d4c6f181c5061904168e58677122219d2060c9fd2461026604c8aeb0db228fa04cc099083a0dfc4c590c6813326ac4be897680530804014406b929a2b9c87d89a480bf29ac46089431ab6261a014c017000e0bcc014887700be046c38c864b15a1017e00382df043a089c115820703f60b8c01480c105e6005c6e38f7b00be3d4c0b280c300d616741dc84bd0222043c2a981690b3a28c405988770132041489883f508aa083c23741058242137c962887708660414112416599e2230a090c1df04a9046e43b89651366491c796410584da2b4206ac117118102fe43b816515ce45944d24029840200a4299800705e61424003822b03f6035406081050236102c8308b2b017d046e08280c1005203541dc83bb0a5e10ac05f41058a6a00a206ac0290a66001c1798509045a081c0148017000e0bcc0608535059a055c11588bb25ae035430588c3020a0c340b38b1d04a90416012833681ab005c00380c10052371c0fd82070a6a08ac10e859d07720eec2ca9203161500a6100802880672164175891e8053001c1798017005214c4019811b09da087406a859d0a56041206ac5db01a9046e00380c10052005c0198331045a14c42df857f05e614ac04f80c903f6081c113821d0242182c3049095023600144fe84df200202fa090c21d0b3a04167a180be81ab0324798824481931c6410f8f308067030411680290a62159400b800705e6371c16681fb040e08ac10e815713fa194432980330bb6) (ReplayFast.packedGroup 6 0x4600181130182008c003800d1b8e0b3401480030246047443884d523a9000e00380290cda00341668dc724aa07ec10080bf043a3dec0018169097a1e1c85191150585000e00b800d24aa08ac0ab8277001a00a492a8007017e14c4006820124aa4644001400d800e0ac4014800d0a5e080400380c1104a1dcc015400d8052005c06080070f5207cc01c8035001a209410b805b0042159c008802302260b94104864f00d644d407383b9102a176c30b405b800e0804064400d802e030401a81df001a008a01ac007002e1ea42998034807300e429a80170182001c014805b04e20044104806b017e111c4cf837f0175016e29980388057030400b802a8073001c0148017135a00d60608017040200ae015899e804325844d787671535001e00382f31af600a2003c201000e00d401480210a5a14c429a82cd007205941668dc724aa07ec11380d7068e244a01cc029004224b40034021804214d4003402384e2008a010c0c10412001c01a80390a1209c402d81130a5a008202dc01703be029492a40118022261a01ac0070a6a00a4003852d0072142402d8209000e030400b80351fae465c24c86030452085202dc20100b50036089805f0019016e06080170072016a02fc2710a12004404c8765045900d60ef827100d61424073803500220264116837d022e374c0a48caa80b709c40eb8991130e00347c9402b8056072c48a40398a62001a01ac99109ee26ac4c889970cca04dc1d68e52804700d452a40138b1218a2006c867022e261a003c00d000e017c0094021806a299452f8f7314dd004e0068021059a080492a80130a3e004c010800d0182082459e80a904122cf40994021801a001c100805f041203040108017002601ac299827100450086006800700260084297820102b1008610480210182463405440218a66004e0068007001a35ec009800d00420b34100820724aa00e41b68f7a8073004c0068021041204cc00980c1041202a2009c52b011600346bd8537018200340108201002e495408981df00b6008400681fb059a080492a8121040e371c08e85e3002e030401c82092322077c26c89fd09ba1a844e781f50e360b9c009815d00da02ac3d384a7145a17bc0b9849280b71524219818b013236fa01cc021001a49540898209018200e4060800d00420b341008209002e07ec92a81210226081c6e3811d0d42137426c85e303be122402d85490866018202dc2ff03ea0b9c1e2805b02b900e604484ef021e00e452f408b801a001a010c00d0042001a044c2ad12e901860c580991bdd017e0068d7a807315dc31f855709962992011c44701720dfc02f4021a31a008c0608017004209c4284820103be044c96e818b013e08b405d809913f5008629580208047463400b8201004203040ef852b04e2142401c8ff50142006c1074021801a00846bd800d0402005c0ef80c103a2027c11680990176022c8c88c3a804300346bd80c10042005c100896d04121d340f94021801a35ec0308209004208040b7800d0402030400b81c5004607940ef82710a1202640fc815d053e08a46d940618a5600860bc806104120034100817d25ba044c0608017075635ec01080a701120bba030c17902460474006820100c23d3c33484d30ca2178c05b8709234101860bc8201002e0304089817b00c2062a010ca8f00420e2a0bcc00d05c9059600e812080570d040ca880c801b0b8c0064011948e1d9c4a1400d84020044297801100520bcc06080170412081c11582df123a00ac05e8c33018e14cc00682710a122ca488e834f03c500ae0088207123a03041798209044e08ac014801700d605e4138816502b2111c31885db063e483405c837f00550596284827100d605941f68a2d04460c820bcc5330021059603582250af100461008010801b142c006411b84320a444ee400d801a039c1cd84ef055a3bd2008c2e30021030e0ef88a910ce030c4bb40d58a9a18ba061c9910236022c8eb4089a37e46ba030c2ef045a02640c6401183ee464400b82f3005200440ab822b018e09dc001c2cd1ef607ec06b822b02ae14ac17980c1002e05e40178431043e077c04c88d11452000c0458888802303041799191002e0044138850903be00e611d80bb045a02646218cab01160352008c0c105e608240fb861d2322005c0b281df00d608f47a987771faa3f4c1ab852b037e030c062802d005e03dc0e882190752026405d822d0022105461685af0456089c5a680890072407c122837b06ee0a8c03081e904bd09162bc90870b0e2ba211ec01701820bcc0fb8165232208ac29581df03a2026405d822d11a2022c001c00315fa051460c40bb817624da0e8c86712ee264448f8997096626ba0e2c1c5136102960ab80a4804722640e88022847722a4433897713ae261a0ebc1cb03ad08b643f876710b108960f9822380d616944ae89ab0ece2a5a0fbc01705e603040fb4173844616944d5817311b9088e4d2817311b107de0fb8ad0843f22a443389af12ee26444cb808b026e104c610420f86ae09aa035c06b1349075e0eb89628317062c45441f9916e2374460897d11b107de4cf817311a107ce4b189b103af1d9c54f41cb813206520e2c9a5135625dc4be8986832b0d041a183171145062e4338977023606320bdc8a91146210c37088ca82e702641a1411f8ba6)) (q (ReplayFast.packedGroup 6 0x12a052c5271f05026e26d9270811304dc043c3c9010e02ac8fe83c31c5200bc1ab81c6810f352c0a083ab2566377c66c814f17b5021648585a5120901fe47f807992020ad46fd406391da242c14f889e80ab187c246404f85ea076a026c2f5067100ce5808312804b02042368cb10abe408c800836100aa00940278033204601542af804c809f1194224404d809e2c04026404f83fa12ea026c1ef05ad00ce03f8cb120460ffc012867d08da40042af8d9500aa0d840268081009e018c0fe8b2b097214bc0888085089200cc811855f1b2a0ffc19d82711e960e5408a811711fd018e1b0855f010236bc0ff9034809f32c481180250abe01541b08081009e36bc47d404f9962408c236900100fe127c027852f0135013e658902300fe013c2369001004a157c288805506c202040fe8b2b0972021403c806302ea18c4088909a80c7319481183ff08020fcc1e4861d1a1e06fc3168063010e31a46358c4718c62c1c6c28c50810f319496c808717862e7c5c985611775021e3c086a9029a1b2c67786d318f5018e70b8bc11d8e3b7c7708d851cc9009603f8cb10abe3654811804d0ae202140fe83f3199a127c1ff8401079211b48008081165614bc2288087239a08d40448ea10cde19c4012862d24b5009607f861d06a2009444982610f6213cc2684025804a37345b580631879022693b866f0e721a12043c171046a2172042c21b03d643b43a5407f9962408c23690010abe14ac04340798ca207c40868b2a809f01ec811404d809a41ac2fb8477204618bc31890010a8e2512026d155085a487423c869c804b00947128cc4804b05440aa8b1e803f01541c980c2801b14d400680c300a20134068852f009e0324125801f00f2011c02a807f017644f4042885d02ce00946ec830d058a19342e885db05b6240c48091df121d0216475840880f302ec37a400d809e15c41e4818103da01fc06490230abe0e2457d80f7001a4b5c24f849707e60ffc20080d105f2092c010816910ba416c57c81a1004a07246d7852f017601e43168daa80f3187468590ed0cde184c338808500f216f439b872f0d9a057c5af8d631ada30946b38d7108c634aa03cc07925b21da40af8fc1011234846898461019e2e82044c14b029a2de2042c0850b7a37c2042c7370d9a057c5af8d6e801b013c064902303da01fc00680212136029431a400d8192013c67a807f03da408c57d83730a6608c418a8f2b0c5e17e429786371baa0a64114800d148a067c08980ff044e43bc042868509da173a042c08509da0572042c33f133e362c4d0404f8192021429a8089009e157c37a85331bad02260648535000602140f680c32542007c023852f0a6602ec89e86f50112141406a40d7a242423c31740d5841a423c1d24089800613bc31e89cd011208e44fa40c9817a495a05dc5cd01a9021606480d1017a408c05d8229010902ee00180c901a202f429a85330abe375c81183b502d617e47be92710a0e1a1448e8227124602ea068c1ed049e426c0b19256819303240618051008e006c29985351e2204f48a58227247603c428380ba819318dc113828c818707b40018210806317dc86a86f51a1633d4079846d0062030c681864504060ec2061c28315ee151c835832d212900c637a8cf508da342c07985f70a9a047c018828315ee093c19682428183034436140bf87961afa021c0df1f563fb412c8435008502ee594871701761dbc0a88b3081771c5c3e48b188173428c4da40ab878a0f0c05a87aa8153381c2338e0e814f17a434540a59e72172c294924881430df47bf4099a5e204d42d3803501321f4c29982a081334bc42d887eb1e61022e29a803480fb0c5489c403580063744978809925e216d443b80350ae201f405280e680fb21dc01a807d0bea1594210851b014221dc97885a71ba2022c479407da5e2169c05088770b7e029c4428ac90b4e206c2d8881700f9029e2d38dd111dd0286001803525e202842988035026a15c42da80e7014a16c43ea40a58bee465a050c0350a624bc409a85b50b6200d4338857101422b4c8cd87d30a39028697885b114ee028433892751b1502868cd8034812f1c447e540358ae2000c6e880350676197c04b8098806b00d4405865f0b62028404b88f08143197c2d385b1026a242c3e98906806b0284052865f000a16c42d3803510d221943b98862806b04d405380350e6619b405f8ff10d8e215a053c8950fa6226a052c0a1108a213c97885b1006a2132050c9d1066616c486f8dd1108a212c3e9884c813f104411885d6813316c448540978b4e001443b80030116025c3b98906812f000c487408b8c3a16fc47688490f221e5403ed0fb06360cfc0e781d308863e5413a846b192100d601a813480d715ac17d406190763e6a02fc28107b5016e06e84e0809701f404b403983460f0201ac6f51a1617dc15b82af058218bc59783290d3241ac3248a050a8e3de40ac402b81a62072014c6271e92176c3fd40238bd2156c4e04021872e0e2458540178bee343a008c90109ea23da006c04d04d1001e8118134800700a48c680030a5e0042001c20100060044295801d001a0b341048207000e0db48e84007802e030400380290cda000c008852b04e214240ef801d0756003416685650c0e2adc3288421009612b406180991a022c5458d91732575) (ReplayFast.packedGroup 6 0x380c1a9902e813700240588181030a06246ba8cb301fa136c8924097834e0694701879f1a0d025602a8d9f0012193432480b10296042c683408380ce01ee08a8055816203a45bf80090c9a19240858d07028a32cc7b6852f0dc5014e004864d0c92193c059825904b622046fb40418012014c07480411b3d014e00480b101662dfc02a81451966040c02984db024e04ac0ec82cd065d01b60c08003025901060a18cb30073000c081809a801300245bf80391c1a2b3c0a98041196500ae01580cf1c1610e4704843d00f63812020c0b10275002601580df019e382c06580b101c203a46228d9f0012381421e8041030206240c28cb31aea034426b8e090a22116404b8b648083038462280cf1c160024702843d01d637fc06f80cb1c961af438280ff09210026004882b1c0d00260708c4500e603a46cf80eb1bfe00e4706802b019e382c06580411c0a002421a84391c120d8496580a50a2235d40c281a300da058407b80fb201e341a036c45b00ba1b547e086cb0e0a1b1436b85b9053a0752004c0cf1c16116c0748d9f01c2311401c8e0d0056037c05889490e421c7c7ed87130d6a2c9c659806d00120ebc272813b1a0d01b60708c4501d2367c5938cb3019602c4047808303020614288806989ae35d2020c0e91b3e038462280df019e382c065843d007e2524390871f1fb61c0c35a9129127a01040478d07097e32cc0c08b6e807300ac0678e0b019600e4703805d08b601a4622806d01d603a46ff8d9f012a381421e803f0156380c7088625017e1c8438f8fdb0e261ad40f08083137614442c540ab81d2367c0758dff00e6037c0678e0b019609cc0d380ff1fd90256036840301d637fc06f80cf1c163844312863713d101b60348b7f188a037c088802b015a02d405980951b3e2abc6ff8721019e382c01c8e0708b6037c0364095839a0152041c0cb01622c9c047878301cd01a601580e101c6015202dc315067a036c1a987ba80ab367c0648b7e807300e40788c44807302d40158e111c76381406f80cf1c16032c21e805b1bfe03bc0758d9f16fe025402a8e1300724ac48bf8e090d22168430e8f4480ab117c02a40399c0a033c705843d0106384401580b1197a01a422a886f1eda35ec30385110a4a04d46ba8a1d222600e409c8d06812b367c38f86b501e602ea034c5231ed9016e0158e3b1c0a033c705843d010602d470880df0532189403483fd16fe03d402d8f59054e117c7048e132562148c65e4069848217b44f485910c69016e06f80cf1c16032c70887810c4a400a015ce0f012a381c0788c4500b6367c074806900563822034c0e916fe00dc08980cf1c16117406f90f301de37fc0748b7f00e601740678e0b08ba037c06580b5016210d421e81171c0a37dc1b0826f085a16fc034870b202a402c88b81af1a0e3cfc6ba406984b609bc02e823f03ce2cac08880c1035e06cc6ba81071a0d016e039805d019e382c06f806900b602ac5bf80eb01fe37fa034c113019e382c22e80df01562dfc0758dff04e609bc7018df700d21c8438f8fdb0e261ad40878e0906ba10e488c8545082e139c6ba85111a0e0c1c0bf410f819e382c06580b30b9a045c0f68cf104ae0964183810f0125045e21a843d02ea0d8470240ab80ce073405880aa8227384c0898dff01d603bc08ac0b1015d044e039805d019e382c22e80df019609d4247871d0e62200c06ac1b301a903fe3128e1081e30394070822e812b033c7058e0f08ba03c404a8e0906ce044c62280e101ca2dfc6ff827504de01a47098df70e4205d47f3844d01fd044e70780f1012a38241b3811316fe03ac6ff827504de384c6fb81750b9a14b45184113819e382c22e81131bfe03bc6cf80f3029e32ca089c0df00d21c84088cfe70f01043e0c28d7481e7019c0588110812b033c705845d016203cc390871f1fce1c4c35a810f1bfe039407780eb188a367c21c8b270129044609d86e6821f037c0678e0b04e609bc7018df7021e31140888e050f0220ac5bf411196ca392c2888513030207046ba410f81c2038c5bf8d9f029e1b9c8068cb281ff036470240f381be033c70580cb091610e462280e500da37fa078c0cf1c16383c22e80df0016311407080e501c637fc0368b7f00ae033c705845d01961c7440186e701db3d4c6ba406981be033c0368e0a8017033c7058e0f08ba037c06580b500e6002c683805903661cc4364871d0e4e122c21a843d087238147048f430a2214fc2718cbb1c19002e0678e0b1c1e117406f80cb016a02cc056800b1b3e03a43dc8b7f1bfe00dc03486b10e0a01b63be8e1080572dfc01b80cf1c16117406f92f2801701cc0678e0b1c1e117406f80b301da1c4400780570002002c5bf80eb1bfe01b470484390056106412c825b0b7e33c46fb406d80ae2dfc03685e681db037c0678e0b019602d438e848b087a10e47028e091976179c70683f702aa2dfa06fc0cf1c1602d41e480df1c1a0f7c1e98e0520e2381a073ccb301a2382206fc0cf1c1602d406f8e1107c232ec70240df819e382c70383d51c2103566ba8f531a0d03460c081851aea040461f40cf81da03cc11740c98dce053c8098cb2812b025437340bb964e32ca057cd9f16fe02ae373814f012b04ec659406b8cd2464c72886988097347c124928b015e414c0358649061e025423c8b251e8a))) (q (q (ReplayFast.packedGroup 6 0x6c40178e0f161e384c4dd82631fb60eca017ce0701a601cc01682211c1210e4654402d9c2626ec30f805e802b002c70280271a0e00246cf8001002a2dfc0a28cb3033a00640048d9f004e341c000800b1c0a00545bf81451966429473c81dc804f00240a08d9e803337fc0058e050012367c0008003003208bc2438e0d23b600b468381471966009c3a28128804f00246cf800b1c0a121c706814719660fdc70384e508b601747088625000631140c0818f1aea06ac0cb8df70a66458c01787f5086a1d24013402f840a00345298685244500b60058e05045e00048ed8dff1c2218940048d9f090e3834241802d07261a1431b8804805b00246cf81b90002077462280091b3e002c702822f0002476c70886c1196600f40dc83f71c0e116c6ff8625003206040138435027a14cc830402781a61454047401b9c1a2b3c0a986c11965006600083c923b5002e00583e11c21002e622843d007e0dcc241801b005a002c01780811c1211541ad8381000612fc01380190f1204ac08c8cb2805f0a645bf8057087a034c0048d9f0056036435586b11fce1ad43828e4b0e8212340c082590c3a40cc14381a11c061e6412e400b80362dfc6228701001500b600d8b7f1bfe3114088843d0d6e1c5439087410f16096412d8e131bee07b43a9828f04a238242df87628037011c114801a8057117c22e8e13161e383a00dce110006311421e80d30012367c0008dff0c4a006c6ba81b70056123438f86b51f86392a015c0091b3e000422d845908ba381c7048e0f06ce1d1c052401b8c4a001421e80d30012367c000801b0f5e1e2c2468e091c26115c22e80651c1e380c14284a9051e06040d68df6803710f401f80d30e421c7c38186b51c9602440c0818704b2096c6598df70252030c25f857107050026000800916fe006c683814b02863834659803b002a01143bc8e071c0a382c1ac83cb08b6000c06e802b1aea00b4622818500a900b600d8d07028632cc0048b7f008a00040a58e0d002a38143bc8e0b0076381c1ac83cb000603740158d7501f601d422d81a500b200dc01c802d005e3d7a01cc00904522dfa01bc001086a0274114802f9c2237fc312804304ce2d02016c0751c2237fc3128043091a09cc137871f1c0637dc36681ed04ce40f4374402b820204940958181032612fc622843d0d75006e7a9800916fe0eac65981511c1a00041ab801b00de0ff4703805d080a382c22d80dd1c220f240178027005a00547028d75196603e40c181a300aa31140158fd51c0500ae03a83150f1a3ef46ff8df70506099497d8b0b049d0056201822923b5003e1ac8015075d002e35887808013019c0e6814f19660eac3734001816200240008c4501c202ba000c0411c1e00246cf80cf1c16117406f80cb00e600ac245871f0e3a1c8c35a86db001620240478001006e003c5bf82291bfe0a6c049400b807232cc0048d9f001602c40c0818500d100e60678e0b0082383c0048d9f08ba037c065803d03120154702803912fe023a01cc00b019e382c05a8435087240047044009807232cc0748b7f0012051403d8d068073002c0208e0f095635d40d7800903de02c405980b51472311403980e916fe00dc0778dff019e382c0208e0f08ba037c3c080cd0d5609cc13a826f0d6a380c7098df70f420c0c12785cd04b220d4704400b8a22002c01c8d75009231140c38cb300a20024288800b007235d40248c45030e32cc081852b00d901260048511007214ac6ba800b0302038c6cf81831966040c17085b6807302c401c8c4501c2038c05740398012002c0c0810d016205dc1848df700ee0c1470182790082383c0da803916fe03a46cf818900b632ca01cc0cf1c160104707845d01be00dc3df400b819e382c0208e0f0012037c0658049188a01cc0058d9f01d203bc5bf8dff00ae00dc01c807b1a0e02549678d7500a6020c0468e0301461aca04ac1110d9d020e0748b7f00120c140c78145196501ee0848ec28073010470781af01a9002e0248c45019e382c0208e0f08ba002406f80cb0016380c3cf8d0700aa38140a18cb3029600e47064055887a25fc725400b8082383c0678e0b039a012462280090162002c404833d1bfe03ac37381090279002e0208e0f0352033c705807308ba037c06586d70dba1ca438285411af2122c34386890c3a10e47098f051c12173413c800b0e6201747034049819e382c0208e0f08ba002406580e101ca038c5bf8dff1b3e015c024879f1c060cf413988090dae200c076404981c60384373404180f6012402a8d9f001202c40708c45008206140c48d7519660b4c02dc04512e101060208e05019e382c0708c45087a03ac6ff8049001201546cf809701be392c35986bd0d961c143c58e1300b61e7c182858b1a0e249c6ba405b81d637fc024800900aa367c32686490162380c1a9833d10be042c09b8d06809301ec0c080411c0a002402a8d9f012e037c0678e0b019603ac0708dff188a10f472586b90d7a1b6c382878b1c2618143538e028083002402a8d9f012e037c0678e0b0196020c5bf80eb01c201246ff8c4500e602547068e3b0806381c02e845b0136010401c8cb3033e00f4029808d0d66016c3988e0304ea1814709404180aa367c0418b7f0092038462280951c1a026c20180eb0012037c055879f0082341a055cdff1b3e) (ReplayFast.packedGroup 6 0x2122000c89f000a001c48380111216000432686450abe15b4042801511da05b4487811b12021a6c05c81371a26004c6a540018022242c0038907002a23b400c8001121a19a400b88f712021a6c09b8d7b221e13b42818009095e089c008801500c6001c4838d2122b2021200ccd47121d005e003890712020eb4008890b0b5a022200ac0150022242c003890711ee16b400b40158002243417a833b0022001c483812f1af6140c00a4011803e23b40028019002200044868071121e00848e290230abe18dc8a084450946480c01240218002243400f88ed000a00642af8071121e462c2e8401f800a000448680190abe08d400880070c260af417a90ef08f608ba00cc007120e004447b89050b52005e00c890080230004486800500e2001c00782bd025e0bd431b840509e1003e48788ed0016003629787fd18f9001e3cb80070ee6001c000890d000a181c7c583151bd623b4031833e800f0014000890d001a001c33591850739001e00388ed121e227c66f890a801b001c2ed88ed22ca243a003c0011bd62432002c0051216227c4848001121a00343358deb11da48ac48780070bb6486c34c4007800224340068909113e00144858007120a37ac47685591382006c05e898d068500360038905000a242c4848aa9120d001e006890f121200144858001121a001c6f5922b11d90036000890d000e443c6bd8e2d0c1e003a003c90700022434002890b1202001c17a88ed0ece351c09b801b121e02f48878849185600b45108008800f241c4808663000a242c48485dd0ab6227c000890d1af6243c3088eb30b5a23dc03080090d1a17142578315046208dc32191b3003500160028907000e006c000890d1bd623b43b38900800f02f40028907000e243c000890d1bd623b4005c98d21f5001e3cb8772800b00044868007120a002c0068669000a3e6c47e875511ed00363328909121e14ac3fe80a6801719940048901095e30ac4088849059602f400d400780022434484855b113e1e5c003801b046e008c2e2890f0bb62c8a003c007001202f403c4007800224340fe91330afe242444f879700c20e3c10588f701ae240409b83ad000e08dc00d80bd009a2c0447681df131a33f47a98fd50625001e48081370f2e345c71a8f531faa20fc17a8e3d00660c62002c5350a5a240c4848849000a006c0ad8301113d0016000890d0cd22db43cb8005065a125400389291665001e3cb80010c662432002c001121a19a45b69127000a070c3ce4005800224348f88797001500060068011000e001448386570042007c2af89070bee005c6f387cf054a0c9406380008043004400289070cae19d40038005120e16ac018890a803f3e844854011826a00148d2400d800a241c32b800c800f00144838657000e00367fe8904800f00348118010800b00144828035000e243c29981050011001e3cb8773000a241432d90f71215001600380050021001e002800d20450016017890b0aba19c4336802b25ce1be43038cd708ea008400391f90b360fcc65d801f043600141d3402f8f2e1dcc00690fe805704d4010c02b0ce90036006801193a2243a006c373113e157c0068849002200bc47e401186e619c41c88399242214b4925400d921e19c400688fd0de20e4400891f92201003621a8039001a343c29787d8801b00e4208889f11fa0dcc487823103da0034485803704ba10fc311802100774a0400d40378caa00da01cc55f121e195409f85d103fa2d3c00685db1216008401bc8f700223e7a010c90f0caa1e5c8ae8020805f097c04f9180805b16b41d68086805719644804027a40e14ac481401b800623a400d85c30011007627691748037000c47485331016215200cc3ad01110056487890b0bc224040048df30ffa14bc6158f4a801f15742be8cbb0ebd002e59986328013000c816400180024a4c528400588e22432000c0091b3e00645bf801b002a311400c8b7f000a382c0048d9f0002002c0ee8f410372383c683801d07920fe41ff8e0701523814273800e803b00645bf80091b3e000400581dd0372341c0a28cb303be04c44c4400b8012367c0cc80091b3e00640058b7e803300147058001003210148494019800a382c0048d9f003232cc00181991c42077c7b58129037614c48d188f4803338340028e0b1e7a38140048d9f0002051c2618d0703723d5484f85330a6a14bc0c88d75003238240408b2f08da23e450185168033383400a8c450876283413e851314521a0c70740158012367c0cd80091b3e00040ee801500322dfa00ac0051c1600246cf9123069610140018e0d0a6204a47aa8cb3028e341a002c0091b3e00040028015003a2dfc1a58ff5212e1d1a00ec0150012367c00081dd002a001400cc0091b3e06ec0dc8d0703be05141a690991965005600280090336367a005ccb3028a05046834005801638140138005018a00bc5bf8acf197631140048d9f000a06dc6ba81bd1c1e381c017848307ae009c68384e7002a38240058e0516fe2b3c0a28cb309b606ec7018019016e00ac062805901a601cc708802d0332380c6ba8129003a2c4c6ec87c504ae16fc3ba8df6805f08a400c401588721f82002c0271a0e00640058e05188a00246cf8001002a3834567814716fe32cc7f08e1107920fdc00290a51c05001670384e5000a00ac02c80d300e6)) (q (ReplayFast.packedGroup 4 0x24142d988f70b622434375807e80270054482801301162432009c015120a003c000800b120e006448485310012441c00988f68033181c973895f048e01aa006c00b120e243c4768001001a08c4124803a801b462c97640058016241c00285f504660002002c00d003214c400589070d46001428340198016241c35184ed000a23dc47e80190012486425789008033242447e800b120e1e5c3b9852b1202240c3fe9050800b242400589070f2e1dcc480800d0dd60024002852f0a6a240c3fe905111f900363cb800b120e1dcc48789d11219002e0058001001e003448685ab026a269c485400d8016003c00082051af6087488786690002241404285a9056623dc7eb86371f3623f41ff83f912021a6c004813706fe34242c38d3a8017006448788ed001a14cc005400d921e23b4006802111d90066476801f0cd2006429a801d11ee3e6c010c98d03be009200ec01912020054482802119a6028200cc019121600044d388fd003e19a401588f71f36005c33e8901003a0022015c9090ab623f400a8e1d120900960048129056a32ba011c2051209006600b801911ee008c3aa88fc8047006447b914d06fa008629880088033006400fc6f7121900660098017920a005610280008027443c008c4ed0a062404004917511fa001e29a80059856) (q (ReplayFast.packedGroup 3 0x155431c863f0c82155c483866b0dd6240400484f3026e0bb410984ea801738741bd85550051001e0008023000a02644868901000e002c487800f8cd23e74002400b8a62009c47e40079202002c00388fc801b15c430e8005010a37ac48340079202001c004400b801200143ff9174800b003c0008205002a002c483866d000a242c00988fd120a19f4276800d0b6623dc375800922ea2402006c0150016241c33689050cfa00344848559002623f40088e1d11ed0056006887712190036476800b120e005400d800d1d4a4b9a00ac00b120e159400088ed12be34d48c5890e802714d400980051216002c4838001040a) (ReplayFast.packedGroup 2 0xc6e88009000a001c485804f0001001e0038009800a243404c8016800f002c0078531001214d4424852d1206001c483866b0cfa13b425840078c3a243c0038909000a00043cb857f001a01f4025400d93a6006a005c001004623f400280071212003400588f70022431c8f080088023)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30000 : (runProg 6 (evenMask 217) (s30000,get4 s30000 0) p30000).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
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
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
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
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h27 h28 h30 h46 h48 h54 h58 h61 h64 h76 h82 h84 h91 h107 h110 h112 h116 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u18 := (R u82 Z864 82)
  have u20 := (R u84 Z970 84)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
  have u94 := (R u126 (R u110 Z3209 110) 126)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3882 u208 208)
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
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s30000 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4602 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 (R u82 Z901 82) 84),Z5702,(R u84 (R u82 Z901 82) 84),(R u84 (R u82 Z901 82) 84)⟩,⟨Z1857,Z6890,Z1857,Z1857⟩,⟨Z2858,Z7582,Z2858,Z2858⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5029 u48 48) u112 112),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5798 u48 48) u107 107) u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2024,Z7047,Z2024,Z2024⟩,⟨(R (R Z3120 u122 122) u128 128),(R (R Z7739 u28 28) u116 116),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5383 u48 48) u107 107) u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6719,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2262 12),Z7198,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3633,Z7824,Z3633,Z3633⟩⟩,⟨⟨Z652,Z5611,Z652,Z652⟩,⟨Z1734,Z6809,Z1734,Z1734⟩,⟨Z2619,(R Z7343 u28 28),Z2619,Z2619⟩,Z4252⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R Z4664 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z1001 84),(R (R Z5725 u48 48) u112 112),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1905,Z6911,Z1905,Z1905⟩,⟨Z2885,Z7618,Z2885,Z2885⟩⟩,⟨⟨Z298,Z5222,Z298,Z298⟩,⟨(R Z1203 u20 20),(R Z5815 u107 107),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2077 u112 112),Z7071,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3319,(R Z7758 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z485,Z5521,Z485,Z485⟩,⟨Z1581,Z6740,Z1581,Z1581⟩,⟨(R u110 Z2323 110),(R Z7246 u116 116),(R u110 Z2323 110),(R u110 Z2323 110)⟩,⟨Z3691,Z7850,Z3691,Z3691⟩⟩,⟨⟨Z705,(R (R Z5637 u48 48) u112 112),Z705,Z705⟩,⟨Z1762,Z6831,Z1762,Z1762⟩,⟨(R Z2664 u116 116),Z7414,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4732,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1047,Z5751,Z1047,Z1047⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6940,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2946 57),Z7656,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z329 71),Z5275,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1228,(R (R Z5842 u48 48) u112 112),Z1228,Z1228⟩,⟨Z2145,(R Z7133 u28 28),Z2145,Z2145⟩,⟨Z3384,Z7775,Z3384,Z3384⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),Z5548,(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z6758,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2425 u48 48),(R Z7270 u116 116),(R Z2425 u48 48),(R Z2425 u48 48)⟩,Z3824⟩,⟨⟨(R u71 Z745 71),Z5661,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1814,Z6852,Z1814,Z1814⟩,⟨Z2735,(R (R Z7451 u28 28) u116 116),Z2735,Z2735⟩,(R (R Z4444 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4984 u48 48) u112 112),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),Z5779,(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1102 u18 18) u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),(R Z6998 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 (R u27 Z3031 27) 57),Z7698,(R u57 (R u27 Z3031 27) 57),(R u57 (R u27 Z3031 27) 57)⟩⟩,⟨⟨(R u71 Z361 71),Z5310,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u82 Z1322 82),Z5858,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2194,Z7162,Z2194,Z2194⟩,⟨Z3500,(R Z7792 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z621,Z5582,Z621,Z621⟩,⟨(R u65 Z1692 65),Z6776,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2541 121),Z7291,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4100⟩,⟨⟨(R Z808 u112 112),Z5684,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1830,Z6870,Z1830,Z1830⟩,⟨Z2830,Z7474,Z2830,Z2830⟩,(R (R Z4528 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4628,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u84 (R u82 Z905 82) 84),Z5706,(R u84 (R u82 Z905 82) 84),(R u84 (R u82 Z905 82) 84)⟩,⟨(R Z1867 u116 116),Z6894,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨Z2863,(R Z7591 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z265,(R (R Z5040 u48 48) u112 112),Z265,Z265⟩,⟨(R u71 Z1165 71),(R Z5802 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2042,(R Z7051 u116 116),Z2042,Z2042⟩,⟨Z3231,(R Z7744 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z5399 u48 48) u112 112),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1490,Z6723,Z1490,Z1490⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z7219,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3644,(R Z7830 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z663,Z5616,Z663,Z663⟩,⟨Z1741,Z6813,Z1741,Z1741⟩,⟨Z2632,(R Z7355 u28 28),Z2632,Z2632⟩,Z4272⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4676,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 (R u82 Z1008 82) 84),(R (R Z5736 u48 48) u112 112),(R u84 (R u82 Z1008 82) 84),(R u84 (R u82 Z1008 82) 84)⟩,⟨Z1914,Z6920,Z1914,Z1914⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7622,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z316 7),Z5245,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1212,(R (R Z5819 u48 48) u112 112),Z1212,Z1212⟩,⟨(R Z2081 u112 112),Z7076,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3351,(R Z7763 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z5525 u48 48) u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1589,Z6744,Z1589,Z1589⟩,⟨(R Z2347 u125 125),(R Z7251 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3750⟩,⟨⟨(R u7 Z714 7),Z5644,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1766,(R Z6839 u28 28),Z1766,Z1766⟩,⟨Z2669,Z7425,Z2669,Z2669⟩,Z4384⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4945 u48 48) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1058,(R (R Z5761 u48 48) u112 112),Z1058,Z1058⟩,⟨Z1954,Z6965,Z1954,Z1954⟩,⟨(R u121 Z2957 121),Z7672,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z333 71),(R Z5284 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1242 57),(R (R Z5846 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2160 u58 58) u170 170),Z7146,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3390,Z7779,Z3390,Z3390⟩⟩,⟨⟨(R u12 Z551 12),(R Z5558 u107 107),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1640,(R Z6762 u116 116),Z1640,Z1640⟩,⟨(R (R Z2448 u107 107) u112 112),Z7275,(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,Z3868⟩,⟨⟨(R u71 Z751 71),Z5667,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1818,Z6857,Z1818,Z1818⟩,⟨Z2757,Z7456,Z2757,Z2757⟩,Z4460⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4990,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u82 Z1114 82),Z5783,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u7 Z1996 7),Z7006,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3045 121),Z7723,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z5333 u48 48) u112 112),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),Z5864,(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨(R Z2212 u171 171),Z7171,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3517,(R Z7796 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z631,(R (R Z5591 u48 48) u112 112),Z631,Z631⟩,⟨(R u65 Z1700 65),(R Z6783 u28 28),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2548 121),Z7298,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4116⟩,⟨⟨(R u1 Z823 1),(R (R Z5690 u48 48) u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1834,Z6875,Z1834,Z1834⟩,⟨Z2836,Z7478,Z2836,Z2836⟩,Z4548⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4648,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 Z915 82),Z5715,(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1871,Z6898,Z1871,Z1871⟩,⟨Z2872,(R (R Z7595 u28 28) u116 116),Z2872,Z2872⟩⟩,⟨⟨Z270,Z5045,Z270,Z270⟩,⟨(R u71 Z1172 71),(R Z5806 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2056 u48 48),Z7057,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z3254,(R Z7749 u28 28),Z3254,Z3254⟩⟩,⟨⟨Z436,Z5411,Z436,Z436⟩,⟨(R (R Z1498 u94 94) u125 125),Z6727,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2295,Z7224,Z2295,Z2295⟩,⟨Z3661,Z7836,Z3661,Z3661⟩⟩,⟨⟨(R u110 Z682 110),(R Z5623 u107 107),(R u110 Z682 110),(R u110 Z682 110)⟩,⟨Z1750,(R Z6819 u28 28),Z1750,Z1750⟩,⟨Z2656,Z7363,Z2656,Z2656⟩,(R (R Z4285 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4700,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z5740,Z1023,Z1023⟩,⟨Z1922,Z6926,Z1922,Z1922⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z7634,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z5252,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1219 84),Z5826,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2089 57),Z7081,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3359,(R Z7767 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u27 (R u12 Z496 12) 27),Z5531,(R u27 (R u12 Z496 12) 27),(R u27 (R u12 Z496 12) 27)⟩,⟨(R Z1601 u91 91),Z6749,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u126 (R u110 Z2391 110) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3756⟩,⟨⟨(R u7 Z722 7),Z5650,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1788,(R Z6843 u28 28),Z1788,Z1788⟩,⟨Z2677,Z7439,Z2677,Z2677⟩,Z4404⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4966,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨Z1072,(R (R Z5770 u48 48) u112 112),Z1072,Z1072⟩,⟨Z1963,Z6983,Z1963,Z1963⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7676 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5296 u48 48) u112 112),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1271 121),(R (R Z5850 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2164,Z7152,Z2164,Z2164⟩,⟨Z3446,Z7783,Z3446,Z3446⟩⟩,⟨⟨(R u12 Z559 12),(R (R Z5571 u48 48) u112 112),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R Z1656 u94 94) u128 128),Z6767,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R (R Z2452 u107 107) u112 112),Z7280,(R (R Z2452 u107 107) u112 112),(R (R Z2452 u107 107) u112 112)⟩,Z4068⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5673 u48 48) u107 107) u112 112),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1822,(R Z6861 u116 116),Z1822,Z1822⟩,⟨(R (R Z2766 u118 118) u125 125),Z7462,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z4484⟩⟩,⟨⟨⟨Z194,Z4999,Z194,Z194⟩,⟨(R u7 Z1135 7),Z5787,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2012 71),(R Z7032 u116 116),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3071,Z7729,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z369 71),Z5349,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1433,Z5869,Z1433,Z1433⟩,⟨Z2245,Z7182,Z2245,Z2245⟩,⟨Z3524,Z7808,Z3524,Z3524⟩⟩,⟨⟨Z638,Z5597,Z638,Z638⟩,⟨Z1706,Z6787,Z1706,Z1706⟩,⟨Z2560,Z7304,Z2560,Z2560⟩,Z4204⟩,⟨⟨(R u82 (R u65 Z847 65) 82),Z5694,(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1838,Z6880,Z1838,Z1838⟩,⟨Z2850,(R Z7484 u116 116),Z2850,Z2850⟩,(R (R Z4564 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4654 u48 48) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u91 91),(R Z5721 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1894,Z6902,Z1894,Z1894⟩,⟨Z2876,Z7602,Z2876,Z2876⟩⟩,⟨⟨Z294,Z5054,Z294,Z294⟩,⟨Z1182,(R Z5810 u107 107),Z1182,Z1182⟩,⟨Z2068,Z7064,Z2068,Z2068⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7753 u28 28),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z456 12),(R (R Z5514 u48 48) u112 112),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1557,Z6733,Z1557,Z1557⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z7232,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3668,Z7845,Z3668,Z3668⟩⟩,⟨⟨(R u110 Z691 110),(R (R Z5632 u48 48) u112 112),(R u110 Z691 110),(R u110 Z691 110)⟩,⟨Z1755,Z6824,Z1755,Z1755⟩,⟨(R Z2660 u116 116),Z7384,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z4292⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4716,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1038,Z5745,Z1038,Z1038⟩,⟨Z1928,Z6935,Z1928,Z1928⟩,⟨(R u57 Z2939 57),(R Z7648 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z5268 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1224,(R (R Z5838 u48 48) u112 112),Z1224,Z1224⟩,⟨(R u121 Z2126 121),Z7104,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3376,Z7771,Z3376,Z3376⟩⟩,⟨⟨(R u27 Z509 27),Z5541,(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R Z1605 u91 91),(R Z6754 u28 28),(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2401,(R Z7263 u116 116),Z2401,Z2401⟩,Z3795⟩,⟨⟨(R u71 Z736 71),Z5657,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1794,(R Z6847 u28 28),Z1794,Z1794⟩,⟨(R Z2688 u20 20),(R Z7444 u28 28),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4420⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4977,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5774,Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R Z6994 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3021 57),(R Z7688 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),Z5301,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,Z5854,Z1288,Z1288⟩,⟨(R u110 Z2175 110),(R Z7156 u116 116),(R u110 Z2175 110),(R u110 Z2175 110)⟩,⟨Z3470,Z7788,Z3470,Z3470⟩⟩,⟨⟨Z599,Z5576,Z599,Z599⟩,⟨(R u1 Z1663 1),Z6772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2512 57),(R Z7285 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,(R Z4088 u107 107)⟩,⟨⟨Z798,(R Z5678 u107 107),Z798,Z798⟩,⟨Z1826,Z6866,Z1826,Z1826⟩,⟨(R Z2771 u125 125),Z7469,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4504⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5019,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1143 7),(R Z5794 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),(R Z7043 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z7735 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u1 Z392 1),Z5357,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,Z6714,Z1447,Z1447⟩,⟨(R u12 Z2252 12),(R Z7192 u28 28),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3550,Z7819,Z3550,Z3550⟩⟩,⟨⟨Z647,Z5607,Z647,Z647⟩,⟨Z1723,(R Z6791 u116 116),Z1723,Z1723⟩,⟨(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178),Z7326,(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u18 18) u54 54) u58 58) u178 178)⟩,(R (R Z4228 u48 48) u112 112)⟩,⟨⟨(R u84 (R u82 Z891 82) 84),Z5698,(R u84 (R u82 Z891 82) 84),(R u84 (R u82 Z891 82) 84)⟩,⟨Z1849,Z6885,Z1849,Z1849⟩,⟨Z2854,Z7571,Z2854,Z2854⟩,Z4580⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4604 u107 107),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 (R u82 Z902 82) 84),Z5703,(R u84 (R u82 Z902 82) 84),(R u84 (R u82 Z902 82) 84)⟩,⟨Z1859,(R Z6891 u28 28),Z1859,Z1859⟩,⟨Z2859,(R Z7588 u28 28),Z2859,Z2859⟩⟩,⟨⟨Z247,(R (R Z5036 u48 48) u112 112),Z247,Z247⟩,⟨(R u71 Z1158 71),(R (R (R Z5799 u48 48) u107 107) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2030,Z7048,Z2030,Z2030⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7740 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z5390 u48 48) u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1484,Z6720,Z1484,Z1484⟩,⟨Z2282,Z7199,Z2282,Z2282⟩,⟨Z3635,(R Z7825 u116 116),Z3635,Z3635⟩⟩,⟨⟨Z653,Z5612,Z653,Z653⟩,⟨Z1738,Z6810,Z1738,Z1738⟩,⟨Z2620,Z7344,Z2620,Z2620⟩,Z4260⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4666 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z1002 84),Z5730,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1908,Z6912,Z1908,Z1908⟩,⟨Z2888,Z7619,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z304 7),Z5233,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1205 u20 20),(R Z5816 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2078 u112 112),(R Z7072 u28 28),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3321,(R Z7759 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z486,Z5522,Z486,Z486⟩,⟨Z1582,Z6741,Z1582,Z1582⟩,⟨Z2332,(R Z7248 u28 28),Z2332,Z2332⟩,⟨Z3692,(R Z7851 u116 116),Z3692,Z3692⟩⟩,⟨⟨(R u7 Z707 7),Z5638,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1763,Z6832,Z1763,Z1763⟩,⟨Z2665,Z7417,Z2665,Z2665⟩,Z4312⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4935,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1049,Z5752,Z1049,Z1049⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6942,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z7657,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨(R u71 Z330 71),Z5276,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1232,(R (R Z5843 u48 48) u112 112),Z1232,Z1232⟩,⟨Z2151,Z7139,Z2151,Z2151⟩,⟨Z3385,Z7776,Z3385,Z3385⟩⟩,⟨⟨(R u12 Z547 12),Z5549,(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6759,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2426 u48 48),Z7272,(R Z2426 u48 48),(R Z2426 u48 48)⟩,Z3825⟩,⟨⟨(R u71 Z746 71),(R Z5663 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1815 u107 107),Z6853,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z7452 u28 28),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4448⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4986,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u82 Z1103 82),Z5780,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u7 Z1992 7),Z7002,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3032 57),Z7699,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z362 71),Z5311,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u82 Z1328 82),Z5860,(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2196,Z7163,Z2196,Z2196⟩,⟨Z3501,Z7793,Z3501,Z3501⟩⟩,⟨⟨Z623,Z5584,Z623,Z623⟩,⟨(R u65 Z1694 65),(R Z6777 u116 116),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2542 121),Z7294,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z4102⟩,⟨⟨(R (R Z809 u76 76) u112 112),Z5685,(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1831,Z6871,Z1831,Z1831⟩,⟨Z2831,Z7475,Z2831,Z2831⟩,Z4532⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4632,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 (R u82 Z906 82) 84),Z5707,(R u84 (R u82 Z906 82) 84),(R u84 (R u82 Z906 82) 84)⟩,⟨(R Z1868 u116 116),Z6895,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨Z2864,(R Z7592 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z267,(R (R Z5041 u48 48) u112 112),Z267,Z267⟩,⟨(R u71 Z1167 71),(R Z5803 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2052 u48 48),Z7053,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R Z7746 u28 28) u116 116),(R (R (R Z3232 u61 61) u64 64) u191 191),(R (R (R Z3232 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5400 u48 48) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1495 u94 94) u125 125),Z6724,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R (R Z2292 u76 76) u107 107),Z7220,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3645,Z7831,Z3645,Z3645⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5617 u107 107),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1743,Z6815,Z1743,Z1743⟩,⟨Z2651,(R Z7356 u28 28),Z2651,Z2651⟩,Z4276⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 (R u82 Z1010 82) 84),(R (R Z5737 u48 48) u112 112),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨Z1919,(R Z6922 u28 28),Z1919,Z1919⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7624,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z317 7),Z5246,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1213 84),(R (R Z5820 u48 48) u112 112),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2082 u112 112),Z7078,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3352,(R (R Z7764 u28 28) u116 116),Z3352,Z3352⟩⟩,⟨⟨(R Z490 u76 76),Z5526,(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1594,Z6745,Z1594,Z1594⟩,⟨(R u126 (R u110 Z2380 110) 126),(R Z7252 u28 28),(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3752⟩,⟨⟨(R u7 Z716 7),Z5645,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1768,(R Z6840 u28 28),Z1768,Z1768⟩,⟨Z2671,Z7428,Z2671,Z2671⟩,Z4392⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4947,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1064,Z5766,Z1064,Z1064⟩,⟨(R u110 Z1955 110),(R Z6972 u28 28),(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 Z2961 121),Z7673,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z334,Z5290,Z334,Z334⟩,⟨(R u57 (R u27 Z1248 27) 57),(R (R Z5847 u48 48) u112 112),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z7147,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3441,(R Z7780 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R u12 Z553 12),(R (R Z5566 u48 48) u112 112),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1649,Z6763,Z1649,Z1649⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z7276 u116 116),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3966⟩,⟨⟨Z754,Z5669,Z754,Z754⟩,⟨Z1819,Z6858,Z1819,Z1819⟩,⟨Z2758,Z7457,Z2758,Z2758⟩,Z4464⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4993 u107 107),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5784,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u7 Z1997 7),(R Z7007 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3046 121),Z7724,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z366 71),Z5340,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),Z5866,(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R Z2213 u171 171),Z7173,(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3519,Z7798,Z3519,Z3519⟩⟩,⟨⟨Z632,Z5592,Z632,Z632⟩,⟨(R u65 Z1701 65),Z6784,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2550 121),Z7300,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z4120⟩,⟨⟨(R u82 (R u65 Z840 65) 82),(R (R Z5691 u48 48) u112 112),(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1835,(R Z6876 u116 116),Z1835,Z1835⟩,⟨Z2847,(R Z7481 u116 116),Z2847,Z2847⟩,(R Z4554 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4650 u48 48) u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R Z5717 u107 107),Z917,Z917⟩,⟨Z1879,(R Z6899 u116 116),Z1879,Z1879⟩,⟨Z2873,(R Z7596 u28 28),Z2873,Z2873⟩⟩,⟨⟨Z271,Z5048,Z271,Z271⟩,⟨(R u71 Z1174 71),(R Z5807 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2057,Z7059,Z2057,Z2057⟩,⟨Z3255,(R Z7750 u28 28),Z3255,Z3255⟩⟩,⟨⟨Z440,Z5509,Z440,Z440⟩,⟨(R Z1499 u125 125),Z6728,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2310,(R Z7225 u116 116),Z2310,Z2310⟩,⟨Z3663,Z7837,Z3663,Z3663⟩⟩,⟨⟨Z683,(R Z5624 u107 107),Z683,Z683⟩,⟨Z1752,Z6820,Z1752,Z1752⟩,⟨Z2657,Z7364,Z2657,Z2657⟩,(R (R Z4286 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4704,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1025,Z5741,Z1025,Z1025⟩,⟨Z1923,Z6928,Z1923,Z1923⟩,⟨(R (R Z2928 u118 118) u128 128),Z7637,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z5261 u48 48) u112 112),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1221 84),Z5831,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u57 Z2095 57),(R Z7097 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3372,(R (R Z7768 u28 28) u116 116),Z3372,Z3372⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z5532,(R u27 (R u12 Z499 12) 27),(R u27 (R u12 Z499 12) 27)⟩,⟨(R Z1602 u91 91),Z6751,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u126 (R u110 Z2393 110) 126),(R Z7256 u28 28),(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3757⟩,⟨⟨(R u7 Z723 7),Z5652,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1790,(R Z6844 u28 28),Z1790,Z1790⟩,⟨Z2678,Z7440,Z2678,Z2678⟩,Z4408⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4967,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1073,(R (R Z5771 u48 48) u112 112),Z1073,Z1073⟩,⟨(R u110 Z1965 110),Z6986,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨Z3018,Z7677,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5297 u48 48) u112 112),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R (R Z5851 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2166,Z7153,Z2166,Z2166⟩,⟨Z3447,Z7784,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z561 12),Z5572,(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R Z1657 u128 128),Z6768,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R Z2453 u107 107),(R Z7281 u116 116),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z4072⟩,⟨⟨Z772,(R Z5674 u107 107),Z772,Z772⟩,⟨Z1823,Z6863,Z1823,Z1823⟩,⟨(R (R Z2767 u118 118) u125 125),Z7464,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,(R (R Z4486 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5000,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1137 7),Z5788,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2013 71),Z7037,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7730 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u71 Z370 71),Z5351,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1435 84),Z5871,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u12 Z2246 12),Z7184,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3545,(R Z7810 u116 116),Z3545,Z3545⟩⟩,⟨⟨Z641,Z5598,Z641,Z641⟩,⟨Z1712,Z6788,Z1712,Z1712⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7305 u116 116),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4216⟩,⟨⟨(R u65 Z849 65),Z5695,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1845,(R Z6881 u116 116),Z1845,Z1845⟩,⟨Z2851,(R Z7486 u116 116),Z2851,Z2851⟩,Z4568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4655 u48 48) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 (R u82 Z997 82) 84),(R Z5722 u107 107),(R u84 (R u82 Z997 82) 84),(R u84 (R u82 Z997 82) 84)⟩,⟨Z1895,Z6906,Z1895,Z1895⟩,⟨Z2877,(R Z7603 u116 116),Z2877,Z2877⟩⟩,⟨⟨Z295,Z5055,Z295,Z295⟩,⟨Z1184,(R Z5812 u107 107),Z1184,Z1184⟩,⟨Z2069,Z7067,Z2069,Z2069⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7754 u28 28),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z472,Z5515,Z472,Z472⟩,⟨(R u27 Z1560 27),Z6736,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z7235,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3670,(R Z7846 u116 116),Z3670,Z3670⟩⟩,⟨⟨(R u110 Z693 110),(R (R Z5633 u48 48) u112 112),(R u110 Z693 110),(R u110 Z693 110)⟩,⟨Z1759,Z6825,Z1759,Z1759⟩,⟨(R Z2661 u116 116),(R Z7393 u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z4296⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4720,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1041,Z5746,Z1041,Z1041⟩,⟨Z1931,(R Z6936 u28 28),Z1931,Z1931⟩,⟨(R u57 Z2940 57),(R (R Z7650 u28 28) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u71 Z326 71),Z5271,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1225 84),(R (R Z5839 u48 48) u112 112),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2128 121),Z7112,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3378,Z7772,Z3378,Z3378⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R Z5542 u107 107),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨Z1606,Z6755,Z1606,Z1606⟩,⟨Z2413,Z7265,Z2413,Z2413⟩,Z3800⟩,⟨⟨(R u71 Z739 71),Z5658,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1797,Z6849,Z1797,Z1797⟩,⟨(R Z2691 u20 20),(R Z7447 u28 28),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4423⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4978,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,Z5775,Z1079,Z1079⟩,⟨(R u7 Z1984 7),(R Z6995 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7690 u28 28),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨(R u7 Z342 7),Z5304,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),Z5855,(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154),(R (R (R (R (R Z1310 u18 18) u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2177,Z7158,Z2177,Z2177⟩,⟨Z3472,(R Z7789 u116 116),Z3472,Z3472⟩⟩,⟨⟨Z609,Z5578,Z609,Z609⟩,⟨(R u1 Z1666 1),Z6773,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2518 57),Z7287,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z4092⟩,⟨⟨(R Z805 u76 76),(R Z5679 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1827,(R Z6867 u116 116),Z1827,Z1827⟩,⟨Z2825,Z7470,Z2825,Z2825⟩,Z4508⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5022 u48 48) u107 107) u112 112),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1145 7),(R Z5795 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2021 71),Z7044,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3107,(R Z7736 u28 28),Z3107,Z3107⟩⟩,⟨⟨(R u1 Z398 1),Z5361,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z6715,Z1461,Z1461⟩,⟨Z2256,Z7193,Z2256,Z2256⟩,⟨Z3608,(R Z7821 u116 116),Z3608,Z3608⟩⟩,⟨⟨Z649,(R Z5608 u107 107),Z649,Z649⟩,⟨Z1724,Z6806,Z1724,Z1724⟩,⟨(R u82 Z2596 82),(R Z7333 u28 28),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z4236⟩,⟨⟨(R u84 (R u82 Z892 82) 84),Z5699,(R u84 (R u82 Z892 82) 84),(R u84 (R u82 Z892 82) 84)⟩,⟨Z1851,Z6886,Z1851,Z1851⟩,⟨Z2855,Z7572,Z2855,Z2855⟩,(R (R (R Z4594 u48 48) u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4616 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 (R u82 Z903 82) 84),Z5704,(R u84 (R u82 Z903 82) 84),(R u84 (R u82 Z903 82) 84)⟩,⟨Z1862,Z6892,Z1862,Z1862⟩,⟨Z2860,(R Z7589 u28 28),Z2860,Z2860⟩⟩,⟨⟨Z261,(R (R Z5037 u48 48) u112 112),Z261,Z261⟩,⟨(R u71 Z1161 71),(R (R (R Z5800 u48 48) u107 107) u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2033,Z7049,Z2033,Z2033⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7742 u28 28),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5397 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1485,(R Z6721 u28 28),Z1485,Z1485⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z7200 u116 116),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3641,Z7827,Z3641,Z3641⟩⟩,⟨⟨Z654,Z5614,Z654,Z654⟩,⟨Z1739,Z6811,Z1739,Z1739⟩,⟨Z2621,Z7347,Z2621,Z2621⟩,Z4264⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4668 u48 48) u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z1004 84),(R (R Z5732 u48 48) u112 112),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1909,Z6917,Z1909,Z1909⟩,⟨Z2897,Z7620,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z314 7),Z5234,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1206,(R (R Z5817 u48 48) u112 112),Z1206,Z1206⟩,⟨Z2079,Z7073,Z2079,Z2079⟩,⟨Z3322,(R Z7760 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z487 u76 76),(R Z5523 u107 107),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1583,Z6742,Z1583,Z1583⟩,⟨Z2334,(R Z7249 u28 28),Z2334,Z2334⟩,⟨Z3694,(R Z7852 u116 116),Z3694,Z3694⟩⟩,⟨⟨(R u7 Z710 7),Z5641,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1764,Z6833,Z1764,Z1764⟩,⟨Z2667,Z7420,Z2667,Z2667⟩,Z4372⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4939,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1051,(R (R (R Z5754 u48 48) u107 107) u112 112),Z1051,Z1051⟩,⟨Z1951,(R Z6961 u28 28),Z1951,Z1951⟩,⟨(R u121 Z2955 121),(R Z7658 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5282 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1235,(R (R Z5844 u48 48) u112 112),Z1235,Z1235⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z7141,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3386,Z7777,Z3386,Z3386⟩⟩,⟨⟨(R u12 Z548 12),Z5550,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1637,Z6760,Z1637,Z1637⟩,⟨Z2427,Z7273,Z2427,Z2427⟩,Z3854⟩,⟨⟨(R u71 Z748 71),(R (R Z5665 u48 48) u112 112),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1816 u107 107),Z6855,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z7454,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4452⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4988,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1105,Z5781,Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z7003,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7701,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨(R u71 Z363 71),Z5312,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1337 u94 94) u122 122),Z5861,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2198,(R Z7165 u116 116),Z2198,Z2198⟩,⟨Z3505,(R Z7794 u116 116),Z3505,Z3505⟩⟩,⟨⟨Z625,Z5586,Z625,Z625⟩,⟨(R u65 Z1695 65),Z6780,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2544 121),Z7295,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z4108⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z5687 u48 48) u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1832,Z6873,Z1832,Z1832⟩,⟨Z2832,Z7476,Z2832,Z2832⟩,Z4540⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4636,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u82 Z908 82),Z5709,(R u82 Z908 82),(R u82 Z908 82)⟩,⟨(R Z1869 u116 116),Z6896,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨Z2865,(R Z7593 u28 28),Z2865,Z2865⟩⟩,⟨⟨Z268,Z5042,Z268,Z268⟩,⟨(R u71 Z1169 71),(R Z5804 u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2053,Z7055,Z2053,Z2053⟩,⟨(R (R (R Z3233 u61 61) u64 64) u191 191),(R Z7747 u28 28),(R (R (R Z3233 u61 61) u64 64) u191 191),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5401 u48 48) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1496 u94 94) u125 125),Z6725,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),Z7221,(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3649,Z7833,Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z5618 u48 48) u107 107) u112 112),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1744,Z6817,Z1744,Z1744⟩,⟨Z2652,(R Z7358 u28 28),Z2652,Z2652⟩,(R Z4278 u107 107)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4692,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1013 84),Z5738,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1920,Z6923,Z1920,Z1920⟩,⟨Z2914,(R Z7630 u116 116),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z318 71),Z5247,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1215 84),(R (R Z5821 u48 48) u112 112),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2083,Z7079,Z2083,Z2083⟩,⟨Z3353,(R Z7765 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z491,Z5529,Z491,Z491⟩,⟨Z1595,(R Z6746 u116 116),Z1595,Z1595⟩,⟨(R u126 (R u110 Z2382 110) 126),(R Z7253 u28 28),(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3753⟩,⟨⟨(R u7 Z719 7),Z5646,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1773,(R Z6841 u28 28),Z1773,Z1773⟩,⟨Z2672,Z7435,Z2672,Z2672⟩,(R (R Z4396 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4949,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨Z1067,(R (R Z5768 u48 48) u112 112),Z1067,Z1067⟩,⟨Z1957,Z6973,Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z7674,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5292 u48 48) u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1268 121),(R (R Z5848 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z7148,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3443,Z7781,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5569 u48 48) u112 112),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6764,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2450 u107 107) u112 112),Z7278,(R (R Z2450 u107 107) u112 112),(R (R Z2450 u107 107) u112 112)⟩,Z4056⟩,⟨⟨Z758,Z5670,Z758,Z758⟩,⟨Z1820,Z6859,Z1820,Z1820⟩,⟨Z2761,(R Z7459 u116 116),Z2761,Z2761⟩,Z4468⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z4995 u48 48) u112 112),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1129,Z5785,Z1129,Z1129⟩,⟨(R u71 Z2007 71),Z7023,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3055 121),Z7727,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5345 u48 48) u112 112),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u155 155),Z5867,(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R (R u27 Z1365 27) u28 28) u155 155)⟩,⟨Z2242,(R Z7178 u28 28),Z2242,Z2242⟩,⟨Z3521,Z7799,Z3521,Z3521⟩⟩,⟨⟨Z635,Z5595,Z635,Z635⟩,⟨(R u65 Z1703 65),Z6785,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2551 121),Z7301,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z4192⟩,⟨⟨(R u82 (R u65 Z843 65) 82),(R (R Z5692 u48 48) u112 112),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1836,Z6878,Z1836,Z1836⟩,⟨Z2848,Z7482,Z2848,Z2848⟩,(R Z4556 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4652 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u20 20),(R (R (R Z5718 u48 48) u107 107) u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1885,Z6900,Z1885,Z1885⟩,⟨Z2874,Z7599,Z2874,Z2874⟩⟩,⟨⟨Z289,Z5050,Z289,Z289⟩,⟨(R u71 Z1175 71),(R Z5808 u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2059,Z7061,Z2059,Z2059⟩,⟨Z3257,(R Z7751 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u12 Z452 12),Z5511,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1553,Z6731,Z1553,Z1553⟩,⟨Z2313,(R Z7228 u28 28),Z2313,Z2313⟩,⟨Z3665,(R Z7842 u116 116),Z3665,Z3665⟩⟩,⟨⟨(R u110 Z685 110),(R (R Z5625 u48 48) u112 112),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1753,Z6822,Z1753,Z1753⟩,⟨Z2658,Z7367,Z2658,Z2658⟩,(R (R Z4287 u48 48) u112 112)⟩⟩,⟨⟨⟨Z35,Z4708,Z35,Z35⟩,⟨Z1028,Z5743,Z1028,Z1028⟩,⟨Z1924,Z6933,Z1924,Z1924⟩,⟨(R (R Z2929 u116 116) u128 128),(R Z7645 u28 28),(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u71 Z322 71),Z5263,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1222,Z5833,Z1222,Z1222⟩,⟨(R u121 Z2117 121),Z7101,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3373,Z7769,Z3373,Z3373⟩⟩,⟨⟨(R u12 Z500 12),Z5537,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1603,Z6752,Z1603,Z1603⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7259,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3793⟩,⟨⟨(R u7 Z725 7),Z5655,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1791,(R Z6845 u28 28),Z1791,Z1791⟩,⟨Z2680,(R Z7442 u116 116),Z2680,Z2680⟩,Z4412⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4972 u48 48) u112 112),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1074,(R (R Z5772 u48 48) u112 112),Z1074,Z1074⟩,⟨(R Z1973 u118 118),(R Z6990 u116 116),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3019 57),Z7682,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z339 7),Z5298,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R (R Z5852 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u110 Z2169 110),Z7154,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨Z3449,(R Z7785 u116 116),Z3449,Z3449⟩⟩,⟨⟨(R u12 Z564 12),Z5574,(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z6769 u28 28),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2507,Z7282,Z2507,Z2507⟩,Z4080⟩,⟨⟨(R Z782 u48 48),(R Z5675 u107 107),(R Z782 u48 48),(R Z782 u48 48)⟩,⟨Z1824,Z6864,Z1824,Z1824⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7466 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4488 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5010,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5789 u48 48) u107 107) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2016 71),Z7038,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7731,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z386,(R Z5354 u107 107),Z386,Z386⟩,⟨(R u84 Z1438 84),Z5872,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2250,Z7185,Z2250,Z2250⟩,⟨Z3546,(R Z7813 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z644,(R (R Z5601 u48 48) u112 112),Z644,Z644⟩,⟨Z1713,Z6789,Z1713,Z1713⟩,⟨(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),(R Z7322 u28 28),(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2582 u18 18) u54 54) u58 58) u178 178)⟩,(R Z4220 u107 107)⟩,⟨⟨(R u65 Z854 65),Z5696,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1846,Z6882,Z1846,Z1846⟩,⟨Z2852,(R Z7488 u116 116),Z2852,Z2852⟩,Z4570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4656 u48 48) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 (R u82 Z998 82) 84),(R Z5723 u107 107),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨Z1897,(R Z6907 u28 28),Z1897,Z1897⟩,⟨Z2878,Z7612,Z2878,Z2878⟩⟩,⟨⟨Z296,Z5056,Z296,Z296⟩,⟨Z1191,(R Z5813 u107 107),Z1191,Z1191⟩,⟨Z2072,Z7069,Z2072,Z2072⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7755 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z476,Z5516,Z476,Z476⟩,⟨(R u27 Z1566 27),(R Z6738 u28 28),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z7239,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3689,Z7847,Z3689,Z3689⟩⟩,⟨⟨(R u110 Z696 110),(R (R Z5634 u48 48) u112 112),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1760,Z6826,Z1760,Z1760⟩,⟨(R Z2662 u116 116),Z7411,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z4300⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4724,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,Z5748,Z1044,Z1044⟩,⟨Z1937,Z6937,Z1937,Z1937⟩,⟨(R u57 Z2941 57),Z7653,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z327 71),Z5272,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1226 84),(R (R Z5840 u48 48) u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2131 u107 107),Z7122,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3380,Z7773,Z3380,Z3380⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5543,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1614,Z6756,Z1614,Z1614⟩,⟨Z2415,Z7266,Z2415,Z2415⟩,Z3821⟩,⟨⟨(R u71 Z740 71),Z5659,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1803,Z6850,Z1803,Z1803⟩,⟨(R Z2692 u20 20),(R Z7449 u28 28),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z4428⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4979,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),Z5776,(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1098 u18 18) u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1986 7),(R Z6996 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3029 57),(R Z7691 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z343 7),Z5305,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5856,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u110 Z2180 110),Z7159,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3475,Z7790,Z3475,Z3475⟩⟩,⟨⟨Z615,Z5579,Z615,Z615⟩,⟨(R u1 Z1672 1),Z6774,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2535 121),(R Z7288 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,(R (R Z4094 u48 48) u112 112)⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5680 u48 48) u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨Z1828,Z6868,Z1828,Z1828⟩,⟨Z2826,Z7471,Z2826,Z2826⟩,(R Z4520 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z5026 u107 107),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5796 u48 48) u107 107) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2022 71),Z7045,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),(R Z7737 u28 28),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z5366 u48 48) u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6716,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2257 12),Z7195,(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3610,Z7822,Z3610,Z3610⟩⟩,⟨⟨Z650,Z5609,Z650,Z650⟩,⟨Z1726,Z6807,Z1726,Z1726⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z7334,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩,Z4240⟩,⟨⟨(R u84 (R u82 Z894 82) 84),Z5700,(R u84 (R u82 Z894 82) 84),(R u84 (R u82 Z894 82) 84)⟩,⟨Z1853,Z6888,Z1853,Z1853⟩,⟨Z2856,Z7577,Z2856,Z2856⟩,(R (R (R Z4596 u48 48) u107 107) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4624 u48 48) u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 (R u82 Z904 82) 84),Z5705,(R u84 (R u82 Z904 82) 84),(R u84 (R u82 Z904 82) 84)⟩,⟨(R Z1865 u116 116),Z6893,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2862,(R Z7590 u28 28),Z2862,Z2862⟩⟩,⟨⟨Z262,(R (R Z5039 u48 48) u112 112),Z262,Z262⟩,⟨(R u71 Z1163 71),(R (R (R Z5801 u48 48) u107 107) u112 112),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2036,Z7050,Z2036,Z2036⟩,⟨Z3211,(R Z7743 u28 28),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5398 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1487,Z6722,Z1487,Z1487⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),(R Z7217 u28 28),(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3642,(R Z7828 u116 116),Z3642,Z3642⟩⟩,⟨⟨Z657,Z5615,Z657,Z657⟩,⟨Z1740,Z6812,Z1740,Z1740⟩,⟨Z2623,(R Z7351 u116 116),Z2623,Z2623⟩,Z4268⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4672 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 (R u82 Z1007 82) 84),(R (R Z5734 u48 48) u112 112),(R u84 (R u82 Z1007 82) 84),(R u84 (R u82 Z1007 82) 84)⟩,⟨Z1911,Z6919,Z1911,Z1911⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z7621 u116 116),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 Z315 7),Z5237,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1207 u20 20),(R (R Z5818 u48 48) u112 112),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2080 u112 112),Z7075,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3326,(R (R Z7761 u28 28) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R Z488 u76 76),Z5524,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1588,Z6743,Z1588,Z1588⟩,⟨Z2336,(R Z7250 u28 28),Z2336,Z2336⟩,Z3696⟩,⟨⟨(R u7 Z713 7),Z5642,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,Z6834,Z1765,Z1765⟩,⟨Z2668,(R Z7421 u116 116),Z2668,Z2668⟩,Z4380⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4940,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨Z1053,(R Z5759 u107 107),Z1053,Z1053⟩,⟨(R u110 Z1952 110),Z6962,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u121 Z2956 121),Z7659,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z332 71),(R Z5283 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 (R u27 Z1239 27) 57),(R (R Z5845 u48 48) u112 112),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z7145,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3388,Z7778,Z3388,Z3388⟩⟩,⟨⟨(R u12 Z550 12),(R Z5556 u107 107),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1638,Z6761,Z1638,Z1638⟩,⟨Z2443,Z7274,Z2443,Z2443⟩,Z3866⟩,⟨⟨(R u71 Z749 71),Z5666,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1817 u107 107),Z6856,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z7455,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,Z4456⟩⟩,⟨⟨⟨Z141,Z4989,Z141,Z141⟩,⟨(R u82 Z1108 82),Z5782,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u7 Z1995 7),Z7005,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z7703 u116 116),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨(R u71 Z364 71),Z5328,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u27 Z1358 27),Z5862,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2207,(R Z7168 u116 116),Z2207,Z2207⟩,⟨Z3506,Z7795,Z3506,Z3506⟩⟩,⟨⟨Z628,Z5588,Z628,Z628⟩,⟨(R u65 Z1698 65),Z6782,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2547 121),Z7296,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z4112⟩,⟨⟨Z811,(R (R Z5689 u48 48) u112 112),Z811,Z811⟩,⟨Z1833,Z6874,Z1833,Z1833⟩,⟨Z2833,(R Z7477 u116 116),Z2833,Z2833⟩,Z4544⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u82 Z910 82),(R (R Z5710 u48 48) u112 112),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R Z1870 u116 116),Z6897,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2868,(R Z7594 u28 28),Z2868,Z2868⟩⟩,⟨⟨Z269,Z5044,Z269,Z269⟩,⟨(R u71 Z1171 71),(R Z5805 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2055 u48 48),Z7056,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R (R Z3234 u61 61) u64 64) u191 191),(R Z7748 u28 28),(R (R (R Z3234 u61 61) u64 64) u191 191),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5402 u48 48) u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R Z1497 u94 94) u125 125),Z6726,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R (R Z2294 u76 76) u112 112),Z7223,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3651,(R Z7835 u116 116),Z3651,Z3651⟩⟩,⟨⟨Z679,(R Z5622 u107 107),Z679,Z679⟩,⟨Z1746,Z6818,Z1746,Z1746⟩,⟨Z2655,(R Z7359 u28 28),Z2655,Z2655⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5739,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1921,Z6925,Z1921,Z1921⟩,⟨(R (R (R Z2925 u116 116) u118 118) u128 128),Z7631,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R (R Z2925 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z5251 u48 48) u112 112),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1217,(R (R Z5822 u48 48) u112 112),Z1217,Z1217⟩,⟨(R u57 Z2086 57),(R Z7080 u116 116),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3357,(R (R Z7766 u28 28) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R Z492 u76 76),Z5530,(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1600 u91 91),Z6748,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R u126 (R u110 Z2384 110) 126),(R Z7254 u28 28),(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3754⟩,⟨⟨(R u7 Z720 7),Z5648,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1787,(R Z6842 u28 28),Z1787,Z1787⟩,⟨Z2674,Z7438,Z2674,Z2674⟩,Z4400⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4951,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1070,(R (R Z5769 u48 48) u112 112),Z1070,Z1070⟩,⟨(R u110 Z1961 110),Z6976,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 Z2963 121),Z7675,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5295 u48 48) u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1270 121),(R (R Z5849 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u110 Z2163 110),(R Z7150 u116 116),(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3445,Z7782,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z557 12),(R (R Z5570 u48 48) u112 112),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R Z1655 u94 94) u128 128),Z6766,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R Z2451 u112 112),Z7279,(R Z2451 u112 112),(R Z2451 u112 112)⟩,Z4060⟩,⟨⟨Z761,Z5671,Z761,Z761⟩,⟨Z1821,Z6860,Z1821,Z1821⟩,⟨Z2764,Z7460,Z2764,Z2764⟩,(R Z4478 u107 107)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4996,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1132 7),Z5786,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2010 71),Z7031,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3069 u91 91) u107 107),(R Z7728 u116 116),(R (R Z3069 u91 91) u107 107),(R (R Z3069 u91 91) u107 107)⟩⟩,⟨⟨(R u71 Z368 71),Z5347,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1431 84),Z5868,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2244,Z7179,Z2244,Z2244⟩,⟨Z3522,(R Z7801 u116 116),Z3522,Z3522⟩⟩,⟨⟨Z637,Z5596,Z637,Z637⟩,⟨(R u65 Z1704 65),Z6786,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2556,Z7303,Z2556,Z2556⟩,Z4200⟩,⟨⟨(R u82 (R u65 Z845 65) 82),Z5693,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1837,(R Z6879 u116 116),Z1837,Z1837⟩,⟨Z2849,Z7483,Z2849,Z2849⟩,(R (R Z4562 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4653 u48 48) u112 112),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z950 84),(R Z5720 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1893,Z6901,Z1893,Z1893⟩,⟨Z2875,Z7601,Z2875,Z2875⟩⟩,⟨⟨Z292,Z5052,Z292,Z292⟩,⟨Z1177,(R Z5809 u107 107),Z1177,Z1177⟩,⟨Z2062,Z7062,Z2062,Z2062⟩,⟨(R (R Z3258 u125 125) u128 128),(R (R Z7752 u28 28) u116 116),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u12 Z453 12),(R Z5512 u107 107),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R u27 Z1554 27),Z6732,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z7231,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3666,(R Z7844 u116 116),Z3666,Z3666⟩⟩,⟨⟨Z689,Z5630,Z689,Z689⟩,⟨Z1754,Z6823,Z1754,Z1754⟩,⟨Z2659,Z7383,Z2659,Z2659⟩,(R (R Z4288 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4712,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1032,Z5744,Z1032,Z1032⟩,⟨Z1925,Z6934,Z1925,Z1925⟩,⟨(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z7646 u28 28),(R (R (R Z2930 u116 116) u118 118) u128 128),(R (R (R Z2930 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z324 71),Z5266,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1223,Z5835,Z1223,Z1223⟩,⟨(R u121 Z2119 121),Z7103,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3375,Z7770,Z3375,Z3375⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),Z5540,(R u27 (R u12 Z503 12) 27),(R u27 (R u12 Z503 12) 27)⟩,⟨(R Z1604 u91 91),Z6753,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R (R u110 Z2396 110) u112 112),Z7262,(R (R u110 Z2396 110) u112 112),(R (R u110 Z2396 110) u112 112)⟩,Z3794⟩,⟨⟨(R u71 Z733 71),(R (R Z5656 u48 48) u112 112),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1792,(R (R Z6846 u28 28) u116 116),Z1792,Z1792⟩,⟨Z2683,Z7443,Z2683,Z2683⟩,Z4416⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4976,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1075,(R (R Z5773 u48 48) u112 112),Z1075,Z1075⟩,⟨Z1977,(R Z6993 u28 28),Z1977,Z1977⟩,⟨(R u57 Z3020 57),(R Z7683 u116 116),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),Z5300,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u91 91),Z5853,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u110 Z2173 110),Z7155,(R u110 Z2173 110),(R u110 Z2173 110)⟩,⟨Z3469,Z7787,Z3469,Z3469⟩⟩,⟨⟨(R (R (R u12 Z569 12) u28 28) u140 140),Z5575,(R (R (R u12 Z569 12) u28 28) u140 140),(R (R (R u12 Z569 12) u28 28) u140 140)⟩,⟨Z1659,Z6770,Z1659,Z1659⟩,⟨(R u57 Z2509 57),Z7284,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z4084⟩,⟨⟨Z787,(R Z5677 u107 107),Z787,Z787⟩,⟨Z1825,Z6865,Z1825,Z1825⟩,⟨(R (R Z2770 u118 118) u125 125),Z7468,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z4494⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5018,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1141 7),(R Z5791 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z7040,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7734 u28 28),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z387,(R (R Z5356 u48 48) u112 112),Z387,Z387⟩,⟨(R (R Z1443 u76 76) u91 91),Z6713,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R u12 Z2251 12),Z7191,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3547,Z7818,Z3547,Z3547⟩⟩,⟨⟨Z646,Z5606,Z646,Z646⟩,⟨Z1718,Z6790,Z1718,Z1718⟩,⟨(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),Z7323,(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u18 18) u54 54) u58 58) u178 178)⟩,Z4224⟩,⟨⟨(R u65 Z856 65),Z5697,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1848,Z6884,Z1848,Z1848⟩,⟨Z2853,(R Z7568 u28 28),Z2853,Z2853⟩,Z4572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4660 u48 48) u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 (R u82 Z999 82) 84),(R Z5724 u107 107),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z1903,Z6909,Z1903,Z1903⟩,⟨Z2884,Z7615,Z2884,Z2884⟩⟩,⟨⟨Z297,(R (R Z5201 u48 48) u112 112),Z297,Z297⟩,⟨Z1197,(R Z5814 u107 107),Z1197,Z1197⟩,⟨Z2075,Z7070,Z2075,Z2075⟩,⟨Z3318,(R (R Z7757 u28 28) u116 116),Z3318,Z3318⟩⟩,⟨⟨Z483,Z5519,Z483,Z483⟩,⟨Z1577,Z6739,Z1577,Z1577⟩,⟨(R (R Z2321 u61 61) u173 173),Z7242,(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3690,(R Z7849 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5636 u48 48) u112 112),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1761,Z6830,Z1761,Z1761⟩,⟨(R Z2663 u116 116),(R Z7413 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z4304⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4728,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1046,Z5750,Z1046,Z1046⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6939,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u57 Z2945 57),Z7654,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z328 71),Z5274,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u84 Z1227 84),(R (R Z5841 u48 48) u112 112),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2136,(R Z7131 u28 28),Z2136,Z2136⟩,⟨Z3382,(R Z7774 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5545,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z6757,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2423 u48 48),Z7267,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3823⟩,⟨⟨(R u71 Z742 71),Z5660,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1813 u107 107),Z6851,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2719,(R Z7450 u28 28),Z2719,Z2719⟩,Z4440⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4982 u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),Z5777,(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150),(R (R (R (R Z1101 u18 18) u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),(R Z6997 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3030 57),(R Z7693 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z344 7),Z5306,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u82 Z1316 82),Z5857,(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨(R Z2186 u122 122),Z7160,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3498,Z7791,Z3498,Z3498⟩⟩,⟨⟨Z620,Z5580,Z620,Z620⟩,⟨(R u65 Z1689 65),Z6775,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2538 121),(R Z7290 u116 116),(R u121 Z2538 121),(R u121 Z2538 121)⟩,(R (R Z4096 u48 48) u112 112)⟩,⟨⟨(R (R Z807 u76 76) u112 112),Z5681,(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1829,Z6869,Z1829,Z1829⟩,⟨Z2827,(R Z7472 u116 116),Z2827,Z2827⟩,Z4524⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5027 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5797 u48 48) u107 107) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2023 71),Z7046,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z7738 u28 28),(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5375 u48 48) u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6718,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u12 Z2258 12),Z7196,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3613,Z7823,Z3613,Z3613⟩⟩,⟨⟨Z651,(R (R Z5610 u48 48) u112 112),Z651,Z651⟩,⟨Z1729,(R Z6808 u28 28),Z1729,Z1729⟩,⟨Z2613,Z7337,Z2613,Z2613⟩,Z4248⟩,⟨⟨(R u82 Z899 82),Z5701,(R u82 Z899 82),(R u82 Z899 82)⟩,⟨Z1855,Z6889,Z1855,Z1855⟩,⟨Z2857,(R Z7578 u28 28),Z2857,Z2857⟩,(R Z4600 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30000 ok30000)
