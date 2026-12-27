import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s32457 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 963856087935844363) (lf 57349) (lf 57349)) (node (lf 15235080355) (lf 9150449837458353291292) (lf 15235080355) (lf 15235080355)) (node (lf 44535120453641) (lf 125351439925338) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 12751945754) (lf 811091) (lf 811091))) (node (node (lf 352267) (lf 100064618692662) (lf 352267) (lf 352267)) (node (lf 94569476931722) (lf 8486466138791496826924) (lf 94569476931722) (lf 94569476931722)) (node (lf 52232775721031) (lf 1130511268676403222) (lf 52232775721031) (lf 52232775721031)) (node (lf 3219847) (lf 1044943976341749798) (lf 3219847) (lf 3219847))) (node (node (lf 12013723795) (lf 1080987063388209163) (lf 12013723795) (lf 12013723795)) (node (lf 16174686353) (lf 8855446060660679245876) (lf 16174686353) (lf 16174686353)) (node (lf 6510288929) (lf 138000521101360) (lf 6510288929) (lf 6510288929)) (node (lf 3391797) (lf 127556637933638) (lf 3391797) (lf 3391797))) (node (node (lf 10537361549) (lf 8265042148516679974936) (lf 10537361549) (lf 10537361549)) (node (lf 141300197744801) (lf 1116998268757950528) (lf 141300197744801) (lf 141300197744801)) (node (lf 136904835915977) (lf 74772696924168) (lf 136904835915977) (lf 136904835915977)) (lf 3457383))) (node (node (node (lf 1204359) (lf 1116978478823964700) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 85769021243420) (lf 125906229436579) (lf 125906229436579)) (node (lf 127556839309448) (lf 1080987063388291168) (lf 127556839309448) (lf 127556839309448)) (node (lf 991351) (lf 108862389141536) (lf 991351) (lf 991351))) (node (node (lf 11611119757) (lf 963880280480464968) (lf 11611119757) (lf 11611119757)) (node (lf 130303739076749) (lf 8855464070661142249516) (lf 130303739076749) (lf 130303739076749)) (node (lf 1108003719927611542) (lf 1130514567479771162) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3178765) (lf 107763951239216) (lf 3178765) (lf 3178765))) (node (node (lf 810733705035399300) (lf 1117024658312331376) (lf 810733705035399300) (lf 810733705035399300)) (node (lf 20669964338) (lf 900819987072614454) (lf 20669964338) (lf 20669964338)) (node (lf 15369789603) (lf 16845881432) (lf 15369789603) (lf 15369789603)) (node (lf 3408193) (lf 127556637098054) (lf 3408193) (lf 3408193))) (node (node (lf 14966595743) (lf 1080947480969560088) (lf 14966595743) (lf 14966595743)) (node (lf 14161584323) (lf 8486466154184659615816) (lf 14161584323) (lf 14161584323)) (node (lf 1630363545429098538) (lf 96766418878476) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3391859))) (node (node (node (lf 4630814725) (lf 819754091852234763) (lf 4630814725) (lf 4630814725)) (node (lf 10847144912193109417990) (lf 1116978477548781596) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5436465223) (lf 1130494775062216712) (lf 5436465223) (lf 5436465223)) (node (lf 1117028512710705334) (lf 8781559994178788212768) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1302663) (lf 1117002667811340360) (lf 1302663) (lf 1302663)) (node (lf 12819243183) (lf 9150404814656219037748) (lf 12819243183) (lf 12819243183)) (node (lf 6376087579) (lf 1130496975964553252) (lf 6376087579) (lf 6376087579)) (node (lf 3326231) (lf 1900734) (lf 3326231) (lf 3326231))) (node (node (lf 7896026205551422750854) (lf 774702704831594520) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 855784546461073558) (lf 1080963973643976758) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1062975421309026468) (lf 138003608223832) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3162443)) (node (node (lf 87045020344130017658339344) (lf 7379472334386467536924) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1646789) (lf 1026930673317609544) (lf 1646789) (lf 1646789)) (node (lf 62129856897071) (lf 87970996813846) (lf 62129856897071) (lf 62129856897071)) (lf 3441023))) (node (node (node (lf 1237127) (lf 98963160465415) (lf 1237127) (lf 1237127)) (node (lf 15637815461) (lf 8855256905078282829868) (lf 15637815461) (lf 15637815461)) (node (lf 62128917192777) (lf 1130496974353940492) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941693) (lf 909817290051633188) (lf 1941693) (lf 1941693))) (node (node (lf 5436088337) (lf 126452897726554) (lf 5436088337) (lf 5436088337)) (node (lf 11216124835161333678124) (lf 963869282344288308) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 105784551419033653416149022) (lf 137999850078246) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326247) (lf 130855440597066) (lf 3326247) (lf 3326247))) (node (node (lf 6107144219) (lf 8855247886883911794712) (lf 6107144219) (lf 6107144219)) (node (lf 106115691372719) (lf 8486403099391829803072) (lf 106115691372719) (lf 106115691372719)) (node (lf 131407143526599) (lf 9127460872) (lf 131407143526599) (lf 131407143526599)) (lf 3277145)) (node (node (lf 7084274890716363292816) (lf 9150395794262824747036) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 98531217821735768226848774) (lf 8486511197877514797142) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407076245678) (lf 891795195497594902) (lf 131407076245678) (lf 131407076245678)) (lf 1008889888743620632)))) (node (node (node (node (lf 548869) (lf 1008892084880637963) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 900805694495195164) (lf 1351717) (lf 1351717)) (node (lf 48933166948361) (lf 1080990361923141722) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056439) (lf 10335485978) (lf 2056439) (lf 2056439))) (node (node (lf 1400971) (lf 900825487650652224) (lf 1400971) (lf 1400971)) (node (lf 26941055131661) (lf 1008900880974168108) (lf 26941055131661) (lf 26941055131661)) (node (lf 103367511432038939215151174) (lf 137998776336406) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3318163) (lf 12752076842) (lf 3318163) (lf 3318163))) (node (node (lf 1253523) (lf 1035953267681312868) (lf 1253523) (lf 1253523)) (node (lf 3691421747) (lf 9150611980239078457396) (lf 3691421747) (lf 3691421747)) (node (lf 17181712606) (lf 2056382) (lf 17181712606) (lf 17181712606)) (node (lf 3359031) (lf 122058542137424) (lf 3359031) (lf 3359031))) (node (node (lf 12684861581) (lf 8855337958876459368472) (lf 12684861581) (lf 12684861581)) (node (lf 1153027620231151792) (lf 9150593972437638709312) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 132506789388489) (lf 127552476348424) (lf 132506789388489) (lf 132506789388489)) (lf 3457387))) (node (node (node (lf 1335435) (lf 94564040146951) (lf 1335435) (lf 1335435)) (node (lf 12148056197) (lf 8486511165991677591580) (lf 12148056197) (lf 12148056197)) (node (lf 12175328519692063694858) (lf 8855473108646722584676) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 974951) (lf 122056528871456) (lf 974951) (lf 974951))) (node (node (lf 385055) (lf 1008916274136809479) (lf 385055) (lf 385055)) (node (lf 8707709976289488486540) (lf 9150620983040286703660) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 66526963769431) (lf 1130534358689366042) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293453) (lf 11811881008) (lf 3293453) (lf 3293453))) (node (node (lf 84023517438318590189256710) (lf 7895909108658213191704) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12148170917) (lf 900819988146356278) (lf 12148170917) (lf 12148170917)) (node (lf 1876069) (lf 1130514570432561222) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 999910174259544138) (lf 3547567) (lf 3547567))) (node (node (lf 12819095703) (lf 1008889886529028120) (lf 12819095703) (lf 12819095703)) (node (lf 15235342531) (lf 1008916274136957000) (lf 15235342531) (lf 15235342531)) (node (lf 16175177957) (lf 111060070252556) (lf 16175177957) (lf 16175177957)) (lf 3375481))) (node (node (node (lf 13221568645) (lf 963869285364187188) (lf 13221568645) (lf 13221568645)) (node (lf 12282355879) (lf 810742496966901804) (lf 12282355879) (lf 12282355879)) (node (lf 6375989323) (lf 1130511267736879112) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 127554086961184) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695903) (lf 1008923973335646294) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 8265006135112823734324) (lf 16040452267) (lf 16040452267)) (node (lf 52232909840411) (lf 1130512369127571492) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277083) (lf 13154058308) (lf 3277083) (lf 3277083))) (node (node (lf 48929945346057) (lf 774702705905336344) (lf 48929945346057) (lf 48929945346057)) (node (lf 1107989974220062870) (lf 1008906379203444790) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 61029808365607) (lf 82472499068936) (lf 61029808365607) (lf 61029808365607)) (lf 3342667)) (node (node (lf 106113677910173) (lf 8855211860285916020764) (lf 106113677910173) (lf 106113677910173)) (node (lf 1876165) (lf 8855473093253559795784) (lf 1876165) (lf 1876165)) (node (lf 7449960527) (lf 12751912982) (lf 7449960527) (lf 7449960527)) (lf 702645114081869848))) (node (node (node (lf 9739988966106397196292) (lf 1080962874132037643) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 127555161342116) (lf 864785692495446060) (lf 127555161342116) (lf 127555161342116)) (node (lf 101553901350691461298454544) (lf 1130512367516958732) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 25636552798) (lf 12752044070) (lf 25636552798) (lf 25636552798))) (node (node (lf 11879456909) (lf 7114276875) (lf 11879456909) (lf 11879456909)) (node (lf 11216124835161333661712) (lf 963869283418030132) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1008928926440472734) (lf 138001461362730) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3260715) (lf 15972810832) (lf 3260715) (lf 3260715))) (node (node (lf 711654513434574986) (lf 819738701105381400) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935550622) (lf 963875879414054976) (lf 105565935550622) (lf 105565935550622)) (node (lf 9076870068535266394278) (lf 882809989696618504) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3211615)) (node (node (lf 8265006124671624741008) (lf 8264961085922410414108) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 127008023044291) (lf 8486529212276024311894) (lf 127008023044291) (lf 127008023044291)) (node (lf 202317723713584) (lf 82469278318614) (lf 202317723713584) (lf 202317723713584)) (lf 83569997447175)))) (node (node (node (node (lf 548883) (lf 1035913683047514123) (lf 548883) (lf 548883)) (node (lf 55528894341157) (lf 8265105201110486532124) (lf 55528894341157) (lf 55528894341157)) (node (lf 110514274869385) (lf 1117024657037197402) (lf 110514274869385) (lf 110514274869385)) (node (lf 2056419) (lf 999903581216423962) (lf 2056419) (lf 2056419))) (node (node (lf 9887580933094851559428) (lf 105562445135936) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1351106279510458380) (lf 1080958476085837868) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 122609976631447) (lf 1130491477735243802) (lf 122609976631447) (lf 122609976631447)) (node (lf 3547567) (lf 122057199960106) (lf 3547567) (lf 3547567))) (node (node (lf 12147990681) (lf 1117018059967332363) (lf 12147990681) (lf 12147990681)) (node (lf 12282405043) (lf 1080962874132480052) (lf 12282405043) (lf 12282405043)) (node (lf 17181712544) (lf 2056280) (lf 17181712544) (lf 17181712544)) (node (lf 3359035) (lf 130854635290712) (lf 3359035) (lf 3359035))) (node (node (lf 2214846487) (lf 8412679151501408124952) (lf 2214846487) (lf 2214846487)) (node (lf 1153027620096835744) (lf 9150611986836148224064) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 15638241481) (lf 855768600991186956) (lf 15638241481) (lf 15638241481)) (lf 3285391))) (node (node (node (lf 1597603) (lf 1026915279751708683) (lf 1597603) (lf 1597603)) (node (lf 125905692565637) (lf 8486529180390187106332) (lf 125905692565637) (lf 125905692565637)) (node (lf 15906414733) (lf 1080990361923174502) (lf 15906414733) (lf 15906414733)) (node (lf 7986798647) (lf 999903581619077152) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187979) (lf 1026930675263766600) (lf 1187979) (lf 1187979)) (node (lf 3288719403) (lf 7379517383576880857140) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882073) (lf 138001461280800) (lf 66526426882073) (lf 66526426882073)) (node (lf 3244303) (lf 1044943977012838448) (lf 3244303) (lf 3244303))) (node (node (lf 118208171548823) (lf 702645111867277336) (lf 118208171548823) (lf 118208171548823)) (node (lf 1396146124410372118) (lf 8265105215404137693238) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 1603336999258325028) (lf 1130534361642156102) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3293509) (lf 1071967769371279434) (lf 3293509) (lf 3293509))) (node (node (lf 35736342749213) (lf 1026904285038542872) (lf 35736342749213) (lf 35736342749213)) (node (lf 55530236715075) (lf 1080973869248626760) (lf 55530236715075) (lf 55530236715075)) (node (lf 15906676909) (lf 15570403340) (lf 15906676909) (lf 15906676909)) (lf 3473785))) (node (node (node (lf 1351813) (lf 1008905279020367879) (lf 1351813) (lf 1351813)) (node (lf 8486322024707295297670) (lf 810742498040643628) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449862223) (lf 137997836812296) (lf 7449862223) (lf 7449862223)) (node (lf 17181909238) (lf 1044931881579446308) (lf 17181909238) (lf 17181909238))) (node (node (lf 1140957193) (lf 1035945571099918422) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 7896107282434980642868) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 794653) (lf 1130534359360454692) (lf 794653) (lf 794653)) (node (lf 3277089) (lf 13288276038) (lf 3277089) (lf 3277089))) (node (node (lf 10268893321) (lf 7084360455804573614104) (lf 10268893321) (lf 10268893321)) (node (lf 172626681348122) (lf 1026920777712959542) (lf 172626681348122) (lf 172626681348122)) (node (lf 13208400238163494748198) (lf 855768600722751496) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3260753)) (node (node (lf 106113677893785) (lf 7379508363183486566428) (lf 106113677893785) (lf 106113677893785)) (node (lf 1630279) (lf 9150666034429723279432) (lf 1630279) (lf 1630279)) (node (lf 110620845065368920025317422) (lf 10066984982) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 810731505138958360))) (node (node (node (lf 9731907717) (lf 864791193073483830) (lf 9731907717) (lf 9731907717)) (node (lf 127555161325704) (lf 8265042159511796252716) (lf 127555161325704) (lf 127555161325704)) (node (lf 1761491) (lf 1130488178931875862) (lf 1761491) (lf 1761491)) (node (lf 17249018049) (lf 11140726822) (lf 17249018049) (lf 17249018049))) (node (node (lf 1204243) (lf 136347495645195) (lf 1204243) (lf 1204243)) (node (lf 16174686383) (lf 1026919677798596660) (lf 16174686383) (lf 16174686383)) (node (lf 122609909481630) (lf 138000118513706) (lf 122609909481630) (lf 122609909481630)) (node (lf 3440941) (lf 15571075166) (lf 3440941) (lf 3440941))) (node (node (lf 1286173) (lf 7379562404179991855128) (lf 1286173) (lf 1286173)) (node (lf 1581121) (lf 963875880487796800) (lf 1581121) (lf 1581121)) (node (lf 9076870067985174806694) (lf 104462732165128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375461)) (node (node (lf 2885984291) (lf 9150404801462079504412) (lf 2885984291) (lf 2885984291)) (node (lf 8486466154191170060422) (lf 8855473100950141190230) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1153054011731837160) (lf 91269800181786) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 1116976279532273688)))) (node (node (node (node (lf 1138821) (lf 1080949681804935196) (lf 1138821) (lf 1138821)) (node (lf 11611185315) (lf 9150548916650155622428) (lf 11611185315) (lf 11611185315)) (node (lf 110514207752328) (lf 9150612004428334268512) (lf 110514207752328) (lf 110514207752328)) (node (lf 1859763) (lf 999883785980543002) (lf 1859763) (lf 1859763))) (node (node (lf 10537279629) (lf 105562176831552) (lf 10537279629) (lf 10537279629)) (node (lf 97318390292621) (lf 1008900881645305900) (lf 97318390292621) (lf 97318390292621)) (node (lf 135804653068439) (lf 1130500273828397082) (lf 135804653068439) (lf 135804653068439)) (node (lf 3227913) (lf 1071961176328224810) (lf 3227913) (lf 3227913))) (node (node (lf 12147990661) (lf 131948912394251) (lf 12147990661) (lf 12147990661)) (node (lf 12282388627) (lf 864791190053584950) (lf 12282388627) (lf 12282388627)) (node (lf 6778806307) (lf 138001864179780) (lf 6778806307) (lf 6778806307)) (node (lf 3506491) (lf 107758045757508) (lf 3506491) (lf 3506491))) (node (node (lf 6375596055) (lf 9150548914451132366872) (lf 6375596055) (lf 6375596055)) (node (lf 5570601027) (lf 9150666030031676768320) (lf 5570601027) (lf 5570601027)) (node (lf 16712016073) (lf 91268860657676) (lf 16712016073) (lf 16712016073)) (lf 3457393))) (node (node (node (lf 2483101701) (lf 1080958476085461003) (lf 2483101701) (lf 2483101701)) (node (lf 56628540137507) (lf 1035913683316555804) (lf 56628540137507) (lf 56628540137507)) (node (lf 129755929673868) (lf 1130480481410842632) (lf 129755929673868) (lf 129755929673868)) (node (lf 16712130743) (lf 909815091028377632) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695889) (lf 109960223342664) (lf 1695889) (lf 1695889)) (node (lf 7449468971) (lf 8412535051706494795828) (lf 7449468971) (lf 7449468971)) (node (lf 66526426767385) (lf 1130525562998865952) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162391) (lf 13557547082) (lf 3162391) (lf 3162391))) (node (node (lf 6715326495144419672198) (lf 6715389545532692463640) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 105015642841255) (lf 1008906378532306998) (lf 105015642841255) (lf 105015642841255)) (node (lf 128108474179749) (lf 1130534361910591562) (lf 128108474179749) (lf 128108474179749)) (node (lf 3260743) (lf 127558247759960) (lf 3260743) (lf 3260743))) (node (node (lf 53328528777241) (lf 9150620972045170425880) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907571876035) (lf 1008916274808094792) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584211051) (lf 1044946173620207628) (lf 7584211051) (lf 7584211051)) (lf 3416479))) (node (node (node (lf 188423) (lf 1026919677798285323) (lf 188423) (lf 188423)) (node (lf 11879637129) (lf 7896026213243641315372) (lf 11879637129) (lf 11879637129)) (node (lf 14966972615) (lf 1130488178260787212) (lf 14966972615) (lf 14966972615)) (node (lf 2056429) (lf 11006509092) (lf 2056429) (lf 2056429))) (node (node (lf 2214731785) (lf 1117010364661170262) (lf 2214731785) (lf 2214731785)) (node (lf 62126769446957) (lf 8486403092794760036404) (lf 62126769446957) (lf 62126769446957)) (node (lf 6510338139) (lf 138001461329958) (lf 6510338139) (lf 6510338139)) (node (lf 3211559) (lf 13556645962) (lf 3211559) (lf 3211559))) (node (node (lf 1269787) (lf 8264952076524132401176) (lf 1269787) (lf 1269787)) (node (lf 12685058221) (lf 1116992771199942710) (lf 12685058221) (lf 12685058221)) (node (lf 131407277777095) (lf 12751798280) (lf 131407277777095) (lf 131407277777095)) (lf 3408215)) (node (node (lf 123708011454621) (lf 8412526031313100505116) (lf 123708011454621) (lf 123708011454621)) (node (lf 47834057990211) (lf 117654858448982) (lf 47834057990211) (lf 47834057990211)) (node (lf 131957436235950) (lf 891817189890899990) (lf 131957436235950) (lf 131957436235950)) (lf 963853892201398296))) (node (node (node (lf 13490135177) (lf 100064886997046) (lf 13490135177) (lf 13490135177)) (node (lf 90068884478223274941366282) (lf 8855337969871575646252) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14430134419) (lf 1130496975025029142) (lf 14430134419) (lf 14430134419)) (node (lf 1157561459784024256) (lf 130853024677926) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1269907) (lf 1035951068658057312) (lf 1269907) (lf 1269907)) (node (lf 16174686381) (lf 1116991671688183860) (lf 16174686381) (lf 16174686381)) (node (lf 6510338081) (lf 16845766704) (lf 6510338081) (lf 6510338081)) (node (lf 3211569) (lf 107764890861636) (lf 3211569) (lf 3211569))) (node (node (lf 2214830093) (lf 8855301930079440338968) (lf 2214830093) (lf 2214830093)) (node (lf 106115691421873) (lf 1026926274868363328) (lf 106115691421873) (lf 106115691421873)) (node (lf 15638257893) (lf 7453376393276635529224) (lf 15638257893) (lf 15638257893)) (lf 3539301)) (node (node (lf 12013838499) (lf 8265006121918684200988) (lf 12013838499) (lf 12013838499)) (node (lf 44535120453701) (lf 123152416637018) (lf 44535120453701) (lf 44535120453701)) (node (lf 1153054011731804336) (lf 765696604417376282) (lf 1153054011731804336) (lf 1153054011731804336)) (lf 810733698323546123))))) (node (node (node (node (node (lf 90117) (lf 963856091493089308) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 900805693421453340) (lf 12013887651) (lf 12013887651)) (node (lf 48933166964745) (lf 1080989262411497562) (lf 48933166964745) (lf 48933166964745)) (node (lf 811059) (lf 108861986488346) (lf 811059) (lf 811059))) (node (node (lf 614411) (lf 100064887128118) (lf 614411) (lf 614411)) (node (lf 95668988559498) (lf 963864885371519020) (lf 95668988559498) (lf 95668988559498)) (node (lf 52232775720983) (lf 1130512368188047382) (lf 52232775720983) (lf 52232775720983)) (node (lf 3227907) (lf 127554489548838) (lf 3227907) (lf 3227907))) (node (node (lf 14161207443) (lf 1117015861950873696) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607889) (lf 9150593965840568942644) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510223393) (lf 138000521166896) (lf 6510223393) (lf 6510223393)) (node (lf 3424565) (lf 1071965575716913222) (lf 3424565) (lf 3424565))) (node (node (lf 10805813389) (lf 8412616101106624823320) (lf 10805813389) (lf 10805813389)) (node (lf 106115557105825) (lf 8412724209487914467392) (lf 106115557105825) (lf 106115557105825)) (node (lf 16712016103) (lf 999873890375827464) (lf 16712016103) (lf 16712016103)) (lf 3359083))) (node (node (node (lf 1335431) (lf 900814492534374444) (lf 1335431) (lf 1335431)) (node (lf 12148121765) (lf 1080949679992815644) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 1117015860944126048) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 111061412429856) (lf 8121147495) (lf 8121147495))) (node (node (lf 6346382602072256233604) (lf 963880280748900424) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6936768500368374268044) (lf 9150611975841031946284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1108007568553853078) (lf 137999044706330) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3195149) (lf 108863462883376) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 6641530511643681980440) (lf 1237015) (lf 1237015)) (node (lf 169328347856932) (lf 8265042165009354391606) (lf 169328347856932) (lf 169328347856932)) (node (lf 15504007363) (lf 138003609010270) (lf 15504007363) (lf 15504007363)) (node (lf 3440961) (lf 8781650087062056714310) (lf 3440961) (lf 3440961))) (node (node (lf 10671579287) (lf 1116976278525394968) (lf 10671579287) (lf 10671579287)) (node (lf 15235326147) (lf 963880278534307912) (lf 15235326147) (lf 15235326147)) (node (lf 1630363545428901930) (lf 1044931879968833548) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3424627))) (node (node (node (lf 9463472261) (lf 900818886352863239) (lf 9463472261) (lf 9463472261)) (node (lf 88859811120685952352403462) (lf 9150666010240467468316) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 1130496974085505032) (lf 6376005711) (lf 6376005711)) (node (lf 2039929) (lf 999887084515360800) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 1117002668079775816) (lf 1433735) (lf 1433735)) (node (lf 16040468655) (lf 7379562419573154644020) (lf 16040468655) (lf 16040468655)) (node (lf 6107586635) (lf 1130500274499485732) (lf 6107586635) (lf 6107586635)) (node (lf 3408153) (lf 15973466222) (lf 3408153) (lf 3408153))) (node (node (lf 1253401) (lf 8264916047727113371672) (lf 1253401) (lf 1253401)) (node (lf 1107989974220161190) (lf 1116992771199811638) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1062977070777794724) (lf 16846225496) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3195211)) (node (node (lf 87046200935750735069642768) (lf 774704903854850076) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 15369576645) (lf 8855464086054305038408) (lf 15369576645) (lf 15369576645)) (node (lf 7584211023) (lf 7453205264187376533526) (lf 7584211023) (lf 7584211023)) (lf 3473791))) (node (node (node (lf 1368199) (lf 98965107064884) (lf 1368199) (lf 1368199)) (node (lf 15637717129) (lf 9150404810258172526636) (lf 15637717129) (lf 15637717129)) (node (lf 12396644407632502259728) (lf 1130500272888872972) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140754267504828) (lf 1044946175230820388) (lf 140754267504828) (lf 140754267504828))) (node (node (lf 5436219409) (lf 126450683035659) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795126800) (lf 8265105214304626065460) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 123710025162959) (lf 1130525563401519142) (lf 123710025162959) (lf 123710025162959)) (node (lf 3162411) (lf 720976) (lf 3162411) (lf 3162411))) (node (node (lf 6107160603) (lf 9150395792063801491480) (lf 6107160603) (lf 6107160603)) (node (lf 106115691372703) (lf 900825485704495168) (lf 106115691372703) (lf 106115691372703)) (node (lf 127008828350631) (lf 9127526408) (lf 127008828350631) (lf 127008828350631)) (lf 3342681)) (node (node (lf 8264866511433774596240) (lf 7379517370382741323804) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 98531217821735768159698950) (lf 1008923971389489238) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1974385) (lf 8781541974282720559126) (lf 1974385) (lf 1974385)) (lf 1026904286984699928)))) (node (node (node (node (lf 286727) (lf 1008892087766876188) (lf 286727) (lf 286727)) (node (lf 55528357404707) (lf 8855337961075482624028) (lf 55528357404707) (lf 55528357404707)) (node (lf 48933703852041) (lf 1117019159478976602) (lf 48933703852041) (lf 48933703852041)) (node (lf 2023651) (lf 122056126218266) (lf 2023651) (lf 2023651))) (node (node (lf 1663115) (lf 963875882433953856) (lf 1663115) (lf 1663115)) (node (lf 24741897609229) (lf 1026915279752085548) (lf 24741897609229) (lf 24741897609229)) (node (lf 103367511432038939215151126) (lf 1130525562327777302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3350935) (lf 111062083518506) (lf 3350935) (lf 3350935))) (node (node (lf 12147990675) (lf 125353386131556) (lf 12147990675) (lf 12147990675)) (node (lf 434227) (lf 1035926877456089140) (lf 434227) (lf 434227)) (node (lf 15101313184) (lf 16845946950) (lf 15101313184) (lf 15101313184)) (node (lf 3408183) (lf 130854635290704) (lf 3408183) (lf 3408183))) (node (node (lf 846764701413228684) (lf 9150485864056349065240) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1153027620231151776) (lf 8486529200181396406336) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16175145189) (lf 82472767504396) (lf 16175145189) (lf 16175145189)) (lf 3506539))) (node (node (node (lf 1597579) (lf 94567328858156) (lf 1597579) (lf 1597579)) (node (lf 15369412773) (lf 1008892085552283676) (lf 15369412773) (lf 15369412773)) (node (lf 99740291233317385788735498) (lf 9150621013826612281444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974935) (lf 15570567200) (lf 974935) (lf 974935))) (node (node (lf 647199) (lf 1008916276754251848) (lf 647199) (lf 647199)) (node (lf 8707709974640019669132) (lf 1080958476085968940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 53332287348761) (lf 1130494776672829472) (lf 53332287348761) (lf 53332287348761)) (node (lf 3326221) (lf 122057602613296) (lf 3326221) (lf 3326221))) (node (node (lf 84023517546408279848181766) (lf 702645110793535512) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12685058213) (lf 8855337975369133785142) (lf 12685058213) (lf 12685058213)) (node (lf 55531981545509) (lf 138001997496390) (lf 55531981545509) (lf 55531981545509)) (node (lf 3178821) (lf 127556905467978) (lf 3178821) (lf 3178821))) (node (node (lf 14966579351) (lf 8855446045267516456984) (lf 14966579351) (lf 14966579351)) (node (lf 14161633475) (lf 1026930672914874440) (lf 14161633475) (lf 14161633475)) (node (lf 1974509) (lf 9395896332) (lf 1974509) (lf 1974509)) (lf 3408249))) (node (node (node (lf 1155205) (lf 98965106933812) (lf 1155205) (lf 1155205)) (node (lf 15503646887) (lf 8264952087519248678956) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 1130512367248523272) (lf 7449731147) (lf 7449731147)) (node (lf 25233924184) (lf 1044957170078826528) (lf 25233924184) (lf 25233924184))) (node (node (lf 1695919) (lf 1008923973604081750) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 8412580087702768582708) (lf 12819226791) (lf 12819226791)) (node (lf 12765570287405265141786) (lf 1130514568150859812) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3440925) (lf 15570862148) (lf 3440925) (lf 3440925))) (node (node (lf 48930482233353) (lf 8855211858086892765208) (lf 48930482233353) (lf 48930482233353)) (node (lf 21072592938) (lf 8855446061760190873654) (lf 21072592938) (lf 21072592938)) (node (lf 61029808136231) (lf 7453160220494521352200) (lf 61029808136231) (lf 61029808136231)) (lf 3178833)) (node (node (lf 123705863954585) (lf 9150359765465805717532) (lf 123705863954585) (lf 123705863954585)) (node (lf 1613957) (lf 9150620998433449492552) (lf 1613957) (lf 1613957)) (node (lf 7449960495) (lf 107762206408726) (lf 7449960495) (lf 7449960495)) (lf 774702708119928856))) (node (node (node (lf 79791760533807327459983364) (lf 1116991672695062580) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1044931881714614408) (lf 9150449846254446313516) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1728595) (lf 1130514566540247052) (lf 1728595) (lf 1728595)) (node (lf 25636487262) (lf 107763280150566) (lf 25636487262) (lf 25636487262))) (node (node (lf 10805715081) (lf 9329000538) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 8855401024664405458996) (lf 11879702701) (lf 11879702701)) (node (lf 123160269340830) (lf 1130512369530224682) (lf 123160269340830) (lf 123160269340830)) (node (lf 3309867) (lf 14898937944) (lf 3309867) (lf 3309867))) (node (node (lf 711654513434574986) (lf 8264961083723387158552) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 105565935485086) (lf 8265105220901695832128) (lf 105565935485086) (lf 105565935485086)) (node (lf 8781695141208057757862) (lf 891817188951375880) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3277151)) (node (node (lf 8265006124671490523280) (lf 8412535038512355262492) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 127008023109831) (lf 1026938369899003990) (lf 127008023109831) (lf 127008023109831)) (node (lf 202317723467824) (lf 999881586957287446) (lf 202317723467824) (lf 202317723467824)) (lf 83569997447179)))) (node (node (node (node (lf 548899) (lf 85769020735499) (lf 548899) (lf 548899)) (node (lf 55528357404677) (lf 8412679153700431380508) (lf 55528357404677) (lf 55528357404677)) (node (lf 128106595147913) (lf 8486529217773582450784) (lf 128106595147913) (lf 128106595147913)) (node (lf 2056403) (lf 1071961175254482970) (lf 2056403) (lf 2056403))) (node (node (lf 9887652990688889487364) (lf 1008911878707740736) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1351104630041640972) (lf 1116987273641672748) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 118211661586583) (lf 1130493676758532122) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 15570649130) (lf 3383707) (lf 3383707))) (node (node (lf 1286297) (lf 126450951569415) (lf 1286297) (lf 1286297)) (node (lf 12148170915) (lf 1116991671688314932) (lf 12148170915) (lf 12148170915)) (node (lf 1859683) (lf 16846143582) (lf 1859683) (lf 1859683)) (node (lf 3391803) (lf 1071978769856446558) (lf 3391803) (lf 3391803))) (node (node (lf 6375612447) (lf 8486466127796380549144) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 1035933474525855808) (lf 1597507) (lf 1597507)) (node (lf 136905372803273) (lf 7453205258689818394636) (lf 136905372803273) (lf 136905372803273)) (lf 3375473))) (node (node (node (lf 7158066364012550996100) (lf 1035922481624170540) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 1026906484061798428) (lf 125906229436549) (lf 125906229436549)) (node (lf 15839346884) (lf 1117019159479009382) (lf 15839346884) (lf 15839346884)) (node (lf 7986667575) (lf 127556100816928) (lf 7986667575) (lf 7986667575))) (node (node (lf 1187975) (lf 1026930675532202056) (lf 1187975) (lf 1187975)) (node (lf 3288719399) (lf 7896026217641687826484) (lf 3288719399) (lf 3288719399)) (node (lf 66526963769417) (lf 1130512368859136032) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260687) (lf 1071984266475061296) (lf 3260687) (lf 3260687))) (node (node (lf 118209782161559) (lf 8855139800492854706200) (lf 118209782161559) (lf 118209782161559)) (node (lf 1396180759362289702) (lf 8412679167994082541622) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 195719848296484) (lf 138002265931850) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162439) (lf 15569977424) (lf 3162439) (lf 3162439))) (node (node (lf 35736342749209) (lf 8855464059666025971736) (lf 35736342749209) (lf 35736342749209)) (node (lf 55530236715013) (lf 1117002666804461640) (lf 55530236715013) (lf 55530236715013)) (node (lf 1941677) (lf 130851279847436) (lf 1941677) (lf 1941677)) (lf 3539321))) (node (node (node (lf 1613957) (lf 1008905279020367883) (lf 1613957) (lf 1613957)) (node (lf 11879637157) (lf 8855247897879028072492) (lf 11879637157) (lf 11879637157)) (node (lf 13893198023) (lf 1130525561388253192) (lf 13893198023) (lf 13893198023)) (node (lf 16712122600) (lf 12752027684) (lf 16712122600) (lf 16712122600))) (node (node (lf 2214731789) (lf 1035945571368353878) (lf 2214731789) (lf 2214731789)) (node (lf 1450033) (lf 900818887560986676) (lf 1450033) (lf 1450033)) (node (lf 191321466421276) (lf 1130496976098770982) (lf 191321466421276) (lf 191321466421276)) (node (lf 3326241) (lf 122059079008326) (lf 3326241) (lf 3326241))) (node (node (lf 88520954929289) (lf 7379508360984463310872) (lf 88520954929289) (lf 88520954929289)) (node (lf 12953559221) (lf 8855464076158700388406) (lf 12953559221) (lf 12953559221)) (node (lf 131407277777123) (lf 87970057289736) (lf 131407277777123) (lf 131407277777123)) (lf 3293521)) (node (node (lf 123705863938201) (lf 7896017197248293535772) (lf 123705863938201) (lf 123705863938201)) (node (lf 47833655337027) (lf 1008923970718351446) (lf 47833655337027) (lf 47833655337027)) (node (lf 132507192058063) (lf 10067050518) (lf 132507192058063) (lf 132507192058063)) (lf 819738704125280280))) (node (node (node (lf 10268778629) (lf 900819990092513334) (lf 10268778629) (lf 10268778629)) (node (lf 1400875) (lf 8412616112101741101100) (lf 1400875) (lf 1400875)) (node (lf 1728707) (lf 1130491477466808342) (lf 1728707) (lf 1728707)) (node (lf 17248952545) (lf 11140792358) (lf 17248952545) (lf 17248952545))) (node (node (lf 1812127763) (lf 136348770959450) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607919) (lf 1035926877187555380) (lf 132504104607919) (lf 132504104607919)) (node (lf 1843297) (lf 1130525563669954602) (lf 1843297) (lf 1843297)) (node (lf 3457325) (lf 130856782774366) (lf 3457325) (lf 3457325))) (node (node (lf 18143888236557) (lf 864774697379168280) (lf 18143888236557) (lf 18143888236557)) (node (lf 21475369008) (lf 8855401031261475225664) (lf 21475369008) (lf 21475369008)) (node (lf 132506789404901) (lf 7453367386077380771848) (lf 132506789404901) (lf 132506789404901)) (lf 3391845)) (node (node (lf 2886000675) (lf 7379562406379015110684) (lf 2886000675) (lf 2886000675)) (node (lf 8486466157489772093574) (lf 9150666042126304673878) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9445818464107210014896) (lf 747682205907861530) (lf 9445818464107210014896) (lf 9445818464107210014896)) (lf 1116976279800709144)))) (node (node (node (node (lf 1204357) (lf 1116978477548142599) (lf 1204357) (lf 1204357)) (node (lf 12148056227) (lf 1008892084881145884) (lf 12148056227) (lf 12148056227)) (node (lf 1044945627757707400) (lf 1035951066711900256) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1728691) (lf 91270202834976) (lf 1728691) (lf 1728691))) (node (node (lf 11611021453) (lf 1080969472745799744) (lf 11611021453) (lf 11611021453)) (node (lf 95119232770189) (lf 8855446056262632734764) (lf 95119232770189) (lf 95119232770189)) (node (lf 1108007568553951430) (lf 16845586458) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3260681) (lf 1044943976610185258) (lf 3260681) (lf 3260681))) (node (node (lf 1286277) (lf 136347495776267) (lf 1286277) (lf 1286277)) (node (lf 819754100241744018) (lf 864791191127326774) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 7181492323) (lf 138001998397510) (lf 7181492323) (lf 7181492323)) (node (lf 3522875) (lf 1071984267817238596) (lf 3522875) (lf 3522875))) (node (node (lf 10805829787) (lf 1008889885857890328) (lf 10805829787) (lf 10805829787)) (node (lf 5033746499) (lf 963880277460566088) (lf 5033746499) (lf 5033746499)) (node (lf 9150666052579048063176) (lf 93467883945996) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3482023))) (node (node (node (lf 4630585349) (lf 1116987273641295883) (lf 4630585349) (lf 4630585349)) (node (lf 10846928735012479320070) (lf 8855473069064303984668) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15839297676) (lf 1130485978969063432) (lf 15839297676) (lf 15839297676)) (node (lf 16577781975) (lf 909815091565248544) (lf 16577781975) (lf 16577781975))) (node (node (lf 1302667) (lf 109960491778120) (lf 1302667) (lf 1302667)) (node (lf 7449468967) (lf 8486322028001467220020) (lf 7449468967) (lf 7449468967)) (node (lf 12691792317210438467608) (lf 138004279853088) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227927) (lf 1556560) (lf 3227927) (lf 3227927))) (node (node (lf 7895918115861830975622) (lf 7084324427007554584600) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 105015642841239) (lf 1026920777310224438) (lf 105015642841239) (lf 105015642841239)) (node (lf 1062977070778040516) (lf 16845045840) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3293511) (lf 130857453863000) (lf 3293511) (lf 3293511))) (node (node (lf 35736342732817) (lf 1080947480969691160) (lf 35736342732817) (lf 35736342732817)) (node (lf 1614019) (lf 8855446071655795523656) (lf 1614019) (lf 1614019)) (node (lf 62129856929871) (lf 999876089399148556) (lf 62129856929871) (lf 62129856929871)) (lf 3359103))) (node (node (node (lf 319495) (lf 1026919680415924276) (lf 319495) (lf 319495)) (node (lf 15637815463) (lf 819749696221659180) (lf 15637815463) (lf 15637815463)) (node (lf 16040714439) (lf 1130491476795719692) (lf 16040714439) (lf 16040714439)) (node (lf 2056381) (lf 11006574628) (lf 2056381) (lf 2056381))) (node (node (lf 3288473609) (lf 123151745499147) (lf 3288473609) (lf 3288473609)) (node (lf 62125695672337) (lf 900818888634728500) (lf 62125695672337) (lf 62125695672337)) (node (lf 6510338135) (lf 1130512369261789222) (lf 6510338135) (lf 6510338135)) (node (lf 3227943) (lf 13556711498) (lf 3227943) (lf 3227943))) (node (node (lf 2080612379) (lf 8412526029114077249560) (lf 2080612379) (lf 2080612379)) (node (lf 12685058205) (lf 900825484630753344) (lf 12685058205) (lf 12685058205)) (node (lf 131407277777063) (lf 107761266884616) (lf 131407277777063) (lf 131407277777063)) (lf 3424599)) (node (node (lf 106113677861009) (lf 8486313007608072929308) (lf 106113677861009) (lf 106113677861009)) (node (lf 56630687948871) (lf 1080981565830021206) (lf 56630687948871) (lf 56630687948871)) (node (lf 1080995317645164718) (lf 104463671689238) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 963853892469833752))) (node (node (node (lf 7379382255801213173892) (lf 1008906381418037302) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 783720904639398026) (lf 9150485875051465343020) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1728709) (lf 1130500273559961622) (lf 1728709) (lf 1728709)) (node (lf 3162371) (lf 104464745431078) (lf 3162371) (lf 3162371))) (node (node (lf 1466515) (lf 123152416636939) (lf 1466515) (lf 1466515)) (node (lf 132504104607917) (lf 8412724202890844700724) (lf 132504104607917) (lf 132504104607917)) (node (lf 53332690018385) (lf 138001461411888) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244337) (lf 108864402489414) (lf 3244337) (lf 3244337))) (node (node (lf 1279039888305635340) (lf 9150449835259330035736) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 106115691421857) (lf 1035933474257322048) (lf 106115691421857) (lf 106115691421857)) (node (lf 136905372803303) (lf 1044943974328483848) (lf 136905372803303) (lf 136905372803303)) (lf 3359079)) (node (node (lf 15235063971) (lf 8412580074508629049372) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964805) (lf 1080987063388209242) (lf 48933166964805) (lf 48933166964805)) (node (lf 1153054011597586608) (lf 765696604954247194) (lf 1153054011597586608) (lf 1153054011597586608)) (lf 810733704162213916))))) (node (node (node (node (node (lf 155653) (lf 85767946993675) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 8265042150715703230492) (lf 15235113123) (lf 15235113123)) (node (lf 48933703852101) (lf 1117018059967332442) (lf 48933703852101) (lf 48933703852101)) (node (lf 679987) (lf 111061009776666) (lf 679987) (lf 679987))) (node (node (lf 1155211) (lf 1080963973643681803) (lf 1155211) (lf 1155211)) (node (lf 1417261) (lf 8855401020266358947884) (lf 1417261) (lf 1417261)) (node (lf 48934106488855) (lf 1130514567211335702) (lf 48934106488855) (lf 48934106488855)) (node (lf 3252619) (lf 1071984265803972646) (lf 3252619) (lf 3252619))) (node (node (lf 12013756563) (lf 1117015860944044043) (lf 12013756563) (lf 12013756563)) (node (lf 8855301943827497320592) (lf 1026919678201331764) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 53332287299617) (lf 1130525564072607792) (lf 53332287299617) (lf 53332287299617)) (node (lf 3473717) (lf 127556906369098) (lf 3473717) (lf 3473717))) (node (node (lf 12684894365) (lf 8486403077401597247512) (lf 12684894365) (lf 12684894365)) (node (lf 141300197630113) (lf 1008911876761583680) (lf 141300197630113) (lf 141300197630113)) (node (lf 15638257865) (lf 127552476282888) (lf 15638257865) (lf 15638257865)) (lf 3391851))) (node (node (node (lf 1597575) (lf 900814488306286603) (lf 1597575) (lf 1597575)) (node (lf 11611185285) (lf 1116978477548650524) (lf 11611185285) (lf 11611185285)) (node (lf 12175256455500754599946) (lf 9150666047623862812768) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8121147479) (lf 10738073632) (lf 8121147479) (lf 8121147479))) (node (node (lf 139271) (lf 109960223211592) (lf 139271) (lf 139271)) (node (lf 8707709976289488486564) (lf 1035922479409578028) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9076798001593970114710) (lf 1130525562596212762) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 111062486171696) (lf 3244301) (lf 3244301))) (node (node (lf 47832447000599) (lf 6715317487938654404632) (lf 47832447000599) (lf 47832447000599)) (node (lf 20669964324) (lf 8412616117599299239990) (lf 20669964324) (lf 20669964324)) (node (lf 15504007331) (lf 16846225598) (lf 15504007331) (lf 15504007331)) (node (lf 3473729) (lf 1071984267951456326) (lf 3473729) (lf 3473729))) (node (node (lf 12819095707) (lf 8412724187497681911832) (lf 12819095707) (lf 12819095707)) (node (lf 13624729795) (lf 8855401035659521736776) (lf 13624729795) (lf 13624729795)) (node (lf 1630361895557480490) (lf 12751831052) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3539315))) (node (node (node (lf 1122437) (lf 900818890580885556) (lf 1122437) (lf 1122437)) (node (lf 12282290339) (lf 7084360466799689891884) (lf 12282290339) (lf 12282290339)) (node (lf 7449747535) (lf 1130500272620437512) (lf 7449747535) (lf 7449747535)) (node (lf 206716307161176) (lf 127554086895648) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1695879) (lf 117656804606038) (lf 1695879) (lf 1695879)) (node (lf 11745452199) (lf 7896071253637961613364) (lf 11745452199) (lf 11745452199)) (node (lf 6107586587) (lf 16845668388) (lf 6107586587) (lf 6107586587)) (node (lf 3162395) (lf 108864805060676) (lf 3162395) (lf 3162395))) (node (node (lf 18143619768329) (lf 8412490000317058220056) (lf 18143619768329) (lf 18143619768329)) (node (lf 1107989974220161174) (lf 8412724203990356328502) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1892455) (lf 1130534363252768862) (lf 1892455) (lf 1892455)) (lf 3244363)) (node (node (lf 87046201075363972919820304) (lf 8264916049926136627228) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15369576645) (lf 9150611991234194735176) (lf 15369576645) (lf 15369576645)) (node (lf 7584210991) (lf 7453223278585886048278) (lf 7584210991) (lf 7584210991)) (lf 3539327))) (node (node (node (lf 1630343) (lf 98963160465419) (lf 1630343) (lf 1630343)) (node (lf 15637815433) (lf 7379562415175108132908) (lf 15637815433) (lf 15637815433)) (node (lf 12396716465226540187664) (lf 16845471756) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 210014640652382) (lf 93469628776486) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 9731940489) (lf 7114276871) (lf 9731940489) (lf 9731940489)) (node (lf 91882494649641645491191824) (lf 8412679166894570913844) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 123710025162911) (lf 1130500274902138922) (lf 123710025162911) (lf 123710025162911)) (node (lf 3195179) (lf 14898937936) (lf 3195179) (lf 3195179))) (node (node (lf 6107127827) (lf 7379517368183718068248) (lf 6107127827) (lf 6107127827)) (node (lf 864796144030826654) (lf 8855337980866691924032) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 131407143297191) (lf 122054918258696) (lf 131407143297191) (lf 131407143297191)) (lf 3490139)) (node (node (lf 8265006124671624773784) (lf 7896026204447548293148) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 127007083520195) (lf 8855446079352376918102) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856716849) (lf 8191264178321450680342) (lf 62129856716849) (lf 62129856716849)) (lf 1026904287253135384)))) (node (node (node (node (lf 548871) (lf 1026906483658555403) (lf 548871) (lf 548871)) (node (lf 55528894275619) (lf 9150485866255372320796) (lf 55528894275619) (lf 55528894275619)) (node (lf 12101460473106039095304) (lf 131948912394330) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 2023635) (lf 909831588668850202) (lf 2023635) (lf 2023635))) (node (node (lf 1155085) (lf 963875882702389312) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 1035922479141044268) (lf 26941055082509) (lf 26941055082509)) (node (lf 103367511432038939215052822) (lf 138004279771158) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3449251) (lf 11409162282) (lf 3449251) (lf 3449251))) (node (node (lf 1286291) (lf 1080989263955099748) (lf 1286291) (lf 1286291)) (node (lf 450611) (lf 8855473082258443518004) (lf 450611) (lf 450611)) (node (lf 140752589668512) (lf 16845979722) (lf 140752589668512) (lf 140752589668512)) (node (lf 3424567) (lf 122058542137432) (lf 3424567) (lf 3424567))) (node (node (lf 1302559) (lf 963853889181499416) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595480224) (lf 1026926275271098432) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 136904835899593) (lf 675616915825278988) (lf 136904835899593) (lf 136904835899593)) (lf 3539307))) (node (node (node (lf 1335443) (lf 1008900880973791243) (lf 1335443) (lf 1335443)) (node (lf 15369281669) (lf 8855446047466539712540) (lf 15369281669) (lf 15369281669)) (node (lf 113263322349706) (lf 1080989262411546724) (lf 113263322349706) (lf 113263322349706)) (node (lf 974903) (lf 104464342712352) (lf 974903) (lf 974903))) (node (node (lf 647215) (lf 1008916274136809483) (lf 647215) (lf 647215)) (node (lf 8707709976289488437388) (lf 1116987273641803820) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 66526426882121) (lf 1130496975696117792) (lf 66526426882121) (lf 66526426882121)) (node (lf 3162383) (lf 130853695766576) (lf 3162383) (lf 3162383))) (node (node (lf 84023517546408279781031942) (lf 8264843990133075312664) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 103366241173668) (lf 9150485880549023481910) (lf 103366241173668) (lf 103366241173668)) (node (lf 195719848542276) (lf 1130525565549002822) (lf 195719848542276) (lf 195719848542276)) (node (lf 3195205) (lf 1071967769371213898) (lf 3195205) (lf 3195205))) (node (node (lf 14966841503) (lf 9150593950447406153752) (lf 14966841503) (lf 14966841503)) (node (lf 15235375299) (lf 1035937872303833160) (lf 15235375299) (lf 15235375299)) (node (lf 16175177901) (lf 9395961868) (lf 16175177901) (lf 16175177901)) (lf 3424633))) (node (node (node (lf 11074117765) (lf 98962086723595) (lf 11074117765) (lf 11074117765)) (node (lf 127005875298467) (lf 8412526040109193527340) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 1130514566271811592) (lf 6375989319) (lf 6375989319)) (node (lf 140754200477928) (lf 91270471270436) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 7600842271574581133446) (lf 1026938371845161046) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16040452263) (lf 864790091615698996) (lf 16040452263) (lf 16040452263)) (node (lf 794715) (lf 137999715794980) (lf 794715) (lf 794715)) (node (lf 3178785) (lf 111063962566726) (lf 3178785) (lf 3178785))) (node (node (lf 1261056276323049494) (lf 9150359763266782461976) (lf 1261056276323049494) (lf 1261056276323049494)) (node (lf 21072592922) (lf 9150593966940080570422) (lf 21072592922) (lf 21072592922)) (node (lf 13208400242012121219142) (lf 675614716802023432) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3211601)) (node (node (lf 123708011454623) (lf 6715425576528734748700) (lf 123708011454623) (lf 123708011454623)) (node (lf 15369543813) (lf 1080973869248757832) (lf 15369543813) (lf 15369543813)) (node (lf 7449927759) (lf 108861718052886) (lf 7449927759) (lf 7449927759)) (lf 810731499300257799))) (node (node (node (lf 9740205138888510980100) (lf 1116991671687872523) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 127554490237064) (lf 7896107278036934131756) (lf 127554490237064) (lf 127554490237064)) (node (lf 6107619411) (lf 137998105182220) (lf 6107619411) (lf 6107619411)) (node (lf 17249018097) (lf 108862791794726) (lf 17249018097) (lf 17249018097))) (node (node (lf 11879456905) (lf 131950724382810) (lf 11879456905) (lf 11879456905)) (node (lf 106114751783085) (lf 9150548929844295155764) (lf 106114751783085) (lf 106114751783085)) (node (lf 123160269275294) (lf 1130514568553513002) (lf 123160269275294) (lf 123160269275294)) (node (lf 3375405) (lf 1900632) (lf 3375405) (lf 3375405))) (node (node (lf 86871888846986) (lf 8412535036313332006936) (lf 86871888846986) (lf 86871888846986)) (node (lf 864796144030826654) (lf 8412679173491640680512) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 9076843046387410583718) (lf 909831587460890632) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3318163)) (node (node (lf 1335331) (lf 819740901202378780) (lf 1335331) (lf 1335331)) (node (lf 7896134315035445444742) (lf 8855464093750886432854) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 132507192107241) (lf 855771900465643546) (lf 132507192107241) (lf 132507192107241)) (lf 83572212711448)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85771235967004) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 55528894275589) (lf 8486466129995403804700) (lf 55528894275589) (lf 55528894275589)) (node (lf 128106595131529) (lf 1026943867457142880) (lf 128106595131529) (lf 128106595131529)) (node (lf 2056371) (lf 909811792493494298) (lf 2056371) (lf 2056371))) (node (node (lf 9887652997286160605194) (lf 1026926277217255488) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 1351106279510409228) (lf 8412724198492798189612) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 135804653068487) (lf 1130494776270176282) (lf 135804653068487) (lf 135804653068487)) (node (lf 3178761) (lf 130853293113386) (lf 3178761) (lf 3178761))) (node (node (lf 1253509) (lf 1117019160485757030) (lf 1253509) (lf 1253509)) (node (lf 12148170899) (lf 9150666023434607001652) (lf 12148170899) (lf 12148170899)) (node (lf 6913040483) (lf 2056424) (lf 6913040483) (lf 6913040483)) (node (lf 3440955) (lf 130857454518382) (lf 3440955) (lf 3440955))) (node (node (lf 2080595991) (lf 963853890255241240) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 9150620994035402981440) (lf 4765294659) (lf 4765294659)) (node (lf 16712081641) (lf 7453223273088327909388) (lf 16712081641) (lf 16712081641)) (lf 3408241))) (node (node (node (lf 1089541) (lf 94565113888775) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 8855464061865049227292) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13557596300) (lf 9150666050922397696102) (lf 13557596300) (lf 13557596300)) (node (lf 16712130791) (lf 1071961175657136160) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302673) (lf 1035937874518523976) (lf 1302673) (lf 1302673)) (node (lf 7449485359) (lf 819754094268170292) (lf 7449485359) (lf 7449485359)) (node (lf 53332287234073) (lf 1130514567882424352) (lf 53332287234073) (lf 53332287234073)) (node (lf 3293455) (lf 13154893892) (lf 3293455) (lf 3293455))) (node (node (lf 118209782145171) (lf 9150287705672744402968) (lf 118209782145171) (lf 118209782145171)) (node (lf 1396180759362289686) (lf 8486466144289054965814) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 125909316706469) (lf 138002265997386) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211591) (lf 127558247759952) (lf 3211591) (lf 3211591))) (node (node (lf 53330676293663) (lf 9150611964845915668504) (lf 53330676293663) (lf 53330676293663)) (node (lf 1459205866317692932) (lf 8412724213885960978504) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1957999) (lf 127556100653068) (lf 1957999) (lf 1957999)) (lf 3187075))) (node (node (node (lf 13221798021) (lf 1008905281906409524) (lf 13221798021) (lf 13221798021)) (node (lf 11208532105) (lf 9150395803058917769260) (lf 11208532105) (lf 11208532105)) (node (lf 14966972619) (lf 138004279656456) (lf 14966972619) (lf 14966972619)) (node (lf 17181909224) (lf 108862657576996) (lf 17181909224) (lf 17181909224))) (node (node (lf 3288473613) (lf 117657073172566) (lf 3288473613) (lf 3288473613)) (node (lf 35737416622125) (lf 8265042163909842763828) (lf 35737416622125) (lf 35737416622125)) (node (lf 1826911) (lf 1130500274633703462) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 15570878534) (lf 3195173) (lf 3195173))) (node (node (lf 10805780617) (lf 7896017195049270280216) (lf 10805780617) (lf 10805780617)) (node (lf 12953559213) (lf 9150611981338590085174) (lf 12953559213) (lf 12953559213)) (node (lf 128108608643271) (lf 91268592222216) (lf 128108608643271) (lf 128108608643271)) (lf 3342673)) (node (node (lf 106113677893777) (lf 810733700873879580) (lf 106113677893777) (lf 106113677893777)) (node (lf 47834058006599) (lf 1026938369496268886) (lf 47834058006599) (lf 47834058006599)) (node (lf 132507192058031) (lf 122055857782806) (lf 132507192058031) (lf 132507192058031)) (lf 900803497418096664))) (node (node (node (lf 13490004101) (lf 963870384875814966) (lf 13490004101) (lf 13490004101)) (node (lf 7181017131) (lf 8486403088396713525292) (lf 7181017131) (lf 7181017131)) (node (lf 1728659) (lf 1130493676490096662) (lf 1728659) (lf 1728659)) (node (lf 17248952513) (lf 122056931524646) (lf 17248952513) (lf 17248952513))) (node (node (lf 5570256915) (lf 1026943867054456839) (lf 5570256915) (lf 5570256915)) (node (lf 12953460909) (lf 98963160776756) (lf 12953460909) (lf 12953460909)) (node (lf 6510338137) (lf 138004279935018) (lf 6510338137) (lf 6510338137)) (node (lf 3522861) (lf 15973810286) (lf 3522861) (lf 3522861))) (node (node (lf 2214830107) (lf 8412580072309605793816) (lf 2214830107) (lf 2214830107)) (node (lf 21475368992) (lf 9150548936441364922432) (lf 21475368992) (lf 21475368992)) (node (lf 136904835916005) (lf 882780299124572168) (lf 136904835916005) (lf 136904835916005)) (lf 3424613)) (node (node (lf 11208532131) (lf 7896071240443822080028) (lf 11208532131) (lf 11208532131)) (node (lf 8486466157489704943750) (lf 1026943867054456922) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1085498367919587504) (lf 93468823470106) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 774704900767711243)))) (node (node (node (node (lf 1335429) (lf 1116978478555529244) (lf 1335429) (lf 1335429)) (node (lf 15369281699) (lf 1026906483659063324) (lf 15369281699) (lf 15369281699)) (node (lf 1044945627757707400) (lf 8855473106447699329120) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1126035161941164210) (lf 747685504442744864) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 10537246853) (lf 1116998269764829248) (lf 10537246853) (lf 10537246853)) (node (lf 97318390243469) (lf 9150593961442522431532) (lf 97318390243469) (lf 97318390243469)) (node (lf 999917328870719638) (lf 138001461231642) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3293449) (lf 1071984266072408106) (lf 3293449) (lf 3293449))) (node (node (lf 1482909) (lf 136348770959466) (lf 1482909) (lf 1482909)) (node (lf 1482805) (lf 9150449851752004452406) (lf 1482805) (lf 1482805)) (node (lf 15504023779) (lf 138002266832970) (lf 15504023779) (lf 15504023779)) (node (lf 3350935) (lf 1044946177512521798) (lf 3350935) (lf 3350935))) (node (node (lf 10805829783) (lf 1026904284635807768) (lf 10805829783) (lf 10805829783)) (node (lf 13356277955) (lf 8265105225299742343240) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 855777397084340236) (lf 61030076604459) (lf 61030076604459)) (lf 3539313))) (node (node (node (lf 2483134469) (lf 1116987274916986924) (lf 2483134469) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 9150620974244193681436) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 1130488177992351752) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 8191264183819008819232) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433739) (lf 1080973870792310856) (lf 1433739) (lf 1433739)) (node (lf 11879702699) (lf 819754095341912116) (lf 11879702699) (lf 11879702699)) (node (lf 6376087635) (lf 1130534359092019232) (lf 6376087635) (lf 6376087635)) (node (lf 3277079) (lf 1556568) (lf 3277079) (lf 3277079))) (node (node (lf 7896026202252887867526) (lf 7379472332187444281368) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 105015642742935) (lf 1035927976699183158) (lf 105015642742935) (lf 105015642742935)) (node (lf 1062977070778040484) (lf 138003608223824) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3342663)) (node (node (lf 53330676293661) (lf 1116976278525526040) (lf 53330676293661) (lf 53330676293661)) (node (lf 15369543875) (lf 9150593976835685220424) (lf 15369543875) (lf 15369543875)) (node (lf 7584211047) (lf 84672461881366) (lf 7584211047) (lf 7584211047)) (lf 3383707))) (node (node (node (lf 581639) (lf 1035926879402246196) (lf 581639) (lf 581639)) (node (lf 15637733513) (lf 8486322023603420708908) (lf 15637733513) (lf 15637733513)) (node (lf 16040845519) (lf 1130493675819008012) (lf 16040845519) (lf 16040845519)) (node (lf 2105581) (lf 15570599972) (lf 2105581) (lf 2105581))) (node (node (lf 5435957257) (lf 123154631229530) (lf 5435957257) (lf 5435957257)) (node (lf 62126769446929) (lf 8855337974269622157364) (lf 62126769446929) (lf 62126769446929)) (node (lf 6376087639) (lf 1130514568285077542) (lf 6376087639) (lf 6376087639)) (node (lf 3260711) (lf 122059347443786) (lf 3260711) (lf 3260711))) (node (node (lf 1946378259) (lf 8486313005409049673752) (lf 1946378259) (lf 1946378259)) (node (lf 12684992669) (lf 8265042170506912530496) (lf 12684992669) (lf 12684992669)) (node (lf 135805324288199) (lf 108860778528776) (lf 135805324288199) (lf 135805324288199)) (lf 3178841)) (node (node (lf 123708011454617) (lf 810733701947621404) (lf 123708011454617) (lf 123708011454617)) (node (lf 98530627489893313900199942) (lf 1117010363385856086) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131957436039342) (lf 999903580947988502) (lf 131957436039342) (lf 131957436039342)) (lf 83572212580376))) (node (node (node (lf 106507) (lf 1026920779659116598) (lf 106507) (lf 106507)) (node (lf 783720904639398026) (lf 963864884297777196) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1720516) (lf 16845553686) (lf 1720516) (lf 1720516)) (node (lf 3187075) (lf 127556100866086) (lf 3187075) (lf 3187075))) (node (node (lf 1728659) (lf 123154631311456) (lf 1728659) (lf 1728659)) (node (lf 12953460881) (lf 8486511179185817124916) (lf 12953460881) (lf 12953460881)) (node (lf 53332690018337) (lf 1130512369932877872) (lf 53332690018337) (lf 53332690018337)) (node (lf 3309873) (lf 108864402554950) (lf 3309873) (lf 3309873))) (node (node (lf 10805813403) (lf 7896107267041817853976) (lf 10805813403) (lf 10805813403)) (node (lf 106115691323553) (lf 105560230543424) (lf 106115691323553) (lf 106115691323553)) (node (lf 132506789404873) (lf 909801896888844296) (lf 132506789404873) (lf 132506789404873)) (lf 3408231)) (node (node (lf 11476983971) (lf 864776897476165660) (lf 11476983971) (lf 11476983971)) (node (lf 40136939708425) (lf 1117015860944044122) (lf 40136939708425) (lf 40136939708425)) (node (lf 974947) (lf 8191120065332397817882) (lf 974947) (lf 974947)) (lf 819740903416971292))))) (node (node (node (node (node (lf 286725) (lf 85771235835932) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 8412616103305648078876) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 44535120437257) (lf 126450951569498) (lf 44535120437257) (lf 44535120437257)) (node (lf 1666396739890462770) (lf 10335420442) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1269899) (lf 1116992772206690358) (lf 1269899) (lf 1269899)) (node (lf 26941055131685) (lf 9150548925446248644652) (lf 26941055131685) (lf 26941055131685)) (node (lf 52232641372183) (lf 137998776270870) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293443) (lf 1044931881982099498) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 1117015862219309152) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 8855464075059188760628) (lf 1466419) (lf 1466419)) (node (lf 141302345490593) (lf 138004279984176) (lf 141302345490593) (lf 141302345490593)) (node (lf 3522869) (lf 12751405136) (lf 3522869) (lf 3522869))) (node (node (lf 103914654638221) (lf 900803495471939608) (lf 103914654638221) (lf 103914654638221)) (node (lf 869299194305052832) (lf 8855446067257749012544) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 136905372803301) (lf 999873890375893000) (lf 136905372803301) (lf 136905372803301)) (lf 3441003))) (node (node (node (lf 1204363) (lf 963864887586111532) (lf 1204363) (lf 1204363)) (node (lf 15369347237) (lf 8412724189696705167388) (lf 15369347237) (lf 15369347237)) (node (lf 12175328513094792527882) (lf 1035953265735155812) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8121147447) (lf 10738139168) (lf 8121147447) (lf 8121147447))) (node (node (lf 647185) (lf 109960491647048) (lf 647185) (lf 647185)) (node (lf 8707655931444491223180) (lf 8855473077860397006892) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287348809) (lf 138004279803930) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260685) (lf 11811815472) (lf 3260685) (lf 3260685))) (node (node (lf 84022336846697872777953286) (lf 7379400274593406222360) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685058227) (lf 8486403093894271664182) (lf 12685058227) (lf 12685058227)) (node (lf 1035953273856082082) (lf 138004682752110) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3522881) (lf 111056580640842) (lf 3522881) (lf 3522881))) (node (node (lf 14966579355) (lf 8486511163792654336024) (lf 14966579355) (lf 14966579355)) (node (lf 14161600707) (lf 9150548940839411433544) (lf 14161600707) (lf 14161600707)) (node (lf 13355938164155175485482) (lf 108861046964236) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3252619))) (node (node (node (lf 11074084997) (lf 900818886352863243) (lf 11074084997) (lf 11074084997)) (node (lf 15503515811) (lf 7379508371979579588652) (lf 15503515811) (lf 15503515811)) (node (lf 5302214727) (lf 16845438984) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 999887084515426336) (lf 25233924214) (lf 25233924214))) (node (node (lf 1433759) (lf 117657073041494) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 864790090541957172) (lf 12819226795) (lf 12819226795)) (node (lf 6107521051) (lf 138001461313572) (lf 6107521051) (lf 6107521051)) (node (lf 3195163) (lf 13153992772) (lf 3195163) (lf 3195163))) (node (node (lf 48930482233367) (lf 8486276976612030644248) (lf 48930482233367) (lf 48930482233367)) (node (lf 1107986125593821334) (lf 8486511180285328752694) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 61029808365639) (lf 7453115184498247565320) (lf 61029808365639) (lf 61029808365639)) (lf 3293515)) (node (node (lf 87046201075363972919787536) (lf 774704904928591900) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907571875973) (lf 1035937872572366920) (lf 125907571875973) (lf 125907571875973)) (node (lf 7449960551) (lf 91269531746326) (lf 7449960551) (lf 7449960551)) (lf 702645113813434392))) (node (node (node (lf 1122313) (lf 98965375500340) (lf 1122313) (lf 1122313)) (node (lf 96768164659336) (lf 7896071249239915102252) (lf 96768164659336) (lf 96768164659336)) (node (lf 12396716473473078771728) (lf 138001461116940) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 25636552814) (lf 96768163708966) (lf 25636552814) (lf 25636552814))) (node (node (lf 10805715085) (lf 9060565082) (lf 10805715085) (lf 10805715085)) (node (lf 11216124835161333678096) (lf 8486466143189543338036) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 123160269340878) (lf 16845717546) (lf 123160269340878) (lf 123160269340878)) (node (lf 3244331) (lf 1900624) (lf 3244331) (lf 3244331))) (node (node (lf 85232590831888008332066826) (lf 7896026202248525037592) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935550638) (lf 9150485886046581620800) (lf 105565935550638) (lf 105565935550638)) (node (lf 135805189808295) (lf 15570370568) (lf 135805189808295) (lf 135805189808295)) (lf 3178845)) (node (node (lf 8265006124671624773776) (lf 819740900128636956) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 127008023060679) (lf 9150593984532266614870) (lf 127008023060679) (lf 127008023060679)) (node (lf 202317723713616) (lf 1044946174291296278) (lf 202317723713616) (lf 202317723713616)) (lf 1035911486239457304)))) (node (node (node (node (lf 286739) (lf 1026906486276390940) (lf 286739) (lf 286739)) (node (lf 29140078338053) (lf 963856088204754972) (lf 29140078338053) (lf 29140078338053)) (node (lf 128106595147973) (lf 136347495776346) (lf 128106595147973) (lf 128106595147973)) (node (lf 2023603) (lf 104463940124698) (lf 2023603) (lf 2023603))) (node (node (lf 80999653353768227677749252) (lf 105559156588555) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1351106279510458404) (lf 94565114265644) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 122609976631495) (lf 1130534358420930582) (lf 122609976631495) (lf 122609976631495)) (node (lf 3482023) (lf 11409227818) (lf 3482023) (lf 3482023))) (node (node (lf 1482899) (lf 1080989262411497483) (lf 1482899) (lf 1482899)) (node (lf 3691405347) (lf 9150620987438333214772) (lf 3691405347) (lf 3691405347)) (node (lf 140752589668512) (lf 2056272) (lf 140752589668512) (lf 140752589668512)) (node (lf 3522871) (lf 15570813016) (lf 3522871) (lf 3522871))) (node (node (lf 2214846491) (lf 8265105198911463276568) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231053472) (lf 8855464081656258527296) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16712016101) (lf 6272586616372495335436) (lf 16712016101) (lf 16712016101)) (lf 3244399))) (node (node (node (lf 1597587) (lf 1008900883859898412) (lf 1597587) (lf 1597587)) (node (lf 125906229502117) (lf 9150593952646429409308) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713357) (lf 1117018059967381604) (lf 13624713357) (lf 13624713357)) (node (lf 7986798679) (lf 104464342777888) (lf 7986798679) (lf 7986798679))) (node (node (lf 81605370723245044590002182) (lf 1008916277022687304) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 9150666019036560490540) (lf 1433647) (lf 1433647)) (node (lf 48934106505241) (lf 16845635616) (lf 48934106505241) (lf 48934106505241)) (node (lf 3211535) (lf 127556100948016) (lf 3211535) (lf 3211535))) (node (node (lf 100615985504407) (lf 8412417942723020161048) (lf 100615985504407) (lf 100615985504407)) (node (lf 1499191) (lf 963870381855916086) (lf 1499191) (lf 1499191)) (node (lf 195719848542244) (lf 138004280164422) (lf 195719848542244) (lf 195719848542244)) (node (lf 3227973) (lf 999910174259609674) (lf 3227973) (lf 3227973))) (node (node (lf 1318945) (lf 8486529178191163850776) (lf 1318945) (lf 1318945)) (node (lf 1613893) (lf 109958277054536) (lf 1613893) (lf 1613893)) (node (lf 1941733) (lf 122055186694156) (lf 1941733) (lf 1941733)) (lf 3449251))) (node (node (node (lf 13221601413) (lf 98965375369268) (lf 13221601413) (lf 13221601413)) (node (lf 127005875364007) (lf 8486313016404165951532) (lf 127005875364007) (lf 127005875364007)) (node (lf 7449731143) (lf 137997836746760) (lf 7449731143) (lf 7449731143)) (node (lf 140754200477928) (lf 1044928583044513828) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 1187857) (lf 1035945568885194759) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 9150449850652492824628) (lf 16040583343) (lf 16040583343)) (node (lf 745501) (lf 1130525563267301412) (lf 745501) (lf 745501)) (node (lf 3244321) (lf 13288210502) (lf 3244321) (lf 3244321))) (node (node (lf 10805780631) (lf 6715425574329711493144) (lf 10805780631) (lf 10805780631)) (node (lf 21072527386) (lf 8486529194683838267446) (lf 21072527386) (lf 21072527386)) (node (lf 13208400242012121219110) (lf 84671522357256) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3244369)) (node (node (lf 88521223381137) (lf 7084360458003596869660) (lf 88521223381137) (lf 88521223381137)) (node (lf 15369543813) (lf 1117002666804592712) (lf 15369543813) (lf 15369543813)) (node (lf 7449927727) (lf 111060741341206) (lf 7449927727) (lf 7449927727)) (lf 810731499300257803))) (node (node (node (lf 9740205143287027277830) (lf 1116991672963498036) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127555161342088) (lf 900814489514475564) (lf 127555161342088) (lf 127555161342088)) (node (lf 5839151171) (lf 1130525561656688652) (lf 5839151171) (lf 5839151171)) (node (lf 17249018081) (lf 111061815083046) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879587985) (lf 136348502523994) (lf 11879587985) (lf 11879587985)) (node (lf 12953460911) (lf 1008905279020679220) (lf 12953460911) (lf 12953460911)) (node (lf 1008928926440472734) (lf 138000118448170) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3391789) (lf 15972810840) (lf 3391789) (lf 3391789))) (node (node (lf 86871821664394) (lf 819738702179123224) (lf 86871821664394) (lf 86871821664394)) (node (lf 105015575691422) (lf 8486466149786613104704) (lf 105015575691422) (lf 105015575691422)) (node (lf 9076870068535266164902) (lf 104462732099592) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3514795)) (node (node (lf 2617548835) (lf 8855256896282189807644) (lf 2617548835) (lf 2617548835)) (node (lf 8486430125394151096454) (lf 1035945569153761366) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132507192074417) (lf 720660608143589402) (lf 132507192074417) (lf 132507192074417)) (lf 1080947482513244184)))) (node (node (node (node (lf 1106053) (lf 1080949679992307723) (lf 1106053) (lf 1106053)) (node (lf 10773132750418740527108) (lf 963856089278496796) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 127556839325892) (lf 8855464099248444571744) (lf 127556839325892) (lf 127556839325892)) (node (lf 1859795) (lf 1071941381092147226) (lf 1859795) (lf 1859795))) (node (node (lf 95118293082253) (lf 1035933476472012864) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318390292645) (lf 8486511174787770613804) (lf 97318390292645) (lf 97318390292645)) (node (lf 122609976533143) (lf 1130496975293464602) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 127556100898858) (lf 3211529) (lf 3211529))) (node (node (lf 1482905) (lf 131948912394247) (lf 1482905) (lf 1482905)) (node (lf 12282388643) (lf 7379562420672666271798) (lf 12282388643) (lf 12282388643)) (node (lf 7181475939) (lf 16846274670) (lf 7181475939) (lf 7181475939)) (node (lf 3473723) (lf 1044946177378304068) (lf 3473723) (lf 3473723))) (node (node (lf 6375596059) (lf 8855401009271242670104) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1116998268758081600) (lf 5033730115) (lf 5033730115)) (node (lf 16175145161) (lf 1044925282898968588) (lf 16175145161) (lf 16175145161)) (lf 3441009))) (node (node (node (lf 872488965) (lf 94567328989228) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 9150611967044938924060) (lf 1368103) (lf 1368103)) (node (lf 15839346828) (lf 1117024657037197418) (lf 15839346828) (lf 15839346828)) (node (lf 16712130775) (lf 7453376406470775062560) (lf 16712130775) (lf 16712130775))) (node (node (lf 1433745) (lf 1035937874786959432) (lf 1433745) (lf 1433745)) (node (lf 3154468903) (lf 8264961099116549947444) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769369) (lf 137999447359520) (lf 66526963769369) (lf 66526963769369)) (node (lf 3326223) (lf 13289111622) (lf 3326223) (lf 3326223))) (node (node (lf 118209782210711) (lf 6641602569237720039448) (lf 118209782210711) (lf 118209782210711)) (node (lf 1396180759362191382) (lf 963870382929657910) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 130307766132901) (lf 1130525565817438282) (lf 130307766132901) (lf 130307766132901)) (node (lf 3227975) (lf 130857453862992) (lf 3227975) (lf 3227975))) (node (node (lf 35736342732825) (lf 1035911484293300248) (lf 35736342732825) (lf 35736342732825)) (node (lf 13490495683) (lf 8486511190180933402696) (lf 13490495683) (lf 13490495683)) (node (lf 62129856929895) (lf 1044943974596919308) (lf 62129856929895) (lf 62129856929895)) (lf 3219847))) (node (node (node (lf 73735) (lf 1026919680147488820) (lf 73735) (lf 73735)) (node (lf 15637733541) (lf 7379517379178834346028) (lf 15637733541) (lf 15637733541)) (node (lf 16040714443) (lf 1130485979237498892) (lf 16040714443) (lf 16040714443)) (node (lf 2105595) (lf 111061680865316) (lf 2105595) (lf 2105595))) (node (node (lf 5435957261) (lf 1117010364392734806) (lf 5435957261) (lf 5435957261)) (node (lf 62126769446959) (lf 8412616116499787612212) (lf 62126769446959) (lf 62126769446959)) (node (lf 53332690034775) (lf 16845684774) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162407) (lf 130855172161606) (lf 3162407) (lf 3162407))) (node (node (lf 87971199107208) (lf 810731501850624024) (lf 87971199107208) (lf 87971199107208)) (node (lf 12953559197) (lf 1035927976967716918) (lf 12953559197) (lf 12953559197)) (node (lf 135805726957799) (lf 96766150443016) (lf 135805726957799) (lf 135805726957799)) (lf 3359063)) (node (node (lf 123705863938193) (lf 8264952078723155656732) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 1035945568885227606) (lf 56630687899719) (lf 56630687899719)) (node (lf 131957436235982) (lf 15570485270) (lf 131957436235982) (lf 131957436235982)) (lf 900803497686532120))) (node (node (node (lf 13490069641) (lf 100064618561590) (lf 13490069641) (lf 13490069641)) (node (lf 7181033515) (lf 900814490588217388) (lf 7181033515) (lf 7181033515)) (node (lf 14430134467) (lf 1130494776001740822) (lf 14430134467) (lf 14430134467)) (node (lf 17248821441) (lf 15570616358) (lf 17248821441) (lf 17248821441))) (node (node (lf 1237139) (lf 1026943869403299936) (lf 1237139) (lf 1237139)) (node (lf 11879686289) (lf 1080962874132348980) (lf 11879686289) (lf 11879686289)) (node (lf 6510338129) (lf 1130534359763107882) (lf 6510338129) (lf 6510338129)) (node (lf 3178801) (lf 891820491110137924) (lf 3178801) (lf 3178801))) (node (node (lf 1946378253) (lf 864774698452910104) (lf 1946378253) (lf 1946378253)) (node (lf 175926222913568) (lf 1008911876090445888) (lf 175926222913568) (lf 175926222913568)) (node (lf 128108608659657) (lf 882780299661443080) (lf 128108608659657) (lf 128108608659657)) (lf 3457381)) (node (node (lf 11476967587) (lf 864776896402423836) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 1035951066443415642) (lf 1646665) (lf 1646665)) (node (lf 1153054011731837104) (lf 855777398023864346) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 774704907143184412)))) (node (node (node (node (lf 1597573) (lf 1116978477548142603) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 1035913683048022044) (lf 125905692565667) (lf 125905692565667)) (node (lf 127556839325832) (lf 9150621011627589025888) (lf 127556839325832) (lf 127556839325832)) (node (lf 2023543) (lf 12751994912) (lf 2023543) (lf 2023543))) (node (node (lf 11610988677) (lf 1116998270033264704) (lf 11610988677) (lf 11610988677)) (node (lf 103915460010125) (lf 1026915280154820652) (lf 103915460010125) (lf 103915460010125)) (node (lf 1108007568553951382) (lf 1130512368456482842) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3326217) (lf 12752126000) (lf 3326217) (lf 3326217))) (node (node (lf 1482885) (lf 1117024657037197323) (lf 1482885) (lf 1482885)) (node (lf 169328347856932) (lf 7896107283534492270646) (lf 169328347856932) (lf 169328347856932)) (node (lf 15369789635) (lf 16845881424) (lf 15369789635) (lf 15369789635)) (node (lf 3375425) (lf 127556637032518) (lf 3375425) (lf 3375425))) (node (node (lf 12819112095) (lf 83569997987864) (lf 12819112095) (lf 12819112095)) (node (lf 13624713411) (lf 8412679177889687191624) (lf 13624713411) (lf 13624713411)) (node (lf 1630363545429098570) (lf 1044928581433901068) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3359091))) (node (node (node (lf 4630618117) (lf 819754097288069172) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 1080949679992946716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5436465227) (lf 1130491476527284232) (lf 5436465227) (lf 5436465227)) (node (lf 16577650871) (lf 1044946174962384928) (lf 16577650871) (lf 16577650871))) (node (node (lf 1695883) (lf 1080973871060746312) (lf 1695883) (lf 1695883)) (node (lf 11879702695) (lf 8855256909476329340980) (lf 11879702695) (lf 11879702695)) (node (lf 6376087627) (lf 1130494776941264932) (lf 6376087627) (lf 6376087627)) (node (lf 3293463) (lf 14899724382) (lf 3293463) (lf 3293463))) (node (node (lf 7896026205551489900678) (lf 7895981166252251250712) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 135802505322663) (lf 100062672404534) (lf 135802505322663) (lf 135802505322663)) (node (lf 1044961022799544484) (lf 16846225488) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3457353)) (node (node (lf 53330676293657) (lf 9150666008041444212760) (lf 53330676293657) (lf 53330676293657)) (node (lf 15369543875) (lf 8486529204579442917448) (lf 15369543875) (lf 15369543875)) (node (lf 62129856897103) (lf 693636811892932630) (lf 62129856897103) (lf 62129856897103)) (lf 3408255))) (node (node (node (lf 1122439) (lf 1035926877187244043) (lf 1122439) (lf 1122439)) (node (lf 11879620745) (lf 819749697295401004) (lf 11879620745) (lf 11879620745)) (node (lf 62127843434569) (lf 1130494775330652172) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105533) (lf 7453376408669798318116) (lf 2105533) (lf 2105533))) (node (node (lf 3288604689) (lf 125353654517850) (lf 3288604689) (lf 3288604689)) (node (lf 11215908654132681342992) (lf 9150485879449511854132) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376054815) (lf 137999850012710) (lf 6376054815) (lf 6376054815)) (node (lf 3309863) (lf 15570911306) (lf 3309863) (lf 3309863))) (node (node (lf 50029725442067) (lf 810731502924365848) (lf 50029725442067) (lf 50029725442067)) (node (lf 864795044384964764) (lf 8412616123096857378880) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 128108608413863) (lf 111059801817096) (lf 128108608413863) (lf 128108608413863)) (lf 3227993)) (node (node (lf 123708011454609) (lf 8855247889082935050268) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 8412724221582542372950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080995317645164718) (lf 882787996242837526) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1008889888475185176))) (node (node (node (lf 221195) (lf 1035927978913873974) (lf 221195) (lf 221195)) (node (lf 95669055742090) (lf 8265105209906579554348) (lf 95669055742090) (lf 95669055742090)) (node (lf 1761367) (lf 138001461198870) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 1044942876830105638) (lf 3195139) (lf 3195139))) (node (node (lf 10403111059) (lf 1080987064931844192) (lf 10403111059) (lf 10403111059)) (node (lf 16174817457) (lf 1008905279691817012) (lf 16174817457) (lf 16174817457)) (node (lf 53332689952801) (lf 1130514568956166192) (lf 53332689952801) (lf 53332689952801)) (node (lf 3375413) (lf 999907981678854214) (lf 3375413) (lf 3375413))) (node (node (lf 88521223397517) (lf 900803494398197784) (lf 88521223397517) (lf 88521223397517)) (node (lf 141300197744817) (lf 1080969471202115648) (lf 141300197744817) (lf 141300197744817)) (node (lf 16175145191) (lf 8781559980984648679432) (lf 16175145191) (lf 16175145191)) (lf 3424615)) (node (node (lf 12013854883) (lf 8855301932278463594524) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852103) (lf 1035953265466703962) (lf 48933703852103) (lf 48933703852103)) (node (lf 974899) (lf 8781415875692177211418) (lf 974899) (lf 974899)) (lf 864776894657298443))))))
set_option maxRecDepth 524288 in
private def p32457 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1854304834707220d9a835c54b07bd412e02d823b201a07b467282c7050534fe0ec84ec999b125c2784ca79a2e0b2c653903120e2412c0c6836b06de0cf41258cf906e20ae40408c650512063432c86570bee41d42f28c871a7e065412b8ca3199a05b40b8906aa0eb2a9c2e38aaaa097345c8388ca72062403c16580632096067c1b5836f067a092c67c8c6506e20a24005843d088a114483a80cd03be13b469e5075906e171c419504b8596196c32b839106ce0dac197833d035a069467c808118fa412c12e8d148017020414480d5001541ce7c78d2ca0e3329c818900f19cd41be07880f32042325a836c069000a049a172c2e5015d41ae06a803d20d3023c16f904f8d4641263db86f8994f413c16580852092345c32d8657194e06340d681a9034a067c1c88367065e095463e8cf920ba412a833c7a70d75417e2438c7ca0b71aec828c7a70d61412e6238059056a036c6578c9b20a2051407986b30aba049a653c2cb2096413c042904900c6345c32d865706d60dbc066837107220cf481c8fff050a329a172c6b505ca416634486fc994f196432b905f20b2416c83284550bee329c0ca8c87190a17942ce81631819329e12b8ca6a0cb418c652819918e1418e0ca81971915417e82f8cf8a0c300241ef505fa0ba10f400580db04aa095c62a400b856a0b7c80386f70016016402e867d18f2320c3718f8f04f21674642505d80fe020464b505781c6036c62743bd877a14ea827c2cb010a41240318d170cb6195c827836b06de0dc419e904b0722033481c905719ce31f467c8c9b0572065403f843d00b2401c0718d0ea0b732640ca8c7aa0b3325c0ca8c78a0af33e482b8cc49fff02140c18ffea0af0a1c67350558f6a1ae2827ccc5209e33e2811c0592045400e05790030d29413e68b82cb010a4124673819f035206b40c68287209e037c0718cb6a0a7121c096504f8572020482786f70cfa1ab4828cc7d1a26016422880aea09f0ae417185e51a1d41361b3836f033e0e42825c65b0cae02d40738ff2a09307f414150478a8a0f8a822cf8705bd410e24d813aa0830acc02d80af200e1ac41b8868506ce1b6c197823aa07f0dc41978366a07b0654093503b85960d1a81cc17f02d940de16f8f87047540d63da86d6a0671edc36350318cb6196415482ad01120b1c817c1f7050540b63da8732a0571edc3575029833e409e160837d06d5135e079805909ad3fd632d86571fe940960e080af20061b320b6c08702d93fe630a860900c2018c1a38ff8a04703cc05784d78d5a1abc358867d0d021a1436686c70d76070c0b384d7025140860d28feaa03f03dc09c501d8d7a1e4436e501b824e01a480cc6b90f6a1a52807c089201d3dc60458f70a02f1a2436f501583b2143a809c7bf0f0b1ee43c250118dbe02bc34486b4a01f0b1c13f500b810e402a806c1f30475402e07f816ea013164429d500785be401605786f720071ed4356500184c20e427ffc04b01453ff622684491ff734c47c78d389ff30304061836e9fef02d405b836e8f331f0c2f4868f8d1e1e627fac0b701da3fce1c8836a9f9b18847e686669fe30f2429d4fef878a11f27f6c22b1f193fae043816e9fd311642784f4d8c423d327f3c4590a110da6310864686cf0da406383669fcb0b3c2f080c906d53f8e32c86570e1f0bfc2fd46918d221c3a7d9cfb30e2107fe0ff82010c393f862c0864c9fbf3eec7e6cfcd0f753f7609983469fb7026421d4fd98c4619127ebc6210cd13ea67d487109fab0c2c7e9c6491fa30c847e7c7ab0e031ee4380468d8f5a1a3439183729f9b1a4c3d486489f6f06b47db836a9f970f0423e4fc98c723eaa7e3c66d1f8b16543274fa78cda3e9a7e1c6210c913f062cc86529f7f3ddc0194fbd8d261c7a7ddc62d0cd13ee60df83748e131ef43844fb7819613ba381c70306ea1a343914fb58f763ece3de86fe9f630c241904faf80f2107a7d6c12506693eae33886508f471e8c3034fa98f7a1ea27d3c57b0c99164e2c9864c9f4b07642884fa38d1a1c3419a47578f7a1d5a7d0cf9f0c391b2e36583038f5e1c0a179c30305e603327cfc02d005e149a7cec6111eb109ee163827a9f370b1413e4f998b5e0f242194f978cde193233dc3b5002a1cac3da867a9f2b19942f38f938f761ef43c94f918c5a0cca7c7c08b08a60e942164f8d86a60cb27c5c14f01ee04827c4c66f0ca93e1e36b8f858f6a1bda7c1c4590356125c2744f8186aa198a7bfc0b90192078a6bdc3ff1af53df603283ef0c760fb27bdc05f01d6055403d455d8f221af22aac3ef0aaa157430e4f79817e03140194f7783f207ec30e449d8c761274032845307dd3dd6032845307d93dce0458c531ee311542164f6f81d606740a981e09edb11740664f6b8c16185c24f4f69834213a27b3c6710ca907ae31a865283cb07ac05a81e49ecb03bc1824f638e663d863da874a8947128c306849c89d731342648c5289cf13ac06484e6846711dc23c861b065a0886119822100653d7e31384b70c913d761ae86629eb7184c7acc3570cc53d5e323852f1eab1eac3b9c7b90ee53d4e3098f518b66198a7a7c61b0c1a092c1a34f4d8c8e199c7a5c7a91e931ef43dd4f478c4a12c4324416b8cde1942083c10702d53d1631386489e8711cc23a80329e8317fc18f4f3f85b217aa79ec30d0695) (ReplayFast.packedGroup 6 0x1e3c0d480a519f2329c2a4859d18de338c51d8cdb0a8e1674263865b0cb241e41048287054a2a3a2a4cd170f1e16740d4900b20ba029467c854919e234ec14384c720f1421e356908182c602ba349c6930f7619a283cc6590cae16f460685f30b2a162c6078c010a5e3f5c828cf490ee13fce6958a3b1a7934ee0f9805b0b3a0ad413c86e30dca19f434086f70db24034197836706e216f41704cf1814a345c3c7859d18df196432b84c90b7a17dc6064c6d875e11f23c7c1a9201641740528d1719f20ad46538cd3192e016c2a58ceb1f1e28ec6378ced19e6112c0cb84c9015e1ab435786b10cfa1a0434286f70e861b6c3c7823b065e0d9c1b885bd05cd1e3e2a58ceb1f1e33b4225878e85b7013405140a58352402c68b8cf9056a329c0528f8f14760b6c2e88cd319e6325c6768451035228ec67984c9032e020c02d8c6d015e31be0718cee98db020c02d86af0d621a0434287430db608f43c7c0130849174604482c704fe0a0c843821904d2104c81881a900c2196c32c865700860394131807b054a054c1638ff285b706a40528a3b2016345c67c82b5194e0b6c2e8859d18b232543c78ce298b3020402d81f320ee09e436c88e58f6e1b923c7cd17194e33e405281a905b617442ce844b04e6020415a865b0cb218443048197099223946038a8f0ad20a941319057015e1ac43428cd70db641da2e8c081035228ec7c7900b1942337469b819703e6114462c904085b7020451d8f8f20160ad42e885e505b61e3c6508cdd1a6e065c02d907708a2404262dd0510db51e3e2ce8d3d0f1e016c63688e48f1f112c69e80810f1e1a1436d907719bd244e0ec83908f1f1ac405781971945174651d900b056a316c225859d0ba21e3c34286db1226338c48bc05b20ed244e32c8657122e17cc2bf891318de301a48bc917181a31be83b8c6d8992325262dc08114763e3c80582b51942337469b805b20ee11440cb86db0d0a1ac40578c5981c634ca51dc459199902960d4900b1a2e33e465386590cae1844304857119e2029462c85f71475316615a85e505b609d4603808120fa337c6958ca320ee113c84a86da947709d461840a599e2329c83e86090c2215c40d4900b1a2e33e415a86590cae029464a90770dae19f437b85f71946038c2f29080814b19646788c59014a0204653907d0c1218442b88d1719f20ad432b85f71476179466f81f320ee1b6434086e50b7209e251dc0a11475316665386090c2215c468b86590cae316a052ccf1194e41f430486110ae206a48058d1719f20ad432c8657206202946368c590512316e2fb909a98b3020462f8c5918b641dc06f818f2021029667c8d17212e0294636c445089e34aa052d03119e20204653907d0c1218442b881a92016345c67c82b5014a02dc05c836b20f2077c14484ed18dd02968188cf1014a329c30486110ae206a48058cf91a2e196432b85f71a76426c1448c6918da10048458c3898df020462f8c5918de424483b5079856a2a3455285b920f133c6653907d1a2e33e415a8cf1210e334c6758c43089e036c8448c61213e4272850c18f02e602bc04886ad0f6a1a82844ccf1194e421c6218ceb2112427e2008ceea10f0224163827f210e40c2678c0a50352018432d865719e20224163827f05060dac818801d01ca01ec0a98390a133021402180a2947730240b08a3aa1170184022815100f533c668b8ceb014a329c30486110ae233e432c86570bee33bc2f28bc907fe33c2052cca720fa182430885710352402c68b8cf9056a196432b80a52062403c82e909918c233ac06a844f0bee33bc2f28c09211641e284ec03720c201b411e8695002619f439983dea13306a480580a507ee329c68b909919f1426e55285b9154d426669d909781c6035463640a587ee329c0d4900b19f2345c052908920ae34ea84ac68502c6423a849c73d0d1702bc34586b6a0c31b5c36f867d0d121a5439d9060a113329c843907d0c1218442b881a92016345c8448cf8a1231b6c0cb8685211f1ac405750898cb2195c2fb9082a10f0214163827f0536099a841d057056a417464b8ceb19de310c22785e51812058c05786ad0d6219f434286950e6e4186830806c814b329c0d4900b1a2e33e40529083210e4222846c7a70e6d422e1638ce6a0f306a4805836b06de0dc419782e70dee19f435686d7015e090483c5089810a09a467382c7053609fa843c613210b105423e508387ee34ea83fc6df0eda1cea69dc08120fa18243088571056a196432b85f71a7641fc83b86d70db619f434286f70d6242042f28d2b194634f42278197015d4206618827505c541fe04082b519be325467184450bca065c61880af04ea1ad482c82e2a0fb016c02e8cda9a77020415a8d3b088a17946188c0904ea0b8c37b867d0d5a1b5c057907720f3058c64a4d3b99be34ac83b844f20f90296072808507ee329c0d48d1719f20ad405280a701c634ec83c8cdf1a5641dc83ec6df0d121cec1ef83e1073611fc699907b88aa13c283cc1a900c233bc66f8d2b058e0dbc066832f08aa090469986df07361a2439d83de9a77038c0528085056a41e469e8d3b19de337c163823d03da0a0a83ccd13014a0ad469d8cd720ef07cc11e4d3b81c6029c05286df0d121cec68583f707c2120469d4d038902340a83ac59d099210a2838c65b0cae)) (q (ReplayFast.packedGroup 6 0x1b74866814501b2015c09386b90f6a1a5435e8c63006e01a236ec14501b20acc00746bd80ae05140c681270d7a1e4436e86b90f6a1a5406c80c9018e434400780690576001c01c8cd1047f08fc869c5450bc133de0b9808e99a333dc14b8cd0a1a305140c680d9219f0adc00750cd80ae05140c690cd024e1ae43da86950d7a1e4436e814501b2063406480c700ae003c03482b3056e0aec0038039198608fc85f85450bc233da866c14501b241b40c680c7001e0acc15b8c99217e325a865c145195d43261588cfaa18f036406e8cb6a18b15942f04ffd88a211347fe85e10aca1afc69750478192031c06080bb1a3a3e3c2168d1b00620e4c243904704a141b60ac8ff4991b1afc646501b89fe11a235fc0c9018e156c2f0400f80ae1a743b686df0476003c003901a8d3b015c34e86bf20d932f62288ffc98b7316c1204cbb997617bc65e4c57a17e315a861c449089a32147c78c82a0df1124221844d20dd40be16090568dd71db43754cc399863394044902e852f07dc14b472f8f4e1cba860c1f705511cf638e873ca17f021414c827ea17b1abc05750bb815e3d867b08462a17302bc2348f619ec21ab285bc2c30be10b1604482c498cb05c40b9829d18c90a5e0448297050142d633e86a4824f03cc09350b3834a42c6160836aa15f1efc389c7b90e2542b602b80d90322070409390aba0ce1b3a374c7910dd142a607c8fea85b71bac3b686a8853b0214074829d05b5429e0ee8510a14b1eb4391468b8d161d52162c1fd058a0a0a851c4dd1a451eb63d787aca13f1ad4057509d993a3ffc63f509ba05240c27dec30b06413e161418ce88dc71b8c7c282de8e230dcc7de8710a133094c1a150979f9e0c7a84ac5e30bb142460d483469feb3fd468450898b7a30b283ec62b09b619a283bc30b063d41be7e88d1ca0cb34742258d26a0a7021c8295057834a0dba829c28104fe00b40638feaa09b07b41405039833640e2820c5151ead402e660839082df03e40b74fff8346402a7fad04119353f8e16782c1001533be186834c9983039c7ff47bb8f7a1eec7eb4ca386160d3438887bd0f52191a3a3c0b501d63fd2275c4eb18790b8632b865908ba17ec2ee40a785a6196c32b800b059e413480782e105a6002c16786150c12195c32c832f068e06a41b58371014e116c37ec5e10bba15642fd40a7a01641743a9907d0dfa029c0718cef18ea115c22e8cdf194634f46998d2b201a0e6c26486df0eda1d1c2124c758c2218242f085dd0afe15b23a9c2b10566334a37ed07d20160b7c37d87a70db61bf43a9900d19ad1d4e83e8cd3047607bc67a826319811bf616f86fb0f4e1b6c34c907d20ba1bf4806823b188633ac003909f00d91bf616f86fd0eda1d4c83e8c9519b6310463a85e30bba10f422e9007032e338a63accdf088210043c78469032e13cc671845d09d90b86169800b059e196c32b907706e20e440cf836f065e092c19e85d90bc2178c7f1845b08ba095c12e905705c20ba437d87a70d061aec66782b118e9333e02c8cf319d641bc0cc905298eb016416785e108ba116c22b808105ca41940cc90211a5a314c6678d3701e207c401c839b00290b8682b8c7905620b846438c830df631d461d840100ba1e9c01c869900d941de1b3824b1fc941c60729098a08303e481042e58bb217842f1843d05c940ae185908898df31bc638818f18e51b9613c80af20561b9269fc7b50dc5322604482c704fe0a0c14281ed20811a2662d900c8d0b1e9c36d46818d9e19f63d38698814b0164057905b0259002e6538d1719f20294005868519ba3e3c66d844f18ee016434082b50c2a18241a3907106ce067c2a3837101960b1c69f8cd3010202bc3568cdf0cfa179437b82e68d0b029468b8cf9056a329c02d90710a8e02f406582c721223e3c216802f07260e7c81086851906320463c844f0a9641dc36f86890e760f7c1fd8c888d0b41747c7805b056a339c6858c9b03e6113c2a58195047a1b6c34286b11a1e038c057509180163432844c31f1f660d32843c7bd0e2134d62018d34a0f30e7c21d504980fa0a34049500581920dba7e8cf8f1a5530fe06f80db187d34ee18f8c919f9e191a637c191032a32422a4c6e520920b8a005c0a518fa329c05290710a8e032c0cf86090c2a0d1c1b3800b032a066464d8d3b1a25002e65380a520e2151c16386090c2a0d1c1b38371033e345c2258cf919ce002c63290391936345c65380a520e2151c1638ce70b3a1524225808319f20ad432c86570bee343c07185e518dd3dee0228f7a9a7f06540cc8c9519c634ee69f816c99e30c2c2e8cfd10c8d151e30a8609033e0d1c1b740a5994e345c05285470ba2342c2a58cd6999333742a58d288a8f151c2a44ca58f6e1a8a3c7d00505c51a060718cde8a93329c66b45479a2e329c0d4900b014a151c2a4878f20ba1a047c78d0c8d03345c2a581f300b633e415a8ca5199209e437186e50cfa1a0437b86d9201a0cbc1b3837105c217946954cc98b8e345a652cd170a9634bc67c82b50cb2195c1438cc904c617dc6959057088a17942e38c6f80b6303484381630cfa02bc37b86b105ce1a141b886db06ce0cbc8064549992a32842a58f8f193d151e3c781a9201602946538d170cb2195c2ce8547192a152c64f8a3b194a16f42fb8c0d09b2142461045479a2e) (ReplayFast.packedGroup 6 0xaec0af46a3806e0e6c04886a50d461e9c3db87370e9a1af286fc063057e0332665c6110c12332a86ec6570cb211148668ffaa1b7101c23150c3811610b41cf80250cb20afc86180cca18b0b3486250d980de156e34081c685c3156c1704d2f857e43142ee85ef1a5d435e02b9002a1ab179423250d180ae002403650cd859a17742f0855b0bf5332e16185dd0bc217bc2b646bd80ae10041ee86bd08c5317603f8057015e1ac43d38737001e0e6c62e90cd019613c423f8ccb07b9433604486ad0f6a1a5402b828303ee32fc01c806d1997100c6704c5d8736022402b80af0d621e9c39b800f0a960f8c23f84f101960a0c0f68c7282bf022403f8057015e433c00782bd052e42fc13f8283050a008c0f6815f18ba31a632b845909da0334077851098bb1ab43da86a100fe42e4634415f80fe015c05786af0f6e19fc35687b50d42317401c8ccb19ba317c1cd815e9997015c8664c5d8d5e1edc33f86ad0f6a1a8403f8057199631741cd803702bf057c04746fd8cae196416486fca19f130468950cd8a9631ca85fc2bd217d057e0af8014996f40a465b50c7865e0dba861c0e90875411e823842ca17300dc04950ad80ae403284ec2e71f0e4032839c43f00ae0e6c839507580ae41ce20083de8daf403436b906120d71ed42a286f720d61762837cff905e541ae2f182e6a08f0094066501181120b24141803108ae10b2801c54518e532760578039193934ae8628d2a801f400c0cf800f01ba347a801d0c7001d3ff61628ce69fa33e3c68e8d378b3a10a2693c6b7015d346668882b91a3643146934d11858a33a2683cce90572349a640c42d19020e7c68c4cc5815e327635687b50d2a01b235ac057028a04a2007c00f0d6a326612d8d14991f121c6424c8d8b3a10aa640c6ad0f6a1a5402b803b07fa01b235fc4ff21711ae633e874e8d6b33e400780c9018e195c32c86b50bba1afc2fd46b5801e0b146538c810d6a41b402b82c520ba063435c8cb1193a349c6748d23033a41bc63f80af01e61abc3db874320ea063483780af0d621e9c39b8d1d208e3e3c1978d1b090e0292645c5b91a2d1ad600780c9018e1ad42ee8c83994e342263bc14521591ad600782c50cae196435a8c83194e17cc6408c770bc6003c1628c8b00ae00e403486990f4e1bec171828719d1322e6638257001d321e35680ae98ef31dc0d58d129907003c35f8d1498ef051463e46b5801e03240638ffd0bc641b400782c520ba063402b86570cb21ad465385f319020b1412b8c768d6b1ad46844c81a19233a263bc78f19d20a1c66346b5801e06a40d782c50cb6195c1c88367065e1ad41588ce68d6b41b400782c520ba063402b80af0d621e9c35d8c8d028a049c64d400f8d6a06a40078cd8847f341c2ac8cfc801f31dc06480c7047e17842a286b5033a06a4688800f031a015c84e8cb11932348c03f80d920de31ca63bc0c9018e08fc2ee86b5035202ec64082b3056e33a463b8cfa99031ad40d48cd898ef0be413f423f8d6a06a411f8c719a4e0aec66c423f8d6a06a411f8d2698af0bfc1c6423f8d6a06a4688823f1a451b1e8398d36847f315c35a81a9047e1b1c6388cd918ee06a464c4c7788a2063402b807f015e1ab43da86f7035231cc06380bb19d233ec13f82850b7a0b8a638c6b5035241b464e46c78d6a06a483686c7193908fe7fa86b5033a06a4658845118ae063402b807f015e1b1c35687b50d421ad40d4807f018e02ec674827f217e0a1411f8c668d8f315c05d80c90d6a06a40ce8451031a015c03f80af0d5e1edc363874318e210b41c98f8f0d621e9c39b8c77195632dc659840120d531de35a819d035211440c6805700fe02bc35787b70d8e1d0c6388f8f0d5a1ed43a58d1f1a3613fc200846298e301fc228818d19623474264859d1fa1315e35a819d218d1ad6688800f20da063406380bb00ae31c463b8c8b00fe331486186b518f20a0c0188c81191e0aec6418c7301b6034462b8c7a9907032406086090c2615142a58c83093e0fd2640c00f20da31c46888c8b0176032406386b518f231dc13f90c3198a01fc0c680570bc217742a28c8118e60acc17c8c7a98e7404411e46b5801e344464590c318ee33148368c7100fe063406480c700ae0adc6398c8f0bc2151411e86df0eda1ad40578c8181ba321a639c00f18ee0adc6888c8b218641b4638807f031a031c02b8c81190a13242ce8c7f0a8e31cc06c80af0d5e1edc36387431fa310ac008817502cd320606480bb00ae3e3c2168c8307260e7c2a58c8100760ff41ef8f858e661ed439583b49a23003c0d58c7c998b031c05d81ed03e60a0c63c4c6598ca0902007c00f1a1131967c382e6801f031c091800f0a8e32ba3d0c5b500151ae60d081ad1961135e3dc87a10c0d003e6848cd70cae003c19783670cb606bc1c881ad028a0364836818d00ae326c68980f309ae331434e86950f6a1ae409484831a21135e8368c9b00fe051406c818d00ae0a5c6328ce709ae0adc0578443089211347e88d0c8d3b015c34e4cf7a00601ba668c51109cd326606380bb03da07cc7c24c9381b2318e02b806e8d7b11fc27984e68d3b00e4034423f806e33da007c14501b241b40c686dd0d7a32640078c93052e433c64b400f828a0364836818d0192031c02b81ef001e1a7415d876d19521b7c11f46bd831a))) (q (q (ReplayFast.packedGroup 6 0xe6c2124c6997b2171c1f047a1832e348a363cffd05c11ade32b81af09fe143c5fc827719d1112635887a70e6e41cc68e42e1801e185430486b705820dbc1a382e1087a1b1c3d08ccb147611223d0cd17197a113c7f946c7887a110467b86c685c3343c17086b70582003c1b5902902be195c67b850f0f4232ac67184ff17f2237483785dd19162fea3d0d0290f420b04007836b195e345c17f85dc85c3343c05f86b70582003c7fc902918ea0b840c787a118d232ca170cc750d6e0b8468b80bf19ae0b040078ff9195e31a46854caf995e003c160836f065e40a432b850f1972344a657d029195d32e603f80570576057c27f8bf90b8e316a63ac6b7205231d40c78cae98eb0b8468b8cd7001e1adc160836f065e01fc02b82bb0a96316a170c2e11a1d316e62d80ae85c31adc814845d0f42116c1708d0a8f43065c0c78cb885c3335c22e82e11a251cee15b900c85c31adc22b80bf0582003c1b5807f0e760adc3d08d0d07360b8483947a18a8a17642f782fb04fe33d2170c15f00fe0b8239dc401001e0b041b7832f00ae02bc35686b10f6a1e9c3a587370db61cec83a801304851cee2da9029058215142ec8cbb0bc6406a35bc6b71a3d112621e8ccb1f1e34f42248d328d6f1e8439d843d0882111421f86b71ff51cee66c87a102be01fc0078057199213c427686b708fe13cc6388d170e76184430483d1080231d42a585710e66301c3da85b90e9611a2664c15f00fe116422e84551a36345c68e854b07360b848394cb78f6e1d0a63ac057080232da3d0c15f00fe015c63a8cc90d8e348c66c8d1b032e01947c78d1d0f4231c405786ad0d5e1ed43db86950e8610941c9801321a20fdc68047a185861e842ee46c7888610fc3634d01a0060fba670c057015e1ab43da869500da001c6394cdf81de078a664cc7502be01fc02b80bf019610f46918d1b032e3e3c22d8d1d18e2345c05786ad0d5e1ed43db86a10e8610940048cc91a6e33a2664d0bf04fe319c142809298eb057c03f80570c2218241e88441080231d46658c710ae2348c66c8d17032e152c0578c070d5a1ac42dc87b50f4e1d2c39b846909b632de1e883dd07c20e4c1cd842d199234e263ac40108820f440af807f00ae18443048d2319b2065c63a8d1718e215c42a580af180e1ab435885b90f6a1e9c3a5873708d2136c1f04c75819611040af807f08ae34741cd82e120e615142ec87a18bde3492170c7350f6e1d0c212423f89e6118a0afc15f02cb036406d80dd1a3e32dc680415fa19e057c0b2823f19c20b2c65382e10bc108fe11f90cf001e057c63a84ec82cb337c0b287a102ca433c007815f19ed059666f85b502ca346c6908f8f20c9337e11f8165219e003c0af84ed1a2e31d46708cdf1a020acc6324ce1847e347a63ac6571a6a144211fc16502be08fc7b18d17088a33846538cfb056a31d2670c15f219e003c276823f0cae0afc670815f02ca08fc7b18d17088a346463a4f63a18a342a11fd0cf001e057c11f8d17088a348467b800a9a4331c463a4cf789da195c670d0290a2131d60b290cf001e057c278847f00fe015c39dcd1b147631fc69080f3032a0524157c0af20b604a211fc16502be433c32b86590d6e1cec15785dd0bc217ec2ac823f0566336a39dd0cf02be1adc0b28c651a361cec7c7843f1a39319600780570cae1964167836b06de17742f08371065e178c2fd85450ab208fc6328cda8e770594867800f00fe015c68d8a3b18fe34840ca8149081633da35bc00f0cb2332c16180651f1e31a4042843682cb057c0b286b70e7631746538d1e98bb195c32c90cc8e771adc0b2873b0016347a39dc6b707a2057c63a82cf1a3d1ade0b290cf001e057c27684f309e211fc03f80570882100439d82c50eda345c6538ce919f60ae42f284690eaa1c7435b90808edb0b34670473b880211040b290cf001e057c27684f309e211fc03f80570dbe345c62f816318ba02ba36fc4010882015c67082af059e0b246748cd903e61b7c1ee8393073610b468e46df8e661cec3da876d0e961b7c234823d0bc615142eb416599320592637c159031e31bc6588f61867a0dba670c4410bba17842f18c778a8a31da0b2c3d102be433c03f80571996345c22781651ec2338439b87a70d6202bc0c78d35196e32c269ad0291a3d338622783d1001e13c423f805719c20e4c1cd842d199234d41f0442d811610b27b0c2bb19bd3386227800f09e211fc02b83dd07c6100c2a58ce082cb015c0af90cf001e13b427983d11996345c2008c5d089e01fc0b24c7787c23d8c2344c5d889e3d8235ec74b08c505960b180af0576335a0afd0cf08b2342c68790cf08ba11540b2815f194e131c68e416582be433c22a80cb001e05840b284c71a3a0dbc1b59029065e0cf41b88cb518ee32120afd0cf08ba345c0af82b908aa10f4065807f001e015c0b180af0d621e9c39b86db19ae07cc2a590730486431c68e415fa19e11740af86bd058a329c67446bda19e117432b865902be17dc2008d1708aa116421e80cb017e056430886090ae21af413f828502c6317c03f805718ba33fc2f2878e98bf0ad415d8cd48d7b015c0338ce519a6152c841415f9ffa433c21e807f02c6058435e86a302be42fc673415fa19e117468b8455087a31840af8c5e8d7b433c22e8d1708aa10f46768cdd02bf) (ReplayFast.packedGroup 6 0x196405485f700de057c007815b05c2065417487a085c302a4638812d024e195c32c85f700de057c03f80571a2e336417285e505c202242a2878f18e60a148264449825a049c32b8659015217dc037815f08921a2616282e59a2e346c67485e51f1e0b92224c12d024e195c32c80a90bee01bc0af815b08b21e840af806f0152049c32b86590bee04b40ad8f8f18e2032c05f807f00ae345c68e85e5181a1e3c2ce828504fe33a20adc6110c1234c42b882e0815301bc09380a902b631d462e415b824e056c2248c650ea60acc37e8cda8893003c167836f065e01fc02b845d08b6336c69682b3032e3224057868919d5056e67e845b0dfa431463286a319c902a6037812702b602a462e415b80de003c054815b032a1e8468d82e9999a31fa0adc06f025a02a4093815f00fe015c68d8cd91f1e1bf41598d1d19d202bc0f986af21ae1edc2eb87430bc61e3c13a84288153116c68d406f824e057c30886090cae19641e8806f0bee02a46538d170ae20b842158cd50a9616e460340a9824e195c32c806f0bee02a4200815f001e015c67d815b0f42345c27884ed0bca0b8423f84f318ed056e03782e9058a341c093815b19f50ba609386570cb201bc2fb83d102be184430485711a2e33ec170c5e5085501be0548401024e057c32b86590b6a01bc16785dd0bc217ec2be857b1e9a2eca037c12701523174007806f0f4213c4276847f09e61b7a037c0a90802049c03f800f00ae0b8486480af0d5a1ac43da87a70d2a1cdc36d8cd919c24034036806f0a8a0cbc00481430bc20f74061847f024a04fc63f42e1825a0b841598cd885c302a403f8057015e33a480882c921a61122096c12719f502a6093815f0cae196405482c5025a329c2fb8cfb05c21e8468b8ce908aa1794172cd1d0b3a3032170c12701520b140968ca719f6341c0adc40100fe015c05786ad0f6a1d2c86a8d16825b02a4065800f08ba04b43d08f6120c504b622b845d01520b14065840107a2049c0af800f00ae1824309815b06d60dbc1b8832f067a1294170812d05620ba413b8bd8825b1004093807f00ae02bc35887a70e6e1aec09682e91a260b9464742e99a0a121c63d42e187a233cc6768c790736333c24386c10e7a0f720adc45701961004093807f00ae056c68880a988020f44093815f0c22182432b8659015217dc2b882e11a2e10ac2f282e919f510ae60685c718110ba602b8cd50d6e152c83042e198be345a054c0cb0802049c007805708ba0b8405481970f42338c682836b06de0dc419782e90dae33ca174c0cb017e0a0c13f81ed050a40da170c45d0196049c03f800f00ae0b841b7832f05d2338c68282b3015e1a2436342e9824e0ba4139842b0ea61a8e15b8cd488570ba400780cb05c20dbc197836b06e2115c093807f00ae02bc35887a70db633e417290ad19b90b9603f8057015e1ac43d387370d5e1edc3a1815f073641cc215854504ea0b92174c0cb001e0b841b5837108ae02fc200812700fe015c351828304fe07dc14286c70eda0acc66e8cbf007201b434a86990f6a1e9c39986fb20e60ba42a290948edb032c093805719fe330c1cd803900da1a543da87331a060f72363c0cb017e1004007836b06e21a8c13f828500ae02bc35887a70db6401c35bc00f01960dbc19780bf20963352351c05719ca334c15980af19c241ac35642e1819602fc200812700fe015c1708ce9050607dc66c8cfb198e0acc64e42e188ae032c200812700fe015c0add0c9015e1ab422487b50a8a1d2c2ec85e308c9049e00782e1057e049c21e815b0d6e34ac68b844b0d451ade0ad843d088e1a8e8618d3282b710f42208445087e3fec86290c31a51049e68782e1057e018c03f800f18d2049c0ca8c6f205203bc3d08c7f019a13c424b80850116346c6338d1d02b61a8a093c6b70d8e0b8400782bf06de0cf4197836b205231a4162815f024e345c2ee906f05f623ac13a882a8d6f01fc02b8c6905c20afc35b8d19015e1abc3db8743058a057c6458c691a5e0b8235bcc6905c20b140af807f001e015c35b876d1a0e02bc35787b70e8633a468b8c8d218634723b6c2e11a461004007805709e213b423f84f30ed91ade63482e1058a057c03f80570d6e341c05786af0f6e1d0c6748d17191a34740458c808d6f100463482e1057e0b14031815f00fe003c02b86590bba178c35b8cb101de033463ec085011610da35bc4d50d6e1afa634c2e1057e0b140078d0920520dbc637832f067a31a463a8d17024f01fc02b8ce7057202bc35887a70d7631f4865812698eb116c6854c699a120b8400782bf06de0cf4197836b06e240a463782c502be01fc02b840118ea345c6348d1308aa1b1c15c80af0d5a1abc35887b50f6e1e9c36687430e6e1aec096847f09ce13cc6468cb5190a05140e34c8d87363232096c3dd00220e6c0968c8498d310041e8815f00fe015c304861309aa32ac25282b9015e1ac43d3873720be31a263ac45d1a26184c68482e1001e0afc1b7833d0c120f4422e84a52052195c2878c6f058a057c03f8057195631d4057827717f2136c5ec4c7588ae3424170800f057e0dbc19e902918de015c35887a70d7631d465a8c85028a03cc243812898eb1abc3db874302be01fc63a4cab8c2618241e884a50cae143c6568c7909fe121c5e94c8b99d2346c7e88d1698eb)) (q (ReplayFast.packedGroup 6 0x1d2c13c81c1050e0b642328e60990307041b883668dc70e741c340a5865e029200ac6e3002a39bc06d81f3056236a414482790dd61aa43c84c7f80d200dc6d44c7b83e640d4634c23b065e0d92371ce23002a036c73781f301023ae40cf80e718d2050c6608183050a07841b886e298f33ddc11a4c778cfa01b2638c39d07dd31a606d81f30562330414282790dce19f46318edb18cf102c76c46c58a7209ba00ace6f1d7200547118c7103e6016c15880810d8a351c144878904f215242a286e711ca178c342823b065e1cdc6a58195217a10f42df8d7f18a30b3c2ef46c598d20ac43628da918a2395a00ace2318ce00546af8eb91cde31a40cf8c77050e395a63bc0e7028607cc04086e306e2060c0f04c75872a0f7a638c0d51b51005600a8c6781c63b6200ace6f1d7231c400a8e2287b706a4153c0f7027100560f9805b056202041538d4705121e2413c85450dce1bac833868504760cbc39b8d4b032a03cc094909f08fe0f6c21e8d79070e0e4c1ce8015007e35ca153c19f18d205547bd80eb03e60ac415182a70d8a0dc43c4827903c21b9c0b88685047618c463385910b3236a44a2894d05b64102633c6c50562398c16d8db8854f020463386e305123652151c2a70cc20a8a638ce6f1d7231c47114c7381fa3f2a638c1f30102067c0738cc103060a14371837103c205546af45498562152413c4c6f859e0daa0c3c187014531a61318ede989b1cec80e8c4c8d6f19f4631438f81e605140c786950d6e0e3c0b342db807a07c404782db04f1319e040828703e21b8a628c03d03e209e437586a918a13196393837498bf0e8c1d0861c93770a844dd894905b225da62ec1970e8126ee2d589ba98b701a480c8c4c98b31c2437f4c558cda1952629c2b30f6f035401e828d0f6d31460bb808e989f1a5c65280908f7b04ec1a4c63f06850d061a0860f06911ace02d86b28f73065c811473380ae1cca371c2b10dc51ede03e90688f6b016c63947af80b6316a3d3c627194515560328554824f111c09340ad856602b23d2c05d20c1127624e849e8f47037486d479f8886406a0b2c0cb02c91ad60c886b48dbb064436e479b888241d23c8c07d21711e2615b8c5889d7003c2754783881635ea036c05700d901a602b806880d7015c035423b80b608ea049c07d012509e6040827882cf01fc0b343df80ba0f7a047c07d011d109e041842687bb01741ee43e380ba0f8a1f0c05d07c1090e02d82428483016c120412980b204a2095c0590255109604184248853020c214409180fa024204ac07d01291dfe3d787a28eeb1ebc3bf475b8f5e1d6a386c7af0e191dbe3d787748ddf1ee437746838f4e1a0a3afc7a70ebd1d063da8c868e531ed43a047278e521c9a38dc7290e351c1e39487068deb1ca437a47658ede1d923c0c79b0f111dee3cd87808e7f1e6c39f47778f361dda343c7bd0d0d1dae3de87828ec71ef43bd471d8e3a1d8a3aac71d0ea91d9e3c8876a8ec31e443b046d18f221b4233fc7b70cfd1cb63db872c8dab1edc36a46078f4a181a343c79f0c0d134e3b384d2802b1a1c00a46838d06005233fc67f00291cee02d873a989b03cc02c903c989718dc3284c4981123e6a13dc08904f5164e336859284a3018c128428381120a0a13ec08904f909fe044827e8503022414043ef80ca0fba09cc061027104fe030813e828301840a0407b80be01ea051c085014504f6030813c8277018409d4107810e041a0b4c08702d10fc603283f087e701941f943ed80ca0fb2037c42300dd311e31a8fa6988b0e947ba4c43801e314a620c00f18a130f60078c4e9877003c6264c39801e312a604c00f1891301e0078c449477003c62147a1801e31023b6c00f18751d4e0078c388e93003c61e46e38dc609e23a1c5af0cc51cde0ce8061029e407a399c5050816436237ec2930e0a1bce3cd86f28dd319cc2fd46df86aa0a9236dc6771f011b5e1ac85b305491b2633786c78c6e1932362c289050e3652351c35507111a6633b842b86aa3d421fac5b308650e3e0ca80db0d321e9c36784cd03850e1e03283f485d3068427842e18dd21b220afc38f0cbe0e1a037cd090c2a18240af8fff00dd057e68482c105c20dbc06483670c221824174815f0d5e0bfc13285dd181a15a43518d1682bf3fd468482c105c2057a174cc9b1a120b84160836f0d5e03241b386110c120ba417f82650bba10aa174cd090582057e1b781ad02bd0b8635782e905c11a8e2de8c0685d334243048615068e06a481482e914761a8a174cd0903520ba235dc71d0e9110ae2b48d170b7210aa35bc7b50d891ace806827520891ac60cd817d02d91abe0078c468d5b067406646a381ca196421983c10c12195c309908b09423342344c00f18a911260d58a3a847b016c11e416588b6184430486570cb217ec0b240af8d6602ba174c0e500be182432c8613211610cc07b81510822410a172c0d321410b8632c843682df0bbc06641658ada17620afc4c91a2501be1a3902e801f003c0378c9a801f021c007816e82b7136c5eb412da05a1a52093c0570106424c839406f82ca01ba056c057213901be0378d0e81533e3c2b8406f824e01bc21e80ad0882111421f8ffb21ba31940548f8f1a3902a62208d1a80df049c054800b024e195c32c80a90bee01bc0af812d0d12112409681270cae) (q (ReplayFast.packedGroup 6 0x1872049c28d0126413c1714e378bca0b9a711c45907e534e62298d389bcf069416383649bcb18e43284dcf86061c8a6e2c2750b723a626e1c2c106dd36e67a486649b2b14542974d938a9e35ee3b187709af30bd41c84d7384460cb26b6c6710cc5352e2dc86669a8f11f469fc6170a7534f63368c869a730e941f74d3788fa18343284d358c1a11f2699c52d0ede1e1a698c0a1055934be33686629a5b1c1c18f4d2b835e1432694c6030a59348e26e84ca9a4318fc1a24d1f8cea0bfc2f94d1d8cee142268dc6730cc5346633985109a230c2419a48e386a6198a408c81111c5217e1e485409023133c408811d10be3436683871506063ef2685c5b90b45341e03f8081069d34160ec838a9a0718fc099849e9a03198432f85f099ff01e42104cfd8cea0bfc1c84cfb858e0daa67cc72d0e9933d667a832099ef148428f803299eb17fc3244cf3a14a0dd2675c2d9052133a637a829299cb0f2423e4ce386160d42670c1f704f93376041808119a5336e3d6878699b30bd41c44cd58f5a1922669c5170b4933461639056999f020c2258740999b021407380cc999719842194cc9a0f210b2663cca50e69330e1ef812d00d932fe01d83fd07be32f6096806a9977068c07f8168997316cc21c4cb5820a05a2659cf671f12079a0cdc19b02fa05a2658c39d092e0f6248bcca5012514060cf81e880d306b4277401580d2245c00a8500995b02840c545018a02388a00accad002932be293861c995b40a475c43a987520e9c30e4cab86b60cb2034c069122e037476c4383870a0e0c3314c8988e211f2640c183196131ee0cf836a922f00546568d5e8d030f0403d406980d23a2a16dc60b0c9d0706188832c80d339bc00a81c11d72381416d818f031a0b0434089171b2600dc0348695206a431c39d4c6988b20e1a48bc68105b6063416082b706fa31ea340c2db205203a40428197031e02ac0c682c1056e32fc71e806118d21a0422c8e411c7238dc2a584010f4a245a626c40f07dd0b6e6268c8105b531fe221874085b731fc34b8ca51b52388c01b82da9903313416082b706fa067c63dcc7b0d2a31fa626d029056e313434a81f31a7e09e4142869b0da240d439d832f1c4603a402580a302e23202634c06103520332626c69d00d200ec1608e57053a09840c48c6906fe0dac1b381a9065e31346f34c69801e3222472c1ab02710b6e0b98090838339bc00a8caf1c0a07040768d5e8383357c0e082db056e32d40b98e2285b70adc1be82db1ede05c465a42db833e0df415b88e505b632ec65948e582e205540f041c1997a070465e8da911ca063c1328e3e91cb017c0d482c1010a0adc0f9805b197205c46348e22838336a40428cbf00be0b0415b808100b623946558dc318d2330c84780af0d0a1b440e0873a998706b46644cab810a32fc02f82c1056e02047118c69035a3b7466387b898d30adc040805b019a10f463483712049239665f82c1056e07cc040805b02e232ac65c8285035a09e437388e520ce42f46618cc99bca331e2218ed8998703cc0948edd09063b6a65fc18f032a370a65eccbd1b52067c1be815303d213cc02f82c1056e010c03d83f718f61d2c65f4c69856e07cc040805b211e1a146344cbf85820214066843d08c63b6265ecdcf1977067c1be82c106ca0cbc6264cb980be02040429071019a0a1421e86e4996b0b6c12f8e569967097c6e24cb1829e0782657c0151ada32b61328ede8d5b01843564cab82e2328e02580a2991714542984c878b56198a642c1ad0d01319e2388fca937714142314733872a0f7200ac0151d491bae07b8140802b00547454681859e3db21c7c459092e0fca00ace051cde07cc159838f051209e437586a901aa00540b98094871f0e3c70243938d72118a1c7cda9002a39bc75c83931abe0e3c280c14b1db50e3e0c7838f01be0acc6e781a90d0202dc280468183e6016c76c804b01be322c14280a302e23b6c205850518c61a040e1438f831e037c159838f016e02d4280ced90e663b6a1c7c38f1db50f6622c83ec871f012c0c780df190a0a140518171071e319c6314393810a00540c780df1cde0acc75c80e50726050c1ec805f0102016c6e781a901ee04e4197873b202e26ec84f43d9828e3b6a1c9c393000a00547378eb907b2063c06f80810566016c76d8c85050a41c40b88500990b07cc04082b300b609e42a4878911ca178c2a290bd087a16fc6288ee08727005473783d91cde00541598393031e03cc75c80df0102016c76d8501990a3b7464387410d9a14040e14c87835a039402f8085137710f406682cf1dc2111476c4393802a39bc0b89071050a0e4c1ecc0e5137605446e7439380b6037c040818f056607cc13c88e5217a10f4373906701e604a4341847f07b20e4c7668c8707d90b6e14582da993b0c2c1a54c9b863e323e380872106e5323628281c2854302dc05a836a853f0a8414f86628e671ccc205837118c631ec34a4c8b8562020413c85490dce239433e90bd08be318a644c66308623c5a642c4fd0906070c85581289377063c0f9805b008601ec1fb81af190e0a1414380a302e226ec6448c849377028c0c483c1086619741c889ba9913398413484410826397a643c0df0562020413c88e5217a3b642208ecd08263b7a0e0d03f0381321606f82b10102427c3a086eb0d9a) (ReplayFast.packedGroup 6 0x19486890db21ae3b42872c40308023cca871c1f30f69438610890dd864a403429950db880643662008ee2a1af102c7674c5b806e316a869c7bb06d14346032805f1aba358c1ff8d60a19f0a343c750cd8b5a198a037c05f00de301a865c627219332447d8406f818a018c02f8025085a01bc61d4db98c8a36e43d450c78e023ec2790cf1f08163c82862c6870f51430e30b860b094142fe40e81bd11390b9603f82e4a173134440e456f8c7641a22b5c56f0c1615aa856c2831d1d42ae76583fd1da942a630285ff091142863108664a13f16cc050843aa08307bc8204f2f832a3cba849c5150a59407e80f864a998708442994013a1263572003c013000e330a84ec5a90a7542561aa82fb0721424e20084071d89420e34a902d07b9331e6638090a10318e441947df8fbe11843f750798c72411264dc309193532fe1ca8cbea0eb18dc834506fa01a14b2835c8211b2941a603280611bbd418e02f90611aca418483150658b7a3e52831c06100ca128c7758ed31baa100c24288a10b323bc2830c0c5018213b282fcd63028e352282dc1451c51415e0328ed2a09f3eec826c37320971c9c3e2504580c601841888346a0871a6c39c840107ba0024035504185661ed23d2c7a5047940fe30b861b040d40f61ca83fb07b940de0f7902f857608f263bc46318ee1d3a021c04301ca01ea812c43f0e8b10941da872f0e89408e7bc83ee9ec3116c1f746e785963d82341c0b9016e17820f8c03d057207c414586830dce09e2801c4771ebf0eb430e45f9829e04ea121c2b7048517d62fa865d0bf13b860c0816c9d230f3c02885409d1733cc3254e89a152062a71ac4230b3d384e3d587730a5937d62388d338c7e1872696c5170a5934a631f849e91bb23743bb852f0bfa180c69d48dd8e0a1ec419185ff0c8d15de28e857691ab18fc24d48cb86061dbc463cd290641229e2dc88838a2e34cc2cf43c786ba16cc05082a887730ee41e380328f2f1dbc3cb487b8c6a20ce338864e904f145c29788219a5a1de2401c803098d205604280890b6208bc1554803810a022417a87fd84460a8a263c7fd0cee131c4018651106e02fc05e80bb0c6a20cc2f0836f0b8e3b0a401ce13017a02ec0448821102a09d440148218cee312c05f80bb010e20840b084f11c16209c13a84dd11a9209e04480871be92086410827511d5208605e80bb0112200e1b78e88898f1ff426388f31c26133c41047fd898e1ff448384cd11e515de2bb853a8ffb21ec44187fd06ae19c405f80bb010a02240438c4b0316209c2748daf1d220a2475f837d1d551ff6441887b0ce2312c40180bf0176021c46384e90ff9220e43d8fab0c6e231c26c88ca90f711fc05f80bd017613a41b78ebf10f3137426d88dc8ffb058470547f78b32193a263c7f71ebe21ec26387fd10f2058404480871bea09d444144c79c6a1fdc7af887b0c4e131c45384cf11ba19dc3318353109e022c0428439075e0f2477088de914f1fdc7af887b098e133c7af88dd1d1607743ee90031d7a12e425888a718ce231a801c0bd01760dba745c6610cba02f405d836f0715131e403808b0112021c40a82751bea131c7454ee184223b827ffc1dd072133c67a4866690f7384c43d86271c26047467888549ebf021404384d120063d7c7ff84d120453d7e7af9023899a201a7afc11d099a1f74427901f1ebd20be2da8666905708ac29e47f79056133c26687f71c2620ba80fc7ab203b1c047de501b8b5631f280bc52f201b1ddc382500786aa021404482fb200d384e1ab8085010e384a801c4cd10f13fce18190769fa31eac7d6c70120ed3c4e28b852e9c6b02f405d836f1a11384e0ec818a9c0309d42d0480b8c663eb23fdc80b017a02ec80187fb06de009c05d81411fea208404280871c021cdc7f9480b8ff6400c01380bb028202f41b2880a8aa7154c30e480b9016383641084cf11e537b60b08e0091fb0d647e8480b817e02f405d80b1189619bc33684ed03ce177447e8ded100e202c40c881509b216e47894ded82c238d247ec08b0112021c6fb8e0d1c1e38446f68e1309fa167447e4e359122237447688eb0b7206f471a50078b5a0aa238bc7810e2d3f4611182aa8d23189c3484fa39f461f02348c3350c921a443d947fb817602f41b79003004e02ec09c81231fa2045c80384cf1ffa1fea803c4cf0ff93f4639b90031fa2201a72bc0371cae01aa801c0270176044c09c4fff86ae07440c54ffd8c4e0c341908c5906693fee0428087031535e61aa8d789ff30f146444ff58c6e3eaa7e8c0851fa23fce6d281731c3d3f460438e008c0317f430084889f4f195c102c203040a1872626c39d18990f8e225839b0a960f8a797c0f3055d38ee71e8f2f09fe38ea71ec4fb0a0a38f27cdc1a502d13e0631486669eeb067c0664f6f81de06840664f6d88b60fca7b1c04700f51eee3dd87a89dc314cc76ecf550c8d0cde03083369d73145c2984cdb99b61682752c5e91d331a3c3d84e6399e63d126efc471094132f665e83dc866f01942514331866217fc19b4ccf8816101c6ef46a187de10a61ce847c884f1a9c0484093807a024a0b1c2c106c90036225859d0572035c04886a10e52109c214800d02c6333a730c0370121397e04482c7019904160828fea9caf1a5c6528790855f01641574e4180aa00ca71fc5230c7a))))) (q (q (q (ReplayFast.packedGroup 6 0x38c425884b9173938c64c084ad131d38b67168f090a0a38c2716c4fd09f638b2717ce2f1e0e13fc78651f185b20dca8f7c2bd04f947b63128627166147ae2dc90a0a3d318f4125851d0af215a2302c605064134be2d48d2ea09b413433351e788d611f2752cea506d147962de85e6a3c715b42b4845b07d915de2d78576a3c3137433251df88e23392378cff30de121ee2c1887aa3bb160c0f551dba0e2106a8ecce131549475e1eb8c9ea3ab118431485bd09b63e528e9c2d90422326a8e8c21111b946968e884d1234947465fc84cf1455473e2668c2295ff2bd42668afea39b3ec452f515f85e2099a87ec4d922bd0eae1d590fca39706dc8a051c98c7a149430e51c7980a133460c51c58096470e07480a2a383137426c8be6a37f46fc5fe84cf145d46fe26684d1144946f604e91bb879610ea8dcd1b913af275c2678aeea37313344fcc4d113a927de4fb84cd13f146de7a1847c864713745ef430386060c8a8dac47d075e3b728d9c521043a14f22b9c5a90a3a15cc29d51b18c7618728d7d1991d7146b680b8324a027171c8c290131f011c3e33a870ea1cf16b487351ab8d1a191a8d4c5b505a617da76ecedd1a59469e80991a2a34b133451051a38b8e18a43324f4186063d028d0c4db0cc9467e28a86231ead467628d85c72251466e17f8388a333403419250b7a16e17ea8cbc58b0bf54656826914ea32718f41a35191818e07828c7c211212f425c7a24fc58cda3f12880c2ff220146362be85f09f8b18e47e2518b8c46191a8c4c1dd0a19461e10891589ebf0eac7af51858a36171c2cf5183835e44ca8c0d0d110e545fe17c82a4875b0eb4293517d88ae17828bdcc650f8945e611382a4a2ef434445550978612425a8bac2cf0bed45ce239842c8f171e2c2515171817210b28b7c63b0ae145b62cc8416a24f0d54893516b82c2281a8b4c10d0065459e5da84b913494596064836ca2c706f44985161805e10b28afc4db17a933563108cd49adb0d546b6476f8f0e1dbc69648c1a1a22302444d0d111114576016802f0506032c2165147818e03248a3515b834a0daa8acc3090645455e3378662a2ab11dc01951538ce614228a8c76b0f25453e3168666a29b0eb4216513b8ce644ea862c51b0c4643128a5cfb3193945261b48fa919393f3e7de8fcf06d1451e1419145806210b288dd11b0f8115de1e18576a28716f47e651418e063ec289fc58f209144f631485bd0cc92f262dc85c7179130762dc85c7183944ee17c85f6a27311e430e513789ba2f8289acdcf06ed44ce339850ea263115c880512f8dd6055a896c0c703d1338e6718fb320ed44ae3dd8648a2530f5c2a645a78a36171c2d3512785ea0ab26c2cd85179944962bc853ca24716e47e651218e0e0c8288fc7071f6144763c087c30ccd0f361e682310a81446e3d68368a1cf0bec88050958f560da282ed0d1108941261138542a08718847ab46cb8d960c92812c5850ad540462c585429fbf165c3cf4f7385ee0ab27b0c5b91e9938de6778d23a15e199a674c9b707ae2652654c5bd1e9931de06e8c7683e301f40f84ca18c5a3f7a64fc62921cd325e06e9042992b0e5c8124c4381c638da093c0dd024d02b606d80ac987f00f4824467f80b619fa61dc0d701211e862368d228f3f16ac2fd479181c21e7a3b6c43f1ec105a60d381688dcf19d484a45f9833a17e22a3c1a90dcd13ae0688790801f003c7b940a580fe020c6508f8f193e020464b82c5192a404465486110c1233a2037c16d034a3422012c02301860a0c01080c11fd64174030805f0eda1d24079806518720094062842d1876111c03780630f420acc2758c4309e211fc0ca8d090a8e30fc052836e902b0d6440a48138cde312a083c1a7020d203603e808110261fd4423880ca233013411a511780fe0204671511588ba0b240664ce98a9615c4408485984220a4a423ccdd042233a43c644cb8996211c2d588690cba16bc42c886519ba145c3c387850f5a1dbc3ca852d075e16e42f384051f8634dc436484d8b323d9a3c5c8d50e6d132e88a8853109a197403f80830b5e3f2c42c886508d6142466e84d50f161d942655115899a2132889c60d0c99061e0738186a22318642b6510f8bd63a6432547a58c360d1a003c0070f4944360d684ec848707cc121510b9dbe3bd42ce8e92a1cb18fc31e83f09b0b16f42dc8bc68f073c846c287831b113c868728f20a21318fc24b83469fd3123c7f45107834e05b2882c61d18be440e29280329b7318846dc51018cea17da7b0c397084931262ac8f6083fb07f46244c81833a039c64050ff86ba433633990cca1fb0e7c23e45d983ea09422ebc5d70196176281ec5bd0cce1f0438687750666180c2a74d938a2a36542de8d929f0b013c0514cf9880a00fc220839519f23e1481e4cf9880a00fc06b84ab076a33e423150fb8092105403d46db83c61b6c0f04e138c4614547098646a18b4314323502f8a9640ba87cc0c5018616ac2ed423d8db208f2157c19101be0aba87bc199090e04a287ac2d906ed19fe04081f30cfd43ce2d5853ca1e3197421d50ef80ca018c31d856c89d7135406280c100ca018402f80250042184c304876d085a3fac252848709d62312876c7b10c95245e34b828d122d43ae3458466847707bc11d50e984ea3cf2873c5bd0a99436e2de8f80a1a3) (ReplayFast.packedGroup 6 0x45de8bb906309aa019419b88c9090e120c7685177a5ee16648bb52f780c2375a97ad235041209cc15250458c7a4112979c2050505364e3148d92992f110464b4c43856a310a178c57f05e132e60508cb8a5ab0d4c67e43e58b0a0f9289fc5970e1d405633b9014879b16cc1e6507f8b6244fa42fc5af10bd30fe06a8c3e8d6716c496a45f981ee17e213bc2770d651ee603f87b887c7152c1f1907f04814bc6203803b00d532f60a28c970802157435a8011000a32f2797c07f1e5d44d689a8fbca5df011403d4d7386b235ca976c3d71da1499e29d91b307710bce17992670cc217da975c35d1ea14ba66798646a4130b0c7b74dcf9b9e0dd2415c51d105545f626c8fbaa16f031c06485dc98a73aa472d8dad18a639ca439c11d0b1621cc7cec3c90b5219cc85b85f10ae645f42194873a41216a42c591b31f3a0f241de85430a76082430c860b021a4b9c01980610182030c1b5834510e54b9e042808b087142ae8558d88a5cb34e421952e3826a4b8625092b7093d4b7e09a8346a2734ab489c52dd899a2ef296dc1331a06186c69045f586161c0a178c2f10baa17d27cec58b0b5219d47ce8ff0a3c718f412591e2877b147c1de52098b520f3c90448af915e12cc25b87d6915f1f8425c88ae914712c425c88a2a5b3135428650978c7a15b2439d05d11122304868887322ee48ec184909709fa1c0a96bccfb033e06940c552d58a42087c29e52aba1363422910c0b7225938068e092ab17f9301e31f92208ea7171c28d8e00851f09d414740a7980e029c3a952d384e605641a752d1850e3272967c19f054207a2966ce8f1d520a246d652cb8d0617d2961c08b25854b2615e827ea4034a3490041a3834604ea053d00f014e0a2451d4c3b807e30ea963c1f705014b160d180ff027141b6836818aa5870e7c01952c185f60ab295fc2c705054af69588a54a5770d1c1a181a902751c0e381831ea4d702d49355061a0c20cda95cc2cf0bc14ade22c83ee9a2318b46884d33862234ca3dec7bd06810abe07982ae98b3456462c8d108dbb374c6b18ea91ce61b7471352b584ea4a6a959c63d255a1872718c39d062925f64be8e3082070d1c081861ca56309d458951398c7e44e2085c10b00650c56189831500654ab618b92aca237018c061911aa55f06ac0ab52ad863200ca714ce751aca3aac6ea86dd1c514aae26d8bdca15f19a4857834ea553028421b52a782660d02952c61b068548de91b899b09ba263a951c70d0f814a8607d80fd0c394a7e05c80c903d14a7618c8342a537452c83b52999fa20da288dc06101820dac1a050a1a23642827cac5b91f294a5e0d78510a35b08448d6529588b2107a664ccc9086d4a4e3df87731a594a469488a6d097224fa948c4ad096224f2947c61b08f94a3631d856889371284472849aa517165c20b5289963625dc0928b70a50f0f047e58473250e197421d843303063dc428552878a2214240c18f7108694a1626e91ea8b4b09cc2d252838cde37922d2c4230b494a0605b80b506d949fe5548211161d49f61048266a4f709141a35279873a0fc22cfc5170b3d411e22b9046a4ef09bc7b18268a4c318ac9305275a4b20cb2939c3af1c2544a62db91288c0f2abc1088b14897b0844316918724760c2438384bd0c0d49c63e08668a4df0b648264cc988aa33227f0c6350cde3f82935c0b909e1460e26a9182a2cf49ac5ef811318ce459a935c4b124d549b64d284b117bd49ae08989a4a4d312a425b89909e7f084479f52678cea0bcc1c84eb998da3ae2932c63b0c3a440e2919102a4c716ac1e08432a41f149490752619e921374334525f89ba29fa8f3c3af23cd497688d91eaa257188489550eda1da14ba387c5ab0e1d466e33a919a99ab41f466a87c09e7f208475c437785b23cfc28183769c8f06fc72346fd86121bf292dc4a9096e263292cc21b045200ca1f2c63d0496148c1f2856ca4af18fc7ee52558b5610ea23bc4770a4646c2929c4771c7d43b63bb90ec8edf1dbc91a524da49a192a928c0e30bca0ad43c7524f8c8a49367aa8f12a49718d42bd883299e333c43c951958b7246523b3c0af0ece1382924c4dd1f75411e0459046a457084491552478b2a20ca922d0511e25490e31b8592a4830ebc644523f8c363f2a91ec4d909b62f6a91dcfbb1f6a4562181c21106051bf610886fca4730eec23e523789b2136c4c6511da23a48d628b85a0a46708443788292a463084441347258e4a0dca917c4cd158d48b67dc8dcf9b9e0c82361c7010d8513a622a84e8a01b115c7af842c8a634034298522b861241aa914c5990d8d489e1d483868e4b1a3c3925225837e2502911c1030279488623b861c9d4b16e4752521f88460ebc219521d8b72453a90dc6291741486616c85e8a42f1d8c3c952158cba0e42909c5b905b23a92908d1e51d323f62907c2470ad9483612a841ca41716e42f352098b16481e116854299b7336c32346fd8dfa0c7a902c51b0b8e168281ec62d2079480e184862706653cce86887d49c933ccc72484ff1e7148061f6856aa3ff148410e8540a3fb146c2db85a0a3f7189c3128ab2a3f347e44a984ab15a147e625a84a712a934fe23e865d1a7d47de26d84d915c147d68fa895909622b8a8fac4b7095225528f9c9a309562f724bec4b7095212cc4be4ffb816202ec0f48ffa9c63)) (q (ReplayFast.packedGroup 6 0x4e0e115867e905716bc41548df8b5e237a7d4cf451f523cf247ec085011223f2476c085010e4c5a46fc3c925cd203e46f84cf101d206647684cf103146362d5918ca703197c7fd537f85f217ca9bec355098d4dee70f81451b91373e1858dcea6f318e43294f238b523c8a888c60f22214dde05e80bb06d54dd689f8f7aa6e705cc0e14cd986aa33629b8c59926714dbe69c8436a6db00c4017831aa24334b476e87790bfe4482453c43b086e0ebc21188a693ef27dc26884cf16ed4dae1e0843aa6d3148410f885ea6cf0f2484f536586b2088c15248ef91de0dd27b1c0eb1ec54d8e6ca854f041208dc1335007a00e131a9b0cf551b294d7e0b88cc69923189c6489158a6bb180c18f535ba05a1d72096c12d11f14d662cb82f90f3d4d5e1328390a6ab1104231472ba05a1caa663c0d7198e23e29a9c25104cd4bc606e92f0a6a3072c272850ca69f189c974534d92c608444da534ba41217c29a4c30b04ea0d42922d2451a95336e28d85b719b54d1e3b186fea68b145c99f8646a6870b4c6dc5341a54200ca99fc7ab11ee1ea299ec5790a3a3fc62d78ff08a7b089c2d8853ca67703ac0f15139a27200ca904c45d24114ce631c864ea66f00dc48141c589fe0712057c05701b60ac405753358cc2062a999c4710c7e04cc2504d0388e2340a998c6211db94cbe029847ca65b117498f4915888a245236cc6d9194a30fa995c5af0a8538460c781931c214a9623e860d25494ca6068806ca64f0b2414147118e223cf2992c24b04d14c8e1a98390a64300e4035531f859e177282fd05f029605146e9531d805a0482047c037011d4c6e0798128a6334a84090531786ae062a98ac28905620b7a989c48509754c4601b806aa61f3ef4529530d835604fa6c7c08100fe363a11ec2b7047920864108cc285cf0ac4173530b8c723f02984c59900854c1e4ac84db12a94c16075819d03d14c0e50284d9140538be3378510991b03846464e2d9c5a38ba14cc29d0532081a0d1c0ff0345449607581e888a7114c1d2838693770ffc4dd467f8a3a449211ec67f04791b7e2d686dea60303dc09e52fd835204fa97dc1d106ae33f2232c43f08c940ce31b865285b708ac819832d0cc2197c16d853ca067183c30c864f0cba14f266ac4a919a91da629183e90ad9199631185c70cc91386270816720661da23cbc5e70f2e14b297ac58f1ecd49f613a92349b6f3c047588db704f60a2474d517784e6327286ac36302bd42fe3bd87c2a1730d4c0e0505b8b3209a2827c3531fa708ac0e04fa39e9a16d487346a385fe19d43514f2385fe19d48cb4e7b8b2a3d9a723d0db20a236526dcc5170eee1e0497a852e98b318b462c4cc5899237c262dc62d1f463eea1c1c38303c1245607190d49207015c66248ff96421334591455f8abe313247cc44707360f721c0c38106f6198a477d2fd0e41239e169927c918b0a1404748a58b6a0194031902490ef18ac7d1907c9097034462d44ef8b7e2314791906309de23bc26685be89df18ac2df84a91faa16fc266884a818b031483186371e4503162df80c509de12a483092fa89df031445285bf10d621dc27e90bf09de235c31f888711c33eec445cfb51f7921de2df90b9114a222c06284ef11ce235c26a863f110e20768bd8fba89df16fc25581130fe10316452887711c223e4062847f018213bc83185bf111602cc268881d02261fc40f48e4691f3229443b888b11c2418c43580c501860304032806300be235c31f863b1182221c48a836d209e48ec77e8e7b05a608242a5826b1e22165c2ef48e1914a21dc06180c109aa2384473863906da3af2473c33711ad238643b85bf08fe23e42df847f21a2240c2cc8eec911716fc44e90630c6e136c44548778b7e133489588e711fe187c470887691ff18fc79148e7a25613542df806500c2136c251884891c30c247e948c99baa416c6b248a5919245dc2df88ff00ca018c6dc85b511c215ac26690d10b0a2292470cdb9099a23842e388e6a5ff434445048c9919223fc2df84a911894bf638991aaa5f74344450860d1f954bde70987e2918b133446251ab86160d328bbc8c91e4543be27b85e6a0af0ebc20c4f238b7e136c26c88c49d33136c3ec48ff919216fc86888ff20c62134481c4db114123fe46488d70b7e0314060806500c213bc47c8ed31baa121477548f989b6235a464c8c90c6e319c46048c98c7643444648c6711692326306847d18ce0ebc86883c91c2622c2455c675190d16fe8bb89030b7e232474c88f9115623fc2de90a109aa0cda455c06500be43444558597083d3a662df88c900ca018486888ab0b0a430c87748938bd23a6432345bf80c616fc47c806521a222ac2c2856b0b6a4bdc23f91771206031406084ef1f9a120c24290568b7f16fc8bb89030c4a018c02f826f05a63c8c8d58892a287186430583469e47018c02f85bf04de4bdc23f91771206031406082ff09de23fc2a280c5018601942f185bd2286177c24184851e454be6185868691ef1c0418586050d0d16fe97c917712061894031805f04ce0b4c8bb890300ca018c02f90d10c8e22ac3d587b10b2e16443b9868f11fe23dc6ca85e91c2617ac2df804118ee35542a58d5ca5f345dc48186250412434432388ab0f5616443b98d9511ed4bde03280611b9a018423f80c50182374c24084ef1ba9) (ReplayFast.packedGroup 6 0xc3e092830e8d3b07dc99346038b0a10822f5c4210dc6107a187c30d10ed06ce57f81b3061e05ac58941b3861e2c4c31b8ae903660c3c58985818b323e220d9c47f15b60c3c58981b309aa160458886350bae2c2c71185bd07ae4fc4792858f16091466186880a89bf18ac1b9904b0cd1103633b8510866316448d9430f83660b7626a90d2842f147442f41b38a1219bc58986210cee2b342c08b1110c22194a0189dd15b62944582833109720da4908910f0f561ec43d487b305b20b5c16e87730d1e1c2439385e70b8606cc85e86d5081a085c7c887b5208214647ab42178c060c3c7ab852d0766085a206c66f16260da43d9872703662c2c55e824b15b619bc58984b910ca1ebc73941b38cee2b340d983748663500c4ee8a51160a0cc4574895f0b0214243378b130cee2b3458884f310c22194431886706d21ec43d487b30d1e3d2439391e50bd6179c58582d705ba170ca028abd1f7610343a087670d9a0dd426781c2881b064c1ba43318b0214243378b1315b6188433b8acd16222194256864524221ec43d48b0b0e7e1a3c7a487090bd6179c16b82dd0b860cc4206832f1ce61ebc26f912a881b14243378b130c4212b432287a91e922af47dd84dd15e90cc6256862110c2219411b824b157a3eec199833109be180c243908f1eae103433e869ca80b19dc7ee54038b022c44284866f162619dc56683690f661c9ca0185e506e5500e3378f4d162550061fc933e94a31604284866f16262c445288f7519522c2a528c5810a1219bc5898677159a294458849dd8a1219dc566866f1626160458889dd14a32944346c2d90d1a0da24eec3c1213e2772824c3c30b2241229ffc1b706e94ff612583409e8f16f43148cf099e718d432845818b02454a4eec9dd099e2bd23ddc1b719e63d1a2c0c58116260da458984d50f754fee1e48572a7f30ba428853f78b2a1b2299fc5150a9916062d5867310c6219c2888595269507ae2c081eaa2f316c41aa82f522f141ae311933f23153a56108906a9b673a546d982891d594fd69fa8c350b8e30da9fac5b90b7a30ca9bdd37b1ab104e63de8138a7e7146c2e3854ea7e3145489e90bf193d4f7e33b88e299e333c42f347978b7a1e5a9a5d34b0bf51b9604086e4a36314748d849c1a7be291c4e08fbd0dfe3d248ee859514ea436c53c53efa1b614543df877318da14b224dc4a101ee126a4e0c9c1206629b24e0c9c127be291c52b8f670c663ef437f870906120cd47a48fbb06ce120c78753ed846e0b4c13449c193823f2453249c1a7be291c4e0893d0c724e2c0b58a7093834a0c538811313814fae31c93e6a7d3163c84053e78b1e194a9f2ce1b1b8e05146aa53e3859609424e0c4d1138108f60f9823ca7c30d4c196860f0ca14f7e08e89c1099e29ba335c5bd0cd54f7618684d6a6c714543df87c10ee61dd49b1535d84221dcc380935d0a5d31967e1912b0f6613e463253db896e3f0a9eccfd11f854f5e0ff831a8f330bf41c8466b8f3219aa65ec44119794dfe0c881c29f3f365c2938f9f003a048269dc66d26fd0e0e07783828c03188c69d45518c5e18042a853d588aa367a718c0651c614f4e1d483eca32302dc8c853d18b064ce29e7c5b924694d6e22684fd09020f749ad84baa1074e9c2209082a79b091492b53cb84ea47f28aac0fd22a91b0e2d0871706950b863368c4a845f33dc11782e0829b05343618fb0a7930ea41f853c7862a342430e4fdd8c76092c7ee92a70266186c30a8619093e12841508459035a0fa406692b3058201cc0288266a78b182434c4d1b8b56346a933c1b7269d481e238847323c546ce93391b319ee0ee49034fb5a2b23ed48a753c38cea16b417d85faa783014485c53bf836e3a2a812c3e7049640929a8c65f26a14ef618892568e4b1c942f4509986b2088c0e04da386a60c4485c90990711367e1cf842c9b2f00bc00f812085170a2c6d18d97050e367a9ddc65d0cc20e225ebcbd709b62fda9dcd23d17f513a60d384e8a76f183430d83449a0b19dc1ab8d04a76b29c42668a6ea0bf4cb468b47978a2a1e5a7c3c2b71f0d354e82f8d52a76716dc2f34fe39fc60daa170c5b10a8109e606f878e82cf3cf4677827905c2059a9d8c30d024a12c434853af8cba10ca954c5b325514e9630c860b06853dd62d882270cfd3a1e1678f749ca3037c9d24e4f86ae0e32145ce4f1d0e0a2c7284e4f851a0a247274c7f81c231fa9d6c39d07d94eae3a78462a75300ec203806ca74f100403653a5856a423a63ac44107f231d2179c67505e536061ce8d80a033406409453a38ac6159c30e53a18d3e1d543d146bf83261afa9cfc03b18ed26ee22089baa73b03640a5806a8e3b1b0438e84baa737007c03d473387f21cca80cd01918c54e6624383e0a72f037448146bf88861afa171c5e505c5390662f8e40a2e706ac09d406d81ba01b2871c45522e53e1e04090e29e333e1c1204557850e1e222a4c5e50a91119e07184450bca119a2a9c5570aa536062078c489aef36046bb84011e3136061fc83fd1b01152607185489b8317641384d539c4e354c0a48dc0a72b0d7c3314d21a55a34829c9c1371a5104ae0a2812a9caf034472b539181ba102c23486b900d54e3e00883dc8397072c285538d9f7a2b5290dc62b24354e2e0df8dcea71311c48d8538784224ad29c2c24b04dd))) (q (q (ReplayFast.packedGroup 6 0xd1403d8411073a092c93c92b71a050d161ce841121ca012402f80b101724ab41f783ed068a09342b18747180d113e51284dd14310f8622783e0a27316b43744c07980e44e277fceff090e120c77e4eff9dfe12147865403888a179423453f38a220684284505fa0be34229f0cfcb078214242398c6908314f6e2c79338a733191c3d5878511260a1c2d04cdb8c46336a4cbc4b9095a265a8a4cbd122922b722a4c1f30a9140660a49018a727307461041fd83fa403c1a151158112445262ec07f18b94dce2418466996b069465a535996462d1c1eb8b309ed713745714f4b9e8a3d2c8a749cf939e3daa722d3591c8a13ec724534180be01149a0535989fa392299fc33d27c545862cd8eeca2270204158908e8d6711fc4be8bbd0956262a1cdceef1cb63b8c768839b1ce50ee633985fb086e03a440d42318b62162411886b3077140468bd90da9bb325f44cc8ba7096a2f9a22ac481090637620d3c1a708aa45847f54f858c1e18642b4481b886e3e1421945c38b6610ea2afc20920ed08361ae9011146e0d644f0830b055e286432f8661041a0be49ac85fb0bee28342bf85b5147a18bc28a83d7267e1df4380860509ad08361ae9011146e206c1aa8a0106b227841578a19050a290c889820d0c563ef437f87011e92421c39086670cd2352c64e837506e617142e181930abd444e1ae835913c20abc8898a18a68f11d45155113a0ee1bfc7a4862b205619a42608a24a0230f241ae835913c20abc50c86611eea089c7c89011147a217c5068a430c5e144c5208fbd268e44a24f8cce50c2e217a157c35d055e27c488991bea6a3133c57b5329899e2bc298dc4d112b14c562668956a6233ec47d98ceea32311c423e93332322340a982c4cd1405289e51384cf17e927c67e789f0945328a42678bf6a5b7281492dc4cf175146461ce92b6885311c4999842920d9344610282a293e30abc1ae83592371157e06f86e48a87115c6cf42b98cbe142428884d525b50abe4f88543061a157c409847f06ba0d648c8925b06421bfc3808f490e12421c3908f3d19de445c3168dcf0cce3eec688837308a20ae40a382aea32327c42a1865f0c4e4d3c32381af0f5214347a484d51fad412617c904893e3150c1ac919106ba204c98884d5260a433c4f884cf16854c4632f850d035e373c982cab5099e273296dc1af10394b662729392a2eb0dac1609174a323197c8c88c890a124ccc1ce84e325b2319c1f752d9a3224ccc644839d021218fc8348cb308e24d441aa865b161600cc05e836b04964a9a960c36b25b542961ba90a506d108c6118853aa323150c1ae83592226464292dcaf9099e27828c8c63f0cbe11c4659812101ee127c26a9191252e373a928c9a32423133c49a5191a322479649184cf12ad46468c890d313c146460db84cf15f245ec7eb50c3804e04822a1c54306aa0d744098fcf1402133c5c049cfa56e430a2a1c35906aa0d748f289ce846333dc11885429a4302f40998cb319124ccc1ce8d208abf46449a8865f0a12138c9088355026618fc6598c8920d24ccc1ce925106d64a9c2af8f0ea4a302f4690d2ad1a4148461aa8866a077086411280329a4318fc81d8d20a3e702f41b5519186ba0d5432f91f323221424272836b1d7947ce32f8510a3cb133c56351c983c2144267ac1af25b11eb61ba87210e461c043d68cf4a367039c0f051a182ea0dd28cbc1bd06e946267a48f80a2c73aec74f85e51d8544c626889daa227197c625453d8b1e14f2515c09f0241277612d82c5054525e64ee8b85145606dc4d44933935625e40de8932a19f222c7eb50bd841240aa808c2272021427630786150c364bca244c46d09ba122283fc51711ed41b6084811500651cf60c7873ca09718a49f9495f837e257a69dc5951a7541262d49196a08311349cc412b832204aa81bc62b234140d606a9314815f02040574fbf8cee46227c8c5b320911cce220873298ab165462a40a7a062029a76dc5ab0865370606893108dbf0bec36f4d8f806e4ca26bbc15326091da631d8768962316b45884d7580fa363a659c471265d0b6e2c782da98eb182430885d70ada116c98f8d0882070c6408143e3888a4942049c0d501250aee15d83e29887196c8364b13a4b647ca588c35525812c2e18b91c8960b16ac8984aff9736136c5d44af5988a10da3dacdc104dd1e6e0288fbe8e7b034c9b94467832a4c6a1efd3af0a21023e144808e873707bc81786e10e7a152c2278c751d921ed46d6846707ee0f7c1cd879a8f6b07bc81790350d2a00f49d38d631dda1b641328ea888cf07bc81786e10e7a152c63a8ec908ce1e6e2178eda88cf07bc81786e10e7a152c57a86850df61d5415d844f073641cc3cd8d631d52038c62184671ef61ed40da8e2695eb07bc81786e10e7a152c03e80831b5a3b6c7718c75085e3b223cdc54b206e1b8439e879b1ac62ba61328eec86ff0354867437986f20dfc33142c9859233823d2c60d0f49004e0098d7708060ffc1fd8d748027004c7674adb8cde1422566c11b021a440a55ec5af078610ca528c67127c127f6659912e93bb27740dc81bf13f927768b1897692bf0dd485293da90cf0d9c75e486586ce3b02431c5ad1eb921862cc91131f95164e7e5860d0b251ebe2d783c9077a4274290811b22d11cfe1e4907e8dab0d5c17e81d50721) (ReplayFast.packedGroup 6 0x3060598017004222040619015024102ce06180070ce202cc06286508167001c44b8023018619c41a9832d0c1e1fda011c1e90046001c83a92fe8047030c003884d004a030c01180070ce202cc30080c100c2044402f8d53023a078c4718f670ca2183423e8539075e18d430f9079041216ac56d90f909aa0cdc1b283798d261dc21b2c8370a660494444890c866f107445841118186001c7b386710ca218d43068601041211f429c8e7b06c9008e23f86010186008400b84ef10fe008a032c51b2251008e06180070ce23e2400b802300ca09842c7839106aa08d2032c0c3000e19c41a99000800f001c032805f08320f0400340638cee3e92003c0c300c6001c0ec8336800f16fc460800701860bfc30082d302221fbc3ea87df0966443a088d0d1000e030c03188c105ea0094411811106f2047442285af23a222c2088c5bf118212dc75e406380c604440618471076a0d4c00382ff00ca018402f84a10c1e18ec7f6832d0b361e0c4588209083b22f472388b4876b030c088835300c6001c032805f20d2183c1968261083d044600b80210c020482031c60100c6005c010812080c70444061806300c20d0400390b904120df4822904f0c020bfc02f8d5306cb1fbc3f18e470fcd04463008017018602cc00382f501460194030805f21a204443f888d7110e23040928dcd1a92362c01b8d8f0d2e1cb41e08dcb05bb0e541da41118c02030c00382ff05a60b7408887c70fb212a42df841d0fc60d943f388a50fa51f1e3008111000e030c030805f096e12c46a985bf06fa1074466836511a2161476042dd8c02005c06180b3000e0bd4051885d0f8e1f640618dad05ba0df40bc8e2690bb001c030805f1aa6030c1be8ebc8c03045c440885c8adf16bc9ef400783d2001a29bc30b0c010356104852e800f230444b80c30cee0094031805f0042005c003851103ba076409088e304de099c29b80d50223044425c84ad0fb104463ea84b1114103562b785ab0b35001e44b88990412030c33b806500c6017c010801721a2226c4408121264604441158cc111623aa47688d631dc639cc06a919f05661104003489b912a030a44cc06300be099a44bd06121a213bc06080b300c2017c08e811703c6354c3ea48958cee0d5c489489389aa40523e9c7f10fa634fc3f7441d9102030c33b802500ca017c0108017078a0484471847d083a186c29b8f8c8223030c031805f05ea0442444c06500c2242448583d70b6e378a440c0c300c2017c0ee815690ff0764090487d8b6e486243ac03718ed21ae2d88f5c90bb418427748498c46212242bc2f90a5d21262db88928f5b3bfc6ee47a585a614be1ae80a10b660ab21b2c06500be415c70941e980ca017c1e084188223088c13340c386ca14bc0f481110fe21e943ec80c322361f4a3d2cc890ade3fe41d792f70fcd14be0f4806300c21e943d6886b1092017c03081e902ae06bc2978857228221d242bc06500c23fe46448ddf0ade0ebc30f85d1061221f4709887e909307a408b88491ff232242b78857075e384c42e486b8f5a189402f806102ae06bc974852e8f5b017c03081570222045c43581af0a5e446c8a088868f4b1e947e540c381860304197836d05b90d96030805f1aa6030c0608365065e0db475e80c301820d94197836d00be1eb441fc1491ab10d960d7852f06ca446c6e7883e8f5b01846e44365828603040598365023a07821b2c06100be354a0f4c52f02222304868806503d20cdc1b29333114218940d792e886cb14bc08881e9066e06bc46080c101663ccc0f0806121a2019408e905d0f5a12c4450863f1bbd0cde030805f02ae018402f8d531e6507a60f480c301820d9486888a105bb018444a8dc9090a3af20f4c11111820b7419b4111a23604442ca8889110207a4088805f0c5a434445e88b1112e453c3e1868f0bd20b4c2c193631169225e2dc88b8912b019475b48898b1e0442440c1e9230121c628a83d70a5a35ec64f483790fa34b444041e98b32044606180c10166018402f836d1f1240cc2df906302223a640f4937a822340cc64180c10166017c08889fc8a5f2224603889b10e2225c41b85990b22227444a8515231614bc2db88988a5f018c02f87ab0f621dcc347852f11ce17a2641cf891b4121c6603889b018602cc032806300c2017c2c2856b2222320c2da826f05a60c141118db1113a34fc8c988709b633f846d0d03309dd34fe31388929907018c02f826c980f22242cb8889106f019402f841e906b3bfc6ed45bba7ea3c522b3c2c7213915962c683c51a7e19322b1c63727cd117e2dd845f0bcd0d163068fee85173c54782859d1d2d07c650d84dd142101ce2b282591906091c03980850ac6159c9a040739f1e0b14039825504ba159412c8837048e0d14151805f006603c41458ecb1b623a4c8858edf1cba3bd441a839703e120de044808b106d2bbe8fb8f6b15dd035606a8dab01c6368206ac0d501ae3a9a3a3ce4b0a0a3cd21a2c3450e8e1044024839d07de02e40a8807a868b10441ce825d068a1d1c1f780cb01920dbc76047478e8e104412c8049073a097412a805f180e02fc123906c980f0e742b3856507da11c40848c8303fe00cc9618089010a20de151828b221620da3a3c41104b201241ce807b016202e47be83ef0aca158c1239341001634221a2c4110092)) (q (ReplayFast.packedGroup 6 0x133c5e9499b899e266a642c4dd1fad31667f18d08980f043c0194b9d83be0bf40af49fb93f6133c5bc4b5d991e41da5adc11b0fdd278e18889e3162f03dc1a34a6f82064aea4f9c3630199278e3f190b891ff0f9c99948b9a29e46a41b9479983be1e623d2c77d24711c7e1048fb48e0708243d2469383e621dc0f983b50d26059e0f98167076b2ef42668bb282cf07cc43b83b503e62b7c0b3867316ce0d9c596830d178a219c45a898b1a12218c45c8702876b07cc08e887683e707cc1da816711fe1c7a0f9c16703e61c7c47f9305140923fe33a8e5c9197077468c481da61a374a3dcc35323351c7e0f981670e3e1ee440e89f3119642940de88ff19de1c4c84a48ff82c22ea2465ca05214a13f4869481d9f8644ac3d587b30e261c9c677930302c22d6c8cb8ba88f731a44603471f93c62c5c64286918e3e1a441ba471f8e3e3d246ec8fd68d2306bc68c41f383e6059c803881d0d22232c3dc8113096e13344bf47b98c422ed4186811d15aa4bec3dc8b5d1a921c2c3df8bb70666199c44e857f046e16d494648cb964612dc46546919f861ea47a488ff173a31648be811d1f861eac3898ad327b2463c64e82090d2229ba62ccfc30f5604743dc8ad4973b3f0c3d48f49176a45f45d54b5d93024ec45ce481d83e61a4e0b386751f491a4613986de83e707cc349869116ba044c4b884b7194213645ad46918d22044c40e4aff95fe136426e8b9c903b047440e898112a6433c27e8dce903b257c56a8ffd028e373a348c1711e8a1a443d5895f0e0204749c6469383e60c340b386270ce622d440e811d15861a4c284481d8ce60c346c5811d0a12135462d881d219e051c4a946938642135434986fe8f731c04389918720ee3cf4538820904e616b41ae917e8e0731640a387028d230c347a28ca11e963a2c34887ab0f66114438987271e7a0d341b982b10f71376626a91529b1732848c18e8a893b128c24e83e91a7123461ae8cac83e7059c58b81f31646257c465c11312c907ce339811d1562142426a90ce82cf059c0f98877941a17162678bb283e7059c5e28b2d023a171456f81f317651e9e092887683e70c3431684cd177a19dc3d388b5174e07cc4c547a7991240541d788cb09aa49c22e2c1671766044c0b38367165a0c344c58ec11a1207cc2cd8ba708e218ec0b3811d15be2f144618cb3191204343ef83af21c20c6c0fc88e714f507ce09284dd18b5059e4688dd903e62c841b487ab0e2633bc6ee83690f561c041868167099e0c8456941f3964a2b5c6c587a682cf0c3431383691e9a434c3d587a90b8a1c4c7a487091e7a33bc19a8333032e03cc0f981669bb73f3c56b48d182e2376446883690f561ea438087131e921c246ed8627061a33bc1a5833506660adc0ca80f303e6059c1908adc8f73037c3dc4167a1a633bc3138d4b09822b4c8e881669bb73f3c5584dd99bb204747208de314160da43d587131bb633ba6f1ce4f1bc6397e33b8e5da1a613542844e4f8c4e191489591230f561c4c67784c1175d392e2dc8bc09c83376408e811706d2434c3d5871319de13045018b5b24ce25fa6f1d0d309ea496c9814ddd9416376e0b08bb09bb304745904dcd84ea4f3a6e5c6771ffd36c63c492029b430c343108f4b1e8a398c3d587a90f6632840c987130e121c9c2288f3d06660dcc06f8f86821716e40854d8ba2d62eaa1dac4cf076935ee2688ad49a9314548354d3f89a2260269dc1871a353486238888899ef2eec2688a0a999b06dc87a448b89a22eea236c46d0982122a4f9c9f309a22d72642c4d11645320e2118c7384ea334a590c9e3099e2c8217bc2eb05ee0332603c9f3099e2d6a5cdc0b7059a01ec135413f833a04fa566c0b901920782489d0211c9d243656f895309622b42485cbb312fe12c45cd490984ea16dc8fe91512431239e102811091c749340d948d783fe099a45cc8b915bd04461ae811091a32f1459290cb15ad23362cd826d04d22306076807a917b185c90348b9842229ea45ac1d30a2105be17e816e800f001c88a4429800e10a2458c0071a411e6e003879a914b001c81d48a1800e41b2118c007046122760038acc9137001c9a547af800e1eba117c007045d22660039154912f001c8814889800e4992443c0071fb9220600393c690ff001c720485d800e3a1a422c007256520de0038cf682df001c0b74823800e46da179c00705e51fde00392088663001c19847f1800e4b0a3f7c00722d10c5600383148fcf001c95647e3800e49623efc00722091f660038f6e8fab001c72f47d3800e33323e3c0071909088600382208467001c11940cd800e0332019c00700651df60038f428d671e143be466b90f62efa300c37304e60b4c1e345bf8412449a277c3571a79107e0e98e2e830f16ac8a985111992039c0c3881b003e3dc220ec5b31ad90ed62688ba886cb13345da433785ea14ba0f4d1d114dd04462d980a10555042e34793430bd103162118cca818716b469d40c18f2a4862059c00724e901863598dd880bf001c04280331e8648e2012c183004731cc0904021800e0464085401781ee04ea003c0c3000e005c0118a50802f030426a80b3000e220406186710ca218d402f87e70166001c44080c3004a008400b812106ae455c44a85ab05a619ac3f7405f81662204061806100be008400b887f1aa5) (q (ReplayFast.packedGroup 6 0x13445f04a599666474452c511b981a34b288ac5bd2431443e2af852ea207047488148b98ce616ac45c4f9d8b163e726ddc85f11be36ea641c4cf167128b66418eda93ff43a44a248159faa06ca1e7c9ff037e28b2117c227102a0d6411783bf079e0c54196422f821e047c11751039f6206ca87ec3d71da9420e23e90ab08e60fc2836c51523ad41ae3219160874f0fc41d3847ca09f16dca0093b2939f14744e750258b5610da810c6730bed40060719402891318ac244408f81a2023a4ddc0e11375071607081c4997b036465e4f738b2e3282787c1a502d9072e27281ca9c9f19c466c4db7850a36da270c19709c131fe20090828f5f064c63f41c583260712317c8df0f5d08be40a822e80cb18bc0324d43a3a2145c52c862511ed34ee87489369a4b3c4c606c3af041216924f7d04f1365169608885a51971276699489d893c73b2c76a83f91dcd1b5e08f82f50dad23f625c84ad132923562d9809b1ee5027e04f91ba8ffb48e460345718c7618642b8831485d70ab415582eb05051b5e11186d7058a35cc1118267008601ec3fe80b7213922ee1b4810b0f610bc617888af8b6623f4415cd730fcb047c236c61b24720c52178c2f10af220aa178c46d0afe1f9417882ff25aa4dd49c242f18fca11b4188863d04960d0c1a381a905e20daa3f2c11708da1f941a990009113418c23e47e58fca11b4339811d06ce342469d437f80fa0dfa40cc57f1bd51f963f2846d0afe20641b38f0e903337ac4be47e588da15fc3f284710c76350c23e932f021e126c80d88888fcb0d9c1f384710c7622bc23e932f021e126c692888888db045c23687e50c7a0c441258347117603dc188863d04960d0c1a381a9002e047440c88d491771f94188863d04960d0c1a381a91fc622ec09d8a6f005a393a4cbc9b3277e28d245dd02522051f962368643117641b43498997023a188432387ab0e2627bc26787e491770f9c87e47ed934213344d547e5981a2d047d28a9088db045c23683110c7a092c1a18347035241b483590b9002e03dc96387e51f9a448c89585b520421fb404588eb097e00523f6d3c1049618f44f188970ae30fa42b847e5a1720824188863d04960d0c1a381a9002e188446a88bb09721fb492287e491ab42e410d93c11132235245dc8bb248a22ca46ad3c1062218f4125834313c6225c1f488d5265a45ba881c3110c7a092c1a1834703523f8c85882a106d62c6c05e87e2a0d70c4431e824b06860d1c0d48fe321620a841b580bd1636005c3f1c3110c7a092c1a3813524a61f8a58dd2ef04cd11b608b910320da151483586430d26188488786450f561c4c236806322462c6c6d0c9ed099e2cfa58dccef225613044cf93b117b111b631086450f661c9c8918b1b0c4219143d487570f561c4c6d08cef16e24a242368b7ca21f12b425c8967127e26444ca830d04ea16e428b86c2a0d70474835510586a6200c822c47508fa4cbc08783bb2089440e08b906d21f92c6e58d8a5ea1fb18ec08e8471196611f4087849b07d243f41b38d09111202c405d87fb03c201ec6a987c9099e1f72444ce31111143f61a988031c6202ca87cc4cd09a22872868c4d1138d27ae4f584cf1675433e49484cf131942de1898c06a04b0c4431e824b06860d1c0d483e5204a4c7c16780bf13c60daa58dd1f1163541e63df8d4aa0eb318c21f8392a0db0474834447586a6186c23a8473016541ae7b091a4a0d316141e0841708423e3c8388434a0c70edc6035061912e4182727c0271c9d4186123826904da081c15e8077060941769518d4aa0af49a493650378b7240da497c9a509a224ba827d21d1361246648c8cdd121d27be4f78a3f21d22722822c315016540ee33b90a69fff0d5417a8dca9b9328b42678bfa94570f042d98fcb08ea28ac21d483f907e3722191d0fd06451b962ce86e49e67188c7ff4bd797ae136489b45f38b56319c1e092630876114c8ed404d809a3cca2ecc2ff04e209bc2ec82cd059617ca655c11307cf18ec1f3811988e2126a010c11904360082252c1ad0949046665581190629401e0d681a90945400617f867523360e440cf82f106dd37ae1e08deb24c53ffe312862716693ff6123877c83e7190c0f94fefa4d6143a7f3c1b321d2294a7eec4e50a11378e2388de29f8742dc1b7408d82b2023498b4fa98b6a362a7d2c2751f513dbe1b9819304f1174e2e983eb0ad53dae07b91729ecf0efc3f74f4b959a142a7a2c0b9060911e623c8e349e8708ac4f84d478b5e351a79ac3c508fa4cac2398f0588ea0872198c10d066138662298432845b0bd444a421d845a08740194deb9f1e105a6ddc51f0a42301a20dcf050835361e566850e909711c496c45d59aa648dc6dd8d871bd6212c70c412f825e0d02127c63d0baa093c2b44f3381460a749654f0588a610d271ac63f25c5351e1e48d46939f147c4e741e7817203240f343b99b1616ac71a83b89dff3f0c3d987270f561c4c9ec92d106e51b8e3398faf19fe3f9c3714e358b6a38d276fc3b70fdd3a6610282a49d270f0467f432386462fd2745c5f906810e2e0e4838a8be719d49dd85f29d0f005c1a34e63a65e00ca72ec2af0555393e2918c07823e301a720cddd1bc711f41dd88a09bbb11cc4504dd98a4a148c4504d2b9a560dd26c5c6730b5617c23cfc6730f3d328617c9138991f) (ReplayFast.packedGroup 6 0x12bc46c4c0da38610d22cecf251e3a167474d4c09987a30241fc8c3897cb3b9c6b384071d952f6608f807a8f3319dc3cc4b578b7233c25a8cb51096a129c4cc4b51935a12bc5f34b379dd23b642ce8e8c96630d4c8224abda16e02ca4a2c9451ac20ffc6ae49458806435a394d23d15791ace3948945135e1acc9e54b29824a2d32590c59b1de92af65f284dd27712966065900494a306b403480cb06dd27fe045843493df4a3c7c649eb8ce219443068a511f9211f4401821b0776301a451c5911e6920de41b87e71be91f6e45187db095a1f5a4f4d26b0a15279633991531db64fcc83d499b8ce6346433f93f32365265628d85c7234612042a6498d88fa19cc8a9928b27e63fa24bac4b9095a26424b3c0791319253e3b987851a5a487c2cf492d8c4216e49cc474587824502394c9b300ca26ba33fccc922a5134e26987290849112e71f889710890af62978111057a4bca0ddccd3246a0e5c2258744836319fc0d881bb1b4106c64a781b1022e24b433f81bb13d524b64968c89125f0ebc998492d8cfe265449787ab0ee634b41d78975036224b408989671642188449787ab0f52145c6a1899b124a12b489149a9998214424cac6210cfe25d43238edd0f561ec43d483af08fa184c8a08994933723dc55949958b66145c68d810b11ee2afa4c6ccff083216cc2c28e1892ef237c42f8109022a20da4bac67f0362044c4ba8c8313d125d626684d10226279a497c6470c4a29648fd490ba3a206ca33fc67f125e189c485496f81120214155496b8a2e349476e49679a32330492a492f8cfe24ba1e1c5af0aee0f0c55e843b08a641c420c492f925e253e3f481b0925f06c4089892f21962762496c11300f241a420c93e108a64eba492d35113bd24366bd89d090cf02c405e83048fd7237c9b48ddd19c91fa62d788df079233948ff8ddc8dc7114c20c467f822e06c21f3c5970dc508c628b852d23ce1a1a110c21d0cfd06ee08981b190ce08840d8896f096212e459b8b2919120f9c7fc83af16ae384c5a841b1921a11fc3138221046225dc32387b30e4e1ea47a487ab0e021fa43f58867220624c449284f306ea453c7dd8373036206ec22882b5099e1d9a492c9a90966319c4c3490d8c4e088411886470f523d244ca9249133d08c6486823110ce12e41108627124a191c3d98727125a4ffc504492d99120ebc31386470f661c9c1f38ff922d6384c9ff8a32924b08845b183e719122e4c7fc9168921b0884313811d121743240d9423190ce12c4110862716e2191c3d587b30e021c9c88193ff142d08be2678bd8844308848ef890a84430884117896d12162434238811d08fa08c44a7490b844208bc485890d924a133c4b4490b845e08844338967095225ac256928712c908be1178867044224348ef890a921b08bc43384b904422434485c4b113ca133c597422f90ce088425884b9096e08bc49691df121524b65988ff9164508be4338221097208bc486cc89075e4cc46338b24845f12c425c84b7045e242e9438b1e84630ebc890422f968a2cc459183e7191249cc5a3422190ce08c4117890d23be08847a1890a8443189c32387ab0e020f1423e80fd08e624b446f82209217242c494cc91041227c2485c955095a254a117c231045e189c32387ab0ee61c4c485847108fa0ebc69689fe921708c4433890d1216219c118890d12ea189c49486470f523d243d587731f960f048a086131a3626341048f1313dd26367e5861b078245424bac6270c8e1eac380892d9f624792486c231045e047431386470f561c4c8658d3a8463219c7ab8230844308846dd48b9991e2842118c23110ce12e4258822f0c4e22e47fc8a650c8e1eac38990e89173189c5b486470f561c047d88ac5023a133c4fa423190ce3d5c89c422f921a08bc49691b70c4e25d432387ab0f521ecc3b98f490e4e08c464483af1a5a22e44f74231a36e08c4433899b1217303432184cf121612b44c6499b8c4e191c3d48f49125a46dc4868359125e3f2c7a9867313dd25d68db8975125f145c3138647226e1eaa496c90d045e46dc118862710ce24a423891b5125d24a649484d1133524a649684a9125146de4338f57121a08bc89cc867097207cc63388670962189c5b6830d236d24361188867121a189c32387ab0ee6432c5158953095a255464491df23ad303649484ad124d243643384b9096208c431386430c8e1eac3808c0d23be3e447d8890c981b189c32387ab0e021dcc6068c89075e34b47d88a2b15ad303631386470f561c047d89138846304748dd86270c8e1ea47a487ab0e02190c7d887d1181a256c1188d4b12c1303632387ab0f0a30328ebc3af1a5a256a7abc6270c8e1ea4384830d066a051c9a74c0d8a2e3b746068f56a3774d9c43384b90c8646ec9438692a37712dc31386470f561c043b991bb08e211f41d78fb11a5a2bea8ddc6270c8e1eac3808fb123e946de32387ab0a2e3b748f384d6a35314749c4518f836e0f3a8c5c85f2307046c0868836a303217c8bfc11b021a237c41b423190e6043411848c7875e231a8b7c2750b8e48d28b5ca3927fe26da63fc39518fd45a69398b8ca2ab11849d9462f8b1618ba15fc2bf04a14546196914188fa197c66590e30a11446e28b911aa26f1dcc89b45f38b2e17ca89cc9d3099e2b8289bcd2d075e11f423593dca253)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x148e0a2865f19e6148c13d8367022e14960308ebc8a4709ec0a2865f19e6148a252c6d707e60fc406580b900621292291c1b1064e0d6432d9389023e043c29288970a463de405e87ca8fc73bb471581471bad1f862eb8ec28fbb19bc67947cb8bba1f2a3eac0cb22c91f2e0448367123a20f46e289208c8342fc86d4145823a05122ddc0b70172177a2cec2c3060911b62cd85ba857f09c415f826c828b045c0a2432d937e26e472389b4865320fc75e4223837206dc5c4414588da0cb410d82290b3a14fc05f80bb044609ec194814500ee078463387e08a7f1df4444414586ce14fc0448085016202ec05e87fb03c2051468c87cb060a1f52194c59d08da0cb4114821b04f616142cc82630652319c98086410fba354c3f1877d03621fca3f1c889017602fc3f0c4f10a151f7656687dd20c602c405d81e08fbb11f4309922708311f5674b8eaf051236d22cec27b06ce0cb42ce82631d8116761968229043609ec2ce853e8f9306c48df45d9935a06f44bd432d88da48fc196459d86ce1762236c59d17b201c4058846d043614fa3d2cd851d8516762ce827b017602c40f083670ff6021c6a987c91bda1f72359c9910d6626ca3b4c5d703624fd476146a1928a3c1c6b884011df918661dd8abc8bb31fec0f2937b0fc213343ee446d88da0cb22cec5490fca0cb22b8c0cb1e89152610d82290a7f1e946034535818e02d418244a5860a4d4a23ac38708310d4e9fa8ef284f7045c13d42bb8576342218ac1991c150c4e33b8d05112a07646e181ad0a1d08ce273823285973a2c0af42bb8bae002c130825f0d110a762cc908084f7441413d84750bb20ca401083c11f962cc430686130c2e11cc05f8a6f070e095c906427b98ce0082119ce011dd508ae2668c24828b359c71581451bad029e2668c0a8043008430a8657053a3e3412f8f7b2645008614e80a708fe0d4c1b8823300420cbc85c93c1062218fc104825f04aa3dec0af93bd068e010c03d8263026a3f4c84c821b016202e406780b310fe09ec3f18c510752400c11582bb0b3a3a6c7408f251d6236dc2a442bb85760fe46c289c11d3a3a1413b8eb2857739fc78b82bb1e3508ae79b8e831e560aec78f4021846608ac08b88030042007c14e8f7b00f602dc05a82fd06de057a119d2d51ef60a72115c2cb053a029c1a988031fda08ac119860f0c320c4c7bd9341062a054425089ef0a8214fc32e9356862b3dec022807b077e0bf490a854085970b2c14e80a706a6200c1118d7305ea183c30c83131ef64d047fa839102be15c432e826926ca29649f188d50faa0fa480342cb814e0a7416582630a6a086c12f80470412131c1a98f7b11320e4432e8315022e18ec03d80b90d4212946ee89e2894b07cc5e88bcb1c8e2f1218ac29d0596011c26380a704360ca41a98c0718be400c5a942cb814e3fd42638f8d053a011418a83130c1e186c7bd80a70ae21da4134815f27c60b2c2a3836f07d212923b4c4c70ae23e3414e8045062a183c30d9071014e03b412c807b0ed2054462084a08ae33e3414e8045062a3dec053825d04ca166c2b8815f07d20b3c803836e93832f045e38e47179920ce6c28db3138114d631b8832853b04741a985350c2a0cb4111835316a219dc29a8615065a0a746678c3c8a6b2d441a98d1b220a42e4053863f06222d446678535068e07d49e0824b1912043c6ef8c5f204514d61a986770712029c1c881df1b9642e431f8311102604d419e8471191237d47bb887f0a6a49dc6928e0c999f029c882863f16a219dc667837d1b45333e2068b50988334e44f7843496a31abc0538ff5220a42641a988ab16a244141a98fd30b3642e410d80a7062237d41d68281234a175c8854c0da7ea3bd25a9c433086a19742d98c0d20152d4617891be946f175c51b48b7a56e0fbc45b849e946f361477a49ef80a638c24f5c39d1ef9236651b84cf18091b5e46c86d707fa101c77d48d99df235a42008ef6917f18b45ab48b781920a9a459cde9199e35323dcc27f040d029e08e80a68f3326cc5a993b117d91b5e6b583f91add029e08b80a717b202c459845d9a1724412129c9451aad029e36b80a721723e342638313180e0eec4f780a784a61ee417f82290dae0d4c2ec87990146029c68d456f9a863552129c253021e176402a867704360eec28885091ef20ba223ac24b19fd094e2ec86d708fa094c263847484a719dc23e860d0ca2185c3098329021e047c104811714de08dc0fa877d19e215bc12989eb270a236445988bf1b2622da46cd0ab0fb6236214ec29d201527ae2cd825719fd17662ec8f8d06261b5c85c84c7180e0eec4f785d9822e0d4c4f586750bb201846208c868bb327ac92585950bb127ae08b8b5113d60184115859b1c32362471f92791e413a1e030916096a33a1c5a8938522092d4608b825716a13a1e08b825316a333fc882406196a2018236bc1170dad38fe03085d71e7636165e48d849c3338645a890829c33018457f84e71e7137761dd8c7d180d2d464be8b509b4339cc0a48dc692074e5c48180d11b5535ee62280129aaf3b4486c8d629a8739b42008e708bb342042ec4d3f9d463a841fe8d569a7734fc4934d258c860bc42cd4cff862218f41a18363062218f47434cf187523de49e94c8f859e3f0a641c0d9038d30f60538388987311649d648d98fe6) (ReplayFast.packedGroup 6 0x329a161c2c317351e960268c7880bf012c02f46bf81c21afa012c04b00491da612b89dc8e8b135472245378a6e2a92374ccd126691b8e2da8f4c81e711440794619a3221782141c2c5213a0a0c01687bc8be715e499245e1996611c46cb8e35024116262738eeb1da23b8c6b1840115fd07260e490d48a7f09cc66d44b7879a3d9a252c2f5001511b607682ac882b16c4156438391121432195c4d51f7d0c0622e8d1c85b707bc36c902e8577317c0e0427b84f61872145c4370fa6144213dc2070ef908a62d485890dd107067bb8cae83531f1c2844145828a12dc254893e828b250c2588a7e823f43e4513404d828a0c44026824b035218ec1a1827b26ee0134188827b0c76092c1a19193026e3f8c09a811f1a4106a608b8145009a18f4188824b021f0d0c8c980b38352005a026c145062201340e08c4b08e2043c32e865f247231f405941c1828a013431c831105b6043c08b92bb048a1b8c0e082570ca5086e6e484d1099a288a0fec4cd1529013608e82bb028a0c4484c804d04f608a431f81fd06020704195824904ae086c04580bf26ee24742f0828a8437051418081c104361e92195c1450382086c31f831104f60d0c9bb87a48603047c08781450c7e3d0c2d583110cb61b8c3fe8029094908a608b83010452051484c82bb0be616ac13d832b0ce618641c1843a8657045c026823380c208ca180c14521320aec2f985ab06220704087811f0cbe196c195860b08da14fc18082490b5610542d586830bc2206c0649046860316ac1338301238a206c3f8843a8a7f09143b4446d822e047c41f42bb828a0c44236863f022e319c7a182bb023e3d0c18881c10fb62332236c46d0436047c08b804d04f61d1429f865d100646fa29fc3c125ce14fa3f6cd450cc51d167a1804d27ea175c590446d828a0704026846d0e8a46fa236c14503823d0c08f810f022e01342eb8311119a0914430833f08d90cae1888117190e043c19592bb1b761f6e12286e28bab09542ea807a8f93456c63d818a8f8f4a542f547bb816201ea252c4a50289148e2918c2e809b22bc02643798066226407b849e86b310ec02580a3086602e48a6404d9e860132178c039274d0136178814506220de413d8359009a00a401580bb0a4e31646fa404d821e047c08e863f0b560c4413d84a500620eec37192550382028c02682570bab0a841a144a58c7e0c4413d80330166091432f83430baa0d1a1acc3790b5609ec08e85f306b2129408b897c86b30de408e85ab04f60d64252c673022e1ab4252435986f2051408e85f3065e09ec08b81e506b2021c00c8027010a02c405d807b027615221acc11d0b560c4408f810f107e0d6412292bb0c16086c3b4d15f0f711b8e08f810f10c11ab618087c88c33028c07487c88bab04dc8ba42d185a21ab22a4c4e70ba9105632f85f704b63402097d26b09e21f1c097437985e2051418883790c86045c20a82bb843615240158527057637d22a4c21b021e18fc1888c89057621fa20ac471023e0c4413d81c10cb637d423e83a30a4e091437188cd04d210541334379822e0514188827b06f2152401380bb26ee1ef412b8ec08a9315241bcc61904f6045c0a286430622047c087876906f202ec3ed937702764edc7e54769848a1b8c95d88cd04ce09a4306908486f3190c0a28619022e047c0e0865f04f60de4831859b12fa23343fd824904e20c1493585088dc714d496490b1274a081a30cc2f10fda09ec1048117023a1da4087832b0dc6203c30c8c888ed3188432287690f5227ec7a487bb21b6265a3ddca31135e1eec5f447ed828a047413d8643022e26448d289f722463f343f6895f272526460e0874522c1218632d86610ffa149c019861d08f64b9a401c50924d612923fec3bb1ebe332a3e5c6250c462fa2371c6e30ed3191492787ab0f661dcc3938d9518622a948f88b928dc717f487644e18dc610ca15cc2b91a3503ce07984e08447088c3b481bf145d1f2634190208f4b11c43fe476992f6088c50046d78b564daa359cf932431176622e84f087071f2c40d843701ce3fba1adc9bd0b7226fa1accc0707760de20c3c5d91269059e7b685f0828b059c62a81450cbe059c1c1835906b6061a1c1c27b028a0d6c3e44327809201ea0b3c3270782059a193c167028a197c4308327070512969f991c8864f09ec0b3814506b20c9c19586d70b0a09ec08f810f20c20de608f882282cf09ec1b381670f4a12943b4816710060b6c13d814506b2204c1d783670cbe045c3fd86512602187c19486b313222b6c26a83788d671acc4d849919a5a424c4db492187ae23562578ed091134abc89748038ed2051432f8d368ed3059c1c1c27b06ce1da20b3c4a5028a198413d87dd07064e0c0b3438387060cac0a247cb873e4f546c3842c8daf06c405e80bf0f950e0e0a28661094a0d6c32d865f0dae0e0c40147fb8cbe1fea401c3590cbe19844d484368707022c1cf83830ff73dec2884383822e301c9f98511048e0e0c13346d7828a332c64481450cc209ec1ac836706b6311440186d68f4b175c3d2452384ea2a8a252c14506561fec291814504f60d9c1ac835b0cc2045c08f81e5260220fc9bd8d3b094a49e435044a586ce129241fd07100f6200c21b80b91b3d200e838843a8ff7148c13d814506ce197c6dd8c4b0fe706c43f2c5d708d9)) (q (ReplayFast.packedGroup 6 0x34e2cd89b104e102b693c8be4811f3f241b8806101a605c475e8363011e45842a2863d04961cc4056816f0086046c03d89ef05fa098c629416f9c4e068c7398d6302fe036417a91ef02de3a3c21e8f86834706440c78dd3034638220bfc32f002e1b72056ce7306c20dc4197837d1d520acc12086850df602b40218f6318a502b67398ea90566358c13380db05be0a1467091192599023e1b1836106ae05c41b8867505fe33f436a8ea9019a023c6b180431ec636b472d8b110f6e403c1588e8e811f10f475486750bc60dc40478e8f25d6403a047c0db00ae05c41978081015a0ac41738e730df21bdc2a38ca50e82374c04781951b5a05fc70440d39f9201841b8832f0a92010c6d6852506c20d8c99d8e2701a6193c2a2863d04961cc47398243050a0bd475482b31091090e1b8832f04fa3a3c12186850df640d45748ea88c9f018499d916105fe1b9c4e445499f9201842a491610cea0bfc75e836106c6193c6bc89c88c9f01847bf83f30b11152631e87311d7a0d848568ebd06c6092c7398371065e1cec34286fb0c9e26dc00b816d0242012c2a4464f99be078c0738ea9206a36b226cc4e70bae361457f8ef283e313640f845758aea193a290c521079a11f226cc4d90ff514862d88521043e15021e6c617079a1df255ec63f15792c2e26d85f2960b114c93c8432959b19bc9ed45f38c56468c85f919c85df2b348c8421d8c4a188c5f041038af214748f4824b212e116c08182ef0bb9040e125851d0c7a15e48f48c750206425c22d85f3043a0e7429d931f27750e2e23989f11e0a3392176c4d91755043e31e810e817f41c427040bda50602fc05e80bb09da4b02141c67107160d54050841d0a5e044474482ed21360a0a566c471161610a221acb0508691906320904a811b1c1437f86f3210e0a5404691aa957b0c6496f4aa38c7a1cc4125847313ba26dc0194a838cba19841c84a6f82361cc435c4a5f83be10321c5c35706c60e2a518c6170c3629ba513c5992065288e2dc92930ccd27ee2398b5a93df22f431e87310496277423e89b7257600cc1ce911093db1614125807500a209b24dbc31901ee26da4eec01b265e186c95d482f8f7e20ba4e6d051212516762dd859c939316ac4e386832201271e2d580cd160a206a4e2d03f08f927062c29384936f092c8c949b180a208d2254c4d1099a12a4507499189823f5a4b3c317279911d605c84748e571cac16e494f8112021415448ed98ce4642126c24d2575221e95f82c5068521fe1258133254e3d3c96c91f3110d212678c82de902b095c16286de8f7b16e44a74731805a0c5c12292ba8d733b7c41145c3809a319c1e08fcb0b86259c9a346458d72318a2dfd2fd1d8114de6bd8432871b06c4005c04d00150c4e2dc8d4b129e1efa0e8cc950b3d051605083570cea0bec64390310d45002e3c4800b06d21eac3b98145075e34b42d980a1036616fc7d641458f12427c005c78906ae002c0e881d5028a16ac33a8c871eb6046c23e83c100f61aba0a2c38d0f12002c0ec81d106d21eac3d48f4919121c040a28537224621fc987400b80160c4c3c4454d9fb601ea005c00b071b0da41d787ab0ee634b40d9935d1322297a005cc8900161e241ab838d0cea315a29bc1b326ba2a6483e8a82871b0da400586210f12044c0a288150f561c043c4835710fe4c3c2dc838c80171e243988621028a19143d58773001620542d586751a5a3d6c636400b8c421cc40a286450f561dcc40a8d2d075e1e24476800b249e082469a889d02360434647900f0a6e1ef47fe93d70c3914de23e903f0ef9002e52c878906ae4ae429b8675190e0bfc00545378e6218840a2864513820dc47098621028a19143d587730a9a14da398c1130f11153602085151e661ec4347877b0f5620544d885b71092336c82793b3136e153415880e305ba0b7c82c873093631ea438487ab0e024c3c9ae89b1157e146457549c18f521c243d5901d12ba2aec28c8ae6936f1e149ae8287246a06ca18ac9b7062a36f24dbc195032e37524d8c78526ba06cc4b093cb12b90e363d587731a5a0ebc3d8868f0f0a167c2f4842305a610cc32e838c932f182433145379e2606cc8e8853693230da43d487090f561c4c31093451a9236c464e498da6c23f624a1cf010a9639f23c4c789036123361e088ae907f0f04284847d0a22438c6608434901f16d44a747898c421e2476e83af101e0d541b487b10b66042c41f821b115f0d5433b8f5308f91e2602681b30f120da43d58701099e3ec459f4789901e0a141b487a90e121eac38989ed107e1e2451f48998cee3d423c4c1b30612188479e8ca90f120cca41fcfa3101f0134407883f06d21ea47a487ab0e021884267887f151e352c987487f86d21eac389877323a206cc28b8f13125a3f9c55f483f901e01341b487a91e92188441f89c71a962722407c04d101d21861e0898c907f0da43d5871323a206cc87489cc901f16ac40785b52201203e2d583690f561c044a781b323a24732401c803099a133c4e24803951213444e147fd953613444e447fb89b6283a3f8cd9523121dc23edc57f278505160a291d123e9159617f857f26490e0e0ee867700f20e0a23cc02f08f111ce2399238868b0d142b244499a1206b41608615089218241b78c99068d1f1e7f180c906ce092c95c87bd9932) (ReplayFast.packedGroup 6 0x6c224ac28317a21524505804d092915262678bb08917452c7de42838a921ae45dd848b05062622245c48b0226282a245c48b0d7319bc35c8de516551ae633786b91896031235cc6b909ba2ec235ccfbb0f8a11542a44689824a202c62d870d09aa1c8c695464f8b064ada30ec6ff1f6115d631a85748bbf18b419992a31f75167e184922c8b13202c863870a85074e2c5b2867106160a0c6258b2b0f4e03121dfc4710c6e32241df88b709350a0e1418a7906164a0c5dd938b16ca4fa45e1923117990a0e9418bbb05064f6c338859e8507162418592831776050c141859fa7162d92141cbc3179a209c10482828b134a0c67b456ba2f641f22a4c04d15b912565e18add23a229e424a854784124a6224ac643022209cc8a440c5818a1252293cfd10c8d0316062921b0a4e222c3334527818a2e842e38ba28a4b222c86d450f8b6a222c8a744d98b2a4f0a060d35d018103168ee80c4892b013456840c5818a16d47a68ba687eb348c87440c5809a2b448ee8ba7018a0fd45cf91e919222c7a1facba30a2e410a062d1dd174e2e8c0268ad10412085c5cf821114da18841b487ab0f623b743c283af0b660fd42bf8ba50b72042c062859e87eb2e9c10b8b9f075e0e34125856b188a0fd2247c62d20ba0cca243cab10422295a1afc0190f7506160c2835e88ab1c1c7de444d89b6137a21cca1909be280220dc05d0106111c847423b856608ea1e7c0f718be1e6a1dbcbb5037e2d7a0dcc3cf03720eda206c5b91e290ede8c78b8686f70e3431e80a8849f237447140a9871a02a480d889c815316ac2bf837b049e02a41e083cb077622f4089901b108a196c3448d0900861f221bdc6751a2a3d62054c57f049611f4309861b117a498c80680a886c7357c1a9cd650992353a19fc48f0aa90ce60fb804d04690c564e6913c84b7084412d430186ce342217ec6730b56203c2fb42e78422322a16fc6770e850a7610891ae834f069c287425b809a2b0212bc27512990926124825b145d09260268b0308e211f41d791df1832044c1248b4d04ae09a688f877884b711cc4838471265e09a4019804d02e2048412d87790e0e0a745a687e727990a760268fb11605096e238825a84d304242388249169a01345818fb10e0a1ddc12dd1df08fa0ebc60c82579a5a308a124cc67049226dc23c4249809a2c0c238847d075e477c60c932f08e6241c0908c2304922a7445282570222309413985b90edd0926108824884af0be4452852e849346bc6114243892a123c7bb42338ab23db20efc43f0f45073682a902d090e11349c790f6839300ec03592f101b238720d4d29f0b7644b42ef416f88aa1eb209dce231e960fca087c3f307e202e49cd408f9b2e0fc203acaa301b625f40478e73021e3bb4197804304ca098c6d68ea91cb60acc03a410f848211f493c858881b708cc04786390e6218e44ee89fb019b365c09087e7162d023e047897d0c42139c7758fd515dd023e0478fc50465023e047824b1d0e4de4122824b04b6095c29780cd0b6610ec0258822819b3a1c31c83cb08f60334090408f84963a1c9bc808f048a1df41e5824b0b3618e430d93c904ba004c26c408f848a27ec04740cd86323e82047c249048a09f4125859b0c72096c12e80231b2e0fc429385d70c3a1f9c1e5804b106634fc4fb821b05b2200a011c38b004501d636c823a8047023c09d808f019a018c06d80750045036e066808f049619dc288802503521da441f40cd811e033403a80db07ca092c3f3810e81b7023c06680db04b204ea06dc08f227e07240b7808f019a0a74120908504d20824537861f09ce068c32380db1de107260b7808f019a0a74120908504d208241658363002e450c03a81212542187c27391bf0c8e0724778416f811e033403a82450efa05bc19c833f0c3a1ae47cf416f84ba3b02066c08f019a18f412589c10b0a1cc417a826d13da08d2066c08f019a04ee1208fca819b033412d8245011e05bc17e82f519460f0420d40d3a69a2532066c08f053a04ec137859704ce0824069836306c20fdc00b81df019a0cbc27381cd1c52188432380db9fa22bba066c0170d6207540c180cd09ce10f418a80db1c022f5c8cf832281b7359473a8eab1b5e0acc06d807d266d077e10481de83933d540e442418c1a28c20efd1bf0c42191c3d5877321a607265eb81c91b2a415a0e4c98d064504ee122808f02de04ec069808f15060cfc19c81c8839b139c70088c9065907267cf861d08f6138209dc0d3067e0ce4122813b011d068e2eb84e71c020d4a09dc13b02df046c35c413b9efe489c09d8f9f0c3904ee23d841881a7057c745808f01a63b040af93bb04ae009489340d3a776057c66080d3019207246cb842d078210e2069c15f048a33049dd80d3021a046c01983b70875034e1248f7f0fa64daa047c08f0cee14447bd813b06fa034c31e87310496023c13389b106f62262069c08f081a023c09d81df1f920df4069927706f6166c33b8c8681a73dec122813b011e0dec1be86771f92034c0b78815278505be09d836306c2023c33b837d03be3f240ec837b048a271c069cf5101a504ee04786770a22023c0e6816f0c7a092c9fe929d027505be7bd808f039a3f240b782ff0b363b020b7c67719b22e749dd816f0682099c09d817f805a006c11a416f848a092406683012202))) (q (q (ReplayFast.packedGroup 6 0x156421040ed80123554739804f1ce202d40cc8e6b01da050c6d08cf91cda125c00b40ed816202e402780b701da386c3ec8e67001235541b78e57050a0a341448e4d19c239920ccc0b10172013c05b80ed1c361f6473380091aaa0dbc0cc8e57050a0a341448e4d1cca015419c85391ced08ce21f8e6e833302c405c804f016e03b470d87d90012355473880b519ae050c6d0801701ee126424b849118be1e6c0fb8e6c81db00246aa80371ce60dbc9ce8697194a0662004c0b501ca03ac6cc8e1b0f8e03946cc8e71067e39ac0048e6d1ce603ac70d850501da399c027836f019e30ec35386ab0da21d542318915015639e46468e77028e104c11984971b8d0cfe0048e6d009e02e466b839d08220fb419f8e76801339c422080eb1c3639cc1b780b513761d3c3a6908d194a0bc400483dd08fe12146e38151002d0bc60728d9901d6066470d41f79cce393417890b5187d066606780b50f8e0242093c42f1cdd03fe0748e6701ca35547388e6d08820dbc06780b9016e00ec07f8cbf00d6151434a869f0cfa1d5409385e30bca176c73c41279ce240b4399847f01ce386c0748e67088201741b780cf19ae11942348e6f09e613a46f8807f031e39448898e691cf2154c73240ff81ca03a4137404f9ce239d402784fb1ce5013e73a81f71cda013c6cc80ff1c3603ac2aa40ff80fa0174738844306de033c09380ff1ce2110c0cc8d5501da399c1588e650f921d346528c3f0d3a39320ccce7108860dbc06793ab006e0dbc33e876c81ff39e407f8e6701da35540778e1b00ba0dbc738819909261e443a785cf07c1124e07f8e6701da3554738844306de033c2e093ab07c30dbc05a908d0cfa0f848208dc108fe371c0a180168333386c03e8e7108860dbc06781278f5e1af207fc07d00ba39c4221836f019e0ad42f290010d7e1d343a58e1b194a1d0462e80eb033239a46f88d551b8e00dc07f404f83ee39b402e8e7506de39c407480e71cce386c2498e6f0106013c73c82b50bca1afa027c0e51aaa39c473a836f024e013c735412788864e7a027ce6f0106039c70d819301d2399c0728d5500ba39c41b7804f1cca0ac409385670d7d013e0278e6f01d203946aa8e710d060bc414d86c506710bc66aa82f11c991a0e738844306de033c34a869f205a1d5483984690acf15142f185ba8927124c34f875506de39c42218682892703946aa8e71085e159a0fbce75092607dc7c78e6e8ff719f46c741f79ce2110c1b787c90e9e1d3433e8cb7194a07dc73380e901de03b46cc8e1b1aaa00dc3b6d39d1ce507de1b78e7119ae0ad41588e691cf239943fd8d99187e39340fb876d1cd601546c7880f1aa91db63b68c3b099205c47878df0901f02e4058839d082200cc1f78f7d0ac24a823fdc0e51aaa39dc73c8e711b02159e9d48e6a892739c473a84430926366407280e70f92355470d8e7106de033c3d685668f930dbc7388683819e118a2b3c0570e9e1d2c33e87af000601aa249ce711cea110c1b784931c3603ac43a8d548aab355401b8e7108860dbc63b44939cea064c03e8e7108860dbc06790bb035e0dbc02b8d5500ee142c454436f9ce202e466b83f71ce6102c20283ff1aaa39ac7368e7701da0394075839d1b02399c6cc8e1b07da39e42f28505056a1a0c73a836f032615542b3849300b2371a341ce711ce6102c6aa80ed1cce0ffc7368e77080a39ac6c08e79056a11141fb80eb1c3614140728d9900fa17940678cb11b8e01640c890ea86df39c473984051cd6102c6aa804907fe39b41ce836f1cd1159e738844300fa033c875436f816a02dc05887e706dd154e2b390e30aa61a0a3e3c17102e605b46f847bb82d237c23dbce57187e0a141448e4d05930b2473247ad829639ca07fc0ff012205c47cd477d854e4f923b7c0a1114d17f613a85b906961b0c38d85fd0f8a352a147c6f1051d1da62dc90ef23d514b631885b70a2e41e4809866716ae1dcc3e087c30a5a1dd4347904f19291cee2eb8ef48e4721ec26c8e4f0bae12921a8cfbd0dfe421c185835d022214bc13982d306a244d40ac81af19591c362dc852f078e082413993cf223a3d043c347038a2e44742ff86c2837306e449943498fce0d2237ccf752092175c68486150c1212947f183670f8e4242300c4fd18390f368a38fea84534da41e68ce482eb3ef437f8701210e1c843008c9c814f1be418e870d05a6029c94d827302ea0f1c55482751865029e38682d3063a029c5ca8769193a1c4c3908723183e1cec3818aa924fe0b646158c35045221ca381c7030e191da6104870d04e60a1c55481110e770c740ba470d814e2e5438683728e47029c5ca91971f7228f408989b882eb029c5ca8b0f147a3ef46e786ff210e05d48d546fb8df61c3680e87208df70dd41b981af05a632b4297815921791bde33a886287eb0cc443942cb8c5a0fd2053c0a70df60474587867703b230cc1658d7915510b2e7de8fb30ded029e0538c1e852f0b1418890b903ee0a5c44392bf0c7e0b2a37dca3d099e302a37cc04d161d1bde185827506951b9e31585b923c105be0b78834821f01340d9402f87ee043c93c83f1005e04f445946dd92b61e5c4b046b9803a4c722a4c0330fce49ea24ac20927d90a0e24a8b6500422b741418fcf17a1125624a828317a23d345e6828317a216d41b88bc923d2) (ReplayFast.packedGroup 6 0x4046e381130bf2386c28292da81d339cc73883f701d2319c1e08e6b025a39b420c813d020a049c6cc413d890a04040a88dc6825b00342098d5525e21a7c3aa812b03be39bc22985591cf211143d14127878239ac63380e907ee39cc738800d024e39b42098d5525e21a6c3b084bb0257141427d8e1b1cea11647b44127878239ac1fb8e731ce200341e8873308321ce43b084bb0a0a13ec70d8e7502aa06840c1933a820b1ccc01f872a81d33a4c07441018902121473a8f6b1b8d03a663380e881db311473740e9801a139c91b8e74819f38041c6832280ab100c02a40cd88ce37c202ac12d1b81000e0018696801b003473840358242009607e847c801b003401a8e1b02860154021804d004901a60258183190200847c54055801a00d470d8cc10306355402a8143000201a40ce8c81115e078a02ac00d006a386c0008cd70286060c66084310db606746d0400d801a0154034cda11aa901560348e6b028600040248680801b003401a85f91c35003601a8e1b033a050c1538abd08fe00d470d819d00aa01a47358d99028600040298e7721f6033405980870112022c6f88e651cde00340b881e102420df41888138801b355401b80d71cc200343528e79211a3604736856f11f103366aa803700a611fc66b83a107460e7c1ce8d331cde39b42b7935f1f1502ce029819d204e0d22057c47f07560e747378cc71cd902ae0458e6d19ae1e6c0fb405580d239ac0a1800100aa01b687d8e7680ab01a473580ab009a366406b80351c36335c6aa826704de00dc03680550a721a5c6528da10bf21cdc7c5847b0c7e05c446287a48157050c00083f724ee43ec04bcd55012b102c73940699b32035c0a1800100d20fdc1fc84071cda355473b826300f60994726801f1cce0a3461f8c490d5239e482c82b505c501a66cc83af00d202544ff8d55007e00d470d803d275231dc34b8ca509a230ea04ac0691aaa399c6cc87fb0d4a1d3c2758c3f122a0a141448e4d059239e2034cd99012a007c0238e4d1cee00fc03482651cce30fc35286ab0e5e1d5448a8e7918920b7473640959b32050c000807b1cee01a62098e7319f239b201ec445088639e43fb8e74806b049c0a187ad1aaa0004022807b078203dc0a18c8901664a9409e400588fa3224120922280071cb416e4001816202d4001860f015600046cc80e5006a05c400281430efa0c4402580cc800b00046cc80e51aaa015c0748e67000a39d40558e1b032639c427f844300060dbc06780b519261a5434d869f0da21d5408281c70f2237c416b8c5c806b00046cc80e91cce03946aa80051cea02ac70d81931ce2110c1b780cf007a1b3c368867d015e399473b806903924c840358e6b1c9a00d429c829b067101a600180011b3203946aa80e91cce39c40028e75088602ac70d8193007a1b440578e65040601a408080b5016e050c3be8311009609f404b8120807b00046cc806901ca001473a80ab1c36064c73884ff0006033c05a81c3028639a419d877c8003001473a80ab1c3639c427f844306de033c03e84630e9a1d2c3a88ca50da203b40e28091000200f401b87af1c9a355412f8e6705aa0252076c0ab1c3602d43e340ab800a39d43588df1032e000c05581f9016a02dc05c87d31b3201f40758d55006e03bc7338e71000a39d4221836f1b1e240c34b82b1194a399413e828509d502ae05a80b701721f4c6cc80eb1aaa00dc0778e6706de033c72689171b1d01a673880051cea039c70d84ff01ca033c6e393e526fe1b3c33e8068800b0014935404f890a32f2002ce7108fe013c73580ab01da35549788695205a41543998e6d092e39cc6e380051cd103b6055804f1cd611fc1b78e7101ca03ac6cc8e1b1ce6141407686a50ebe12ea076ce71187605c40b991071be102ae05580eb1c3603b47368497024f39cc0a38dc681db013c73580e51b3200fc738847f0e661cd465282f0815711fc0278e6b1ce235540558e6d007631fa055c4971b4101a66aa836f1925013e7398e69000601a46aa804f0296368470d833b0e6d01a6001860f0c3602c4024806909420e743f38ff680d3000c19d8ff6809f39a423f836f1ce235540278e1b0a0a01a46e384971cda325c3b084ba80d3013c70d836f000a1574004c69b192500160278e1b032211fc1b78e71019e04ac35a832f000a0d9c1b88008809f11fc001836f017202d405b87d31b32370434a9055009e371c2338df1196a07548ad404f80060cec08088e503b64a0201cc6b11be10026282814b0ab64e72001ce7101da36640558e6b000610fc093400381da366473980091aaa039c70d8e710a0a0dbc067800307264e72001c00308fe02ac73580ed1b32039c70d80091aaa013c73880b119ae001401c8e4d00d239b465e8dc7093212441e74069800611fc0768d9901ce386c0048d551ce6013c1b780cf092e371c0c89018800739cc0048d5501da36640738e1b029639c428280e91cce015c1b780cf016a0664736844100d239e415a85e520024e443a580030e82063c7708df080d303b46cc80e7009e39a405c80b500d2144433b8c6e833302ac73580b9073a0fb407fc40f1ced02ae73980091aaa03b46cc80e71c36052c738850501d2399c027836f075e03fc0e4869b0d3e1b443aa900103be39e473783a50f9202ac64183711cd24a048848c4518d2)) (q (ReplayFast.packedGroup 6 0x171c7c040258366009449b83690f561dcc0d887850f523d2401b895b1e26145c4968961036218f41b487ab03661e143d48f49004a00dc4ad85170afe02a40d9892309a20ee44ac4037806e257437191e8806f06cc8d19185097e255a012c28506d21ecc39387a91e9218840d989510f9e1f348528f4d1fae0dcc6a581930b92172c13c401f8062007c11a401185a616d4826400d8a36171c0034009881e49e2003c275061a1b0a002c2af0829000e3a287471c9100060048037000639b40008dc7191211f42fc850b03563fa2000c001006e0092000c0371cd639cc00084051ce1000609180031cda00dc002800919ae00ec6f8800700023554022804d0242322423e860d0c36142c22c807927a5000670d80371cd639cc002800909e6003400080670072055c34d86d10e7a3664042804b194620ac0904007806e39ac00280090002335c01f8e750a0e068473880551aaa00f40088d99088a328c73c829f000e271402f4055808a05540268120807f00ec6f88e73001213cc00684830e3a4dca01dc6b10076142c004403b806e0014083847c807300ec9ce4003806e39ac7398005001213cc00683fb08fa03f40018dc7090a4c4c3ae9055039a119c3dd8e74800700dc23e80fd191239ac1ca8e7307f600342fc8e1b26b639d48b981511aaa00ec06c800300d500de73880391cda39cc1ff803f00aa355406e803701ba39cc1ff8441047e002202ace6d1ce60ffc09e83c1018900fe7368e7307fe110400484f3001a11fc25d875d0ebe40b43a788f9007e39ba027c78b0a1500fe2178d9901ae118a01cc0531ce6001400484f3001a00041ce80391aaa104403d81511b8e02bc7388055097603143ae81cb20aa05b406640399ce200fc6cc8039007b0034739840b1b821a7c3aa869b0da21a5c65280d1000a002427984630886111421f8e751cf239bc0b4808b0f6e37c4733873d007a386a01fce73001a39c40278d5501ba102c322803e809f39c41ce8053007202140008e730012335c208807b1ef605442858e2f0fd211ec6e392b700aa225c422869280730e740298e73001213cc0068001005a009c07880f701f2371c6f8819500723664738804f015e04a43608755007e3554720807a807f39c4739800909e60374205803e809f00341fb84111aaa03740274039873a03fc07b8dc701f237c40ca80f11ce60024279800d015e04a4833855d0d9e1a6c39e8e1b1ef635546e0840b1ce100de01c874e80230024279800d27424bc2002c00d002239c40028d990306386c0c08df1031e0024279817101c2070c36987551ce60f7c4dd8f8f1cd900460028d990306386c0c08df1031e05c400484f3001a39c407081c30d9e19f401b80111aaa15bc64940119ce200dc7368441000a36640c18e1b030237c40c7800909e600340b880e103861b3c3af8e730a160ffc0088dc702a206ac00b847f097500de0028d990096000401b80911aa900de0028d990306386c0c08df1031e0024279800d02e239c407081c30d9e19f401b8c92807f10bc1198462806f02547384005800a355401b8171001a016404b8e70800b00147358009000200fc70d81d300d900fe7388009000a39ac01f80011ce605c4279800d015639b41ff84410022371c0a8806c802306449bf848500221b32055c05301231044089807a800b001401fc0d71ce1001673983af02e2335c0488dc7007e35540a88004807f00fc006840900b10246055847f090a120c7368e7508b200fc0b8800909e6003404886a70da24dfc1748e1a815700fc0b8842702e20024279800d0aba1b44233937f1be205f470d40599b8203446274011a05a41541ee80110251013e21790751cdd00e66aa800d0d6d00260068e711ce603a40278e6d0012371c02a80591aaa037401c839d0156260408b811302ae2b5450281af015e12ec3ae876120aa1a6c2338dc126421b2c0bd40af88fe120c1f684591ce902ae0278e6d00720e7473880591aaa037473980e90012371c02a800d0002335c28284fb1c3639d422c81a107da11fc0968df108ce157434d8dc12642366472680850306090c45081e2807301646aa8e711ce603a40278e6d0012371c02a800d1cd64bc434a9055015614140958e1b08fe00e2055c00d25e21a7c3aa869b0ec212ec0ef847f01d901667388e7301d2013c73680091b8e015402c8f7b1c3603842828191115a39dc23982651892399c73c9001088a0ad4345405580b210142058e6b1cee355413182651b023dec7268e671cf2386c0718445056a1794282819106fe366421790eb010639ba004c0e91ce639c400080090816422c6aa40099ce639c4074804f1cda3e0c73a84fb001a2604089815100aa35540048c4480ab39bc73a8ba919763312004ce731ce2102c0278e6d01d2003423f84971cea13ec4c084bb029e1d840048e1a809f03a47398e71001a00041e883ff020211fc238804f01ee049c28284fb1c3639d47bd81a100d2053c39b84991aaa36643eb81e3020a00dc02a81711cd602bc73780b30155013e080847108fe39cc73883ff07a203a40008dc70946128426a863f009e35547bd804500f6386c08b850515aa2c8c18485de809f003464b804f0aba386c01cc467007104b60be9106824f040423f8e731ce20ffc074800d130212ec0a88761192e3552080ce731ce20ffc07480c5090a) (q (ReplayFast.packedGroup 6 0x144c42f41c99f9e230c1c541c38022351c2c5858f0af20a0c5968ca9164d00460e680111f9e2f12008c1c916be070c7e28b250c5a165433685ab0396340400885fa839716ac33689971f8d07260e181c909b207240e18bc50c42191c94c87ab04121c4c8bb86de8393070c53981c9178a1a4c310864725321eac10487850aca2efc3a98bc0839329cc0e48b251782003433541c99f8a070e0e38b2503862d7c5d581c903963f245e241c9839213540e18b5f05063fd45e28e4b214107260e38b2503862d7c01081c9178a072c31f836503a711c433b850d196640547c5849e8397188414186470f523d240629285178107260e38b2503863f245af41c783862d7c19781f3178a19c40e384d505da14245da41c783862d7c01088e115ad070e14181cb03862f147a685bd038e2efa0e1c1cb039219bc0e1933883971a4c0e581d306e204740898ad713060edc6e741d38d26072c592830d038619bc36480c5116a1a244c141cb940e072c5df863509a22ed40e18f96839b013456b41c79782071c0e4c04d0391071e14185b91e9a071a0e5c28321b61f14026845515ad07265da8ad705060c2c2688a0702ea29cc2fe8bc0838f2f140e2c66f27a1070e14181c3178a01346ed41c3978201342c18ad7177e0c2c31490db0a36404c3e0877f09862eaa0b9c1a1160603c40cc8b010cea022c8248afb0fb605ca0d0c0f103322c0426c808a833306cc04581c301163dd457e819901e2022c8bc93e904e6336c581419981e2022c0cc8afb03422c0c7ba91790a7e2bf20d0c08b0342066655b819915c618cc04585b30625066655b8c89075e18b451140f183660664580808b01e22bf47ba81c395f6025c8dc419983322c0c0788afd2372022c9b3837b15f506660788c4715f903c6045819901e22c0c1b487b30e4e1ea47a48ac9050a21444298f4d1fae17342e78f6f06e906660788ca9160503c662a8b0121b61efc3e087730eea066456a834515f6145484980f1193d0666045819903431cfc57d419da1b6066628a85bd0f7e1f043e187730eea1a3c8498c9f07f2179a0cbc631031f16f4937408b81162c0c0bc818f160206cc57e85b70e76166452581971fea2424564419795aa0244571418f81164774581417982f22bf40458c47160505e60d9808b1606292c7e2800d156d022e0bc8afd0c46292c0c78b010c8e1eac3c2808a831f063c8dc419582f205ca0c7c64302f22bf431188550c8e1eac3c28191031e2bea0c8c5a907e905e699e8afb02f246e20b9cafd06d21eac3c289d70c8605cc1d7909f031f292c8b781b282f30da43d5878502f2292c1bd8b0102f737340d9417986d21eac3c287730c4225ac0d941739c262c0a0b4c16904220b6414a83250e021c840bc90f482d3084437841578782319c41f90f1194633044f4413d8cea4122096c8c7213d04ae849877102533d2486d41278b2201b2083caf91f622d0a07fcb2917cd02ae0558a6281fb13344d140fb8b5e402206ec4cd135900ee2d48330806f00ec4b080dd12a603f44ac803712aa4c1c315806b036500de07f810712ba160c06e89530076258407e895908c21f4401b86c712b6197432b91a9077a03ec110410781ba254c01d896101fa256423080ff0a8a041c01b895b0b1e4de41df41078c5203744a9803b12c203f44ac8461260e419207ec0ff01ba254c01d896101fa256c3ee895d020e183431b847d12aa0ebc438410781fe00ec33787dd12ba25847d58951252e4042082c5bd20da485c2f340ff92c600944ad80fd8fa20e2a06ec0fd12c6009406e895a81fb03f498a895881fb3f8456d895d09aa03f44ad858d1f1103f601d8961227a1efc3b993f1212603c61e883af22d900ee07880ff0b26049c4a9895b01fa00ea07fc963004a256c7ce83c90ae625741b487a91e9203fc9838665036503c64918105263500ee1fb810512b203c498381070366049c4ad803b1a7a139c6a041278b0e01b2083c96310e600944ad41058b561f447ce867312b600944b1810195b638bc2ca889a81e303c48fc40ff81fa477c4ad40fd804a03fa078c0f112a603f407fc2e112c503f601284b312b63e744ac40f1a486258c0128ff912b500de98a89590a52178c64486c9075e1b742c1895c804b190c0128643071a03c44ae81b30a2e00dc4b090430412159201bc037126e0d540d985b3117500de3218285006d0096012896281e306cc4b180ed8b8e3d3201bc963126e00dc4a8800b06d21eac3b987850366145c7898209125a25842b2916f12b900de01b896281d3014401a40dd8fa2228a06bc4cf141903460268ade819b17642fb40b38b8e06ca057c44f087102ae12d8b54815311cc73140a39bc6365a04bc5b30edd025666882a88123436c85f806481174f2c0d9406da2fe3fc2035c4611f29019e9808d8c80bf0bfc3cf40599dba06ca01fc03f124901561e485af022a11cc3f5843b014645c421940459a5a06ca01fc3690f561e143b98621036605c40228b071a5a25ac1d78a5304ea49f466985c9072e00fc3d484f31912134c9308aea808b0da43d8877b0c4206cc01f928723be2b74575919d267a2c3201fcb01099a2bda01ec3f71a36322476d9255188a010c604403b8076171c4ae8c4712c60dec8f2403ba3ca196c32f92eb126e00e613a8702806f0dc4012c1b306d21ea47a4802512ba) (ReplayFast.packedGroup 6 0xdc092814d03430f5c257802f805e4c046f040f980d6045c08980f913be13440d0409180d619c4625804d15d501ae048806a829b213414140938566024a048c6710caa16540a6809100ce19c432a887b189616642c7927900222fb41eb88d5136603e460b8b0b185905361d780911f9207a473d814d21c229820f4c30900ce14541d7906f06410246033806b075e07a404882692125024633886551896081c2c7809106462f5403184cf142502463388c4b00d6024410386550b32163c0f485e3038e21ec93c806709ba0f5c46a899c840f019c445913c83d3213403583af00ce07a410381bb0629081e3388c4b10f601ac93c809100ce3f240e192f512da248459941e98ce219542c7806b075e019c338887b18963f240f44091812201ac1d780670ce2195443d8c4b1f9216642c780f903d307a428a9093062a1e5c3b88763193e13dc9ac41e983922ccc8ea8b44812319c432a8599012209940f48f7b072107a603385bd0ce2194430f860d0caa0a54048825d0cce1efc3898fc904c6182c307937d0152081c1398f3c812319c4625806b0caa163c2cc81e900ce16f41d786510c3e199c3df87731e8e424c008846117be024460a41e98ce2312c7e4822103ba2222035c6711a6d019e33886510c1a11f433886550b2a21340a683af00d6019c33886550ca2187c43d8c4b1f92163c0f4821517d230a400884db08c23e546134215842a330c6968aa4842b1de4383919904223ec452e41e9968e304c54b81ab86120844410414d8ce21944304841c80d719c4328860901f210ac03540f98ce2429a035c6710ca2183423e83af00ce195443d8c4b1f9216642c7927900d606bc7bd814d17d22d3c4d780f9002105368708a8114ba085453a80f9824a25140a6406b8ce21442033c04d00d621ec07c806703d103e63388c4b1f924c0437581ab0441019e43d823100d63f2455d86710ca2183423e805300c6276c625903b006e048409284af01f24f146df89a902ee019a035c04d034208c443d84db0ce2194430f86090c1a3f2c56c913109de06cc0358b0c846319c443d8c4b045f0134573422183ba19c428641e9909a2b620ddc4d51a3902fe255881d1dd501862c78ab880ab013401f4025817e018402a9287022606ec25c81e9075e047484f802523a24a420f4c06100aa02fc089928703764cc447e41bb818612c406240bf80c2015494382030022044c4ba405580aa018405f84b10c4a12b432387a91e9206ec0f48edd075e087450189e50dce0a0a10ec5c302ad07a60f48930837712c426781bb133e07a608b81e39f9e06ca0ddc4cf0c4a191c3d587850ee612b42588edd1e2601040dd827303c625fc4308f611341078e3c484ad022e078c0ab81e915a5078e3128edd075e045432387ab0ee63c4c104847d0c2e184c30687a904620c1c2d992e71c82091413d40bf80aa018405f851703c6133c31086470f561ea410e84b9219e045c47b8ae0843b03144308f6117b5078e05f805503c601344e941e38c424d1202ac1e3043a0154509421d899e01545ea41e383c60184256821d099e015400888611ec2300a10ec21d100e280c4518a1c843b015400883c113ca28d426e925c80ab015402680e883c702fc25884ad03c6133c51980551261078e5d78c0111d608841e140bf845e285a030c0bf00c2078c089829f09620f0408e909f011629fc8e8830b20ae17442bb821c853f263c31286470f561c0408e823e83c7190c26681131625018605f86430226018205fc0bf095222e425692db214246942e385b91452206410d40bf89ea02fc8d288b90c4212b43238aff0f621ea47b0877b1e921ca40f18deb0afa28a205fc0bf09ea4d9c05085b30592459c21d892f17c502fe84a84f5053e02fc38982c917a62f8c2609349023a05ca164c4b1022648da05fc4f5234a22e42568aff1ec20f0439485ab1bd61b5c2be80be856301340b9429fa4be2a2214dcf1303650a5601680271c81036e31c864326164de42c780db0cae1942074c3c901d227c2146cf13009a084401b427d809a3f3c01b4241842a16cc120827d05131c8c6b6427da5060d9a121c87b27a20d9a120c167042a204c2d98ec10b062c140618eb719d216e43f042158cde0854625893e842b030c0b3894b0cde1f746f28947127218743b1906c82cf16ac2ca80c3042a19bc364893f0482251c0b390fc84830854364893f0c6a18ac3cf8d8b05a616d4923904d127508562ca8ca08187261c0618529009a00dc0e4821512e209042c782430506311c7e389850c16171c38f90f284870c242dc9195091e12547da421584824bd4061c04d006e090400885170486030c1b8887b09b20bd44c285d71b0a0a0c75686291c8e19047a3911d01c641e410a82770e2633bc9ee84c50a59030e12080c30c5247744c240c38482013401b80c3050609e44b2827d124e1344941898084fb013401b801112e2030c14185b904864134169870c84f3096c90e40c3809a00dc12182411f8a030c287896484b7431c3df42438022013401b93871279090602680371f9e262a11fcfbd006d08ce0df856a84430f14290420391be0e2a0fbc03f1629011e02385d4825f117409741f3a06627f20f1c629132907862d5899a83bf16ac33f41db8cae0bba0eac6570df1072600881c327d607220e6c5e10045072e83b92f90412))))) (q (q (q (ReplayFast.packedGroup 6 0x19bc041807d0102057c052905318c233b481c81a682bf026c0268d0d0996057c8ab41958aea204209ac1351f11057e33781850a2104d62ca858f121d026e030809a826745741e640f980de029204dc09b103e133c478409b92360134436809b122233743c6871b222d026e9b3883b1236026c03e8081009a21b407c86ed05220446169889481f3026c07c89111f3a247c04180810ed6342a07cc07d0102211a04dc09b00c21334478409b80c2241202cc5af1019012602680f90136012400583690f561e143b991d10c42016414d81b3041214ac49689df0aca45bc4ed40f9a3a204740ca83690f523d243d8868f0f561e140d984cd0ed245bc01f837b15e5030e3b481b28137026c8e8804d245e03c204dc04d0c42191c3d48f4923a205cc038cc6509ea3f5a024d1d109a20ac200cc70f0286012403886af0032026c2bf858b05fe19d48cd86a306ae1ae44d8826704a20b3404a40198d5e15fc2cb82ff0cea030c9dd8f59039a006486140c38d5e026e2d5838080e30124387857f0b160bfc33a814319fa35e40af83570d7226c4133933f1aa50126387859705fe050c024807102be026c7fb90fa8137010c92a40718e1e165c0a1804301d643ec92a40498b2e010c2bf82ff0136012421a82630b2e010c58882ff0afe026c00e828100e20d7c12e80c301f20d844f940f982be0b441a040c385fe165c2bf809b0092010c2f6843a81370d7c03d80b5017203ac0af92b905e502562d585f6810f3ef40b9408583922b7a034cd530185013e8ef81110b6632242388069085e33247c7804e80d3003c633813300d21394239808506ce1a4c271809b060216cc0d887e5010e37649778094810f18ec65984712542220417b808680d33224633800f08e2142c034849f01f218ec3ea87f2826716cc21b4111801e0abc18090cc81f3128c4f5849e8187094c061400588e6001400780f90e6e234207cc47118ce03e424e92a881f33dc495440959d7a35642058eba810f003c15784710c764e2418d81f91d31019e007806106023224089800f08e218dc24d839d021a018408e82af023602b4337938101f21e6c47340058226003c2388087258a046c086818102fa001431b8c890942310c1ce80ad00661e6c32e8206800b0474086811b010e044c633800f08e2001431d889700ce23043579389063607e415e4067855e003c0c0817d000a019c1b38d09010e046c08688970c7604740c0800f08e24e2418d81f91a21019e0af8a8301290016644811102fa046c089800f258a319c00291df0b361f8c06188c10f0634e49544005822205f40c08113001e4b140438c67055e019c4e78005043e12da033c5d7258a166c3f1806702be06c4606406799a2019c1548209150606c4196411185f216b40c082af055a043409982a90222003c6f381350cda195c1048de7023604340438033023a05640d8827326da4c9c23b81c71d8504d66848f5c822319d417d81108267430415641118336244a048c3671c3d009e014802701f1003e6338111001e08040fd81bb0c7e11c40488133034206b40e082bb07521bdc2cd8134835b195c6bc8f630d5d068609980910222003c10081bb0c7e11c40238df51eee0aec1d68cb8826b278c0d041338122013430c4047808e1aba048c00f044a06ec0998135004e02446444135826616cc0dd8c7d1a4104ce00781330c2218fc6848ddf067a1abc131856c826711c41f483eb08fa0444099835f0d5d04ce0268d091f1e04cc886800f00a218fc10c8378826711c400780510cae196408892d9051607a416082c7078d04460dd93331a061164633919107d2044432c86571a12443421681ad11620a2a088d33308e24e8c92b400f82224ccc09981bb0c7e319c2d98c8911da0f2c1dd800f00e60d1a088cc670b6632cc08882af030e3224007c2af12de06ec31f8471094234a41ce84d508b24adc04886570892342400782a5058e44340d6828a812311c46fa844b113a0242088c2af12de06ec31f8471026a322402981870d5e317c0198205022201340f44207840a3972100cf91196606ec23881d5236237d428f82af0b62089c4b78479106d07ee03081bb0c7e11c40fd8133189602f41a3865703fe10a20fdc471265e322402681e903f602849558c4283f706ec31f8c8918be37d4238932f055e01340f4810d00c2204c62580f91ff619740fd820504020d241529143058204dc1b541e9812204820e3c0a719c602ca0ddc317063211c42d98c7d015106862cd8a36830f010c236807a81f300cc7fd812081230f0404840bf8446061a056c2af1ea1024614a804d136e1782035c0ad0f05019e15686e90545018633886550b2a013403586710caa3f2405f8061012201ac7e480bf00ce19c46258ab30caa03e40cc859915620f5c0dd93f081f301ac7e480670ce2312c55991d5109a2ac205fc84d0ce2312c05f80c500d602440338655033a163c57240bf8122019c33886550ca2183405f858f27de071a05fc09100ce01ac05f803723aa066411084d50be606ca05fcfc90ce2312c43d806700d6024442680f9034204940a680bf0332018c4e884cf15a502fe0a184db017d068603386711896067406240f9909a050c03580670ce221ec32a8c4b1f92163c57280f9002105360a180f9824a0682048c04d01f20244035806710f619c46258fc9157e) (ReplayFast.packedGroup 6 0x2eba068c0850186034429489290391035e7b081b281a301340d98f9d1ec20a0a061c0d101860cbc0e4804d02e6133456940c381a2004404281b10042070c31386470f561ec43d487010d1e3d2406b8873050624a4061819881af3ec448640d1810a0da43d587010ee60134068828301ae16cc3de8bb9036613440968a0881af0da43d48f490f621a3c0248a770ed229c2068c08500924ed4042838d06d21ea43d5804d001e03140128625049e08240688bb909a2215c50440d18f0a1dcc4b5851711ee2432042c0d106161714506808501ae2d9c141817514f617f45e740d790ee0ed40108adf03b219dc0428bcf01ae35e453d40d7861617f41414085810a29ec5d9804d15be035c7ce813d177a2d9c0ea8a0d02c206f447741d590e6035e5d992dd009a2b7c0428a7b176607545b3817501ad07560428a7b06aa0bec3398011179e013456f808514f616b404a85b51b721c147de4085809a2b7c0428011042207520fcc5b5012902160fc832f009a14a404241f997661a4c7ce92dc83ab4ad45e741c78b5e217c1e48358832b05bc02389431e29056e83b8172808f011c5f4819511a608a2023c047014e0da43d58701009a2b9c0ca815b05f2443c0ad8a15032a0be48948047014e0da43d582fd17dd056e02380a70a5206540ad85c3004a45820adc04d15ce011c05383690f561c043b9812d0329011e023815b25060752023c15b0c7207340268529032a234c98592830e6201d432c86150cb6011c3578d1526120baa0adcb35039a2dbc0268ae702b62f841c680a7038319bc0d6c4550f8a3eec26a850d035e373a0adcb35009a2b9c12d8fbb22fa056a0cac22f035a2fa45408211039a2dbc0e081ad17d2071c0268ae7150208447e28b3517de145c0e68b6f230e1c0439086ff1e9248ec25e837509f206520e3c1ad17d22a04053804d23a22b9a0d6ca81035a07e44c98a8103f601340e38ae683f7013457381cd16de3e747e28be10b3e2cd20fcca8103aa06b40f4c58f1f1106b605381ad045d0756894811314290736030822f014e18840128fd4832b233c7dd8375229e11441b980df03260ad40ca41c7838e01845b741c78382082410889f117d107065f881bb85b22d720d6c8d3035a0da43d587010abe462a0d6c1ad12522cd20d6ca1522520da43d587011f3a2fc483b83690f661c9c18e88d3041225dc42f89930c22460c0118a15199a2dba0d3c6290b7a14543bb877b1b2a08ec2a741a182e6308c1478a9c8337147408185790056478a0cbcf771361016602c867a832b01643b3418780b20f8a0c0c0591a4d057e02c908e826b01643c74133996607a207eca69244a2a2207cc211202e456206ecaf701a72a448e88c02815b303c13a934902ee0a4a052c9670851027e2678a40813718b471b407f948616e4520407d80de03f44d6406f813601fc4bd807d00de0d5c33b87430c22217a04dc04d006e01fc4bd807d00de0cdc4de80d3064a095c8a5406f926a01f44de804d006e01bc4a6825701361c1437f86f30f02421c9029349014e05dc10b88591369026e026823e80df16cc03f897b06aa24d403e8677119a3d4403789a302c21d2404f818680fb01fc4bd867701360d540268037041226f403e89b520ee1c143bb8f531d71026e03e89b5137a08240268037129a0c943828777051901f6104804d006e3fcc03f897b00fa020e1aa81d505bd01f64a68787137a3e744df93cb00f902062d6909f2552150c2f8407f80fe49441ae804d0df600da03fc07f137e268c04089b51f3a0372040c94d009a00dc10892b5137901fe4de804d006e01fc040894d01a60b64147408180fe26d44de89a3099e025c49a407f934601fc9b3921080ff25342f189bd1346477c4cc835b0d661b9a03ed33d014d016602c807f01020da40cd87aa80b301f402c809b099e223a03ec07d0106016405284d11059029603e80830266029462a8838814b01f404181331f1216048ee858f104a20440ce883080fb04cc03e808101f204cc052818118aa2402052c133014a02b403e808101f333ac37a879d23ba445440840ad815a04d403e80810df902b69418c5511090296279804d010604cc052804d0266210402691dd18aa20440cb8868814b4a0c0454059814a057c052809b0ffe020c3fa813300fa020402c866d102e33ac37690871a0d0166052809b063a020c07c80592729020e0c080ad0106133c46d4083815a020c3c6871b1a0d020e099866f010602040d085a7032a020c0408d0b0b4e246440886350af63e5a0d0c4cf11d102b60528181101202b43b281a0815b04cc33780a5100a03e403f80830f4202b440041a18e32341a0c0c0a509a21334402415f809a1fe2052c0a502670134686886c814b026c052813300fe020c03e8da903023812099c13309aa057a0cdc713069d057e040807f215e18a48ee8810826704cc0af8181033504ce099815f82be068413f8281019645120d0c07f010237f40d0808100fe37fc0d388fb0b72171c6fb8901102219b412141a780fe020427b8df8834301fc0408dfd0b6a37e40d084fb1bf5068603f8083010223ec1a787170b45057e95481a1014235d40af90b3078d057e050815e8343451c67d8133014201fc03e8d90833701f40408d9a82bf01f40408d9c814b19bc0af92eb010601f404080a5014231840998c6a82bf)) (q (ReplayFast.packedGroup 6 0x188425c86490f661c9c9ff40d3811e2894310804d09723f544ea408f815a204c0478a0f095e020c05683f70286034c09d92ed143d034e3ee80ac811f03e405680d30cde0fdc02681430fba312c047928323962cbc4908b3c81f302b404187dd16f603d4364937916d2053458c40f581062dec2ca858f16fe06745bc40d381a64a0c05640d3809a034c57084af02862ad409293011ba5038e57b858f0b062bc40ce8af281a7204c056c0d318aa02b2069c08313ee034c5fe804d1f9e05ca069c04d13f2034c10491bf20ee1c0439086ff1e924f641ba84fd1fad034e8df89f109a204ac1b487a91e92287402489c3001e41f450740ad8436020c4fb804d237202b404184d101a62894071836701ea47748198563143e166450e819d002103d60f884e71d7d038e05684d101a6289407181f109ce4c2c00884611dc9038e05684d10616003c4e185fd1441034e05684d101ea32a466a8a1f141e3194259801111fe020c0d840ad809a05cc0568fcf17f902b65fd852523ba2fda041c061015a0da43d587a90c421c04071808301f2034c54491d117ea18140e540d3825a01840568f6101f2020c08380f901060184056804d01a616ac4658a5f1b2e206c2168457220104b609680f90106041a096c0f901060184056810b951e474460040f9809a06cc02680f900c202b41b480831492038c0b987ab04ea055c085803f1f3a2bc417f82fc82170da43d58785240a2bcc31e87a91e92178c8f593cf09aa2bc40e9819a8107020c08580611f9e02b2085c10b00c202b41b487ab009a00fc09e82fb15e20bf40d940838216020c0968061015a01347e78af0825b018405683690f5601342d987bd03c5042e0718061015a042c5fd83690f523d243108d4b17f1042e0308fa30159038e03080ad09e6042c09690a10b6a439c071412d825a13cc26881f0821713cc026810b020e46e2085c4f300c202b4026815d100613cc030810b01590576524804915e104b6279804d237213cc03080ad01f2003c40181070217474408f410780c202b431085270412071a056c04d015a0d548df810705f6372c0bd4107982246fc0568355009a2be47de87050b66020c602810b181d02b60838c11152628940268af9237e3e74602821120ee1c1437f86f3210e02b2083ca93237e055c2f188f3009a2be407c8c0f0b72041c08193871809041e2f185d70c32345c0118ef50fd2166a07cc061025a46fc08380f902ae0042083c0f90b86004207cc0f9025a01840b58c05009a05741aa8c0f0b66042c382810682bb018407c812d02d63014549804d15f208445a1862d06122894723935d21ba40ac38583b3076205dc0ae8333047a48ca0b5c0f9025a018402681070dfe3d2499e90db014d04b6095804d025a05ac49491b882d7279c2688b38825b04ac026816b025a00420b5c3c51ff227c40288383006904b60958621009a04b455a91df165e12b47ea412d8256013449491df15c212b49d88037065644aa095c789009a05ac57840f980c204ac07c8c110f12300a07cc0f9025a04ac3c4816ba1962cea096c12b01f201840268c0502d604b47ff817b803201f20b5c06115262d0c1848161a462303a096c061237d04ae030812b18223e748df412b81f23c8c4948b4081f301340308af715f21e24578804d1f3a46e207aca1b12be24aa071d1a50b72086a062cc1300922a5a04dc405002102162e3908880b3309c2dc8c28808316f451f4011809a0214030805900222d8404d8085008219bc00880c50c3e18e45938fb10dfe1c047a487210cd2034667a8374818b02140b580408137021400891dd15b101060208059a3ba0212020c011176e00442668bac8023010409680c501a202140268a4715623f1407c828300220a240718ac28083080c042801118aa145431482830b7a436c723903d01361efc02d823927ba04ac1cc80f500820162096c525025a0a0a071c5150b7a3e0480887251e8e1f043e180df034e140c3ba86e1193e1d549aa40c581c603140e4830b1d29038e02680e3050616f40628629010a2ac49378fc9158503e60428acd0b1e01b448640e3818a02140268fc515620c2c0428fc5009a0a141018011090e2ac428a862901f20c7a062c0e30406004428a804d0c52021409682830b7a48ac4218ac31fea3e04723830d013603143df82130416135c07a846f0ee60164849412d98aa021207cc7050dfe1a1c3bb846b18da0b9a071c04d0406004428a80f90166080c0088629229e41343f887bf050e1c4c79e40d18b6604b400880d101c601345618a4702c20a0c16c83730e421e140bd412d8cc2021432c8d2f05060344071865d009a2b0c52381b304ea0b6438893db1561038e09680e282c3198432c8d3d010904b62d980d1025a29949c38b62825b19640428661025a34f4141412d8b6604b453b816104f2295a0b0c5b3025a197404293d10a4a29d2096c211037503062de80c081c716bc00840d180c20212061c0e304ed0216042804d0186034400883690f561dcc096829b036634b402083690f561dcc69683af0f523d243d8868f0f0a322406281c313ca0a0a096c08501a200441b487ab0e021dcc0b0812d0379070e69685b924161b9c0e841bd810a0344008862123a20da43d587a920fe29da0b0c62106d21eac3d4816120fe28220b0c62106d21eac3d484cf20fe) (q (ReplayFast.packedGroup 6 0x36026800d01820352071c345000d03561018af08183013406040d383164b4c15440c18182003455a80071f8a2bdc052800d000e034c8ee8af281a700340608ab5000e3f1457b80d305b22924169806f01c608dc06a8d9281c700340608ab5000e3f1457b80d305a606743f880110412416a069c00d01822ad40038fc515ee034c57985bd0bd204a43c940d3800e3f1457b93d10cde06642c180d10022118477340d1a616001a060c0c1011e00340268af7149206cc066c30d0bf90306047800d00de013457b8097036502962dc81b2811f31540034083822601ba006c06f0226020c071808f001a06fc10885f4811f038c006859f01a2034a006c00d01a2034c00680070382080c5fa400d801a001c3378083042203040478fc5000e311c7e38b3d0c1a145423e83af0a620c92047c083000e19bc06080a50fba023a060c0cd230d023e0418b4101822cf2006c083042200340dd8bfa801b020c0718211063a001c037817102b60c2c37f8f490e12421c7e2800d1671020e047806f000a020c1b8831d00de023c1ae8ffb000e036c04180f317a6038c59c83090b1103ce07180f30466167c59740f381060dc418e806f011e0d747fd80db000d02b625a8010811f020c1b880fd1b9d020e00380f3011e2a4404193f714f9020e079808314b60c24003866f0d12038a047c0ad002203cc0478a8b000e06743ee8a8c815b03cc0418a5b0612001c33780e324521a2453e4083811e03cc54580070cde03d454680831522067405640f5838a001a079c0a5000e19bc037837106024baa047c00700de023c33780f310d6184429e40f3811e038c29480d114b60c2452d80070cde0d143448575077e29f2047c0e30a5203440478a5b0b3e2a22071c0f31282267c9c382031339034600380e3159a034454580f382ea01ba071c00701c6080c7e28c0281c701b40688a8b17ea001c03780dd000a4c2c5ff8bd523aa0042068c0d100da03745ff8629031d03768ee800680db0374036806e81bb163c00340d18106001c601858f26f2001a056d37100210296941800681073f14003c007014a034405683690f561dcc69683af0f0a28b404140d1810601bc31780e2814b001c1b487ab0e023ef4068804d000e0da43d48f49010602945788ac71f3a42947eb80f109fa3192068c06f01a202b400383690f561e143b9862112d503460528a69000e42941b487b30e4e0dcc06f88290f523d247eb81930106178c7a682b5015a172409a40ad81a202b4003810b021d0346041806f11d60642056c0a5009a2df4037835d0df606ca047d36700dd020e037808326ce0344041800706d21eac3c2877300de01340d980ad22362bc2041c08f01ba020c0798a8f000e0da43d58a8b0a2e1c043d486050c424be2079c007014a47445bc92131801020e041800706d21eac380907701b9020e041806e81bb023c00380a5009a041a056c29b15e1023e047804d15ed023e003831d011e0372052c0a5015a038e0268af101a33f3c00340ad800e01bc056889321a502b600380a5009a02b47e7815c815b01bc17a80ad01aa01340968006815b001c2a382f50a5e01ba052c0a5011f001c047806e814b01bc052804d109e064457b40a5800e01bc0268f610366023e94c808384124602006c62d1f76202c677866701e60cd2003c8f300de023c608800703223012003c06f000e020c5c04007814a2d0c186808f182201bc33a8c0f0a2e051454990e9001a001c38a80a70b6a4634010830315f102960478c110b5601bc05283570cea198c0568a9301420bec8188cd8815b01bc052808f18220d5c60786750b56198c13a938715f20a5c67340a5970201bc041c0a5152605d4041408f811e30141e4806f011e3014479918301a201bc0478c0526ce2a4c60782750b5e150496382090a760134056806f06ae00440478c0504c628ec16f8bfd08c23a32068c08f01f63012056caf903762e02047c06f011e2a4c052c04d15f20c2c0b0408f812e303a041c04d15f101be05280ad025601bc5a18a25011e3ec438093110e424682037c083025602b460888f3144a0294047806f1c821fa44b38c0517ba05a43158a930b660c4c60740ad815a4a0c04180d1168202948ee852516790346056866f014a06b404740cd8dfe1c047a4872101a23eea052c04d015a04ac57c80831f1216040718010810704ac0378c5511e603d4052812b015a01bc62a808311e619cc1f380110b5634648a98b0527e6226c12982650199020e09580ad00de315407a808310fe092c2bf88f30c7a37642b4812f22a503d662a808f015a04ac0418b4306020ae2047c083015a04ac5c0808f0b020042047c083015a04ac5c08f8923ba03d2037c08f02762674056812b03d201ba09dc0ad0256023c037866f010625cc0268037027625a409e89a1029a084464d8fb505a607e20a6c08f027a268409580ad00de25047b98166827b0134041808f006e25cc09580ad00de24ac0b480f9048104ee047812b015a4a0c037412b9f9e02b40268083158e04ac3488af6825702b432180830256013c02681b3004a448a096c3690f561dcc14d412b809a020c083cac706d21ecc39391f11491023e056804d0286023c00880f99456055a069c2031675023e069808f0106041c5c081b71b9e03e2083c4b90c423f5407cc04d01a6020c563808f15f2) (ReplayFast.packedGroup 6 0xcc00880c124aa3b6c0218d7a8183080c01980110016044c4ba80c101860316101800b009a3f3c52640c38226080c0198011001625d4037804d0d1a407c56540c19542080c060409d86d21eac380804d0139020e03783690f661c9c3d8868f00162a7c0418b8c818301bc026800b007e3bfc5c7406f9cbe01ba04ec00d02b501c6339809480ab002c77f8b6c809328e42688c1a80170da43d587011f7a0e341b487ab0ee6013414d82090f0a06cc00585171a5a0ebc2d2800706d21ea47a484cf001e027201ec4cd01e1002e01e805500160124038804d0032252454c92fb21a101c6026801911962522024c04d1216002e01e800b06d21eac3b98f13041242e402a801900e2012440192fb04f901c602a803d05fe0da417e87aa80ab0da43d587a90c86013403881f70c4241fc02a8aab00e33f3c01e800b009a01546548a4f049600040d9800b06d21ec434787ab0f0a0cbc1b8920b279e030c752405586d21eac9ae807100aa0134052405586d21eac9ae805480e301341b487ab26ba1e1493e81b2807b013401e83690f523d247e7803f0c42352c0d9404585ae0dca01ec045212a1dcc2d580330022013401e804926ba044c0d991bd1a5a0bf41d788c1191214da01ec03300220dec84a877300e2044c06083af24aa062401e4071809a0dec1b487a91e9203140388a44818b14a400384cd1a92031204cc0992049030669691d880e301c40bc404586d21eac3d48f49008a1c4c05fc007061626441a64045809a0da43d58773008a01341b487a91e920ebc00384cf1912027664289d2812338ec793408f866e195c32c83570d5e097c12a894f07220e2436a84a504c6059442e4087a38e021c46c80631721021e04388d902ea148c2454087809a2c2203bc4cd17bd00ee3c180108027004c20c8010806b00ec5b980070b5600d4336888d099a04045b5403b84062db40268ac50076299c108830b104e2dc201dc03b04062db45b584d113ea025c5b8403b806a00ec3ee8046807700cc0088203033a2db201ac04d158a3f3c5ba40278b02009a019c0271f9618347e04027809a00d400d803300760e34013811e806b16bc03b8027078211f401a86171d2101de019801b18ce00ec03b800d061647b42e84077822e00cc01391b88077009c8df8033843a009e943812702260474633801b019e009c2739301000e00cc03b8dd480670094019402798ce139c0138029003600ec067913f06ce3afa03bc07700f9009e1e0802725ce27ea013c11b023a044c00d86610b6627ec01584c7004d01de26680fe80670e341918032809706c405f81e5012100ce1c6864b0f321eac3d487011e923ef48f581b280370f0463380770066009400d80791dda1614270401b809a021c1e0804b003600d2025c087009a01dc090804b26d5021e943803300df0da43d58701001a01340434033878201dc973803300f2044c08a81091c8211f4239806f08761f9c122861719460a6445282668067013401980f9261646fa019d30b0782319c03b92e7250e008c019859709ce38047784023809a008c2738e011a2500ce943930b0cf2319c2738e0100ee023c060809d07824b9c08681890066265c39840c180ee4c2c1f285d727ea06243f6408fa6d601de2d9930b0cba20fc03b85af238e01dc9858007009a16cc32e883f0b561964633822b099a46fc54e8173120e044c108802303420b645c4407798ce009477685b30cba20fc2d585af18ce161403b808f018201240688c27010a3d32068c0490bae0da43d48f49004a03440428eee81a307340629037185103061b487a91e92030406a80d1039903561b487a91e9203542db8f4c81ab2a1454d84db0cc903065528ca91555023e03b85ab0b66197441f8c670b0a4c2c02685af011e03040d98aa51a922a7a060cc670b5e16cc2d5865d107e0da43d48f490182011c068c0c5206e2a9a060c00d19522a6a047c3690f521eac02487cb011e2e2c5658b8d0a3623da047c0490f960da43d987270f621a3c3d487ab011e030406283771851030628d887d11ee07da047c04906d21ecc39387b10d1e020e6168377182901de2c285b30cba20fc2d5930b18ce068a037c3c118ce01dc3018474806f080c01b406d80a21e9201bc1b11f9e008401b800b01ae2c1a033c4cf000d00de010801100ce12e42598037119605ca033c02100163e8c55c8a4d1f4a06ca017c173001b1334003c06d01a2020c008800d000e01bc047802f083e2ddc2308c5516fd00be047800701a200345bc80c11122020c008806f005e2dfc230806716ee2b6c4fd847324d60d9c00e83d900f61a82047c0d1001a03540478b7e805f00bc1708006805f030400680d1163225cc5b4812501060044257804d158e0c2400380dd0fba00bc1eb8b7a81bb030400680d116321e9c5bb40d581a200345bc80d501ba2dea033c0d1001a001c037811d00ce32245638a69075e438206ac0d10106004400681050f2e49045b440d180c2001a060c0c11f92001a060c00d01822da400386391f8e2dfc06e8b7b0106004494191d516ed030600680070c723f1c5bf80dd16f6020c008881316ee11849bc858f16f249043cb4083800e4c2c003808300de019c003808300c2003458c80e316f201bc5348cab16f601349158ac68107001c2c08007109a03440068b6916ee2c64041830f12e5)))) (q (q (ReplayFast.packedGroup 6 0x322442583af07761f9c69687790e0e02140538fbd0165021662c87de805f002c01080130a2e003c031811300fa00bc8d680892716021203bc077235a03c2059c013008e03e4059870281af0224870817280c7001c0108063099a0412020c0411471035602680d502ea07da069c06100c6008201bc037008d033e00c807c80e71b1c32b9318807f3b9c01f8d6701163bb201fcee71f1201f419380eb007e3bb428587e3017e125c76a403f9dce00fc76a80bf1dd900fe93c93ad187202e422d839d1dce3bb4285808b1ace0c9c039815303ba3e148c987d51d8100de01b803e80230f4c00840c587aa0042061c3f9002102fe1ff8010817b0ff400840af88020042052c4030021028e203801081431184008409587f60042045c40b00210206257801080ff0f5c0084067894e004201ec0331ef500ae015803c8033013400c40659fea02f202fd37903e5011603281f700be16d42d68021008a195c00384cd02e60014050809501ba332489990292145017e03281f700be002c00681730ce6008487f8d1700261c0c13983c70bde0202022c285008a0082032c01300be002c04b802080bf4d9c010403f8066004c08081f7059602fc03380a7240a1e143ca87870eea017c0608011007e1354032915501ba022c31f81d280cf004c0fb80f100be030408180390015017e93785ff0bf9011602390ff007500fe00980a70a3609d48d385a08043019c01f80cf0042028c079857f00be1e7c16980ae807f080c0058067004200fc009804d008a0c2c91880c50b6618ac189402181e6001c26791df001632241d780130042013c062829d0072011403f811703c1008607980a3000e133c009803323be002c64483af0c7600840e9804506163cfc0628699010601fc82f40a38146029c05291df1912002c1d780072126133c3b880c50ed645bc00940a58066004405380a50025027e07d85d7013d029600384cf020e17cc01f40a381e616cc00384cf01fa028c0678d1b010644ec7f28d08814700cc00880a704060674005409f8b363c9204ec1ab00dd02662668088810f105c4f1801080d701ac0084083810600840438fff003201f2043c14501e5020e33a82fb1fbd00f601880a2807716b401d80a1000a0d740ba817301ba11342b5907d05a606bc3df871301a500ee0a2800d01ad004e009803d014a019c04380c280270274061809913f60074019803b00161fa41e485af1f3215347c78012807700ec04f803d014a020c16c83730e424d74087409d809a05c401d809f010600f405281b302d2002c3f480e8807700ec00384cd013a077c0c18d18810f05d4087400b8016021a011c00b004501fe005807e80fb002c03e40ab801602aa057c00b015d041e005844e814f002c053410580160922080c00b257903fe005860681fb002c10640fb80164fd207cc00b256103d600591c081e7002c8df40f1801621ba076c00b113d038e0058bf281bb002c57640d780162e2206ac00b173103460058a2e819f002c52140c58016272a061c00b148103060058ace817f002c56040a580162e5a04fc00b186d02760058c228133002c48e409380162c72046c00b155d02260058a9c810b002c535408380162ab203bc00b107901d60058c2480df002c5a6405580162a1a023c00b14a9011600589e0807f002c50c403d8016001c04f800b000e00f411691ce807b001c005809f001600f40ec803e807b002c01f800b009a06cc556803d010e084483b8111011900f6005804d036600ec022803d16b240743df88931f7500f600580451f3a30dc02681b3123a40743df90db00790116005803f801a308a01ec103014d00ee0058067148100de05281f6804b024c000400b84060da43d48f490f561c4c012804d001602fc4ec402580660094002835d0b66028457a8037078e0aac12f8261007500de012835d0142011c06083bb079600cc01b806f01121f9c16292d70685009601e83690f561c040128fbd040601bc026800b0d222b2a012c3690f561c0402680c5004a3ef401f4025808a080c1b487ab0f0a01bc026800b0d1a2b2c5c693cb004a2e2a022c20306d21eac380804d00163ef442d4025806600dc06083cb07761f9c01e806f000e22740128df510963162012c20306d21ea4037802524c2015201ec2030016001c01e84cd182900f6101800b000e011403783690f561c4c0268075099a00f4609830b26921314862407580ea0014061800680eb01d4003404580de080c005803306d21ecc39387b10d1e1eac38986ef0022001c03a8005013a01dc04284cd01062e0c47a8c17152a117c022820f269209d487a82e519d501de0038075013a08240898203001600cc01b824b00de03041dd83cb06d21ecc393857f0ba610b404c807b04d60b4c2668373170501d603a8203001601da042c06f009a00f203ac3690f5249840034047806600dc30f863f0c7a0094042804700ea080c01983690f523d24037800b09aa3edc067803706d21ea43ab87b10ef600441eb8551091a08dc0918340808f080c005804701da2faa03ac075006600dc31f80251dd501d60428033006e18fc3048203009a21e40898074810b02142d58033006e03041dd90e50c7a0f2c00881130d5a01ec12940cfa0fa304a042c033006e18fc012863d040641aa02cc08500b1030e101800b03f90306644909f0226) (ReplayFast.packedGroup 6 0x847718ee7014a35841328ea700020acc017823b0d0a3aec0aa8e2501be106c0c6836a806f002c7718ee7014a35842ca8ee704ca36ac75382631cb2097400081ef0db240bc2eb8ee8805f002c771802b005e3b3c05280951ac23b9c7638043064e09946d58c5504ba098c2dd8ea70002396416d8ee8805f0094015d1dd0015005e0178053000a005c2fc8e24802f005c0158d60805f00d40054017801601340178e2502863b8c0a38dd1000a005c9808e2f0176036a017c00b01d6050c017858125dd00d62cc8ee6805f00840a19125033e3aea015c14b1dc500960029279074d008e2cc800a80430184005401982e62d2c0d58c16802700b40bf82be8023067c1b6400f82fa0792006c5830017080c010800b001a003a005c013002200340058005009a03740598101006e18ac053801922390046019800d00460134008800501ba05cc080907d09b6019c3df87c10e261d6c854834a80470474022400d801a008c18e800b0026009401d809701a900960058007270e0262011c02b0046002c002804f00aa18ac01282d3002600bc046888b1a9500be03882fd105d00ae011800b06160d441048056804700cc008800d000a00d4089901d00fa1d640408489000d00460108023002200340028033203a044c0ba870b00fa03b401a851900fe024c05389fb0c7a001401683170499008e011804f0021008e008800500aa18ac44580230cd1009626f802389ba001a008c011009a01140234011809a002c1428011000a0374019803700fe029c0098039003315fc7d44011801a030400280dd001601740b984cd0ad6113483e803301be06d416a87bf018a00440c087850d761094015400d81a6001400380f5001a0064266806f1f76133c3df80d10e26023c6778f3d02b209cc46883c7070a4baa00cc00d000e00bc266807500de02240668012801b008c2d9802f000a006401e800b009a00340128012807b15dc0cd402398fa00140108113004500be00c93fb001616ac017857f1a3e004c2da8038805f020c0068088803300f40178019007b03ec2eb80a7000a00cc239820307e2002c2cd809f1e7601fc05f80950f2e038a017c07d25f60082015cc73002500960b9938701110056003842d06c602bc7698e0309923b32007c04d0089001600a8063000a477c019801508e2003c644804101a600fc13186af00da18ec2cd804d1a32061468d400f802a00bc00a807d004a003c00c8865000a477c026801504c600942bf85ab00fa00640058033001e0d9c6ac802b075e01940568ebc80574b9475a80bd1d6d00960269241000a477c00a8209001614cc3bc8707064a00da002c01500c60054019802b004a477c026800501a6012c01e804f801646b428b8012809702340508088807b05cc05081f6800b00540178015001e00f4002804f009500f6920800f002a32248ef802500fa00ac005803308e200f406b803f06ce166c7298ebd0c7603fc045849b1ab209946c09162807b028405680ff1cb5009600a802f002a033c007801500fa178c015803306ce3b04729857f004a19cc7ee8511054e3dec19440259d8201f401e80730086099412e8da5004a3a7a039cd5900e6028c05780c900ed00f694f803d1ab2028c05780779d6a313475b4073854e4dea02bc827002500ae02b804d002a477c005800f1a1e3964015800506ae02ac45580ff117e004a02bc00f00ad01960b9809d0111018e002802080af0d9c75d40539ba23b8c0a481471ac23dec7124041822600ae010801588e24cbc239847d001e18dc00a8119009a3f1c01991df00c200ac24f80f707b60a9c09080bb018e02d406480050fde0c1403d8c711a1201b4123858304d500ae239802b08e24cbc0078637002a04647e3803323be116495b80630b06193432b8041000a1fbc44e806d048e480416185dc808318dc239802b001e005408c8033256e11c4997804d1f8e0184039856106ce079471981b9081a25e2015c00f0c6e005408c80330cde3e5c3278508802b204c31b8fc723ba01041578285021211c40898033009a18dc030800f005632242d992e118fa04c40a781510152312c81981ed04323e9c32b82ab054a07fc21782f702c610f40b6800700ca0e3c6c08053002a015c7074015802a024460e8f3080af1324786405380ee354402b808b00a637cc6fc8e151c2e384406c82b70dc901de03b808b00a602142648f08810b005479486011e5901de03b8353002a38f460e8d7e80ef35f42648d8280cb00cc024cebd00923b3c02cc08b1ab9012605f80a51ac101060208471009a477c31b8c4b0cae065c32e91dd0212044c019802b18fa4b84054815111ad01066258c89075e18dc32e91dd10263f1c089804d00c200cc8ef800f05a614d48e281630b3a4dbc21b842300b201043fe804909a205cc14e8c208093277c14e8a3e808301242dc81b30082134454c8b4923a62e12024c5e911061e543b990930091016602c8f031e1602fc7884063817613b2029ce431c7213246f7400fa3be003a017c1130041003e026802f1912018c099800f102601849c08c4a801f00bc00786571895003e0178c8900c604cc238800f00a60434030863f00da4c2c1dd80a90fce1524122813702720a841b582c11635018e0328de526664de420781da805f18fc007847100160084086811b00c6004c28b8077005e)) (q (ReplayFast.packedGroup 5 0x32401f8eb480170024015801b1d92030c007400980c200ac00d800500160974000826304ca01b40038009001a005405f85d707350056070805b00ae0cbc7518e55056608ec34286d91b4e10bc766843f02be064c2738ed28017002c009800900b23b42005c00b0136022c6ad400b9d92028c6b14007800e002c02b80530226019a009c0bf015e358a005c00714b2002c011802b004a0054008400f804a3b42003c0070016008c015801102aa003c6b180a3015e3b246388ed0801f026c04580bf1ab631c46ae4007800a001c007803a800f001c007c04527f2018a003c02b0016008c1f9800f000e02c44fd400f80ea4bbc024400b80960074029800b0056003c03583f301d60c9c043400f8056012c0058047003a014c7b4803b00c204fc03680730cba197c00985eb25520184229800f04aa0964698401d801600ac0aa803300d5004e009802b00da175a009c01d00c2002c0258203005601b4026802100de00d4077807121be3da4009800f07e60e1c03c801f04d9004e026805f00260502010c021009a080c00e8051046a07d40aa826e804300740aa8270803b012c015802100c201b403287b501d600bc76040159d6e02fc75e400f807a0652006ce27017e3882003c00d0b66197400380b7001e00dc307860b04c609743dc400f801a1974023400d817200c400380e5085a10da003c007003a00c401487e70086091402a8342800f02d40038005225e00b40a080b9006200341f78068801b001405c803107da0032003c0e7000e197421b80b92289001e01880b9000a0fb405a800f000e13c40314007800a013c7fb80b50dd602e47b48007099e13340b78a10801f00c405c800507da03ac0eb81cf1ed200440078014801b0104006920e80430084910407580424b3a005d033001501ce01081a880e30084433406f804214d2036cc550015019e01081e680cb00847b2406395b6002a030d3790015017e0108d7680bb38bc0054057a506002a02ac0210541014e010929e809f3794005404b9f12002a023c65500150116337800a808718e400540418c6a002a01fc02106d500f60108366807700840f240398ca6002a01bc651001500d60108570801f0084007402f8042140200bc00b0b26289c010800b03d601e42cc8faf0bd6114c06580b901921ed402f92a9060900460058035001647740128ee31d9e029404a8d611dce3b1c1328ea7006e0974131842f0002396476c80111d760b3c1638ee91d1a2cdc2a585568023008401c832f002e004475d4017804200e419784471dc63b9c0528d6104ca3a9c00082b3005e005c71280df02a2374475d84851e5e0db40d28e068073) (q (ReplayFast.packedGroup 3 0x8c00b80390c1a000c005800d0b7e1f8a006c9a527de26aa005c0090016001c01e8e2c80170024000802714a2008c76040038002008c0138009002e4c040018a511d81000e0008009002e008c013800700561f8c00189a6800300240038203005601b4026800b075e017493c800d001e02fc04585051daa3574132825d1d46000402d8eb714a23b4c0c9801314b2314476b40138bca00640c3400f8056002c93c800900da3b440098eed04c609741cd800f18a23af2005c0090056002c76480c31da20fcc007ca591d79002e004802b013602fc76283f314b23ad2004c02b00360014004800b013602fc76283f30196) (ReplayFast.packedGroup 0 0x440028009000e080c0368001004e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32457 : (runProg 6 (evenMask 217) (s32457,get4 s32457 0) p32457).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4601 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 52] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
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
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h29 h30 h31 h46 h52 h63 h64 h74 h84 h92 h93 h102 h104 h106 h108 h109 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s32457 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4087,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u65 Z853 65),Z4989,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1825,(R (R Z5824 u109 109) u117 117),Z1825,Z1825⟩,⟨(R u57 Z2945 57),(R (R (R Z7353 u28 28) u31 31) u92 92),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4354 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5280,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z2194,Z6204,Z2194,Z2194⟩,⟨Z3320,(R Z7616 u52 52),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z427 65),Z4663,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1227 84),Z5400,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u46 Z2467 46),(R Z6516 u104 104),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3564,(R (R Z7780 u31 31) u52 52),Z3564,Z3564⟩⟩,⟨⟨(R u74 Z683 74),Z4842,(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1642,(R Z5630 u109 109),Z1642,Z1642⟩,⟨Z2700,(R (R Z6874 u104 104) u108 108),Z2700,Z2700⟩,Z3789⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4116,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z899,(R (R Z5032 u109 109) u117 117),Z899,Z899⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5847 u117 117),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7446 u28 28) u92 92),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u102 Z293 102),Z4478,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1121,Z5300,Z1121,Z1121⟩,⟨(R Z2239 u108 108),Z6272,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3372,(R (R Z7689 u28 28) u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u74 Z487 74),Z4724,(R u74 Z487 74),(R u74 Z487 74)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R Z5446 u109 109),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2542 121),(R (R Z6588 u31 31) u108 108),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3615,(R (R Z7828 u52 52) u108 108),Z3615,Z3615⟩⟩,⟨⟨(R u71 Z740 71),(R Z4880 u109 109),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1694 65),Z5675,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6982 u28 28) u92 92),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3835⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4255,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z942 u20 20),(R Z5052 u117 117),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1984 7),Z5980,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z3069 u127 127),Z7478,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z327 71),Z4506,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1163 71),Z5325,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z2299 46),Z6356,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3430,(R (R (R (R Z7739 u28 28) u31 31) u52 52) u92 92),Z3430,Z3430⟩⟩,⟨⟨Z545,(R Z4776 u109 109),Z545,Z545⟩,⟨(R Z1388 u92 92),(R Z5485 u109 109),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2611 u122 122),(R Z6692 u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3661⟩,⟨⟨Z779,Z4925,Z779,Z779⟩,⟨(R u106 (R u102 Z1749 102) 106),(R Z5694 u117 117),(R u106 (R u102 Z1749 102) 106),(R u106 (R u102 Z1749 102) 106)⟩,⟨Z2832,(R (R Z7192 u28 28) u92 92),Z2832,Z2832⟩,Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4297 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1009 84),Z5219,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z2047,Z6056,Z2047,Z2047⟩,⟨(R u126 Z3208 126),(R Z7552 u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4630 u109 109),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1204 u20 20),(R Z5382 u109 109),(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2423,(R Z6436 u108 108),Z2423,Z2423⟩,⟨Z3506,(R (R Z7758 u28 28) u92 92),Z3506,Z3506⟩⟩,⟨⟨(R u29 Z609 29),Z4796,(R u29 Z609 29),(R u29 Z609 29)⟩,⟨Z1584,Z5593,Z1584,Z1584⟩,⟨Z2651,(R (R (R Z6843 u28 28) u92 92) u104 104),Z2651,Z2651⟩,Z3729⟩,⟨⟨Z805,Z4950,Z805,Z805⟩,⟨Z1790,Z5797,Z1790,Z1790⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7274 u108 108),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,Z4024⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4095,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z4998 u117 117),Z864,Z864⟩,⟨Z1833,(R Z5829 u109 109),Z1833,Z1833⟩,⟨(R u121 Z2954 121),(R (R (R Z7358 u28 28) u92 92) u108 108),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4422,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1079,(R Z5285 u109 109),Z1079,Z1079⟩,⟨Z2210,(R Z6220 u108 108),Z2210,Z2210⟩,⟨Z3326,(R (R (R Z7643 u28 28) u31 31) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z4674,(R u106 (R u74 Z470 74) 106),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u57 Z1239 57),Z5406,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z6536 u28 28) u31 31) u92 92),(R (R (R Z2501 u104 104) u108 108) u110 110),(R (R (R Z2501 u104 104) u108 108) u110 110)⟩,⟨Z3572,(R (R Z7788 u31 31) u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u74 Z695 74),Z4846,(R u74 Z695 74),(R u74 Z695 74)⟩,⟨(R Z1654 u92 92),Z5636,(R Z1654 u92 92),(R Z1654 u92 92)⟩,⟨Z2704,(R (R Z6879 u52 52) u108 108),Z2704,Z2704⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4221 u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z904 84),Z5037,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R Z1895 u38 38),Z5854,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z7450 u28 28) u92 92),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z314 7),Z4485,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1126,Z5305,Z1126,Z1126⟩,⟨Z2248,Z6292,Z2248,Z2248⟩,⟨Z3378,(R (R (R Z7693 u28 28) u92 92) u108 108),Z3378,Z3378⟩⟩,⟨⟨Z515,Z4742,Z515,Z515⟩,⟨(R u74 Z1322 74),(R Z5450 u117 117),(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨Z2560,Z6632,Z2560,Z2560⟩,⟨Z3620,(R Z7834 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u71 Z748 71),(R Z4885 u117 117),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1701 65),(R Z5680 u109 109),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2809 126),(R (R Z6995 u28 28) u92 92),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4278,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),(R Z5200 u109 109),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u7 Z1992 7),Z6000,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7484 u52 52) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4594,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5345,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2310,Z6376,Z2310,Z2310⟩,⟨Z3446,(R (R (R Z7744 u28 28) u92 92) u108 108),Z3446,Z3446⟩⟩,⟨⟨Z555,(R Z4780 u117 117),Z555,Z555⟩,⟨(R Z1392 u92 92),(R Z5490 u117 117),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2626,(R (R Z6754 u28 28) u92 92),Z2626,Z2626⟩,Z3670⟩,⟨⟨Z787,Z4934,Z787,Z787⟩,⟨(R u106 (R u102 Z1755 102) 106),Z5699,(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,⟨(R u63 Z2839 63),(R (R (R Z7248 u28 28) u31 31) u92 92),(R u63 Z2839 63),(R u63 Z2839 63)⟩,Z3976⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4303,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R (R u84 Z1018 84) u92 92),(R Z5239 u109 109),(R (R u84 Z1018 84) u92 92),(R (R u84 Z1018 84) u92 92)⟩,⟨Z2055,Z6076,Z2055,Z2055⟩,⟨(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R (R Z7588 u28 28) u31 31) u92 92),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4635 u109 109) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1208 u20 20),(R Z5386 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R Z2449 u109 109),(R Z6460 u31 31),(R Z2449 u109 109),(R Z2449 u109 109)⟩,⟨Z3522,(R (R (R Z7762 u28 28) u92 92) u104 104),Z3522,Z3522⟩⟩,⟨⟨(R Z646 u93 93),(R Z4805 u109 109),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5617 u109 109),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2661,(R Z6848 u31 31),Z2661,Z2661⟩,Z3752⟩,⟨⟨Z809,Z4959,Z809,Z809⟩,⟨Z1805,Z5802,Z1805,Z1805⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z7283 u104 104) u108 108),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,(R Z4033 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4103,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z882,Z5022,Z882,Z882⟩,⟨Z1848,(R Z5835 u109 109),Z1848,Z1848⟩,⟨(R u121 Z2958 121),(R Z7367 u31 31),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4440 u109 109),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5289 u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2228,Z6236,Z2228,Z2228⟩,⟨Z3339,(R (R Z7649 u28 28) u92 92),Z3339,Z3339⟩⟩,⟨⟨(R u74 Z478 74),Z4687,(R u74 Z478 74),(R u74 Z478 74)⟩,⟨(R u121 Z1265 121),(R Z5412 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R (R Z6556 u28 28) u92 92) u108 108),(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R (R Z2506 u104 104) u108 108) u110 110)⟩,⟨Z3589,(R (R Z7793 u31 31) u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u7 Z710 7),Z4870,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u92 92),Z5641,(R Z1658 u92 92),(R Z1658 u92 92)⟩,⟨(R u84 Z2708 84),(R Z6923 u31 31),(R u84 Z2708 84),(R u84 Z2708 84)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4231,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z909,Z5042,Z909,Z909⟩,⟨(R u102 Z1969 102),(R Z5863 u117 117),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u57 Z3033 57),(R Z7458 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4490,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),Z5315,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2252,(R Z6316 u31 31),Z2252,Z2252⟩,⟨Z3385,(R Z7716 u52 52),Z3385,Z3385⟩⟩,⟨⟨Z526,(R Z4747 u117 117),Z526,Z526⟩,⟨(R (R Z1362 u28 28) u31 31),Z5474,(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6652,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3639,(R Z7839 u108 108),Z3639,Z3639⟩⟩,⟨⟨Z761,(R Z4890 u117 117),Z761,Z761⟩,⟨Z1715,(R Z5684 u109 109),Z1715,Z1715⟩,⟨(R u126 Z2816 126),(R (R (R Z6999 u28 28) u52 52) u92 92),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3862⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z4285,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z969,(R Z5204 u117 117),Z969,Z969⟩,⟨(R u7 Z1997 7),(R Z6016 u108 108),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u122 122),(R Z7520 u52 52),(R (R (R Z3120 u92 92) u108 108) u122 122),(R (R (R Z3120 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z335 7),Z4602,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,Z5354,Z1177,Z1177⟩,⟨(R u62 (R u46 Z2364 46) 62),Z6400,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3472,(R (R (R Z7750 u28 28) u92 92) u108 108),Z3472,Z3472⟩⟩,⟨⟨(R u74 Z574 74),Z4786,(R u74 Z574 74),(R u74 Z574 74)⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),(R Z5495 u117 117),(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨(R Z2637 u52 52),(R Z6770 u31 31),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3692⟩,⟨⟨Z796,Z4940,Z796,Z796⟩,⟨Z1765,Z5705,Z1765,Z1765⟩,⟨Z2848,(R (R (R Z7252 u28 28) u92 92) u104 104),Z2848,Z2848⟩,Z3988⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4318,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R (R u84 Z1022 84) u92 92),Z5251,(R (R u84 Z1022 84) u92 92),(R (R u84 Z1022 84) u92 92)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6172,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u126 Z3303 126),(R (R (R Z7592 u28 28) u92 92) u104 104),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z387,(R Z4643 u109 109),Z387,Z387⟩,⟨(R u84 Z1215 84),(R Z5391 u109 109),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2453 u109 109) u127 127),(R Z6480 u108 108),(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,⟨Z3530,(R (R (R Z7766 u28 28) u52 52) u92 92),Z3530,Z3530⟩⟩,⟨⟨Z652,Z4826,Z652,Z652⟩,⟨Z1606,(R Z5621 u117 117),Z1606,Z1606⟩,⟨Z2665,(R (R Z6852 u31 31) u108 108),Z2665,Z2665⟩,Z3775⟩,⟨⟨(R u1 Z817 1),Z4964,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1815,Z5808,Z1815,Z1815⟩,⟨(R Z2925 u104 104),(R (R Z7322 u28 28) u92 92),(R Z2925 u104 104),(R Z2925 u104 104)⟩,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4112,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),Z5027,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1866 u104 104) u108 108),Z5841,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R u121 Z2962 121),(R Z7392 u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u102 Z288 102),(R Z4454 u117 117),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1105,(R Z5294 u117 117),Z1105,Z1105⟩,⟨Z2234,Z6252,Z2234,Z2234⟩,⟨Z3353,(R Z7659 u31 31),Z3353,Z3353⟩⟩,⟨⟨(R u74 Z483 74),(R Z4711 u117 117),(R u74 Z483 74),(R u74 Z483 74)⟩,⟨(R u121 Z1277 121),(R Z5435 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2516 57),(R Z6572 u31 31),(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3595,(R (R Z7808 u104 104) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u7 Z723 7),Z4874,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1668 1),Z5650,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u84 Z2712 84),(R (R Z6961 u28 28) u92 92),(R u84 Z2712 84),(R u84 Z2712 84)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4243,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z932,(R Z5047 u117 117),Z932,Z932⟩,⟨(R (R u102 Z1975 102) u110 110),Z5956,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u121 Z3048 121),(R Z7474 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4498 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1145 7),Z5321,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2262,Z6340,Z2262,Z2262⟩,⟨Z3422,(R (R (R Z7735 u28 28) u31 31) u92 92),Z3422,Z3422⟩⟩,⟨⟨Z540,Z4769,Z540,Z540⟩,⟨Z1378,(R Z5481 u109 109),Z1378,Z1378⟩,⟨Z2602,Z6672,Z2602,Z2602⟩,⟨Z3647,(R (R Z7849 u52 52) u108 108),Z3647,Z3647⟩⟩,⟨⟨Z771,Z4896,Z771,Z771⟩,⟨Z1741,(R Z5689 u117 117),Z1741,Z1741⟩,⟨(R u63 Z2827 63),(R Z7025 u52 52),(R u63 Z2827 63),(R u63 Z2827 63)⟩,Z3875⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4291,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1002 84),Z5213,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2021 71),Z6040,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3197 126),(R (R (R Z7526 u28 28) u92 92) u104 104),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4616,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1197,Z5358,Z1197,Z1197⟩,⟨(R u63 Z2404 63),(R Z6416 u31 31),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3500,(R (R (R Z7754 u28 28) u92 92) u104 104),Z3500,Z3500⟩⟩,⟨⟨Z599,Z4792,Z599,Z599⟩,⟨(R u126 Z1544 126),(R Z5504 u117 117),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2645,(R (R (R Z6839 u28 28) u31 31) u92 92),Z2645,Z2645⟩,Z3718⟩,⟨⟨Z800,Z4946,Z800,Z800⟩,⟨Z1776,(R (R Z5792 u109 109) u117 117),Z1776,Z1776⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7258 u31 31),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4014⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4340 u109 109),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1046,Z5255,Z1046,Z1046⟩,⟨(R u121 Z2125 121),Z6188,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R Z3315 u127 127),(R (R Z7596 u28 28) u92 92),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4654,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨(R u84 Z1221 84),(R Z5395 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u46 Z2458 46),(R (R Z6496 u28 28) u92 92),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3546,(R (R Z7771 u31 31) u104 104),Z3546,Z3546⟩⟩,⟨⟨(R u46 Z667 46),Z4835,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1634,(R Z5626 u109 109),Z1634,Z1634⟩,⟨(R u84 Z2696 84),Z6863,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z3783⟩,⟨⟨(R u65 Z845 65),Z4984,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1819,(R (R Z5819 u109 109) u117 117),Z1819,Z1819⟩,⟨(R Z2929 u104 104),(R Z7338 u104 104),(R Z2929 u104 104),(R Z2929 u104 104)⟩,Z4059⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4088,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R Z4994 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1827,(R Z5825 u109 109),Z1827,Z1827⟩,⟨(R u57 Z2946 57),(R (R Z7355 u28 28) u92 92),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4356 u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5281 u117 117),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z2196,Z6208,Z2196,Z2196⟩,⟨Z3321,(R (R Z7625 u52 52) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z428 65),Z4666,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1228,Z5401,Z1228,Z1228⟩,⟨(R u46 Z2469 46),(R Z6520 u108 108),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3566,(R Z7781 u31 31),Z3566,Z3566⟩⟩,⟨⟨(R u74 Z689 74),Z4843,(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1646,Z5632,Z1646,Z1646⟩,⟨(R u84 Z2701 84),(R Z6875 u104 104),(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z3801⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4206,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z901 84),(R Z5033 u109 109),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,(R Z5848 u117 117),Z1871,Z1871⟩,⟨(R u57 Z3020 57),(R (R Z7447 u28 28) u92 92),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z294,Z4480,Z294,Z294⟩,⟨Z1123,Z5301,Z1123,Z1123⟩,⟨(R Z2240 u108 108),(R Z6276 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3373,(R (R Z7690 u28 28) u92 92),Z3373,Z3373⟩⟩,⟨⟨Z493,Z4735,Z493,Z493⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),Z5447,(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R u121 Z2547 121),(R Z6592 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3616,Z7831,Z3616,Z3616⟩⟩,⟨⟨(R u71 Z742 71),(R Z4881 u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1695 65),(R Z5676 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6990 u52 52),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3837⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4265,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z943,Z5054,Z943,Z943⟩,⟨(R u7 Z1986 7),Z5984,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3071,(R Z7480 u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),Z4508,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1165 71),Z5340,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u46 Z2300 46),Z6360,(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3433,(R (R (R Z7740 u28 28) u31 31) u92 92),Z3433,Z3433⟩⟩,⟨⟨Z546,Z4777,Z546,Z546⟩,⟨(R Z1389 u92 92),(R Z5486 u109 109),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2612 u122 122),(R (R Z6696 u52 52) u108 108),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3663⟩,⟨⟨Z780,(R Z4929 u109 109),Z780,Z780⟩,⟨(R u102 Z1750 102),Z5695,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u63 Z2833 63),Z7196,(R u63 Z2833 63),(R u63 Z2833 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4298 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1012 84),Z5220,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z2052 u38 38),Z6060,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u126 (R (R Z3210 u110 110) u122 122) 126),(R Z7555 u52 52),(R u126 (R (R Z3210 u110 110) u122 122) 126),(R u126 (R (R Z3210 u110 110) u122 122) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4631 u109 109),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1205 u20 20),Z5383,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2432,Z6440,Z2432,Z2432⟩,⟨Z3517,(R (R (R (R Z7759 u28 28) u92 92) u104 104) u108 108),Z3517,Z3517⟩⟩,⟨⟨(R u29 Z615 29),Z4797,(R u29 Z615 29),(R u29 Z615 29)⟩,⟨Z1585,(R Z5594 u117 117),Z1585,Z1585⟩,⟨Z2655,(R (R (R Z6844 u28 28) u92 92) u108 108),Z2655,Z2655⟩,Z3732⟩,⟨⟨Z806,Z4954,Z806,Z806⟩,⟨Z1791,(R Z5798 u117 117),Z1791,Z1791⟩,⟨Z2878,Z7277,Z2878,Z2878⟩,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4096,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z871,Z4999,Z871,Z871⟩,⟨Z1836,(R Z5830 u109 109),Z1836,Z1836⟩,⟨(R u121 Z2955 121),(R (R Z7359 u28 28) u92 92),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4434,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1082,(R Z5286 u109 109),Z1082,Z1082⟩,⟨Z2212,Z6224,Z2212,Z2212⟩,⟨Z3328,(R (R Z7646 u28 28) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u74 Z472 74),(R Z4678 u117 117),(R u74 Z472 74),(R u74 Z472 74)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5408 u117 117),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R Z6544 u28 28) u92 92),(R (R (R Z2502 u104 104) u108 108) u110 110),(R (R (R Z2502 u104 104) u108 108) u110 110)⟩,⟨Z3574,(R (R Z7790 u31 31) u104 104),Z3574,Z3574⟩⟩,⟨⟨(R Z702 u110 110),Z4847,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1655 u92 92),Z5638,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u84 Z2705 84),(R (R Z6907 u28 28) u92 92),(R u84 Z2705 84),(R u84 Z2705 84)⟩,Z3808⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4224 u109 109),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z905 84),(R Z5038 u117 117),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1897,Z5855,Z1897,Z1897⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R (R Z7451 u28 28) u52 52) u92 92),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z315 7),Z4486,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1127,(R Z5307 u117 117),Z1127,Z1127⟩,⟨Z2249,Z6300,Z2249,Z2249⟩,⟨Z3380,(R (R Z7694 u28 28) u92 92),Z3380,Z3380⟩⟩,⟨⟨Z518,(R Z4743 u109 109),Z518,Z518⟩,⟨(R u74 Z1331 74),Z5451,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨Z2570,(R Z6636 u104 104),Z2570,Z2570⟩,⟨Z3632,(R (R Z7835 u52 52) u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u71 Z749 71),Z4886,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1703 65),(R Z5681 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 (R u102 Z2812 102) 126),(R (R (R Z6996 u28 28) u92 92) u104 104),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3859⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4282 u109 109),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u84 Z952 84),Z5201,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1993 7),Z6004,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z7486 u52 52),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),Z4596,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5346,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2321 u61 61),Z6380,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3454,(R (R (R Z7746 u28 28) u52 52) u92 92),Z3454,Z3454⟩⟩,⟨⟨Z564,Z4781,Z564,Z564⟩,⟨(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),Z5491,(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1469 29) u30 30) u31 31) u61 61)⟩,⟨Z2632,Z6758,Z2632,Z2632⟩,Z3689⟩,⟨⟨Z791,Z4935,Z791,Z791⟩,⟨(R u106 (R u102 Z1756 102) 106),Z5700,(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,⟨(R u63 Z2840 63),(R (R Z7249 u28 28) u92 92),(R u63 Z2840 63),(R u63 Z2840 63)⟩,Z3984⟩⟩,⟨⟨⟨Z163,Z4306,Z163,Z163⟩,⟨(R u84 Z1019 84),Z5245,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z2083,Z6080,Z2083,Z2083⟩,⟨(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R Z7589 u28 28) u92 92),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4636 u109 109) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u84 Z1209 84),Z5387,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6468,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,⟨Z3524,(R (R (R Z7763 u28 28) u92 92) u108 108),Z3524,Z3524⟩⟩,⟨⟨(R Z647 u109 109),Z4806,(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R (R Z1603 u93 93) u127 127),Z5618,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2662,(R Z6849 u31 31),Z2662,Z2662⟩,Z3754⟩,⟨⟨Z810,Z4960,Z810,Z810⟩,⟨Z1808,(R Z5803 u117 117),Z1808,Z1808⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7287 u108 108),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,(R Z4035 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4107 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z883,Z5023,Z883,Z883⟩,⟨Z1854,Z5838,Z1854,Z1854⟩,⟨(R u121 Z2959 121),(R Z7369 u31 31),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R Z270 u38 38),Z4442,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5290 u109 109),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2230,Z6240,Z2230,Z2230⟩,⟨Z3341,(R (R (R Z7650 u28 28) u52 52) u92 92),Z3341,Z3341⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),(R Z4693 u117 117),(R u106 (R u74 Z479 74) 106),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u121 Z1270 121),(R Z5413 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2507,(R (R Z6560 u28 28) u92 92),Z2507,Z2507⟩,⟨Z3591,(R Z7795 u31 31),Z3591,Z3591⟩⟩,⟨⟨(R u7 Z714 7),Z4871,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z5643 u117 117),Z1659,Z1659⟩,⟨Z2709,Z6940,Z2709,Z2709⟩,Z3826⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4236,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z910,(R Z5043 u117 117),Z910,Z910⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),(R Z5864 u117 117),(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u57 Z3034 57),(R (R Z7459 u31 31) u52 52),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4492,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),Z5318,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2259,Z6324,Z2259,Z2259⟩,⟨Z3386,(R Z7732 u52 52),Z3386,Z3386⟩⟩,⟨⟨Z529,Z4748,Z529,Z529⟩,⟨(R (R Z1363 u28 28) u31 31),Z5475,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z6656 u104 104),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3642,(R (R (R Z7844 u52 52) u104 104) u108 108),Z3642,Z3642⟩⟩,⟨⟨Z764,Z4891,Z764,Z764⟩,⟨Z1728,(R Z5685 u109 109),Z1728,Z1728⟩,⟨(R u126 (R u102 Z2818 102) 126),(R (R Z7000 u28 28) u92 92),(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3864⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z4287,(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u84 Z997 84),Z5205,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u71 Z2016 71),Z6020,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z7522 u28 28) u31 31) u92 92),(R (R (R Z3121 u92 92) u108 108) u122 122),(R (R (R Z3121 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z336 7),Z4604,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1182,(R Z5355 u109 109),Z1182,Z1182⟩,⟨(R u46 (R (R Z2370 u38 38) u42 42) 46),Z6404,(R u46 (R (R Z2370 u38 38) u42 42) 46),(R u46 (R (R Z2370 u38 38) u42 42) 46)⟩,⟨Z3475,(R (R Z7751 u28 28) u92 92),Z3475,Z3475⟩⟩,⟨⟨Z577,Z4787,Z577,Z577⟩,⟨(R u126 Z1539 126),Z5496,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2640,(R (R Z6783 u28 28) u92 92),Z2640,Z2640⟩,Z3694⟩,⟨⟨Z797,Z4943,Z797,Z797⟩,⟨Z1767,(R Z5789 u109 109),Z1767,Z1767⟩,⟨Z2857,(R (R (R Z7253 u28 28) u92 92) u108 108),Z2857,Z2857⟩,Z3990⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4322,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1023,Z5252,Z1023,Z1023⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6176,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u126 Z3304 126),(R (R (R Z7593 u28 28) u92 92) u108 108),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4644 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1217,(R Z5392 u109 109),Z1217,Z1217⟩,⟨Z2454,Z6484,Z2454,Z2454⟩,⟨Z3531,(R (R Z7767 u28 28) u92 92),Z3531,Z3531⟩⟩,⟨⟨Z654,(R Z4830 u109 109),Z654,Z654⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),Z5622,(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2693,Z6857,Z2693,Z2693⟩,Z3776⟩,⟨⟨(R u1 Z823 1),Z4979,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1816,Z5814,Z1816,Z1816⟩,⟨Z2926,(R Z7327 u104 104),Z2926,Z2926⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4113,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z892 84),(R Z5029 u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1867 u104 104),(R Z5843 u117 117),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z2963 121),(R (R Z7413 u28 28) u92 92),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u102 Z289 102),Z4458,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1108,Z5295,Z1108,Z1108⟩,⟨(R Z2236 u108 108),(R (R Z6256 u28 28) u92 92),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3355,(R Z7671 u52 52),Z3355,Z3355⟩⟩,⟨⟨(R u106 (R u74 Z484 74) 106),(R Z4715 u117 117),(R u106 (R u74 Z484 74) 106),(R u106 (R u74 Z484 74) 106)⟩,⟨(R Z1282 u93 93),(R Z5439 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u57 Z2518 57),(R Z6576 u31 31),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3596,(R Z7817 u52 52),Z3596,Z3596⟩⟩,⟨⟨(R u71 Z733 71),(R Z4876 u109 109),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1672 1),(R Z5672 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2713,(R (R Z6972 u28 28) u92 92),Z2713,Z2713⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4247,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z938 u20 20),Z5048,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5964,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u121 Z3058 121),(R Z7475 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4500 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u7 Z1148 7),Z5322,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2264 u42 42),(R Z6344 u52 52),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3425,(R (R (R (R Z7736 u28 28) u31 31) u92 92) u104 104),Z3425,Z3425⟩⟩,⟨⟨Z541,Z4771,Z541,Z541⟩,⟨Z1379,(R Z5482 u109 109),Z1379,Z1379⟩,⟨(R Z2607 u122 122),(R (R Z6676 u104 104) u108 108),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3649,(R (R Z7851 u52 52) u108 108),Z3649,Z3649⟩⟩,⟨⟨Z772,(R Z4898 u117 117),Z772,Z772⟩,⟨(R u106 (R u102 Z1743 102) 106),Z5690,(R u106 (R u102 Z1743 102) 106),(R u106 (R u102 Z1743 102) 106)⟩,⟨Z2828,(R Z7031 u108 108),Z2828,Z2828⟩,Z3880⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4292,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1003 84),(R Z5214 u109 109),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2022 71),Z6044,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3199 126),(R (R (R Z7527 u28 28) u92 92) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4623 u109 109),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1198,(R Z5359 u117 117),Z1198,Z1198⟩,⟨(R u63 Z2407 63),Z6424,(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3501,(R (R (R Z7755 u28 28) u92 92) u108 108),Z3501,Z3501⟩⟩,⟨⟨(R u29 Z602 29),Z4793,(R u29 Z602 29),(R u29 Z602 29)⟩,⟨(R u126 Z1545 126),(R Z5590 u109 109),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2646,(R (R Z6840 u28 28) u92 92),Z2646,Z2646⟩,Z3719⟩,⟨⟨Z801,Z4947,Z801,Z801⟩,⟨Z1782,(R Z5793 u109 109),Z1782,Z1782⟩,⟨(R Z2874 u117 117),(R (R Z7261 u31 31) u108 108),(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4016⟩⟩,⟨⟨⟨Z189,Z4344,Z189,Z189⟩,⟨(R Z1070 u93 93),Z5256,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u106 (R u74 Z2171 74) 106),Z6192,(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3317,(R (R Z7601 u31 31) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),(R Z4659 u117 117),(R u74 (R u65 Z421 65) 74),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1223,Z5397,Z1223,Z1223⟩,⟨Z2459,(R Z6500 u31 31),Z2459,Z2459⟩,⟨Z3547,(R (R Z7777 u31 31) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4836,(R (R Z673 u10 10) u30 30),(R (R Z673 u10 10) u30 30)⟩,⟨Z1635,(R Z5627 u109 109),Z1635,Z1635⟩,⟨Z2697,(R Z6867 u52 52),Z2697,Z2697⟩,Z3784⟩,⟨⟨(R u65 Z847 65),Z4985,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1820,(R Z5820 u109 109),Z1820,Z1820⟩,⟨(R Z2930 u104 104),(R Z7339 u108 108),(R Z2930 u104 104),(R Z2930 u104 104)⟩,Z4060⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4091 u109 109),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z4995,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1829,(R Z5826 u109 109),Z1829,Z1829⟩,⟨(R u57 Z2947 57),(R (R Z7356 u28 28) u92 92),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4359,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,Z5282,Z1076,Z1076⟩,⟨Z2198,Z6212,Z2198,Z2198⟩,⟨Z3322,(R Z7632 u52 52),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z430 65),Z4667,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1232,(R Z5404 u117 117),Z1232,Z1232⟩,⟨Z2472,Z6524,Z2472,Z2472⟩,⟨Z3568,(R (R Z7785 u31 31) u52 52),Z3568,Z3568⟩⟩,⟨⟨(R u74 Z690 74),Z4844,(R u74 Z690 74),(R u74 Z690 74)⟩,⟨Z1652,(R Z5634 u117 117),Z1652,Z1652⟩,⟨(R u84 Z2702 84),(R (R Z6876 u52 52) u104 104),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4207,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z902 84),(R Z5034 u109 109),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R Z1893 u38 38),Z5850,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z3021 57),(R (R (R Z7448 u28 28) u92 92) u104 104),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4482 u109 109),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1124,(R Z5303 u117 117),Z1124,Z1124⟩,⟨Z2241,Z6284,Z2241,Z2241⟩,⟨Z3375,(R (R Z7691 u28 28) u92 92),Z3375,Z3375⟩⟩,⟨⟨Z503,Z4736,Z503,Z503⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),Z5448,(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2548 121),(R (R Z6596 u31 31) u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3617,(R Z7832 u52 52),Z3617,Z3617⟩⟩,⟨⟨(R u71 Z745 71),Z4883,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1698 65),Z5677,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R (R Z6992 u28 28) u31 31) u92 92),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3841⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4266,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u84 Z945 84),Z5195,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1987 7),Z5988,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z7481 u52 52) u104 104),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4590 u109 109),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1167 71),Z5343,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u46 Z2302 46),(R (R Z6364 u28 28) u92 92),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3441,(R (R Z7741 u28 28) u92 92),Z3441,Z3441⟩⟩,⟨⟨Z551,Z4778,Z551,Z551⟩,⟨(R Z1390 u92 92),Z5488,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2613,Z6708,Z2613,Z2613⟩,Z3665⟩,⟨⟨Z782,Z4930,Z782,Z782⟩,⟨(R u106 Z1752 106),Z5696,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u63 Z2834 63),Z7209,(R u63 Z2834 63),(R u63 Z2834 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4299 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1015 84),Z5235,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R Z2053 u38 38),(R (R Z6064 u28 28) u92 92),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R Z7568 u28 28) u92 92),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4633 u109 109) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1206,Z5384,Z1206,Z1206⟩,⟨Z2434,Z6452,Z2434,Z2434⟩,⟨Z3519,(R (R (R Z7760 u28 28) u92 92) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u29 Z618 29),Z4801,(R u29 Z618 29),(R u29 Z618 29)⟩,⟨(R Z1600 u93 93),Z5595,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2658,(R (R Z6845 u28 28) u92 92),Z2658,Z2658⟩,Z3739⟩,⟨⟨Z807,Z4957,Z807,Z807⟩,⟨Z1794,Z5799,Z1794,Z1794⟩,⟨Z2888,Z7280,Z2888,Z2888⟩,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4099,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z873,Z5000,Z873,Z873⟩,⟨(R Z1843 u52 52),(R (R Z5832 u109 109) u117 117),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨(R u121 Z2956 121),(R Z7364 u31 31),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z247,Z4436,Z247,Z247⟩,⟨Z1088,(R Z5287 u109 109),Z1088,Z1088⟩,⟨Z2214,(R Z6228 u52 52),Z2214,Z2214⟩,⟨Z3333,(R (R (R Z7647 u28 28) u92 92) u104 104),Z3333,Z3333⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z4682,(R u106 (R u74 Z473 74) 106),(R u106 (R u74 Z473 74) 106)⟩,⟨(R u57 (R u29 Z1248 29) 57),Z5409,(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6548 u28 28) u92 92),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3575,(R (R Z7791 u31 31) u108 108),Z3575,Z3575⟩⟩,⟨⟨Z705,(R Z4868 u109 109),Z705,Z705⟩,⟨Z1656,(R Z5639 u117 117),Z1656,Z1656⟩,⟨Z2706,(R Z6913 u108 108),Z2706,Z2706⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4227,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z906 84),Z5039,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5857 u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7456 u31 31) u104 104),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u7 Z316 7),Z4487,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1128,(R Z5308 u117 117),Z1128,Z1128⟩,⟨Z2250,Z6304,Z2250,Z2250⟩,⟨Z3382,(R (R Z7696 u28 28) u92 92),Z3382,Z3382⟩⟩,⟨⟨Z519,Z4744,Z519,Z519⟩,⟨(R (R Z1336 u92 92) u122 122),Z5452,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6644,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3633,(R Z7836 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u71 Z751 71),Z4887,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1704 65),(R Z5682 u109 109),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2813 126),(R (R (R Z6997 u28 28) u92 92) u108 108),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4283 u109 109),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z958,Z5202,Z958,Z958⟩,⟨(R u7 Z1995 7),Z6008,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3118 u108 108) u122 122),(R (R Z7491 u28 28) u92 92),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z333 71),Z4598,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u71 Z1174 71),(R Z5348 u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6384 u104 104),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3469,(R (R Z7748 u28 28) u92 92),Z3469,Z3469⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4782,(R (R Z569 u10 10) u28 28),(R (R Z569 u10 10) u28 28)⟩,⟨(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),Z5492,(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61)⟩,⟨(R Z2634 u52 52),(R Z6760 u108 108),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3690⟩,⟨⟨Z794,Z4937,Z794,Z794⟩,⟨(R u102 Z1757 102),(R Z5702 u117 117),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2842 63),(R (R Z7250 u28 28) u92 92),(R u63 Z2842 63),(R u63 Z2842 63)⟩,Z3985⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4307,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 Z1020 84) u92 92),Z5249,(R (R u84 Z1020 84) u92 92),(R (R u84 Z1020 84) u92 92)⟩,⟨(R u57 Z2095 57),(R Z6084 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3301 126),(R (R Z7590 u28 28) u92 92),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4640 u109 109),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1210,Z5388,Z1210,Z1210⟩,⟨(R (R Z2451 u109 109) u127 127),Z6472,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3527,(R (R (R (R Z7764 u28 28) u52 52) u92 92) u108 108),Z3527,Z3527⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),Z4807,(R (R Z649 u93 93) u109 109),(R (R Z649 u93 93) u109 109)⟩,⟨(R Z1604 u127 127),Z5619,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2663,(R Z6850 u31 31),Z2663,Z2663⟩,Z3756⟩,⟨⟨Z811,(R Z4962 u117 117),Z811,Z811⟩,⟨Z1813,Z5804,Z1813,Z1813⟩,⟨Z2905,(R Z7298 u31 31),Z2905,Z2905⟩,(R Z4036 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4108 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z884,Z5024,Z884,Z884⟩,⟨Z1860,(R Z5839 u117 117),Z1860,Z1860⟩,⟨(R u121 Z2960 121),(R Z7383 u104 104),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z271 u38 38),Z4446,(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5292,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2232,Z6244,Z2232,Z2232⟩,⟨Z3351,(R (R Z7651 u28 28) u92 92),Z3351,Z3351⟩⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z4702,(R u106 (R u74 Z481 74) 106),(R u106 (R u74 Z481 74) 106)⟩,⟨(R u121 Z1271 121),Z5415,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2509 57),(R (R (R Z6564 u28 28) u52 52) u92 92),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3593,(R (R Z7796 u31 31) u52 52),Z3593,Z3593⟩⟩,⟨⟨(R u7 Z716 7),(R Z4872 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),Z5645,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u84 Z2710 84),Z6953,(R u84 Z2710 84),(R u84 Z2710 84)⟩,Z3827⟩⟩,⟨⟨⟨Z35,(R Z4237 u117 117),Z35,Z35⟩,⟨Z915,Z5044,Z915,Z915⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5866,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u121 Z3046 121),(R Z7460 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4494,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),(R Z5319 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2260,Z6328,Z2260,Z2260⟩,⟨Z3388,(R (R (R Z7733 u28 28) u31 31) u92 92),Z3388,Z3388⟩⟩,⟨⟨Z535,Z4749,Z535,Z535⟩,⟨(R (R Z1364 u28 28) u31 31),Z5476,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2596,(R Z6660 u108 108),Z2596,Z2596⟩,⟨Z3644,(R (R Z7846 u52 52) u104 104),Z3644,Z3644⟩⟩,⟨⟨Z768,Z4892,Z768,Z768⟩,⟨(R (R Z1734 u38 38) u42 42),Z5687,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2825,(R (R Z7007 u31 31) u52 52),Z2825,Z2825⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4288,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z999 84),Z5206,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u71 Z2018 71),(R Z6024 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R Z7524 u28 28) u92 92),(R (R (R Z3123 u92 92) u108 108) u122 122),(R (R (R Z3123 u92 92) u108 108) u122 122)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4608 u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1184,Z5356,Z1184,Z1184⟩,⟨Z2401,Z6408,Z2401,Z2401⟩,⟨Z3489,(R (R (R Z7752 u28 28) u52 52) u92 92),Z3489,Z3489⟩⟩,⟨⟨(R u74 Z583 74),Z4790,(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u126 Z1541 126),Z5497,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2642,(R (R Z6808 u28 28) u92 92),Z2642,Z2642⟩,Z3696⟩,⟨⟨Z798,(R Z4944 u109 109),Z798,Z798⟩,⟨Z1770,(R Z5790 u109 109),Z1770,Z1770⟩,⟨Z2858,(R (R Z7254 u28 28) u92 92),Z2858,Z2858⟩,Z4002⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4334,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u29 Z1032 29),Z5253,(R u29 Z1032 29),(R u29 Z1032 29)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6180,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u126 Z3305 126),(R (R Z7594 u28 28) u92 92),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u1 Z405 1),Z4649,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u84 Z1219 84),(R (R Z5393 u109 109) u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2455 46),(R Z6488 u52 52),(R u46 Z2455 46),(R u46 Z2455 46)⟩,⟨Z3534,(R (R (R Z7768 u28 28) u52 52) u92 92),Z3534,Z3534⟩⟩,⟨⟨(R u46 Z656 46),Z4832,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),Z5623,(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64),(R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64)⟩,⟨Z2694,(R Z6858 u104 104),Z2694,Z2694⟩,Z3778⟩,⟨⟨(R u65 Z840 65),Z4982,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1817,(R Z5817 u109 109),Z1817,Z1817⟩,⟨(R Z2927 u104 104),(R (R Z7333 u28 28) u92 92),(R Z2927 u104 104),(R Z2927 u104 104)⟩,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4114,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z894 84),(R Z5030 u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1868 u108 108),Z5844,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7418 u104 104),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u102 Z291 102),Z4462,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1114,Z5296,Z1114,Z1114⟩,⟨(R Z2237 u108 108),(R Z6260 u31 31),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3357,(R Z7687 u52 52),Z3357,Z3357⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),(R Z4716 u117 117),(R u106 (R u74 Z485 74) 106),(R u106 (R u74 Z485 74) 106)⟩,⟨Z1288,Z5441,Z1288,Z1288⟩,⟨(R u121 Z2535 121),(R Z6580 u31 31),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3613,(R Z7821 u52 52),Z3613,Z3613⟩⟩,⟨⟨(R u71 Z736 71),(R Z4877 u109 109),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1689 65),Z5673,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,(R Z6973 u31 31),Z2735,Z2735⟩,Z3832⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4248,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z5049,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1977,Z5968,Z1977,Z1977⟩,⟨(R u121 Z3059 121),Z7476,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4502,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1158 71),(R Z5323 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z2296 46),Z6348,(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3427,(R (R (R (R Z7737 u28 28) u31 31) u92 92) u108 108),Z3427,Z3427⟩⟩,⟨⟨Z543,Z4772,Z543,Z543⟩,⟨Z1384,(R Z5483 u109 109),Z1384,Z1384⟩,⟨(R Z2608 u122 122),(R Z6680 u104 104),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3651⟩,⟨⟨Z774,(R Z4899 u117 117),Z774,Z774⟩,⟨(R u102 Z1744 102),Z5691,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u63 Z2830 63),(R (R Z7178 u28 28) u92 92),(R u63 Z2830 63),(R u63 Z2830 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4294,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1006 84),Z5217,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u71 Z2023 71),Z6048,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3201 126),(R (R (R Z7529 u28 28) u52 52) u92 92),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4624 u109 109),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1202,Z5360,Z1202,Z1202⟩,⟨(R u63 Z2413 63),Z6428,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3503,(R (R Z7756 u28 28) u92 92),Z3503,Z3503⟩⟩,⟨⟨(R u29 Z605 29),Z4794,(R u29 Z605 29),(R u29 Z605 29)⟩,⟨(R u126 Z1546 126),Z5591,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2647,(R (R Z6841 u28 28) u92 92),Z2647,Z2647⟩,Z3725⟩,⟨⟨Z803,(R Z4948 u117 117),Z803,Z803⟩,⟨Z1787,(R Z5794 u109 109),Z1787,Z1787⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7262 u31 31),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4020 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4346,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1072 u117 117),(R Z5277 u109 109),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R Z6196 u28 28) u92 92),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3318,(R (R Z7603 u31 31) u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),(R Z4660 u117 117),(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨(R u84 Z1225 84),Z5398,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2461,Z6508,Z2461,Z2461⟩,⟨Z3550,(R (R Z7778 u31 31) u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u74 Z679 74),Z4840,(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1640,(R (R Z5628 u109 109) u117 117),Z1640,Z1640⟩,⟨Z2698,(R Z6869 u104 104),Z2698,Z2698⟩,Z3786⟩,⟨⟨(R u65 Z849 65),(R Z4987 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1822,(R Z5821 u109 109),Z1822,Z1822⟩,⟨(R u57 Z2939 57),Z7340,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4092 u109 109),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,Z4996,Z859,Z859⟩,⟨Z1831,(R (R Z5828 u109 109) u117 117),Z1831,Z1831⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R Z7357 u28 28) u92 92) u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4362,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1077,Z5283,Z1077,Z1077⟩,⟨Z2207,(R Z6216 u104 104),Z2207,Z2207⟩,⟨Z3325,(R Z7641 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z431 65),Z4668,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5405,Z1235,Z1235⟩,⟨Z2490,(R Z6528 u52 52),Z2490,Z2490⟩,⟨Z3570,(R (R (R Z7787 u31 31) u104 104) u108 108),Z3570,Z3570⟩⟩,⟨⟨Z692,(R Z4845 u117 117),Z692,Z692⟩,⟨(R Z1653 u92 92),Z5635,(R Z1653 u92 92),(R Z1653 u92 92)⟩,⟨Z2703,(R Z6878 u108 108),Z2703,Z2703⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4220,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z903 84),Z5036,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R Z1894 u38 38),(R Z5853 u117 117),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z3022 57),(R (R (R Z7449 u28 28) u92 92) u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4484 u109 109),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1125,Z5304,Z1125,Z1125⟩,⟨Z2247,(R Z6288 u52 52),Z2247,Z2247⟩,⟨Z3376,(R (R (R Z7692 u28 28) u92 92) u104 104),Z3376,Z3376⟩⟩,⟨⟨Z514,Z4739,Z514,Z514⟩,⟨(R u74 Z1320 74),Z5449,(R u74 Z1320 74),(R u74 Z1320 74)⟩,⟨(R Z2556 u117 117),(R Z6600 u31 31),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3619,(R (R Z7833 u104 104) u108 108),Z3619,Z3619⟩⟩,⟨⟨(R u71 Z746 71),Z4884,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1700 65),Z5678,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2745 u61 61),(R (R Z6994 u28 28) u92 92),(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3854⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4267,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z947 84),Z5196,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1990 7),(R (R Z5992 u28 28) u92 92),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7483 u108 108),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4592 u109 109),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),(R Z5344 u109 109),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u46 Z2304 46),(R Z6368 u31 31),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3443,(R (R (R Z7743 u28 28) u92 92) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z553,Z4779,Z553,Z553⟩,⟨(R Z1391 u92 92),Z5489,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2625,Z6725,Z2625,Z2625⟩,Z3668⟩,⟨⟨Z783,(R Z4933 u117 117),Z783,Z783⟩,⟨Z1754,(R Z5698 u117 117),Z1754,Z1754⟩,⟨(R u63 Z2836 63),(R (R Z7217 u28 28) u92 92),(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3974⟩⟩,⟨⟨⟨Z141,(R Z4300 u117 117),Z141,Z141⟩,⟨(R (R u84 Z1017 84) u92 92),Z5238,(R (R u84 Z1017 84) u92 92),(R (R u84 Z1017 84) u92 92)⟩,⟨(R Z2054 u38 38),(R Z6068 u31 31),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R Z7578 u28 28) u92 92),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64),(R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4634 u109 109) u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1207 u20 20),Z5385,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z6456 u28 28) u92 92),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,⟨Z3521,(R (R (R (R Z7761 u28 28) u52 52) u92 92) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z621,Z4804,Z621,Z621⟩,⟨(R (R Z1601 u93 93) u127 127),Z5596,(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2659,(R (R (R Z6846 u28 28) u52 52) u92 92),Z2659,Z2659⟩,Z3742⟩,⟨⟨Z808,(R Z4958 u109 109),Z808,Z808⟩,⟨Z1799,Z5800,Z1799,Z1799⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z7281 u52 52),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4100,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z881,(R Z5021 u109 109),Z881,Z881⟩,⟨Z1847,(R (R Z5833 u109 109) u117 117),Z1847,Z1847⟩,⟨(R u121 Z2957 121),(R (R Z7366 u31 31) u108 108),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z268,(R Z4439 u109 109),Z268,Z268⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5288 u109 109) u117 117),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2226,Z6232,Z2226,Z2226⟩,⟨Z3335,(R (R (R Z7648 u28 28) u92 92) u108 108),Z3335,Z3335⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),Z4683,(R u106 (R u74 Z476 74) 106),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u57 Z1250 57),Z5410,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R (R Z6552 u28 28) u92 92) u104 104),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z3579,(R (R (R Z7792 u31 31) u52 52) u108 108),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z707 7),Z4869,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1657 u92 92),Z5640,(R Z1657 u92 92),(R Z1657 u92 92)⟩,⟨(R u84 Z2707 84),Z6920,(R u84 Z2707 84),(R u84 Z2707 84)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4228,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z908,Z5040,Z908,Z908⟩,⟨(R u102 Z1957 102),(R Z5858 u117 117),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u57 Z3032 57),(R (R Z7457 u31 31) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4488,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1129,Z5310,Z1129,Z1129⟩,⟨Z2251,(R (R Z6312 u28 28) u92 92),Z2251,Z2251⟩,⟨Z3384,(R (R Z7703 u31 31) u52 52),Z3384,Z3384⟩⟩,⟨⟨Z525,Z4745,Z525,Z525⟩,⟨Z1341,(R Z5473 u109 109),Z1341,Z1341⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6648 u52 52),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3635,(R Z7837 u108 108),Z3635,Z3635⟩⟩,⟨⟨Z758,Z4889,Z758,Z758⟩,⟨Z1712,(R (R Z5683 u109 109) u117 117),Z1712,Z1712⟩,⟨(R u126 (R u102 Z2815 102) 126),(R (R Z6998 u28 28) u92 92),(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4284 u109 109),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z961,Z5203,Z961,Z961⟩,⟨(R u7 Z1996 7),(R Z6012 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R Z3119 u92 92) u122 122),(R Z7510 u52 52),(R (R Z3119 u92 92) u122 122),(R (R Z3119 u92 92) u122 122)⟩⟩,⟨⟨Z334,Z4601,Z334,Z334⟩,⟨(R u71 Z1175 71),Z5350,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u62 (R u46 Z2358 46) 62),Z6392,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3471,(R (R (R Z7749 u28 28) u92 92) u104 104),Z3471,Z3471⟩⟩,⟨⟨(R u74 Z573 74),Z4784,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),Z5494,(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1471 29) u30 30) u31 31) u61 61)⟩,⟨(R Z2635 u52 52),(R (R Z6769 u28 28) u92 92),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3691⟩,⟨⟨Z795,Z4939,Z795,Z795⟩,⟨(R u106 Z1758 106),(R Z5703 u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u63 Z2843 63),(R (R Z7251 u28 28) u92 92),(R u63 Z2843 63),(R u63 Z2843 63)⟩,Z3987⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4308,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1021 84) u92 92),(R Z5250 u109 109),(R (R u84 Z1021 84) u92 92),(R (R u84 Z1021 84) u92 92)⟩,⟨(R u57 Z2097 57),Z6092,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3302 126),(R (R Z7591 u28 28) u92 92),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4642 u109 109),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1213 84),(R Z5390 u109 109),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2452 u127 127),(R Z6476 u104 104),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3528,(R (R (R Z7765 u28 28) u92 92) u108 108),Z3528,Z3528⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),(R Z4809 u117 117),(R (R Z651 u93 93) u109 109),(R (R Z651 u93 93) u109 109)⟩,⟨(R (R Z1605 u93 93) u127 127),Z5620,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2664,(R (R Z6851 u31 31) u104 104),Z2664,Z2664⟩,Z3763⟩,⟨⟨(R u1 Z814 1),Z4963,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1814,(R Z5807 u117 117),Z1814,Z1814⟩,⟨Z2911,(R Z7302 u104 104),Z2911,Z2911⟩,Z4038⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4111,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),(R Z5025 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1865 u104 104) u108 108),Z5840,(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R u121 Z2961 121),(R Z7391 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z287,Z4450,Z287,Z287⟩,⟨Z1103,Z5293,Z1103,Z1103⟩,⟨Z2233,Z6248,Z2233,Z2233⟩,⟨Z3352,(R (R Z7658 u31 31) u52 52),Z3352,Z3352⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),(R Z4709 u117 117),(R u106 (R u74 Z482 74) 106),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u121 Z1276 121),Z5431,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u57 Z2512 57),(R (R Z6568 u28 28) u92 92),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3594,(R Z7806 u52 52),Z3594,Z3594⟩⟩,⟨⟨(R u7 Z720 7),Z4873,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5648 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u84 Z2711 84),(R Z6957 u52 52),(R u84 Z2711 84),(R u84 Z2711 84)⟩,Z3828⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4240 u117 117),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z917,Z5045,Z917,Z917⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),(R Z5869 u117 117),(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨(R u121 Z3047 121),Z7468,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4496,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5320,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2261,(R Z6332 u104 104),Z2261,Z2261⟩,⟨Z3390,(R (R (R Z7734 u28 28) u31 31) u92 92),Z3390,Z3390⟩⟩,⟨⟨Z538,Z4768,Z538,Z538⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5477 u117 117),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2599,Z6664,Z2599,Z2599⟩,⟨Z3645,(R (R Z7848 u52 52) u104 104),Z3645,Z3645⟩⟩,⟨⟨Z770,(R Z4894 u117 117),Z770,Z770⟩,⟨(R u106 Z1740 106),Z5688,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2826,(R Z7020 u52 52),Z2826,Z2826⟩,Z3868⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4290,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1000 84),Z5210,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u71 Z2019 71),Z6036,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3195 126),(R (R Z7525 u28 28) u92 92),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4614,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1191,Z5357,Z1191,Z1191⟩,⟨Z2402,(R (R Z6412 u28 28) u92 92),Z2402,Z2402⟩,⟨Z3498,(R (R Z7753 u28 28) u92 92),Z3498,Z3498⟩⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z4791 u109 109),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u126 Z1542 126),(R Z5499 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2644,(R (R Z6829 u28 28) u92 92),Z2644,Z2644⟩,Z3716⟩,⟨⟨Z799,Z4945,Z799,Z799⟩,⟨Z1773,(R Z5791 u109 109),Z1773,Z1773⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R (R Z7255 u28 28) u52 52) u92 92),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4004⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4338 u109 109),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u29 Z1038 29),(R Z5254 u117 117),(R u29 Z1038 29),(R u29 Z1038 29)⟩,⟨(R u121 Z2123 121),Z6184,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3306 126),(R (R (R Z7595 u28 28) u52 52) u92 92),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4650,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u84 Z1220 84),(R Z5394 u109 109),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u46 Z2456 46),Z6492,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3545,(R Z7769 u31 31),Z3545,Z3545⟩⟩,⟨⟨(R u46 Z661 46),(R Z4834 u117 117),(R u46 Z661 46),(R u46 Z661 46)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5625 u109 109),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2695,(R Z6859 u108 108),Z2695,Z2695⟩,Z3780⟩,⟨⟨(R u65 Z843 65),(R Z4983 u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,(R Z5818 u109 109),Z1818,Z1818⟩,⟨(R Z2928 u104 104),(R Z7334 u31 31),(R Z2928 u104 104),(R Z2928 u104 104)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4115,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,(R Z5031 u109 109),Z897,Z897⟩,⟨(R (R Z1869 u104 104) u108 108),Z5845,(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z3018,(R (R (R Z7444 u28 28) u31 31) u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u102 Z292 102),Z4464,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1119,(R Z5299 u117 117),Z1119,Z1119⟩,⟨(R Z2238 u108 108),Z6268,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3359,(R (R (R Z7688 u28 28) u31 31) u92 92),Z3359,Z3359⟩⟩,⟨⟨(R u106 (R u74 Z486 74) 106),Z4723,(R u106 (R u74 Z486 74) 106),(R u106 (R u74 Z486 74) 106)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5445,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2541 121),(R (R Z6584 u31 31) u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3614,(R (R Z7825 u52 52) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4879 u109 109) u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1692 65),Z5674,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6980 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3833⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4254,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),(R Z5051 u117 117),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u7 Z1981 7),Z5972,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3060 121),(R Z7477 u52 52),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4504,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1161 71),Z5324,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u46 Z2297 46),Z6352,(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3428,(R (R (R Z7738 u28 28) u31 31) u92 92),Z3428,Z3428⟩⟩,⟨⟨Z544,Z4775,Z544,Z544⟩,⟨Z1385,(R (R Z5484 u109 109) u117 117),Z1385,Z1385⟩,⟨(R Z2610 u122 122),(R (R Z6684 u52 52) u104 104),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3656⟩,⟨⟨Z777,Z4901,Z777,Z777⟩,⟨(R u106 Z1746 106),Z5693,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2831,(R Z7184 u108 108),Z2831,Z2831⟩,Z3882⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4295,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1008 84),(R Z5218 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2036,Z6052,Z2036,Z2036⟩,⟨(R u126 Z3203 126),Z7546,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4628 u109 109),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1203 u20 20),Z5361,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u63 Z2420 63),(R Z6432 u104 104),(R u63 Z2420 63),(R u63 Z2420 63)⟩,⟨Z3505,(R (R (R Z7757 u28 28) u52 52) u92 92),Z3505,Z3505⟩⟩,⟨⟨Z606,(R Z4795 u117 117),Z606,Z606⟩,⟨(R Z1547 u93 93),Z5592,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2649,(R (R Z6842 u28 28) u92 92),Z2649,Z2649⟩,Z3727⟩,⟨⟨Z804,Z4949,Z804,Z804⟩,⟨Z1788,Z5796,Z1788,Z1788⟩,⟨(R Z2876 u127 127),(R Z7268 u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4022⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4350,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5278,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2189,(R Z6200 u31 31),Z2189,Z2189⟩,⟨Z3319,(R Z7610 u52 52),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z424 65),Z4662,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1226 84),(R Z5399 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2463,Z6512,Z2463,Z2463⟩,⟨Z3563,(R Z7779 u31 31),Z3563,Z3563⟩⟩,⟨⟨Z680,(R Z4841 u109 109),Z680,Z680⟩,⟨Z1641,(R Z5629 u109 109),Z1641,Z1641⟩,⟨(R u84 Z2699 84),Z6873,(R u84 Z2699 84),(R u84 Z2699 84)⟩,Z3787⟩,⟨⟨(R u65 Z851 65),Z4988,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1823,(R Z5823 u109 109),Z1823,Z1823⟩,⟨(R u57 Z2941 57),Z7342,(R u57 Z2941 57),(R u57 Z2941 57)⟩,Z4071⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32457 ok32457)
