import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s29189 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 918828891043889196) (lf 90117) (lf 90117)) (node (lf 55528894341157) (lf 864785692898099244) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249052440094493458500) (lf 792714901499052040) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1693419988264583256) (lf 8191327230915257237530) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1155085) (lf 119852807929867) (lf 1155085) (lf 1155085)) (node (lf 8707709976289488486540) (lf 1117004865827602484) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14564352149) (lf 108863999754248) (lf 14564352149) (lf 14564352149)) (node (lf 3408153) (lf 999900283486847014) (lf 3408153) (lf 3408153))) (node (node (lf 14161207443) (lf 85768349859868) (lf 14161207443) (lf 14161207443)) (node (lf 16644571321) (lf 105560230395968) (lf 16644571321) (lf 16644571321)) (node (lf 122610177917086) (lf 7453205258689818394636) (lf 122610177917086) (lf 122610177917086)) (node (lf 3227975) (lf 8191246189211708604484) (lf 3227975) (lf 3227975))) (node (node (lf 88521223348365) (lf 5771804712) (lf 88521223348365) (lf 88521223348365)) (node (lf 15235375299) (lf 1117004865827766348) (lf 15235375299) (lf 15235375299)) (node (lf 136904835916005) (lf 7010456384819777716246) (lf 136904835916005) (lf 136904835916005)) (lf 3375481))) (node (node (node (lf 1204359) (lf 7113965579) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 9150503889449974857772) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1062963875027648652) (lf 891795194289242120) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1121531562716496056) (lf 127555698163744) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 7527046286980976582794) (lf 9060565088) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 12819243183) (lf 1117018059967332404) (lf 12819243183) (lf 12819243183)) (node (lf 53332287348809) (lf 1071964470836232200) (lf 53332287348809) (lf 53332287348809)) (node (lf 3227941) (lf 1071984265803972646) (lf 3227941) (lf 3227941))) (node (node (lf 5838725143) (lf 8043699236229295472668) (lf 5838725143) (lf 5838725143)) (node (lf 12953559197) (lf 981890278997311552) (lf 12953559197) (lf 12953559197)) (node (lf 1859683) (lf 1044949472155140108) (lf 1859683) (lf 1859683)) (node (lf 3211601) (lf 8781587036667273412678) (lf 3211601) (lf 3211601))) (node (node (lf 4228112407) (lf 5771952168) (lf 4228112407) (lf 4228112407)) (node (lf 56629748359235) (lf 125351439925334) (lf 56629748359235) (lf 56629748359235)) (node (lf 7449960551) (lf 1044925283570057238) (lf 7449960551) (lf 7449960551)) (lf 3359103))) (node (node (node (lf 2483200005) (lf 105562176553024) (lf 2483200005) (lf 2483200005)) (node (lf 1333088032240467976) (lf 9150611975841031946284) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13893198023) (lf 127554086502408) (lf 13893198023) (lf 13893198023)) (node (lf 3187075) (lf 1044926384021225508) (lf 3187075) (lf 3187075))) (node (node (lf 1695879) (lf 85766739132444) (lf 1695879) (lf 1695879)) (node (lf 3288670225) (lf 7114129462) (lf 3288670225) (lf 3288670225)) (node (lf 52232909905995) (lf 5534689831825006821388) (lf 52232909905995) (lf 52232909905995)) (node (lf 3391789) (lf 8191291214212866113584) (lf 3391789) (lf 3391789))) (node (node (lf 5972959241) (lf 85769021292572) (lf 5972959241) (lf 5972959241)) (node (lf 106115691389105) (lf 6443155528) (lf 106115691389105) (lf 106115691389105)) (node (lf 1603345245796859940) (lf 6125057704176870785044) (lf 1603345245796859940) (lf 1603345245796859940)) (node (lf 3375457) (lf 1071984268622544976) (lf 3375457) (lf 3375457))) (node (node (lf 53330676293661) (lf 126450683002920) (lf 53330676293661) (lf 53330676293661)) (node (lf 48933703852103) (lf 126450951569504) (lf 48933703852103) (lf 48933703852103)) (node (lf 24696717360) (lf 891813891356016662) (lf 24696717360) (lf 24696717360)) (lf 85766739034123))) (node (node (node (lf 1368199) (lf 9060483144) (lf 1368199) (lf 1368199)) (node (lf 1351106279510458380) (lf 1026926274868150324) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 114912791199888) (lf 936839987327189000) (lf 114912791199888) (lf 114912791199888)) (node (lf 3195149) (lf 7969930278730879074340) (lf 3195149) (lf 3195149))) (node (node (lf 10805715085) (lf 774704904928591900) (lf 10805715085) (lf 10805715085)) (node (lf 1387172460461703204) (lf 119853881704502) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 6241869901) (lf 8781316788803793485836) (lf 6241869901) (lf 6241869901)) (node (lf 3162431) (lf 127556637884486) (lf 3162431) (lf 3162431))) (node (node (lf 14698111123) (lf 1035922479140667432) (lf 14698111123) (lf 14698111123)) (node (lf 1597507) (lf 1117019159478976584) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219110) (lf 936849887495585812) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3359083)) (node (node (lf 6644097059) (lf 918828887084269612) (lf 6644097059) (lf 6644097059)) (node (lf 120410282221763) (lf 675616911396012040) (lf 120410282221763) (lf 120410282221763)) (node (lf 991349) (lf 8191291199919214952470) (lf 991349) (lf 991349)) (lf 9328721960)))) (node (node (node (node (lf 155659) (lf 1116987273641295883) (lf 155659) (lf 155659)) (node (lf 125905692565637) (lf 918828887084433452) (lf 125905692565637) (lf 125905692565637)) (node (lf 114912724082885) (lf 936830091722391560) (lf 114912724082885) (lf 114912724082885)) (node (lf 141303956300009) (lf 828752502127362080) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 81000833945388945089052676) (lf 126450683002891) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3288719403) (lf 126450683002932) (lf 3288719403) (lf 3288719403)) (node (lf 14497235092) (lf 122058139484168) (lf 14497235092) (lf 14497235092)) (node (lf 3162395) (lf 7674728331454972461094) (lf 3162395) (lf 3162395))) (node (node (lf 1220629) (lf 864776896133988380) (lf 1220629) (lf 1220629)) (node (lf 12819259547) (lf 918839883542921280) (lf 12819259547) (lf 12819259547)) (node (lf 53332690051153) (lf 828755799320117260) (lf 53332690051153) (lf 53332690051153)) (node (lf 3408201) (lf 7969930296323065118788) (lf 3408201) (lf 3408201))) (node (node (lf 846764701413228692) (lf 126450682740776) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 97926681079912863791333380) (lf 9150621000632472748108) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16644907238) (lf 7674566193072293806102) (lf 16644907238) (lf 16644907238)) (lf 3473785))) (node (node (node (lf 1335435) (lf 105557411676171) (lf 1335435) (lf 1335435)) (node (lf 88859811120685952352403462) (lf 1035922479141011500) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6376005711) (lf 999881586956746760) (lf 6376005711) (lf 6376005711)) (node (lf 2105581) (lf 7969885240535582031904) (lf 2105581) (lf 2105581))) (node (node (lf 385031) (lf 136348770959456) (lf 385031) (lf 385031)) (node (lf 16040452267) (lf 105557948629046) (lf 16040452267) (lf 16040452267)) (node (lf 5973401673) (lf 127556636950536) (lf 5973401673) (lf 5973401673)) (node (lf 3227943) (lf 999900284157935664) (lf 3227943) (lf 3227943))) (node (node (lf 86871553228934) (lf 918820093004709916) (lf 86871553228934) (lf 86871553228934)) (node (lf 4228309039) (lf 1026926275271098432) (lf 4228309039) (lf 4228309039)) (node (lf 7181459523) (lf 828744804740546580) (lf 7181459523) (lf 7181459523)) (node (lf 3408215) (lf 1044957172628963398) (lf 3408215) (lf 3408215))) (node (node (lf 10805829783) (lf 7114129448) (lf 10805829783) (lf 10805829783)) (node (lf 98530627489893313900199942) (lf 136347495776342) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909359) (lf 7969741119849947774998) (lf 909359) (lf 909359)) (lf 3473791))) (node (node (node (lf 11074117765) (lf 105562176667712) (lf 11074117765) (lf 11074117765)) (node (lf 90068884478223274941366282) (lf 4832280628) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 16040714439) (lf 101166075904008) (lf 16040714439) (lf 16040714439)) (node (lf 3318163) (lf 1044931881579446308) (lf 3318163) (lf 3318163))) (node (node (lf 7600842271574581133446) (lf 85768349745180) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106114751766673) (lf 112156629106742) (lf 106114751766673) (lf 106114751766673)) (node (lf 12765570287955625000986) (lf 6124985642184786214924) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3211569) (lf 972881985465417790) (lf 3211569) (lf 3211569))) (node (node (lf 1261056276323008520) (lf 1035913683316555804) (lf 1261056276323008520) (lf 1261056276323008520)) (node (lf 141300197744801) (lf 136347495612488) (lf 141300197744801) (lf 141300197744801)) (node (lf 130307766132901) (lf 7674584206371291693076) (lf 130307766132901) (lf 130307766132901)) (lf 3490145)) (node (node (lf 106113677910173) (lf 1026940568519524392) (lf 106113677910173) (lf 106113677910173)) (node (lf 44535120437257) (lf 1117018059967381604) (lf 44535120437257) (lf 44535120437257)) (node (lf 974899) (lf 127555698081814) (lf 974899) (lf 974899)) (lf 85770967449628))) (node (node (node (lf 4899086345) (lf 112159246434380) (lf 4899086345) (lf 4899086345)) (node (lf 130304007577771) (lf 5771952180) (lf 130304007577771) (lf 130304007577771)) (node (lf 14027423888) (lf 792726996127137800) (lf 14027423888) (lf 14027423888)) (node (lf 3326221) (lf 1071984265669754916) (lf 3326221) (lf 3326221))) (node (node (lf 14027071633) (lf 85766739230748) (lf 14027071633) (lf 14027071633)) (node (lf 34638307680279) (lf 7114326070) (lf 34638307680279) (lf 34638307680279)) (node (lf 6241755165) (lf 6493929530858903093260) (lf 6241755165) (lf 6241755165)) (node (lf 3350935) (lf 972891881070067792) (lf 3350935) (lf 3350935))) (node (node (lf 18143888236557) (lf 105557411659816) (lf 18143888236557) (lf 18143888236557)) (node (lf 5570617411) (lf 1026932871938097228) (lf 5570617411) (lf 5570617411)) (node (lf 135805726957799) (lf 7674728321559367811092) (lf 135805726957799) (lf 135805726957799)) (lf 3539307)) (node (node (lf 12013838499) (lf 864785690750533676) (lf 12013838499) (lf 12013838499)) (node (lf 981897982156300426) (lf 765688905285599240) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 991351) (lf 1044957169407737878) (lf 991351) (lf 991351)) (lf 9060401192)))) (node (node (node (node (lf 548883) (lf 4832264203) (lf 548883) (lf 548883)) (node (lf 125355399856260) (lf 1026915279751938092) (lf 125355399856260) (lf 125355399856260)) (node (lf 130305886871693) (lf 720658405899026440) (lf 130305886871693) (lf 130305886871693)) (node (lf 136905775325369) (lf 6494001599448057430048) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 112711552868493) (lf 119855827910746) (lf 112711552868493) (lf 112711552868493)) (node (lf 3154468903) (lf 1026940568519524404) (lf 3154468903) (lf 3154468903)) (node (lf 52232775721031) (lf 999903577189629960) (lf 52232775721031) (lf 52232775721031)) (node (lf 3375389) (lf 7969885243834116915238) (lf 3375389) (lf 3375389))) (node (node (lf 10182836931262867980292) (lf 9150449837458353291292) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 104466222563482) (lf 105559559422016) (lf 104466222563482) (lf 104466222563482)) (node (lf 53332689952801) (lf 8781442889593360089100) (lf 53332689952801) (lf 53332689952801)) (node (lf 3244363) (lf 1044953873959813188) (lf 3244363) (lf 3244363))) (node (node (lf 1302559) (lf 918839882200645672) (lf 1302559) (lf 1302559)) (node (lf 15369543875) (lf 1035947767908483158) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545429098538) (lf 6125057705276382412822) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3219847))) (node (node (node (lf 1597603) (lf 112155286749195) (lf 1597603) (lf 1597603)) (node (lf 126455045701766) (lf 8412697176895033917484) (lf 126455045701766) (lf 126455045701766)) (node (lf 7449731147) (lf 738678302235164680) (lf 7449731147) (lf 7449731147)) (node (lf 7449862207) (lf 7969930276531855818784) (lf 7449862207) (lf 7449862207))) (node (node (lf 1302673) (lf 1117019160754192486) (lf 1302673) (lf 1302673)) (node (lf 1450033) (lf 1035933474257109046) (lf 1450033) (lf 1450033)) (node (lf 8120967257) (lf 999913472794427400) (lf 8120967257) (lf 8120967257)) (node (lf 3408169) (lf 7674728336952530599984) (lf 3408169) (lf 3408169))) (node (node (lf 1543675913) (lf 1035913683047989276) (lf 1543675913) (lf 1543675913)) (node (lf 12953575583) (lf 112155958018120) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 8191029990041315360788) (lf 15369789603) (lf 15369789603)) (node (lf 3359067) (lf 1044949476315889738) (lf 3359067) (lf 3359067))) (node (node (lf 12819095707) (lf 112156629106728) (lf 12819095707) (lf 12819095707)) (node (lf 113263053914246) (lf 1117012562409160794) (lf 113263053914246) (lf 113263053914246)) (node (lf 16040706222) (lf 7674611229068567592982) (lf 16040706222) (lf 16040706222)) (lf 9060286475))) (node (node (node (lf 13221798021) (lf 105560230330379) (lf 13221798021) (lf 13221798021)) (node (lf 11745468587) (lf 6442893364) (lf 11745468587) (lf 11745468587)) (node (lf 5436465229) (lf 936838887815544840) (lf 5436465229) (lf 5436465229)) (node (lf 3514795) (lf 127555698196516) (lf 3514795) (lf 3514795))) (node (node (lf 3288473613) (lf 1116978477548240924) (lf 3288473613) (lf 3288473613)) (node (lf 864788446912544912) (lf 6443155510) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066907) (lf 7010429357724455305228) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424565) (lf 936856486981271620) (lf 3424565) (lf 3424565))) (node (node (lf 10404368998033136959498) (lf 94561624227880) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115288670369) (lf 1117012562409111624) (lf 106115288670369) (lf 106115288670369)) (node (lf 1062977070778040484) (lf 7674593213570546450452) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3391845)) (node (node (lf 105563922088092) (lf 7114326056) (lf 105563922088092) (lf 105563922088092)) (node (lf 1663051) (lf 936825696159399948) (lf 1663051) (lf 1663051)) (node (lf 13651122103079349665842) (lf 7674728322658879438870) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1116978477548142603))) (node (node (node (lf 106507) (lf 981896878281670732) (lf 106507) (lf 106507)) (node (lf 97318390243469) (lf 126450682888244) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839151123) (lf 855780690384781320) (lf 5839151123) (lf 5839151123)) (node (lf 3293455) (lf 7969786164642314584102) (lf 3293455) (lf 3293455))) (node (node (lf 1812111379) (lf 1026906483658752028) (lf 1812111379) (lf 1812111379)) (node (lf 65424633159703) (lf 1117019159478976566) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338139) (lf 6272586616372495335436) (lf 6510338139) (lf 6510338139)) (node (lf 3473729) (lf 999917876880851032) (lf 3473729) (lf 3473729))) (node (node (lf 10477894764999764770828) (lf 119852807651368) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13356277955) (lf 981896875395989580) (lf 13356277955) (lf 13356277955)) (node (lf 135805324288167) (lf 1044943975133790228) (lf 135805324288167) (lf 135805324288167)) (lf 3441009)) (node (node (lf 15235080355) (lf 94564442882092) (lf 15235080355) (lf 15235080355)) (node (lf 44535388921925) (lf 909804095508938760) (lf 44535388921925) (lf 44535388921925)) (node (lf 974951) (lf 882806692369694746) (lf 974951) (lf 974951)) (lf 9329000488)))) (node (node (node (node (lf 1138821) (lf 6442876939) (lf 1138821) (lf 1138821)) (node (lf 30239321546787) (lf 918828887755554860) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062963875027697860) (lf 792716001010696200) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 136904835801273) (lf 882806692772347936) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 112711552966797) (lf 119853881704459) (lf 112711552966797) (lf 112711552966797)) (node (lf 7449468967) (lf 126450683084852) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 936856480001851400) (lf 52232641372183) (lf 52232641372183)) (node (lf 3522845) (lf 1044949473899970598) (lf 3522845) (lf 3522845))) (node (node (lf 1237015) (lf 1026906483658915868) (lf 1237015) (lf 1237015)) (node (lf 1581245) (lf 1116998268757917760) (lf 1581245) (lf 1581245)) (node (lf 12986944728738600517664) (lf 7674728317161321299980) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3391821) (lf 8191264204709729747014) (lf 3391821) (lf 3391821))) (node (node (lf 6375612447) (lf 1026926274868150312) (lf 6375612447) (lf 6375612447)) (node (lf 15369543813) (lf 126450683084886) (lf 15369543813) (lf 15369543813)) (node (lf 15906676909) (lf 7231862349700968775702) (lf 15906676909) (lf 15906676909)) (lf 3441021))) (node (node (node (lf 4630585349) (lf 6442893323) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 1026915279752134700) (lf 22542605918217) (lf 22542605918217)) (node (lf 14027448523) (lf 891800691847462920) (lf 14027448523) (lf 14027448523)) (node (lf 210014103650366) (lf 828753601907441700) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 1433739) (lf 774704900767809564) (lf 1433739) (lf 1433739)) (node (lf 3288703017) (lf 119852807815222) (lf 3288703017) (lf 3288703017)) (node (lf 52233044189267) (lf 1071975465952673800) (lf 52233044189267) (lf 52233044189267)) (node (lf 3195179) (lf 7969885249331675054128) (lf 3195179) (lf 3195179))) (node (node (lf 5972877321) (lf 981870487788011548) (lf 5972877321) (lf 5972877321)) (node (lf 175926223028272) (lf 1035940071326974024) (lf 175926223028272) (lf 175926223028272)) (node (lf 55531981545509) (lf 7674566191972782178324) (lf 55531981545509) (lf 55531981545509)) (node (lf 3490139) (lf 1044953874765119568) (lf 3490139) (lf 3490139))) (node (node (lf 14966841503) (lf 1117004865827602472) (lf 14966841503) (lf 14966841503)) (node (lf 1035941177349128326) (lf 9150621008329054142554) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 24696963152) (lf 7674638250666331865110) (lf 24696963152) (lf 24696963152)) (lf 85764591550475))) (node (node (node (lf 188423) (lf 112155286896651) (lf 188423) (lf 188423)) (node (lf 26941055131685) (lf 105557948629044) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223433) (lf 101166210138120) (lf 6510223433) (lf 6510223433)) (node (lf 3211529) (lf 7674737337554715590692) (lf 3211529) (lf 3211529))) (node (node (lf 5435957257) (lf 7527046286976412385308) (lf 5435957257) (lf 5435957257)) (node (lf 3691421747) (lf 136347495612470) (lf 3691421747) (lf 3691421747)) (node (lf 122060489179290) (lf 7674512144379207122956) (lf 122060489179290) (lf 122060489179290)) (node (lf 3359031) (lf 909835988728627270) (lf 3359031) (lf 3359031))) (node (node (lf 10537361555) (lf 94563771711528) (lf 10537361555) (lf 10537361555)) (node (lf 9445602264933595545776) (lf 136347495694408) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1892455) (lf 7674638249566820237332) (lf 1892455) (lf 1892455)) (lf 3359079)) (node (node (lf 1335331) (lf 136347495776296) (lf 1335331) (lf 1335331)) (node (lf 99740291179273090748661770) (lf 1071953476190060592) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1859795) (lf 7969885235038023893014) (lf 1859795) (lf 1859795)) (lf 9060139048))) (node (node (node (lf 1155211) (lf 112157300195339) (lf 1155211) (lf 1155211)) (node (lf 130303739076749) (lf 981896874993221684) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 972874282441244680) (lf 1728659) (lf 1728659)) (node (lf 3211543) (lf 891813892429758502) (lf 3211543) (lf 3211543))) (node (node (lf 12013707411) (lf 85766739247132) (lf 12013707411) (lf 12013707411)) (node (lf 1573049) (lf 981890277923422272) (lf 1573049) (lf 1573049)) (node (lf 6376054863) (lf 8191048000041778364428) (lf 6376054863) (lf 6376054863)) (node (lf 3227973) (lf 130857454469230) (lf 3227973) (lf 3227973))) (node (node (lf 88521223397525) (lf 136347495333928) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624729795) (lf 9150566957436944203852) (lf 13624729795) (lf 13624729795)) (node (lf 8781695141208057757862) (lf 8191327227616722354196) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3359091)) (node (node (lf 1351717) (lf 864785691287486508) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 675621309442588680) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 1044942876024799258) (lf 7986798647) (lf 7986798647)) (lf 94561490010119))))) (node (node (node (node (node (lf 286725) (lf 94567060471852) (lf 286725) (lf 286725)) (node (lf 55528894275589) (lf 8412580083304722071596) (lf 55528894275589) (lf 55528894275589)) (node (lf 12249052440094493458444) (lf 101165002031112) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 206716307161204) (lf 8781650062872800903194) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 42334217707533) (lf 9060483158) (lf 42334217707533) (lf 42334217707533)) (node (lf 8707709974640019669132) (lf 119852807929908) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14161584277) (lf 111063023042568) (lf 14161584277) (lf 14161584277)) (node (lf 3424537) (lf 127555698212902) (lf 3424537) (lf 3424537))) (node (node (lf 12013756563) (lf 85769020948508) (lf 12013756563) (lf 12013756563)) (node (lf 12819341483) (lf 1116998268757803072) (lf 12819341483) (lf 12819341483)) (node (lf 14966964382) (lf 7674584201973245181964) (lf 14966964382) (lf 14966964382)) (node (lf 3260743) (lf 1044943978355015748) (lf 3260743) (lf 3260743))) (node (node (lf 103914654638229) (lf 119852807667752) (lf 103914654638229) (lf 103914654638229)) (node (lf 1613893) (lf 1026932872340865100) (lf 1613893) (lf 1613893)) (node (lf 136355080093924) (lf 8191048005539336503318) (lf 136355080093924) (lf 136355080093924)) (lf 3408249))) (node (node (node (lf 1335431) (lf 136347495333899) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 981879282807259180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 909809593067159560) (lf 1695823) (lf 1695823)) (node (lf 1153058409375531192) (lf 1071957877122252832) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 7527046286980775231620) (lf 7114326027) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 16040468655) (lf 126450951569460) (lf 16040468655) (lf 16040468655)) (node (lf 66526963769431) (lf 936857579513495560) (lf 66526963769431) (lf 66526963769431)) (node (lf 3309861) (lf 8191291210914331230250) (lf 3309861) (lf 3309861))) (node (node (lf 5838921751) (lf 918820092333621276) (lf 5838921751) (lf 5838921751)) (node (lf 12684992669) (lf 9150566950839874437184) (lf 12684992669) (lf 12684992669)) (node (lf 6913040483) (lf 8781650055176219508748) (lf 6913040483) (lf 6913040483)) (node (lf 3244369) (lf 8191327255104513048646) (lf 3244369) (lf 3244369))) (node (node (lf 6375596055) (lf 119852807815208) (lf 6375596055) (lf 6375596055)) (node (lf 56630151028807) (lf 1117018059967332438) (lf 56630151028807) (lf 56630151028807)) (node (lf 909419) (lf 6494001593950499291158) (lf 909419) (lf 909419)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 105557948629003) (lf 4630683653) (lf 4630683653)) (node (lf 1333091880732491784) (lf 9150620983040286703660) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 14966972619) (lf 747687700647411720) (lf 14966972619) (lf 14966972619)) (node (lf 3195139) (lf 828759099465662500) (lf 3195139) (lf 3195139))) (node (node (lf 1433759) (lf 918820090991149084) (lf 1433759) (lf 1433759)) (node (lf 4362477585) (lf 136347495497782) (lf 4362477585) (lf 4362477585)) (node (lf 52232909840411) (lf 5682263784414951669772) (lf 52232909840411) (lf 52232909840411)) (node (lf 3457325) (lf 8191327243009885143088) (lf 3457325) (lf 3457325))) (node (node (lf 1261056276323024916) (lf 1116978477548699676) (lf 1261056276323024916) (lf 1261056276323024916)) (node (lf 106115691389089) (lf 125351037157448) (lf 106115691389089) (lf 106115691389089)) (node (lf 128108474425541) (lf 6272631656766815633428) (lf 128108474425541) (lf 128108474425541)) (lf 3408225)) (node (node (lf 6509830161) (lf 7114244136) (lf 6509830161) (lf 6509830161)) (node (lf 44535120453641) (lf 1117019159478976608) (lf 44535120453641) (lf 44535120453641)) (node (lf 958563) (lf 936849887629803542) (lf 958563) (lf 958563)) (lf 918820090991050763))) (node (node (node (lf 1630343) (lf 125353386082376) (lf 1630343) (lf 1630343)) (node (lf 1351104630041640972) (lf 105560230330420) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912791199888) (lf 972868784883023880) (lf 114912791199888) (lf 114912791199888)) (node (lf 3244301) (lf 8191291207615796346916) (lf 3244301) (lf 3244301))) (node (node (lf 11879456909) (lf 9150359765465805717532) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461703188) (lf 1117012562409111606) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 6241869853) (lf 5682272791614206427148) (lf 6241869853) (lf 6241869853)) (node (lf 3244351) (lf 1071965575314260038) (lf 3244351) (lf 3244351))) (node (node (lf 8043492070650799079562) (lf 94565113888808) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4765294659) (lf 136347495776328) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012120989734) (lf 972878684514615316) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3391851)) (node (node (lf 3422904355) (lf 94563771777068) (lf 3422904355) (lf 3422904355)) (node (lf 120410416439491) (lf 720652908340805640) (lf 120410416439491) (lf 120410416439491)) (node (lf 958565) (lf 1044949472826228758) (lf 958565) (lf 958565)) (lf 112155286634503)))) (node (node (node (node (lf 286731) (lf 105557411659787) (lf 286731) (lf 286731)) (node (lf 94569074278532) (lf 94563771940908) (lf 94569074278532) (lf 94569074278532)) (node (lf 130306155323595) (lf 972858889278226440) (lf 130306155323595) (lf 130306155323595)) (node (lf 141303956299961) (lf 7969732118148251156512) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 81000834017446539126980612) (lf 126453166162006) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719399) (lf 7114244148) (lf 3288719399) (lf 3288719399)) (node (lf 118761350267028) (lf 15570763784) (lf 118761350267028) (lf 118761350267028)) (node (lf 3195163) (lf 7969876236634862157862) (lf 3195163) (lf 3195163))) (node (node (lf 3556941843) (lf 8043645193033766928412) (lf 3556941843) (lf 3556941843)) (node (lf 12819194011) (lf 918839884214009920) (lf 12819194011) (lf 12819194011)) (node (lf 53332690051105) (lf 7453250294686092181516) (lf 53332690051105) (lf 53332690051105)) (node (lf 3457353) (lf 8191291225207982391364) (lf 3457353) (lf 3457353))) (node (node (lf 846764701413228684) (lf 7113981992) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11953940561512599404548) (lf 1117004865827848268) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16644907236) (lf 7969714098252183502870) (lf 16644907236) (lf 16644907236)) (lf 3506553))) (node (node (node (lf 1597579) (lf 4832280583) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 94565114232876) (lf 127005338427555) (lf 127005338427555)) (node (lf 7449747535) (lf 127553415331848) (lf 7449747535) (lf 7449747535)) (node (lf 2105533) (lf 1044943975939096608) (lf 2105533) (lf 2105533))) (node (node (lf 81605370723245044590002182) (lf 125351439925259) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12819226791) (lf 918839882200645686) (lf 12819226791) (lf 12819226791)) (node (lf 8120901719) (lf 1071965570347876360) (lf 8120901719) (lf 8120901719)) (node (lf 3260711) (lf 127555698294832) (lf 3260711) (lf 3260711))) (node (node (lf 10134634630) (lf 9150503880653881835548) (lf 10134634630) (lf 10134634630)) (node (lf 4228309023) (lf 9150611986836148224064) (lf 4228309023) (lf 4228309023)) (node (lf 7181459491) (lf 7010438369321756573716) (lf 7181459491) (lf 7181459491)) (node (lf 3424599) (lf 8781650087062056714310) (lf 3424599) (lf 3424599))) (node (node (lf 12819112095) (lf 136347495497768) (lf 12819112095) (lf 12819112095)) (node (lf 98531217785703672605851654) (lf 1026940568519573594) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960551) (lf 8191102048734865047574) (lf 7449960551) (lf 7449960551)) (lf 3506559))) (node (node (node (lf 13221601413) (lf 105558888153099) (lf 13221601413) (lf 13221601413)) (node (lf 10994736874783114616842) (lf 112155286749236) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 16040845519) (lf 855774093314916360) (lf 16040845519) (lf 16040845519)) (node (lf 3350935) (lf 891813892295540772) (lf 3350935) (lf 3350935))) (node (node (lf 1187857) (lf 1026906483658653724) (lf 1187857) (lf 1187857)) (node (lf 864788446912544912) (lf 1026932871938015286) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 12765570287955624935450) (lf 6272559594774731063308) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3244337) (lf 127556101013566) (lf 3244337) (lf 3244337))) (node (node (lf 1269787) (lf 9150620974244193681436) (lf 1269787) (lf 1269787)) (node (lf 106115557171377) (lf 119853210615880) (lf 106115557171377) (lf 106115557171377)) (node (lf 128108474179749) (lf 7969732111551181389844) (lf 128108474179749) (lf 128108474179749)) (lf 3514795)) (node (node (lf 106113677893777) (lf 1117012562409111592) (lf 106113677893777) (lf 106113677893777)) (node (lf 48933166948361) (lf 1117019159479009382) (lf 48933166948361) (lf 48933166948361)) (node (lf 811091) (lf 1071957876451164182) (lf 811091) (lf 811091)) (lf 85768349646859))) (node (node (node (lf 4899282953) (lf 112155958018059) (lf 4899282953) (lf 4899282953)) (node (lf 95119232770189) (lf 119852807815220) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 972870983906312200) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 828755801064947750) (lf 3162383) (lf 3162383))) (node (node (lf 14027202705) (lf 918820090991247388) (lf 14027202705) (lf 14027202705)) (node (lf 30239992635415) (lf 136347495694390) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839366271999406604316) (lf 7453160222693544607756) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 3375425) (lf 999913478834339920) (lf 3375425) (lf 3375425))) (node (node (lf 15944730714125) (lf 4832264232) (lf 15944730714125) (lf 15944730714125)) (node (lf 6644359235) (lf 1035940071327055948) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777095) (lf 7674737328758622568468) (lf 131407277777095) (lf 131407277777095)) (lf 3285391)) (node (node (lf 15235063971) (lf 94562832269356) (lf 15235063971) (lf 15235063971)) (node (lf 981896882577490058) (lf 792710503452475400) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8121147495) (lf 8781650060673777647638) (lf 8121147495) (lf 8121147495)) (lf 9060483112)))) (node (node (node (node (lf 548899) (lf 112155286732811) (lf 548899) (lf 548899)) (node (lf 1026915284114751620) (lf 1035922479140896812) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130306155323589) (lf 738672804676943880) (lf 130306155323589) (lf 130306155323589)) (node (lf 141303956185305) (lf 828753601639006240) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 95118293049477) (lf 119853210615819) (lf 95118293049477) (lf 95118293049477)) (node (lf 4228243499) (lf 119853881704500) (lf 4228243499) (lf 4228243499)) (node (lf 52232775720983) (lf 127556100014088) (lf 52232775720983) (lf 52232775720983)) (node (lf 3440925) (lf 8191264187117543702566) (lf 3440925) (lf 3440925))) (node (node (lf 10537312403) (lf 918820090991411228) (lf 10537312403) (lf 10537312403)) (node (lf 104466222497946) (lf 1026926274868330560) (lf 104466222497946) (lf 104466222497946)) (node (lf 53332555735073) (lf 936849886958714892) (lf 53332555735073) (lf 53332555735073)) (node (lf 3260747) (lf 1044957172494745668) (lf 3260747) (lf 3260747))) (node (node (lf 2214846491) (lf 105558888153128) (lf 2214846491) (lf 2214846491)) (node (lf 15369609413) (lf 119853881704534) (lf 15369609413) (lf 15369609413)) (node (lf 1630363545428901930) (lf 6272631657866327261206) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3375485))) (node (node (node (lf 7158066364012550996100) (lf 9060401206) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 126455515504774) (lf 8486484153190006341676) (lf 126455515504774) (lf 126455515504774)) (node (lf 6375989319) (lf 747685501624123400) (lf 6375989319) (lf 6375989319)) (node (lf 210014640652382) (lf 1044949473497317408) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 1433745) (lf 136347495776263) (lf 1433745) (lf 1433745)) (node (lf 26941189365801) (lf 105560230330422) (lf 26941189365801) (lf 26941189365801)) (node (lf 8120901705) (lf 127557308121096) (lf 8120901705) (lf 8120901705)) (node (lf 3424553) (lf 7969876242132420296752) (lf 3424553) (lf 3424553))) (node (node (lf 5972877333) (lf 85769021210652) (lf 5972877333) (lf 5972877333)) (node (lf 105565935485086) (lf 981896874993221704) (lf 105565935485086) (lf 105565935485086)) (node (lf 15504007363) (lf 1044917586854330388) (lf 15504007363) (lf 15504007363)) (node (lf 3391835) (lf 8191327257303536304202) (lf 3391835) (lf 3391835))) (node (node (lf 14966579355) (lf 1026932871938015272) (lf 14966579355) (lf 14966579355)) (node (lf 1035941177349128326) (lf 1026940568922259546) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 131407076245678) (lf 7969759134248457289750) (lf 131407076245678) (lf 131407076245678)) (lf 112159246352395))) (node (node (node (lf 882795696851353733) (lf 1116998268757737483) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 11611234467) (lf 125351036895284) (lf 11611234467) (lf 11611234467)) (node (lf 53331750395977) (lf 972867685371379720) (lf 53331750395977) (lf 53331750395977)) (node (lf 3547567) (lf 7305793448880598712356) (lf 3547567) (lf 3547567))) (node (node (lf 5435957261) (lf 774704901304713244) (lf 5435957261) (lf 5435957261)) (node (lf 105564995960976) (lf 125351037157430) (lf 105564995960976) (lf 105564995960976)) (node (lf 122610245001371) (lf 7231790286609372577804) (lf 122610245001371) (lf 122610245001371)) (node (lf 3473717) (lf 972885284000301124) (lf 3473717) (lf 3473717))) (node (node (lf 87421711769747) (lf 864785690750451752) (lf 87421711769747) (lf 87421711769747)) (node (lf 141300197695665) (lf 125351037239368) (lf 141300197695665) (lf 141300197695665)) (node (lf 1044961022799544484) (lf 6494019607249497178132) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3424613)) (node (node (lf 864779649745649808) (lf 136347495694376) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 58829174317131) (lf 127552745021452) (lf 58829174317131) (lf 58829174317131)) (node (lf 2023651) (lf 7969876227838769135638) (lf 2023651) (lf 2023651)) (lf 94560953106443))) (node (node (node (lf 221195) (lf 112159246516300) (lf 221195) (lf 221195)) (node (lf 130304007577765) (lf 7114129460) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107586579) (lf 882802288551657480) (lf 6107586579) (lf 6107586579)) (node (lf 3326223) (lf 1044931881713664038) (lf 3326223) (lf 3326223))) (node (node (lf 1812127763) (lf 85769020932124) (lf 1812127763) (lf 1812127763)) (node (lf 11437512784544503578662) (lf 136347495776310) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510338135) (lf 828747003226963980) (lf 6510338135) (lf 6510338135)) (node (lf 3506497) (lf 127557845844056) (lf 3506497) (lf 3506497))) (node (node (lf 10478164982626875818004) (lf 6442876968) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13624713411) (lf 8412697194487219961932) (lf 13624713411) (lf 13624713411)) (node (lf 128108608413863) (lf 7674755343157132083220) (lf 128108608413863) (lf 128108608413863)) (lf 3457393)) (node (node (lf 12013887651) (lf 1026915279751790636) (lf 12013887651) (lf 12013887651)) (node (lf 51132727140427) (lf 936825693675814920) (lf 51132727140427) (lf 51132727140427)) (node (lf 974935) (lf 891813891624452122) (lf 974935) (lf 974935)) (lf 136347495235591)))) (node (node (node (node (lf 1204357) (lf 9328918580) (lf 1204357) (lf 1204357)) (node (lf 56627600613411) (lf 8043699245025388494892) (lf 56627600613411) (lf 56627600613411)) (node (lf 936861435992506508) (lf 101165136265224) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1153058410315186392) (lf 891813892027105312) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 6346382602072256233604) (lf 1117012562409111563) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 7449600047) (lf 7114326068) (lf 7449600047) (lf 7449600047)) (node (lf 103367511432038939215151126) (lf 972885277557686280) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3277089) (lf 8781587019075087368230) (lf 3277089) (lf 3277089))) (node (node (lf 3691175955) (lf 1035913683047874588) (lf 3691175955) (lf 3691175955)) (node (lf 1548461) (lf 981890278326222912) (lf 1548461) (lf 1548461)) (node (lf 12986944728738600452128) (lf 7969885229540465754124) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3457357) (lf 7969930297422576746566) (lf 3457357) (lf 3457357))) (node (node (lf 2080595991) (lf 105560230330408) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878448541828) (lf 7114326102) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906480301) (lf 7674584207470803320854) (lf 15906480301) (lf 15906480301)) (lf 3473789))) (node (node (node (lf 1409392645) (lf 7113981963) (lf 1409392645) (lf 1409392645)) (node (lf 26940786663433) (lf 1035922479141093420) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027448519) (lf 936836688792256520) (lf 14027448519) (lf 14027448519)) (node (lf 17249018049) (lf 7305658340891777351716) (lf 17249018049) (lf 17249018049))) (node (node (lf 1695883) (lf 85765396955164) (lf 1695883) (lf 1695883)) (node (lf 4362477613) (lf 6443040822) (lf 4362477613) (lf 4362477613)) (node (lf 52233044189259) (lf 127558247759880) (lf 52233044189259) (lf 52233044189259)) (node (lf 3260715) (lf 8191246178216592326704) (lf 3260715) (lf 3260715))) (node (node (lf 2214764553) (lf 9150566931048665137180) (lf 2214764553) (lf 2214764553)) (node (lf 175926223028256) (lf 112157300195400) (lf 175926223028256) (lf 175926223028256)) (node (lf 1603345245797105732) (lf 7969714097152671875092) (lf 1603345245797105732) (lf 1603345245797105732)) (node (lf 3539291) (lf 8781623070961850581072) (lf 3539291) (lf 3539291))) (node (node (lf 1318945) (lf 119852807929896) (lf 1318945) (lf 1318945)) (node (lf 44535120453701) (lf 1117012562409242714) (lf 44535120453701) (lf 44535120453701)) (node (lf 24696963120) (lf 7969786155846221561878) (lf 24696963120) (lf 24696963120)) (lf 774704900767711243))) (node (node (node (lf 319495) (lf 5771952135) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 105558888153140) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750363153) (lf 855775192826560520) (lf 53331750363153) (lf 53331750363153)) (node (lf 3227913) (lf 7969885242734605287460) (lf 3227913) (lf 3227913))) (node (node (lf 3288604689) (lf 8043555121041219354652) (lf 3288604689) (lf 3288604689)) (node (lf 1466531) (lf 119853210615862) (lf 1466531) (lf 1466531)) (node (lf 120410617757850) (lf 7969660049559096819724) (lf 120410617757850) (lf 120410617757850)) (node (lf 3408183) (lf 936857586492899398) (lf 3408183) (lf 3408183))) (node (node (lf 120407060603027) (lf 981879282806915112) (lf 120407060603027) (lf 120407060603027)) (node (lf 9445602264933595545760) (lf 125351439925320) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 56631493189671) (lf 7969786154746709934100) (lf 56631493189671) (lf 56631493189671)) (lf 3408231)) (node (node (lf 2617548835) (lf 94561624293420) (lf 2617548835) (lf 2617548835)) (node (lf 99740291233317385788735498) (lf 127557308424272) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1859763) (lf 1044943975268007958) (lf 1859763) (lf 1859763)) (lf 3624206347))) (node (node (node (lf 1269899) (lf 1117004865827602443) (lf 1269899) (lf 1269899)) (node (lf 6936768500368374268044) (lf 112156629106740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698569923) (lf 127555160375304) (lf 14698569923) (lf 14698569923)) (node (lf 3227927) (lf 909828290939273254) (lf 3227927) (lf 3227927))) (node (node (lf 14161191059) (lf 918820090991263772) (lf 14161191059) (lf 14161191059)) (node (lf 16644571321) (lf 105559559307328) (lf 16644571321) (lf 16644571321)) (node (lf 14967062734) (lf 8781343810401557757964) (lf 14967062734) (lf 14967062734)) (node (lf 3342661) (lf 8781587032269226901566) (lf 3342661) (lf 3342661))) (node (node (lf 88521223397517) (lf 105557411676200) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161600707) (lf 1026932871938179148) (lf 14161600707) (lf 14161600707)) (node (lf 9076843046387410583718) (lf 8781650059574266019860) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3391859)) (node (node (lf 29140078370853) (lf 7527136367765052981292) (lf 29140078370853) (lf 29140078370853)) (node (lf 51132727140421) (lf 720657306387382280) (lf 51132727140421) (lf 51132727140421)) (node (lf 7986667575) (lf 8781559990880253329434) (lf 7986667575) (lf 7986667575)) (lf 94561490010123))))) (node (node (node (node (node (lf 548869) (lf 94564442800139) (lf 548869) (lf 548869)) (node (lf 88255274378863047984037892) (lf 864785693569187884) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12249052438445024641036) (lf 855765297221763080) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1693419988264583256) (lf 6125057710773940551712) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 42334217805837) (lf 6443155467) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 6443155508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14564237461) (lf 114361557975048) (lf 14564237461) (lf 14564237461)) (node (lf 3490073) (lf 1071957877524906022) (lf 3490073) (lf 3490073))) (node (node (lf 14161240211) (lf 1116978477548355612) (lf 14161240211) (lf 14161240211)) (node (lf 12684976283) (lf 918839882871832640) (lf 12684976283) (lf 12684976283)) (node (lf 122610177917086) (lf 828753600296828940) (lf 122610177917086) (lf 122610177917086)) (node (lf 3293511) (lf 8781541999571487998020) (lf 3293511) (lf 3293511))) (node (node (lf 103914654638221) (lf 6442893352) (lf 103914654638221) (lf 103914654638221)) (node (lf 55530505183301) (lf 9150611993433217990732) (lf 55530505183301) (lf 55530505183301)) (node (lf 136355080093924) (lf 6051252714582900473878) (lf 136355080093924) (lf 136355080093924)) (lf 3424633))) (node (node (node (lf 1597575) (lf 136348770959412) (lf 1597575) (lf 1597575)) (node (lf 88859811120682653817520134) (lf 94564443144236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436465227) (lf 936831191234035720) (lf 5436465227) (lf 5436465227)) (node (lf 958557) (lf 7674728328156437577760) (lf 958557) (lf 958557))) (node (node (lf 253969) (lf 136348502524000) (lf 253969) (lf 253969)) (node (lf 11745452199) (lf 1117019159478976564) (lf 11745452199) (lf 11745452199)) (node (lf 6510288983) (lf 972886377069330440) (lf 6510288983) (lf 6510288983)) (node (lf 3162407) (lf 891813893100847152) (lf 3162407) (lf 3162407))) (node (node (lf 84023517546408279781031942) (lf 8412634117704157593628) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1564735) (lf 1035933474257371200) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 5903633724897170210836) (lf 7181475939) (lf 7181475939)) (node (lf 3342673) (lf 1044953874094030918) (lf 3342673) (lf 3342673))) (node (node (lf 6375858207) (lf 6443040808) (lf 6375858207) (lf 6375858207)) (node (lf 56630687899719) (lf 126450951569494) (lf 56630687899719) (lf 56630687899719)) (node (lf 909415) (lf 828753600967917590) (lf 909415) (lf 909415)) (lf 3408255))) (node (node (node (lf 4630814725) (lf 105562444988480) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 1116987273641803820) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 765702099425329160) (lf 16040714443) (lf 16040714443)) (node (lf 3227907) (lf 7305703376888051138596) (lf 3227907) (lf 3227907))) (node (node (lf 1695903) (lf 85767678656540) (lf 1695903) (lf 1695903)) (node (lf 91880723694654925561987088) (lf 112155958018102) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 50033349713947) (lf 5903624713299868942348) (lf 50033349713947) (lf 50033349713947)) (node (lf 3522861) (lf 1071984266475061296) (lf 3522861) (lf 3522861))) (node (node (lf 1261056275651919880) (lf 1026906484061798428) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115691323553) (lf 126450683002952) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108474425509) (lf 6493992585651732906004) (lf 128108474425509) (lf 128108474425509)) (lf 3440993)) (node (node (lf 6510092321) (lf 136347495612456) (lf 6510092321) (lf 6510092321)) (node (lf 48933166964745) (lf 136347495776352) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 972878684648833046) (lf 974947) (lf 974947)) (lf 85767678558219))) (node (node (node (lf 2751537157) (lf 126452897726536) (lf 2751537157) (lf 2751537157)) (node (lf 1351106279510409228) (lf 1116998268757737524) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 114912791199888) (lf 999890383049900040) (lf 114912791199888) (lf 114912791199888)) (node (lf 3260685) (lf 1044949473765752868) (lf 3260685) (lf 3260685))) (node (node (lf 14026940557) (lf 85765531271196) (lf 14026940557) (lf 14026940557)) (node (lf 11363716796102272647188) (lf 125351037239350) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 6510321741) (lf 6051207673089068548108) (lf 6510321741) (lf 6510321741)) (node (lf 3277119) (lf 936859785516154954) (lf 3277119) (lf 3277119))) (node (node (lf 1286173) (lf 1116987273641295912) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 981896874993303628) (lf 5033730115) (lf 5033730115)) (node (lf 128108608643271) (lf 999900282278887444) (lf 128108608643271) (lf 128108608643271)) (lf 3441003)) (node (node (lf 11208532131) (lf 94564442865708) (lf 11208532131) (lf 11208532131)) (node (lf 8043708269824413548682) (lf 738667307118723080) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 958517) (lf 8781587010278994346006) (lf 958517) (lf 958517)) (lf 112159246352424)))) (node (node (node (node (lf 548875) (lf 4832264199) (lf 548875) (lf 548875)) (node (lf 125355869642914) (lf 981879282807144492) (lf 125355869642914) (lf 125355869642914)) (node (lf 130305886871749) (lf 127553281097736) (lf 130305886871749) (lf 130305886871749)) (node (lf 136905775456473) (lf 8191093047033168429088) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 95118293082253) (lf 7114244107) (lf 95118293082253) (lf 95118293082253)) (node (lf 4228259887) (lf 136347495612468) (lf 4228259887) (lf 4228259887)) (node (lf 14094467220) (lf 130854232637448) (lf 14094467220) (lf 14094467220)) (node (lf 3244315) (lf 8191237165519779430438) (lf 3244315) (lf 3244315))) (node (node (lf 3557007381) (lf 8486367050803601473564) (lf 3557007381) (lf 3557007381)) (node (lf 12013887643) (lf 9150503900445091135552) (lf 12013887643) (lf 12013887643)) (node (lf 53332690018385) (lf 7969759128750899150860) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162443) (lf 1044949475913236548) (lf 3162443) (lf 3162443))) (node (node (lf 846763051944411276) (lf 136347495350312) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 13758931139) (lf 119853210615894) (lf 13758931139) (lf 13758931139)) (node (lf 61030076604459) (lf 8191075027137100775446) (lf 61030076604459) (lf 61030076604459)) (lf 3539321))) (node (node (node (lf 1335443) (lf 9060286518) (lf 1335443) (lf 1335443)) (node (lf 95668720124038) (lf 1116987273641639980) (lf 95668720124038) (lf 95668720124038)) (node (lf 5302214727) (lf 101165404733448) (lf 5302214727) (lf 5302214727)) (node (lf 1941693) (lf 7969903254934091546656) (lf 1941693) (lf 1941693))) (node (node (lf 1187979) (lf 1117018059967332363) (lf 1187979) (lf 1187979)) (node (lf 16040452263) (lf 981890277923356726) (lf 16040452263) (lf 16040452263)) (node (lf 66526963769417) (lf 127556905418760) (lf 66526963769417) (lf 66526963769417)) (node (lf 3309863) (lf 1071957878195994672) (lf 3309863) (lf 3309863))) (node (node (lf 10604437638) (lf 981870486714236956) (lf 10604437638) (lf 10604437638)) (node (lf 11732417495893667069982) (lf 9150620994035402981440) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15504023779) (lf 7674521155976508391444) (lf 15504023779) (lf 15504023779)) (node (lf 3490135) (lf 1071984267951456326) (lf 3490135) (lf 3490135))) (node (node (lf 14966595743) (lf 112155958018088) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768226848774) (lf 1035947767908532314) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040902862) (lf 1044926383081701398) (lf 16040902862) (lf 16040902862)) (lf 3539327))) (node (node (node (lf 11074183301) (lf 981890277923356683) (lf 11074183301) (lf 11074183301)) (node (lf 10994736874783047434250) (lf 5771804724) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8781650092566125297862) (lf 882795691481792520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3449251) (lf 936849888569327652) (lf 3449251) (lf 3449251))) (node (node (lf 1140957193) (lf 1035913683047612444) (lf 1140957193) (lf 1140957193)) (node (lf 105564995961004) (lf 1117004865827602486) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765561280206010400794) (lf 6493920523659648335884) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3375413) (lf 891820490707484740) (lf 3375413) (lf 3375413))) (node (node (lf 10404098780955983101962) (lf 1116978477548781596) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 106115557171361) (lf 1026940568519524424) (lf 106115557171361) (lf 106115557171361)) (node (lf 130307497435301) (lf 6494001592850987663380) (lf 130307497435301) (lf 130307497435301)) (lf 3539297)) (node (node (lf 864779649745649808) (lf 125351037239336) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 48933703852041) (lf 82471224000520) (lf 48933703852041) (lf 48933703852041)) (node (lf 811059) (lf 7969849206241004863510) (lf 811059) (lf 811059)) (lf 1026906483658555403))) (node (node (node (lf 79791760605864921497911300) (lf 981896878013235276) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 103915460059277) (lf 6443040820) (lf 103915460059277) (lf 103915460059277)) (node (lf 6107619411) (lf 127554757672968) (lf 6107619411) (lf 6107619411)) (node (lf 3211535) (lf 828759099599880230) (lf 3211535) (lf 3211535))) (node (node (lf 1204243) (lf 981870486713958428) (lf 1204243) (lf 1204243)) (node (lf 34638307581975) (lf 125351439925302) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 7674521151578461880332) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 127557308973136) (lf 3408193) (lf 3408193))) (node (node (lf 18143888187405) (lf 112155286732840) (lf 18143888187405) (lf 18143888187405)) (node (lf 5570650179) (lf 112157300277324) (lf 5570650179) (lf 5570650179)) (node (lf 131407277777063) (lf 7969885233938512265236) (lf 131407277777063) (lf 131407277777063)) (lf 3375473)) (node (node (lf 11476983971) (lf 94563771793452) (lf 11476983971) (lf 11476983971)) (node (lf 981897982089117834) (lf 101164465094664) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8121147479) (lf 828750302701420570) (lf 8121147479) (lf 8121147479)) (lf 6442778635)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060401204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125355869642884) (lf 94565114118188) (lf 125355869642884) (lf 125355869642884)) (node (lf 114912724033677) (lf 747680004065902600) (lf 114912724033677) (lf 114912724033677)) (node (lf 141303956185273) (lf 1044926383752790048) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 112710479093893) (lf 119856096346202) (lf 112710479093893) (lf 112710479093893)) (node (lf 7449468971) (lf 1117012562409111604) (lf 7449468971) (lf 7449468971)) (node (lf 48934106488855) (lf 891820483057057800) (lf 48934106488855) (lf 48934106488855)) (node (lf 3473693) (lf 7969930279830390702118) (lf 3473693) (lf 3473693))) (node (node (lf 10537312389) (lf 85767678918684) (lf 10537312389) (lf 10537312389)) (node (lf 103366039781530) (lf 1035933474257289280) (lf 103366039781530) (lf 103366039781530)) (node (lf 53332287299617) (lf 972878683977744396) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342667) (lf 1071984267817238596) (lf 3342667) (lf 3342667))) (node (node (lf 2214846487) (lf 981890277923356712) (lf 2214846487) (lf 2214846487)) (node (lf 13758931077) (lf 1117012562409111638) (lf 13758931077) (lf 13758931077)) (node (lf 1630361895557480490) (lf 6493992586751244533782) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3391869))) (node (node (node (lf 872488965) (lf 119852807667723) (lf 872488965) (lf 872488965)) (node (lf 1035923583015338118) (lf 981879283881033772) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731143) (lf 792721498568917000) (lf 7449731143) (lf 7449731143)) (node (lf 210014640652350) (lf 8191327234213792120864) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 1695889) (lf 136347495776267) (lf 1695889) (lf 1695889)) (node (lf 3288719401) (lf 112155286896694) (lf 3288719401) (lf 3288719401)) (node (lf 2031833) (lf 999917870841004040) (lf 2031833) (lf 2031833)) (node (lf 3457321) (lf 8191237171017337569328) (lf 3457321) (lf 3457321))) (node (node (lf 2214780937) (lf 981870487116922908) (lf 2214780937) (lf 2214780937)) (node (lf 1581121) (lf 112156629106760) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 828747003763834900) (lf 15504007331) (lf 15504007331)) (node (lf 3440987) (lf 8781650089261079969866) (lf 3440987) (lf 3440987))) (node (node (lf 12819095703) (lf 1035940071326973992) (lf 12819095703) (lf 12819095703)) (node (lf 126457193447558) (lf 9150612001129799385178) (lf 126457193447558) (lf 126457193447558)) (node (lf 131407076245678) (lf 828759098526138390) (lf 131407076245678) (lf 131407076245678)) (lf 9060401163))) (node (node (node (lf 1105927) (lf 112155286896647) (lf 1105927) (lf 1105927)) (node (lf 783720904639398026) (lf 7113982004) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448841) (lf 999889283538255880) (lf 5436448841) (lf 5436448841)) (node (lf 3383707) (lf 7674728330355460833316) (lf 3383707) (lf 3383707))) (node (node (lf 2214731785) (lf 7084324429206577840156) (lf 2214731785) (lf 2214731785)) (node (lf 105564995944592) (lf 126450683002934) (lf 105564995944592) (lf 105564995944592)) (node (lf 122060489244874) (lf 7305577262904345001996) (lf 122060489244874) (lf 122060489244874)) (node (lf 3506485) (lf 999906881764573252) (lf 3506485) (lf 3506485))) (node (node (lf 10671595675) (lf 94562832187432) (lf 10671595675) (lf 10671595675)) (node (lf 141300197695649) (lf 126450683084872) (lf 141300197695649) (lf 141300197695649)) (node (lf 1062975421309026468) (lf 7969759133148945661972) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3457381)) (node (node (lf 105563922088080) (lf 1117018059967332392) (lf 105563922088080) (lf 105563922088080)) (node (lf 58829979623499) (lf 936830094205911060) (lf 58829979623499) (lf 58829979623499)) (node (lf 2023635) (lf 1044942875756363798) (lf 2023635) (lf 2023635)) (lf 3489988619))) (node (node (node (lf 352267) (lf 112156629106699) (lf 352267) (lf 352267)) (node (lf 130304007577741) (lf 136347495497780) (lf 130304007577741) (lf 130304007577741)) (node (lf 1794259) (lf 891809487940616200) (lf 1794259) (lf 1794259)) (node (lf 3178773) (lf 855785095410728998) (lf 3178773) (lf 3178773))) (node (node (lf 10134659219) (lf 1116978477548339228) (lf 10134659219) (lf 10134659219)) (node (lf 11437512784544503578646) (lf 918839882200711232) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 53332690001951) (lf 7010456379322219577356) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522881) (lf 1071975470918910040) (lf 3522881) (lf 3522881))) (node (node (lf 10478164982626875817996) (lf 125351036878888) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 14161584323) (lf 8486484170782192386124) (lf 14161584323) (lf 14161584323)) (node (lf 9076870068535266394310) (lf 7969930269934786052116) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3482023)) (node (node (lf 15235113123) (lf 94565113970732) (lf 15235113123) (lf 15235113123)) (node (lf 44535388921869) (lf 999876089398525960) (lf 44535388921869) (lf 44535388921869)) (node (lf 974903) (lf 936849887898239002) (lf 974903) (lf 974903)) (lf 136348502523944)))) (node (node (node (node (lf 1335429) (lf 125351036878859) (lf 1335429) (lf 1335429)) (node (lf 56628540153895) (lf 918828888426643500) (lf 56628540153895) (lf 56628540153895)) (node (lf 1062963875027697804) (lf 855766396733407240) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1153058410315186360) (lf 936849888300892192) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 7526974222789667537028) (lf 126452897726560) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11879702699) (lf 136347495694388) (lf 11879702699) (lf 11879702699)) (node (lf 103367511432038939215052822) (lf 999906875724562440) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3178789) (lf 8191327237512327004198) (lf 3178789) (lf 3178789))) (node (node (lf 5838659603) (lf 85769021095964) (lf 5838659603) (lf 5838659603)) (node (lf 1548445) (lf 8412697187890150195264) (lf 1548445) (lf 1548445)) (node (lf 12986944728738332016672) (lf 8191264172823892541452) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3490125) (lf 8191291226307494019142) (lf 3490125) (lf 3490125))) (node (node (lf 4228112411) (lf 1116998268757737512) (lf 4228112411) (lf 4228112411)) (node (lf 1630279) (lf 136347495694422) (lf 1630279) (lf 1630279)) (node (lf 130307430383788) (lf 7969732112650693017622) (lf 130307430383788) (lf 130307430383788)) (lf 3506557))) (node (node (node (lf 2483134469) (lf 136347495350283) (lf 2483134469) (lf 2483134469)) (node (lf 26940786647049) (lf 94565114314796) (lf 26940786647049) (lf 26940786647049)) (node (lf 14966989007) (lf 972865486348091400) (lf 14966989007) (lf 14966989007)) (node (lf 17249009856) (lf 7674593222366639472676) (lf 17249009856) (lf 17249009856))) (node (node (lf 1302663) (lf 85765531172892) (lf 1302663) (lf 1302663)) (node (lf 3288702993) (lf 125351037042742) (lf 3288702993) (lf 3288702993)) (node (lf 52233044189211) (lf 1071978764487606280) (lf 52233044189211) (lf 52233044189211)) (node (lf 3309867) (lf 8191264192615101841456) (lf 3309867) (lf 3309867))) (node (node (lf 5972959253) (lf 1026906483659112476) (lf 5972959253) (lf 5972959253)) (node (lf 175926222913568) (lf 1117004865827602504) (lf 175926222913568) (lf 175926222913568)) (node (lf 1603345245797105700) (lf 8191075026037589147668) (lf 1603345245797105700) (lf 1603345245797105700)) (node (lf 3277149) (lf 1044957173300052048) (lf 3277149) (lf 3277149))) (node (node (lf 4362346525) (lf 6443155496) (lf 4362346525) (lf 4362346525)) (node (lf 48933166964805) (lf 125351439925344) (lf 48933166964805) (lf 48933166964805)) (node (lf 202317522141232) (lf 8191147084731138834454) (lf 202317522141232) (lf 202317522141232)) (lf 864776894657298443))) (node (node (node (lf 581639) (lf 9060401224) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 981890277923356724) (lf 24741897609229) (lf 24741897609229)) (node (lf 101553310987325458780586000) (lf 882796790993436680) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3326217) (lf 1044943976207532068) (lf 3326217) (lf 3326217))) (node (node (lf 5436088337) (lf 774704904257503260) (lf 5436088337) (lf 5436088337)) (node (lf 1466515) (lf 1026940568519524406) (lf 1466515) (lf 1466515)) (node (lf 999919527894007962) (lf 8191020978444014092300) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3424567) (lf 972886383511928902) (lf 3424567) (lf 3424567))) (node (node (lf 14698127515) (lf 94564442800168) (lf 14698127515) (lf 14698127515)) (node (lf 9445602264933595480224) (lf 1117018059967332424) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808136231) (lf 1044931880505704468) (lf 61029808136231) (lf 61029808136231)) (lf 3424615)) (node (node (lf 2885984291) (lf 864785690750517292) (lf 2885984291) (lf 2885984291)) (node (lf 113813212455107) (lf 1071971068376105040) (lf 113813212455107) (lf 113813212455107)) (node (lf 1728691) (lf 7674755344256643710998) (lf 1728691) (lf 1728691)) (lf 105557411561483))) (node (node (node (lf 1400971) (lf 1117004867103031372) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488486564) (lf 1026932871938015284) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14698569875) (lf 104465953177608) (lf 14698569875) (lf 14698569875)) (node (lf 3277079) (lf 936849888703545382) (lf 3277079) (lf 3277079))) (node (node (lf 10403111059) (lf 85767678771228) (lf 10403111059) (lf 10403111059)) (node (lf 2031801) (lf 1026926274868215872) (lf 2031801) (lf 2031801)) (node (lf 122610177917086) (lf 6272613637970259607564) (lf 122610177917086) (lf 122610177917086)) (node (lf 3162439) (lf 7674737355146901635140) (lf 3162439) (lf 3162439))) (node (node (lf 86322065875085) (lf 4832280616) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235342531) (lf 1035940071327137868) (lf 15235342531) (lf 15235342531)) (node (lf 9076870068535266164902) (lf 1071984264596013076) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3424627)) (node (node (lf 55528357437477) (lf 864785692227010604) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388872717) (lf 738671705165299720) (lf 44535388872717) (lf 44535388872717)) (node (lf 16712130791) (lf 7969930273233320935450) (lf 16712130791) (lf 16712130791)) (lf 864785690750451723))))) (node (node (node (node (node (lf 548871) (lf 94565113888779) (lf 548871) (lf 548871)) (node (lf 125905692565667) (lf 9150449846254446313516) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249052440094493409292) (lf 891794094777597960) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 206716307144792) (lf 6493992592248802672672) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 80999653353768227677749252) (lf 126452897726550) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 125351037157428) (lf 1433647) (lf 1433647)) (node (lf 14497235140) (lf 118759604551688) (lf 14497235140) (lf 14497235140)) (node (lf 3522841) (lf 7305793449980110340134) (lf 3522841) (lf 3522841))) (node (node (lf 7748434236364146507923) (lf 864776895194464284) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259563) (lf 8043699256020504772672) (lf 12819259563) (lf 12819259563)) (node (lf 53332690051161) (lf 8191102043237306908684) (lf 53332690051161) (lf 53332690051161)) (node (lf 3342663) (lf 1044946177378304068) (lf 3342663) (lf 3342663))) (node (node (lf 720662262378037388) (lf 125351036895272) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953832472922519257092) (lf 1035940071595622476) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15638249700) (lf 828750302432985110) (lf 15638249700) (lf 15638249700)) (lf 3449251))) (node (node (node (lf 1204363) (lf 105557411676167) (lf 1204363) (lf 1204363)) (node (lf 88859811120685952419553286) (lf 1026915279752052780) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5436465223) (lf 972859988789870600) (lf 5436465223) (lf 5436465223)) (node (lf 25502318684) (lf 1044942876427452448) (lf 25502318684) (lf 25502318684))) (node (node (lf 385035) (lf 136347495694347) (lf 385035) (lf 385035)) (node (lf 12819226795) (lf 136347495776308) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882121) (lf 999907975236206600) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211559) (lf 972878686393663536) (lf 3211559) (lf 3211559))) (node (node (lf 86871553228934) (lf 8486421093999130017820) (lf 86871553228934) (lf 86871553228934)) (node (lf 4362592311) (lf 105560230592576) (lf 4362592311) (lf 4362592311)) (node (lf 7181492323) (lf 6124994653782087483412) (lf 7181492323) (lf 7181492323)) (node (lf 3359063) (lf 8781623065464292442182) (lf 3359063) (lf 3359063))) (node (node (lf 10805829787) (lf 125351037042728) (lf 10805829787) (lf 10805829787)) (node (lf 56630687883331) (lf 1117019159478976598) (lf 56630687883331) (lf 56630687883331)) (node (lf 909391) (lf 7674593214670058078230) (lf 909391) (lf 909391)) (lf 3441023))) (node (node (node (lf 10000375941) (lf 918839882200645643) (lf 10000375941) (lf 10000375941)) (node (lf 10994466657705893576714) (lf 105557411676212) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14966972615) (lf 792723697592205320) (lf 14966972615) (lf 14966972615)) (node (lf 3293443) (lf 7969786163542802956324) (lf 3293443) (lf 3293443))) (node (node (lf 1695919) (lf 981870486713860124) (lf 1695919) (lf 1695919)) (node (lf 106114751783085) (lf 981896874993221686) (lf 106114751783085) (lf 106114751783085)) (node (lf 12765570287955625001034) (lf 6051198665889813790732) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3178801) (lf 936853188446388286) (lf 3178801) (lf 3178801))) (node (node (lf 1261056276323024904) (lf 9150611967044938924060) (lf 1261056276323024904) (lf 1261056276323024904)) (node (lf 141300197744817) (lf 7114244168) (lf 141300197744817) (lf 141300197744817)) (node (lf 130307766132933) (lf 828752501322055700) (lf 130307766132933) (lf 130307766132933)) (lf 3473761)) (node (node (lf 87046201075363972919820304) (lf 119853210615848) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 48933703852101) (lf 9150621013826612281444) (lf 48933703852101) (lf 48933703852101)) (node (lf 974931) (lf 999900282413105174) (lf 974931) (lf 974931)) (lf 981870486713761803))) (node (node (node (lf 4899020805) (lf 126450682888203) (lf 4899020805) (lf 4899020805)) (node (lf 97318390292645) (lf 112155286896692) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027440272) (lf 127554489204744) (lf 14027440272) (lf 14027440272)) (node (lf 3293453) (lf 8191327236412815376420) (lf 3293453) (lf 3293453))) (node (node (lf 11879587985) (lf 864776894657495068) (lf 11879587985) (lf 11879587985)) (node (lf 1387172460461588500) (lf 126450683084854) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 6510321693) (lf 6272568601973985820684) (lf 6510321693) (lf 6510321693)) (node (lf 3309887) (lf 972888582535184458) (lf 3309887) (lf 3309887))) (node (node (lf 18143888236565) (lf 3624304680) (lf 18143888236565) (lf 18143888236565)) (node (lf 5033746499) (lf 112156629188684) (lf 5033746499) (lf 5033746499)) (node (lf 128108608643239) (lf 7969849205141493235732) (lf 128108608643239) (lf 128108608643239)) (lf 3457387)) (node (node (lf 11476967587) (lf 1116987273641361452) (lf 11476967587) (lf 11476967587)) (node (lf 927853687049044106) (lf 747674506507681800) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023543) (lf 8191327228716233981974) (lf 2023543) (lf 2023543)) (lf 112155286634507)))) (node (node (node (node (lf 286739) (lf 9060286516) (lf 286739) (lf 286739)) (node (lf 1026915284114751620) (lf 94564443029548) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112713566560397) (lf 693636807732150280) (lf 112713566560397) (lf 112713566560397)) (node (lf 136905775456441) (lf 1044925284241145888) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 112710479126669) (lf 136348502523990) (lf 112710479126669) (lf 112710479126669)) (node (lf 7449485359) (lf 119853210615860) (lf 7449485359) (lf 7449485359)) (node (lf 14497120404) (lf 972881979022753800) (lf 14497120404) (lf 14497120404)) (node (lf 3293467) (lf 7674737338654227218470) (lf 3293467) (lf 3293467))) (node (node (lf 3556941829) (lf 864776897476165660) (lf 3556941829) (lf 3556941829)) (node (lf 104466222563498) (lf 981890277923536960) (lf 104466222563498) (lf 104466222563498)) (node (lf 53332690018337) (lf 8191147079233580695564) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195211) (lf 8781587035567761784900) (lf 3195211) (lf 3195211))) (node (node (lf 846764701413179532) (lf 105557948629032) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 125907840311491) (lf 1026940568519524438) (lf 125907840311491) (lf 125907840311491)) (node (lf 1630363545429098570) (lf 1044923084546768918) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3187075))) (node (node (node (lf 1597587) (lf 4832280587) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 981879283209945132) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 6375989323) (lf 127553683800072) (lf 6375989323) (lf 6375989323)) (node (lf 17181802684) (lf 8191264183819008819232) (lf 17181802684) (lf 17181802684))) (node (node (lf 1187975) (lf 126450951569419) (lf 1187975) (lf 1187975)) (node (lf 16040583343) (lf 1026926274868150326) (lf 16040583343) (lf 16040583343)) (node (lf 6510288969) (lf 972891874627551240) (lf 6510288969) (lf 6510288969)) (node (lf 3326247) (lf 7305793455477668479024) (lf 3326247) (lf 3326247))) (node (node (lf 2214780949) (lf 1026906483659030556) (lf 2214780949) (lf 2214780949)) (node (lf 12953575599) (lf 1116998268758081600) (lf 12953575599) (lf 12953575599)) (node (lf 15369789635) (lf 7969669061156398088212) (lf 15369789635) (lf 15369789635)) (node (lf 3539287) (lf 8191291228506517274698) (lf 3539287) (lf 3539287))) (node (node (lf 10671579287) (lf 981896874993221672) (lf 10671579287) (lf 10671579287)) (node (lf 98531217821735768159698950) (lf 119853881753690) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040902830) (lf 6494019608349008805910) (lf 16040902830) (lf 16040902830)) (lf 9060024331))) (node (node (node (lf 13221666949) (lf 105559559241739) (lf 13221666949) (lf 13221666949)) (node (lf 96218878664867) (lf 119852807667764) (lf 96218878664867) (lf 96218878664867)) (node (lf 1712209) (lf 891802890870751240) (lf 1712209) (lf 1712209)) (node (lf 3482023) (lf 972878685588357156) (lf 3482023) (lf 3482023))) (node (node (lf 2214731789) (lf 85769020833820) (lf 2214731789) (lf 2214731789)) (node (lf 97318457409680) (lf 119852807929910) (lf 97318457409680) (lf 97318457409680)) (node (lf 12765570287405265141786) (lf 828743704692031500) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3391797) (lf 909834889216999492) (lf 3391797) (lf 3391797))) (node (node (lf 85232590831888008332066826) (lf 94561490010152) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115557105825) (lf 119853881704520) (lf 106115557105825) (lf 106115557105825)) (node (lf 1062977070778040516) (lf 828753600833699860) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3375461)) (node (node (lf 88521290514576) (lf 126450683084840) (lf 88521290514576) (lf 88521290514576)) (node (lf 12101460473106039078920) (lf 792710508083281932) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 679987) (lf 8191210135125922136086) (lf 679987) (lf 679987)) (lf 85769020735499))) (node (node (node (lf 1138699) (lf 981896874993221643) (lf 1138699) (lf 1138699)) (node (lf 130303739125901) (lf 125351037042740) (lf 130303739125901) (lf 130303739125901)) (node (lf 5839151171) (lf 101166881308680) (lf 5839151171) (lf 5839151171)) (node (lf 3244303) (lf 7305703377987562766374) (lf 3244303) (lf 3244303))) (node (node (lf 1543675923) (lf 85768349843484) (lf 1543675923) (lf 1543675923)) (node (lf 65425170161687) (lf 1117018059967332406) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332690034775) (lf 7969669056758351577100) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440961) (lf 1071971072872398928) (lf 3440961) (lf 3440961))) (node (node (lf 51129505521685) (lf 5771788328) (lf 51129505521685) (lf 51129505521685)) (node (lf 6644392003) (lf 1117004865827684428) (lf 6644392003) (lf 6644392003)) (node (lf 135805324288199) (lf 8191246162823429537812) (lf 135805324288199) (lf 135805324288199)) (lf 3408241)) (node (node (lf 12013854883) (lf 981879282806997036) (lf 12013854883) (lf 12013854883)) (node (lf 1679437) (lf 855760899175186440) (lf 1679437) (lf 1679437)) (node (lf 8121147447) (lf 828753601236353050) (lf 8121147447) (lf 8121147447)) (lf 126453166161960)))) (node (node (node (node (lf 1106053) (lf 119852807651339) (lf 1106053) (lf 1106053)) (node (lf 1368103) (lf 1116987273641525292) (lf 1368103) (lf 1368103)) (node (lf 130305886822541) (lf 765694402843820040) (lf 130305886822541) (lf 130305886822541)) (node (lf 141303956054201) (lf 855785095008075808) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 112711552835717) (lf 119855827992666) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228243495) (lf 125351037239348) (lf 4228243495) (lf 4228243495)) (node (lf 47834326425623) (lf 909834881834975240) (lf 47834326425623) (lf 47834326425623)) (node (lf 3490077) (lf 8191291208715307974694) (lf 3490077) (lf 3490077))) (node (node (lf 85771907383428) (lf 85768350007324) (lf 85771907383428) (lf 85771907383428)) (node (lf 104465551409306) (lf 105560230510656) (lf 104465551409306) (lf 104465551409306)) (node (lf 12986944728738600517712) (lf 7453340366678639755276) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3375437) (lf 7674755370644922777670) (lf 3375437) (lf 3375437))) (node (node (lf 4228128799) (lf 105559559241768) (lf 4228128799) (lf 4228128799)) (node (lf 125907840311429) (lf 125351037239382) (lf 125907840311429) (lf 125907840311429)) (node (lf 15906676941) (lf 828752501456273430) (lf 15906676941) (lf 15906676941)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 9060483126) (lf 2483101701) (lf 2483101701)) (node (lf 26940786663461) (lf 9150566939844758159404) (lf 26940786663461) (lf 26940786663461)) (node (lf 7449862223) (lf 101165807435784) (lf 7449862223) (lf 7449862223)) (node (lf 210014640521278) (lf 8781623044573571514400) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 1302667) (lf 136348770959466) (lf 1302667) (lf 1302667)) (node (lf 35737416605737) (lf 5771952182) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794139) (lf 127557845057544) (lf 1794139) (lf 1794139)) (node (lf 3522857) (lf 7674737344151785357360) (lf 3522857) (lf 3522857))) (node (node (lf 5972959255) (lf 8412697168098940895260) (lf 5972959255) (lf 5972959255)) (node (lf 35738356162593) (lf 1026932871938015304) (lf 35738356162593) (lf 35738356162593)) (node (lf 1876069) (lf 828750302298767380) (lf 1876069) (lf 1876069)) (node (lf 3473755) (lf 8191327260602071187536) (lf 3473755) (lf 3473755))) (node (node (lf 14966579351) (lf 112157300195368) (lf 14966579351) (lf 14966579351)) (node (lf 126457663250566) (lf 1035947768177016922) (lf 126457663250566) (lf 126457663250566)) (node (lf 7449747505) (lf 7305703369191469744150) (lf 7449747505) (lf 7449747505)) (lf 85764591550471))) (node (node (node (lf 73735) (lf 112159246352456) (lf 73735) (lf 73735)) (node (lf 1417261) (lf 136347495350324) (lf 1417261) (lf 1417261)) (node (lf 6510223437) (lf 127554354970632) (lf 6510223437) (lf 6510223437)) (node (lf 3178761) (lf 8191237164420267802660) (lf 3178761) (lf 3178761))) (node (node (lf 3288473609) (lf 774704902646890524) (lf 3288473609) (lf 3288473609)) (node (lf 1466419) (lf 7114244150) (lf 1466419) (lf 1466419)) (node (lf 122060489244826) (lf 7453151215494289850380) (lf 122060489244826) (lf 122060489244826)) (node (lf 3522869) (lf 1071964475802632260) (lf 3522869) (lf 3522869))) (node (node (lf 120407194837147) (lf 918828887084204072) (lf 120407194837147) (lf 120407194837147)) (node (lf 141300197630113) (lf 7114326088) (lf 141300197630113) (lf 141300197630113)) (node (lf 1062977070777794724) (lf 828759098391920660) (lf 1062977070777794724) (lf 1062977070777794724)) (lf 3539301)) (node (node (lf 105563922071696) (lf 1117019159478976552) (lf 105563922071696) (lf 105563922071696)) (node (lf 99739700883462732043010058) (lf 127555160940592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023603) (lf 7674737329858134196246) (lf 2023603) (lf 2023603)) (lf 3624206343))) (node (node (node (lf 614411) (lf 112159514951756) (lf 614411) (lf 614411)) (node (lf 103915460010125) (lf 112155958018100) (lf 103915460010125) (lf 103915460010125)) (node (lf 1728707) (lf 936845484885409800) (lf 1728707) (lf 1728707)) (node (lf 3326229) (lf 882806693175001126) (lf 3326229) (lf 3326229))) (node (node (lf 10403094675) (lf 864776894657511452) (lf 10403094675) (lf 10403094675)) (node (lf 11437512780695877238806) (lf 105558888218688) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087639) (lf 7453178237092054122508) (lf 6376087639) (lf 6376087639)) (node (lf 3547567) (lf 1071978769453793374) (lf 3547567) (lf 3547567))) (node (node (lf 10478164980977407000588) (lf 7113965608) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 15235326147) (lf 981896876067078220) (lf 15235326147) (lf 15235326147)) (node (lf 9076870068535266394278) (lf 1044949472692011028) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3539313)) (node (node (lf 8338730055520019054755) (lf 1116987273641377836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 51132458688581) (lf 127552744161288) (lf 51132458688581) (lf 51132458688581)) (node (lf 7986798679) (lf 8191210137324945391642) (lf 7986798679) (lf 7986798679)) (lf 136347495235595)))) (node (node (node (node (lf 1597573) (lf 7113965575) (lf 1597573) (lf 1597573)) (node (lf 56628540137507) (lf 8412634126500250615852) (lf 56628540137507) (lf 56628540137507)) (node (lf 1062962225558880396) (lf 882787994900283400) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1153058410315055288) (lf 972878685319921696) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 7527046280383705464964) (lf 126450683084811) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879702695) (lf 125351439925300) (lf 11879702695) (lf 11879702695)) (node (lf 1777753) (lf 127556502716424) (lf 1777753) (lf 1777753)) (node (lf 3195173) (lf 1044957170481479718) (lf 3195173) (lf 3195173))) (node (node (lf 3691241495) (lf 1116978477548503068) (lf 3691241495) (lf 3691241495)) (node (lf 12953559213) (lf 8486484164185122619456) (lf 12953559213) (lf 12953559213)) (node (lf 12986944727638820388896) (lf 8781559983183671934988) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178833) (lf 1044949476047454278) (lf 3178833) (lf 3178833))) (node (node (lf 6375596059) (lf 112155286896680) (lf 6375596059) (lf 6375596059)) (node (lf 47833655337027) (lf 1035953265466703958) (lf 47833655337027) (lf 47833655337027)) (node (lf 1957999) (lf 8191093041535610290198) (lf 1957999) (lf 1957999)) (lf 3539325))) (node (node (node (lf 4630618117) (lf 105557948628999) (lf 4630618117) (lf 4630618117)) (node (lf 1333091880732508196) (lf 1116987273641721900) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 16040730831) (lf 999887084514967560) (lf 16040730831) (lf 16040730831)) (node (lf 3162371) (lf 7969741127546529169444) (lf 3162371) (lf 3162371))) (node (node (lf 1433735) (lf 864776894657396764) (lf 1433735) (lf 1433735)) (node (lf 4362477609) (lf 126450682888246) (lf 4362477609) (lf 4362477609)) (node (lf 51133398212635) (lf 130857453862920) (lf 51133398212635) (lf 51133398212635)) (node (lf 3375405) (lf 7969930285327948841008) (lf 3375405) (lf 3375405))) (node (node (lf 5972860937) (lf 1035913683048071196) (lf 5972860937) (lf 5972860937)) (node (lf 106115691421873) (lf 119852807929928) (lf 106115691421873) (lf 106115691421873)) (node (lf 13134604253569890156580) (lf 1044923084412551188) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3318163) (lf 8781650092559614853200) (lf 3318163) (lf 3318163))) (node (node (lf 6509830173) (lf 125351037157416) (lf 6509830173) (lf 6509830173)) (node (lf 40136939708425) (lf 1117018059967332448) (lf 40136939708425) (lf 40136939708425)) (node (lf 202317522141232) (lf 882806692101259286) (lf 202317522141232) (lf 202317522141232)) (lf 85770967253020))) (node (node (node (lf 1237127) (lf 5771952139) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 105559559241780) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027440332) (lf 891803990382395400) (lf 14027440332) (lf 14027440332)) (node (lf 3178765) (lf 8781541981979301953572) (lf 3178765) (lf 3178765))) (node (node (lf 5436219409) (lf 8412490002516081475612) (lf 5436219409) (lf 5436219409)) (node (lf 1387137825643986964) (lf 1035947767908483126) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6510321755) (lf 1044916486805815308) (lf 6510321755) (lf 6510321755)) (node (lf 3522871) (lf 999907981276201030) (lf 3522871) (lf 3522871))) (node (node (lf 14698143899) (lf 1026915279751708712) (lf 14698143899) (lf 14698143899)) (node (lf 9445602263833815416992) (lf 126450951569480) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 13208400242012121219142) (lf 891813891221798932) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3457383)) (node (node (lf 2886000675) (lf 94562832252972) (lf 2886000675) (lf 2886000675)) (node (lf 120410416455883) (lf 666609712007053320) (lf 120410416455883) (lf 120410416455883)) (node (lf 135255098540210) (lf 7969930271034297679894) (lf 135255098540210) (lf 135255098540210)) (lf 9060286504))) (node (node (node (lf 1663115) (lf 119855827861590) (lf 1663115) (lf 1663115)) (node (lf 8707655931444491223180) (lf 112157300195380) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14564352197) (lf 107764488110088) (lf 14564352197) (lf 14564352197)) (node (lf 3293463) (lf 972878685722574886) (lf 3293463) (lf 3293463))) (node (node (lf 12013723795) (lf 981870486713974812) (lf 12013723795) (lf 12013723795)) (node (lf 16644571321) (lf 1035933474257174592) (lf 16644571321) (lf 16644571321)) (node (lf 14967062686) (lf 828750301761896460) (lf 14967062686) (lf 14967062686)) (node (lf 3211591) (lf 7969885260326791331908) (lf 3211591) (lf 3211591))) (node (node (lf 103914386186381) (lf 112155286749224) (lf 103914386186381) (lf 103914386186381)) (node (lf 14161633475) (lf 112157300359244) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 6272586621870053474326) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3252619)) (node (node (lf 55528894308389) (lf 8043645201829859950636) (lf 55528894308389) (lf 55528894308389)) (node (lf 51132727140365) (lf 747678904554258440) (lf 51132727140365) (lf 51132727140365)) (node (lf 2039929) (lf 1044949473094664218) (lf 2039929) (lf 2039929)) (lf 94567060275244))))))
set_option maxRecDepth 524288 in
private def p29189 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x140a854cf8f0a051b9e07484628dc71cfc37346a98d521dfc37147158dd21c52344c78f0d11429e14180e305a5429603d81b32131428e0ff8f60a14306a4064509f816202d428245b5855216d2262c4c5097e3d9284ec4470afd426e2368f68a13303ac84bc43d019141ae00a906b0cc5192e325808aa12b0a8c169509380ea19ea848c6fd0cad423e02b80770c9241c2846c68b0dfd41961b39064a1172ebc356c4f3172502ae35680aa9fcb0a447f250898dfe1c3e3c8870ea10f01f414e80c887d301fc1f4508581ce073a1f6c07f07d9420e030829f019142061e4845ca0f70674039907aa0ff02d406382ce8ec71d8c3cb907d8f4a18ca83dc0f320f30bb433d5077806a022a83ac0b505a541c6212805706ce41c2839c05720e30f0c1d5466f8cde02aa837c4450b6141b615485b08cdf19bc32d806c8ce719cc055506b8efe1912834c0b120cf030c16750658b1a0f6a335c66b0155418e10a822285f7186417d477b8f2e1dec2e85061809a045a82fc0c5018616c282ec5590b691ab635682268dcb1dac372505b84ae0b2a7f8c01501563fc432146bd8e7e1af282cc0f520a904ae02f812aa0af031c233505580be06dc094504d80be03d482646f98efe1be2829c1e70501414607a8126a09f017c826c1a902511c1e37487068c97192c055504b809209ac0f3820a8cdb19b40554ff381563fcc0a64f7b815611747bd866aa093196c331504789be11b427784c8848f01d4123502d8bc240b2822c27d0506038c81f504381ce0b4a820c7250dd219a21d8c06308760dc41d846678d7a1cfc333503f853e0b4a81ec5e909e21b7a81dc7850ddd08b614f822ca073180c81bc6270f061e5c3ca503587261552819c6d30d6b1dd435a503180be03d4095502f8546407a234c4690a3140b62f48602a05716042bb50298f4a1cce3cb8732a04f16042a85025857e0ce23c2c7870f0919c633880aa8e5b1cb43a587aaa047179409782e2a04317cc27986369fc303847f0501f887e16c23d0c7a30f423f3280ec44b0b61406e2258500a0330abc2d8412780be06d4093501783be157411450158efe1aa2809c1b50259196e3bf865a825b017c096467b80b202ac33d8124a02317941708fcb0c0519863c886609ecb17443138f650ef1403e32a8636a0173d4c3a74fed8ba23fb43a7500180ea016c0ef900b04921a9c7ffc7910d711ab680086a88d4b016c805464b8cd61e3c32f46498e0e02ac32586728c831a9435686410c92195c3828ffea01b19bc0554fff9ffe01b2380c77f0e01402e0ef8222a0130d9c24c83aea00f021c16286610d931e44364500580fe400e21c80c88cf719ec800c77f0cdd3ffe00283aa9fc301e40c08fe09ffb0aac7fdc06104593fe60ff8b969fdf3fbc3524ff78f1e1a92345c7910d151bf63c786fc9feb02ac7f9c68b1fe31e4433646ab81ea049a33ec67d0ed61aaa7f7c78f0cad3fb63d187789fd719243564fe98f4a3f9e3cb8762842b1ab405586490ce10836106801d04293f960ef82209fc70b1405586c70f1e19aa7f0c04701353f7e03082ab03ca08b27eec0610556079411747738b76193e32787729fb717a431a8fd99eaa18027ebc06306e20ed27eac01f0062082a7e9c6350cab1e8432a87938f26189a7abc5e91ead1b7e25684591f45194e32986de83e307bc0f885de85bf04240fc82de9fa3139c0df85189f9f17ac3004fcd8bd218da7e5c7830d9f1e5c367464d8f0a193437783389f9311d42444fbf8c4e146c7df87948ca31d2432886f306753f1e0f580329f8b17d431b4fc3838a0cea36cc7a30db13f0606385029f7f1e5c3a146d18da20cec32686ee9f7b1e843d186cc9f770b8c7c1c6271f061b42790c5a5074a3c82793c4a1074a3c9a7dcc12305e91df63be85d08d0b19443424fb780d612a461347318f461cc27dac64d0dba0bd2393c7a30e4d3ece188831305b60952349c6931f631e1c3684faf8bf612947d6c12309353eae15282549f53165c1c984189f4f18cc2dc8fa58f421e8c3b64fa38c023e8628b84698f0a1e1c3a2445f88be02d42344f9f8bea0c9c1794f9d83d2079c18a4f9b86220c5403e81e7054e09527ccc0f9022d3e5e03f844106f20fb27cac117005a08427c9c31b06291b863c786e09f230c7c3174f8f816a03140e74f8d878232a27c5c06307611c0e381876b0cf915be2b2856f0bbd3e2605d80c100653e1e2f185411f0b189c3a98f838f0e1e620f5c1e903d6177a7c0c06308820ec26b7c44b019134c66bc8d31092a35ba0ebc5fd0c4107460eb80b103a13dfe21e84669efb039c1a882d29ef71e3c38f4f79854616ca7bbc43d08ce02c428043e580fe0dcc1f244ff88760ece0318371076513ee27f80c509f53dd60d6843d0a010f96204843907c93dce21d83b09ee3189c19c87950f2e1bb27b7c59b1edb0c8c3174f6b864218ba7b4c4e107aa3d9e26386270e623d963d187929ec70f542c94f618bc2180c29e8f5f8f061d463cb87509ebb166c3174f5b89c20f542664f5989be13227abc6030c6a3d563c08f538f461e82302c5e10bda12ac3024105820a058a7a8c5e1095a181a7a7c5e10bde18127a6c47708f200ca7a5c2bb0b8108d60f682a504693d2626f84ef08da131a7a3c4e508013d167a28ab7095a2b427a2c4a3094e2aea300c5e10c013d0e22a84591701) (ReplayFast.packedGroup 6 0x46963a48794a34701f415380c8a34301442a58210a33f014401946b985120b1435c8246a33b06bc07e8128a30b11048c2519b8b2246661928245061d465e39c87ab0e6e1d7c2d1858f0b8a18ca16ac27501c6027a166c2d501660b32377cfb10ddd465604c818ea327148c29e51918e4a1d3a8c7c7490f55463631d862ea317168c31a51898bb2153a457c75f0b25227e1538332911311d42434867913e219c44484590be613cc7d385a3115d461e22585b2a30b0de41dc51838b3218ba8c0c53b0e961d928bfc5cd0a7d45f62f2873ca2bb4574202517b8812117a8bcc73d0c9e17028bbc2d90dae0b828bac783205945ce27b84cea2e311d4246516fa05a1e142f08646a2db02648b5c15d031945a623a9167872612328b2d15d0b25458e16c832705e9458639e875f0b29164e2d18592a2bf0c94188515d8e7e1c5a8adc7430a2d45660ae84d6a2af14c4019515589e2132a8a9c11509194546298852f006544b6273912ca29f11d426a514d82ba452e23a84d6a29301dc03a8592a28f40ec19d5145857609828a1c31b0c5d45063628262a27f1d7c39e513d864a0cea89dc3190c5d44e63d19134a26f079c12a513580ee01c4897512b80ee01d489551338f0a1d92898d0370c0144be22b8402a25b01cc03881c102e944ae2928594a2531c6c34a470580b61c143808feb201a002c111512780f203840644df78036082a6e7c04b0139360e02682109b0336040cd8dce9b03360c6c081a31bed360e0d0819d034a360a6e7c19f033a373a848c3ab212201b284bc1ad01d2425a381c05909321e1c3818124a24b0a3419b91238ce21b8c19651218b36107a88fc4d10209447605a80b30b61446e15082cea233034c01f83fd0115445e1679115818e118a889c0eb059d3c6621e85029e2f3c6421484331e2d3c6679784271e31444625b8504a21f11d426d510d9fc209d4884437d86fa0dec2ef4ff380ea0a4c7f94fef9fde088a885c04b091d44261ab834f0c5d441e21d83b8a20b4054110510381d60b4a878c0e721e14406214866aa1ff017c0da80c8a1fb00b408b50fb869618ba87cc2a3059d428602f90a0a1ef03ac23150f5868a43ce1509042a1e30d1416950ef84ea18ba876c19d029943ae1a082a105a543a619880c8a1cf0a840dc90989adf06e46b750e586c60ea2871c12921c300bc7c550df8896423a6b7c2af1add437622383b6a1b70dc486cc4471f15199e12e8666a1af0ff404450d5873600c410850d385c21b3c3768338a1a3152c867c6190b15433639c84c684ef09e413b862ea1970dc47c550c980620e6a002c66b0ce6195c383806d000a0ea2863c499024943167ce820aa187059408b508f855e16ca840c62f0b2e083283dc65b00d941de2e886cc84ff1bd4313427b84fe18b413d50738092038413b8185013541967c2853e8ccf00f40ee80870cce0922831c62706ef1bd419d437586ee0dd42ef5017809209e420b809ea013067c3355007855e0cca800c7951f2b1d2428b4f8d851608dc7a3c0d1007a097c3cf47a38e3a1e52372c6190b111aee35d86e506591e7e03890068c9701c4325479d80b6418a055c05b01551e6e216908e8c830174320479981b242023cbc07720c91e4614b907a8f1f017480b4787885e40223bfc04d1f291df621390728ef301c483b4775852240023b5c04d04151d9e1e68f8c80db015c036453f8bc614fa0a6c0730299088602d8220811701c4045424980ea09220a7c073029d05460398150875701741d5408780e2021a1ecc07707b10ea602e83a8875f01741d743ad80ba0eb2112c05b044908a602d82288447016c111422780b6089a092c05902490f5e03b83d6811301c4044476188ae3d1a172c5e505c90b8e2f282e285cf179417342e18bca0b82126c07504990f6e03b83da8c07178430146078bc2181a125c075049515062f185408a77178c29d453d8bc614f23aec7870ef91d4e3c3875c8e571e1c39546dd8f0e1b72359c7870d651a0e3c386828e971e1c3a947198f2e1de2386c7970e311b063cb86c08c8b1dfc32246a18efe1a82335c78f0cd518fe3c7863e8def1e3c38646f58dee1bd236bc6f70dad1b1637b86c48d6f1bdc35b46998dee1a62343c6f70d0d1d263a587488e731d2c39c471d8e961c7234bc74b0d2d1d7e3ba87668eb31dd43af471b8eea1c6a385c7750e151d563ba87548ba31e8c2e8473f8f461d82392c7a30eb11ba637487248df71ba437d46a38e7e1a8a275c76b09d51a6e3b5869a8c871e44321469f8f221a7a313c79f0c4d1e563ce86268ef31e54313473d8f36189a323c7990c4d17463bc85d089d71cf427540158c8e0052322c6450029190e32180148c7f18fc00a50c1833a0a4c1964fe580b63f92116c06104593eae03e8faa9f3301347cc4f7380c63dca85fc0e91efd028e03c80a2813f01e404f43e780fe0f9a1f5c07f07d508c60308230845f0184117423380c208ca12ac07d04a9027603c809c813701e404d40a180f20282094c05f0251041603d810482c701ec0b143b580c60ed21dbc063076d3e061bc8f80846b018411a50bd8b2e18ba355c05f0d5542ee20a84628d871dd436150b986aa18bc2cb820ea16f06a409646c98b3609f235cc6c90d7142d618f8f5ca16702cc2d950b18b361062857c1ad039d0ee603183b8a15b186425a50ab835a)) (q (ReplayFast.packedGroup 6 0x140c61f4e6f9b5a1efc93e4dad817a212406085031b59219602f8c2a90c707ec90547ff83f207fc0fd886324d61ffa42bc31d25011f6602f929e8f7f4ad43ec8619109239bc3df83c30792018c02f8dc11d9a04c42428d5e8f7f4ad43ec86190c762124430882d10ba048c934886510c61efc190862f24f2115c42b5279901e017c942859b1b2e08043ff47bf90c202f4057805f039e1efc0df8d86a4d3018402f8da49cdf1f64737882d24d22172737d2b50fb2186442484591cdd49a609192b50c32017c60d4e6f906e220c02f81231835046e08f811b1fe122761e183c91d99219673792af0fd51f6695a884900be219493c8f29078630ac3ec805f1e520f0c61583bb193e01846338611002e008c44e92690422315c2428237181a31ec0978351188122767948061078622746334f2980c632a4031805f00d61f646ed4dad80c636b4794527990924a9494a8dad878632ea432c82d00be49e40308dad101e017c00b80230fbe087443285fd24d2218c10881ff1b414ad602f8c29256a20b4952885d0246379a95acc2910924a940318cb507863c8a959c06300be0f0c6ec92b1826a38a2957c4590fbd434e16c90d2a4db0afc19e4e6f8b0249b444ec4591139364624a8d909c7738ec11e8e6ea55b018c03083c1079a317a955c47509f941de83b82e0a4db160493652a9846e08e463c52a7a3ee0b82930c363070d36ae6ce8c53026a382a648c23b027e3512632cc1902663002614cc29110612bc42e4c29894a12a4430489d906e087444e4849a54a49844248ea9110f018c02f8cb5185212546534849a4c2221c4418c651b5632d46488849017a02bc0e281d5187d324602f8c29106604dc6488343187d36ae3f4806b10b9319602f80611d3a319409c8daa910f498495288869d53017c03180c1015e119c79b8de11e3a0f1424a885c910f017c03180611de23bac76f8dc71d02125475485fd110e20cc10e87e89d533bc40318edf00be371c24a80bf0c3e18ec42491030fd20afc75452a5818202f428152a3990e04dc60d5261818202f42819260a53f34dc94f8c0300be4a860978c1aa53f017c61b8d379a6e04d409d8d289a6f34dc0988d86a53b08a433e8124a53730940978c08a4e704c46e1526180be498430c861124be378493987d8a53302f405781d50642073a648c05f18520bb46484d659912371c0988d64a52f16c42be529580c63b7a949c5a50c654a46942862ea51f0c9c7e2928d86724a2e37a87aca51308dc63d52878b3244ea942c0170046165c941c59b042546561919194a50305740c4527f8d9e0b8a93ec861038a210293dc135027634b293cc12310b949ce00b802324e608449348cb300c201ac4168865043a3a6293bc0bf015e0b4a93ac31906b949ce0308cb31d3208e4732527180c6017c6e08c81026a386a3ecc7e902461f62937c23b0472390a936c82d043a2192935c5990aad49a6031806124cf14b42bd526584763a92931c01700460842930ceeb24bf03040578466a4bb00747fd525b85161e7292cc6410445495e2ec85dd03ed495618d8310a4a7076c928c299044541ee22e907b0e45493e00f8025005600c47a6848aa49b10941f883d7070e1c4637c8710a49711241dc4e1584763852924c0c5016a0752923c2a504d20b3a859c0b5216549160f88ffaa487026c920c31d0c5d48fe2618150a47b066c0798124a47701640d18670a4730d0c1a6830ea46f0e042ef523581f2007408b5233852208a2918c399009a1552917c44507020f9a916c73d0ebe163a915c061045e00a406452298b9a0b92913c5250a7548961c2853aa447488c3aa853d0b8a17343018fcb05c9488e369878905ca172430152218356468a90fc4f1243e172c2e387638ec6163a90fc4f1232e486a90ec73d0e36101a8c0c5a30a4a46042c7521b89be13c426347a38a4a1d3c39f858e8ec313943d18760a4331684293858ea42f0c8c2cd809905014856193833aa427012c0514ee3856216ea76bced7191a0efc77152118e961dc2907c5fd241b18ec30e520b8c8e3ec41704fef9fde01b2904c7270935481e2fc85271ec9481622a85b8a40701fc03d84d8a403048c6e351ff80523fea28cd1a50a3147f63c186029a6b3d4c31a41699a6e34d40b48ccea3f70b8c36b878d0c0147e629e91f78eaa1b4a8fac2d923e7043417151f185b20b8a8f7c07900f606328f6c5ef2073178481c51eb8a4a14f28f4c3d5098d479e084818c9f7317ec7dc51e580fe01ec88751e380f201ec0c551e18e7a477e32785b88ee71dcc39e51dd850202e405682d2a3b700640148210a3b344fc2c851d78e7a193c2de4fb59f6a1e9a8e5c6d723954756233841ca3a71d743d351d1856216f28e7c64f0e7947362f09130a3971e343015089853e42228e4c04b013d07d62f2871883e707cc0fa85dea38f18ac16d85df03ea0c528e2c075051219c2844c1e5045d0f6e2168367075e42241ed51c380b6076c31f51c188620d9c2ae83ae9e6715741d64e2f81a2036c5f145158a1e14546584e2d9c5e3ccc2888e2c9c5f143428a8e2ea37f17c431a51bd81ce46ee0d680c8a3733b4c1e48ee8a36f11241db51b58876118a3d0c7a10f0146ce2a091b19ebe180a8d7c5250a7d46b62dd91ab8c9e1e228d4ccdb02723302814d0290991469e07480e119b1374e1e683c91ba5) (ReplayFast.packedGroup 6 0x118a08dc5150792046c031836b24be3c7a1b5d0ad06d51ed612f808a8a2b046c008836b00c63b3403190ad1e050bae296854e83071e24303411b82360f0c1df801106d6017c23182eb030604d48568dd4830702f4057925f1a32389472a818303aa0d54948446380c63cca175d25f1ad1046e00883bf07860304057805f0236118c6e8411b80d64af4175401186d603040578c07023612140088515078611846bb4515890a3032008c36b0a2a186408d848505d6301c219849f018202bc030805f00aa21a41e184631a5a35445ea81a309321ed4447860700d21e2400891de90d30dac08d8485180e0bac02f8bf9093221a406080af08c61154604411b86d6121408d421f826a331208dcd75180e0bac02f811b0932497c696411b9aea0bac60384330a2a0dac030805f187e375c92f8d2d1aa2068c6a48cd9081e105c6b983671cb6356403b828b0476035c02a900d00ce1c0408d83af001e087c33d4d49a4be18641f78d491ab2398693c8e5ba4ee0d4e1a990fa9a93033401a80611aa2015400b802304760a2c1d1864b1a92095c2a5820e9baf0304057920a987f03040578c3e9aeb0e4c60383c30a2a3034867836a980f14541b58c0700c642b46b84c07890a0daa441c5a50abd21062d28327237d1fa605e8021063a058a28ad25f06d6018c2428c031abe0f0c6b0450d8bda18021b5c2eb00c2017c011851524be49ac603836b0a1a10cc9598c2918f232bc6138c6301be0a2c1dd849919361ed4938923b18a63fac0ed823704420bb464780bd015e2104441450d80c6017c6518ca51842143495f436b80c6017c6ba8e5b06d60f346eb8eb709261fa21b5c06306d2396c02f80231e363ae46ec83c91dfe49c41b592b9256135d6030805f004610cc61c83bf078a0f0c7848e951bbe3afc93881a30932035c11d8e610f6a019c0ed925b0742046a6b5c6031f960b8a3f4c23b0fd1301e0318c071aea35b41e68d6a9aeb0f141e18d74980f018c94f8c0686970d2c93b52bd89321fa228ac0c1015e1454233926b80c649ac95e83c525830f0c77452bd9dba4aee1e68edaa56730e465b83c11965145628a82ea9e4b3c0c1e58f24a4d30efc1e28f108a2b4aec28a4c39878a4af228ad25f0a2a30e4614888380be30f46578c270a2212644414c3980be0f0c1e292688a2b497c031851518524acc78d451589da018c02f8c39194a145461092bf8926220a95ec3c31e714aee05e80af06a20752957c1df0f394ab610082e7255747dc2a046a585221a92934d2691c61060e01080170306045a935c0631902321c1e08c849d5332a41de8c9e87470a2c0ed825f0c96022c1d18663202a088a3f2c23724b50bae93582eb018202f43f283c30a063aa23f2c0c1017a4abc2818cb485e30c8c40142eba4d60bac06080bd00c64abc79192ab090d0bae3f282eb00c6008c178844f090a396c95792aca57302f40578063039e07540b28181066a3e3468d42f18fca0bac06080af08ce0bc295bc5c905c54abe3f28649255e229295ac7831d1f1b3c8f842f180c601840118e8f1946121417852af894e220a956cca505e30da493882f106d5396e03180611d224ab4747436b9cb60f3472c43699e3e0f3479242eb85d6018c60387e506d50bae06080af05d60f0c90582eb0fca497c1df83c306d235a21b5c06b0fd50da61b48e151a910da60308d5105e308e43f542eb8c9230a425a8c0a8023157414c900d0e020ebc008836b06d219ec17882eb254b18042e88780a53f302c1e08c08987f119c60447e58c9230fc3f252958da61ad412047e58c9211643f280c1015e119c25a8caea5134a2463352858b1616242968554a4f302fc057858b0b320b3a08dc28b00aa19c47f5811b0441346605e80af00c238947449091039e0d440c0833502ca3ac47c68d188fcb1f94935c64909691f9622c926b078a1f94303878b0e9249e428e52818e1e1a9a93ec5230a7549e606080af00be119c934c1351bbd1f9693583c5077e49a43f284590c92030405780610046119c74a8f0924e2398411c87f4a4e3152c6c1526b8c9230fc22c80c1015e018c9385269a4d249aa938c4671e3549ae3248c3f00c6192425a8f24a4d319241df83c524d212d47885269878a1f9422c80c1015e12142338f388fcb116406080af0fca482e2338d768afb1b3c17345798afa174c2bc47e588b2030405780630fca119c6b547e588b20efc1e2925f1ad21f94324858aa12302f405781d48fcb01846a886490726152c6a482390fea1f9430384e51f413cce92f8f329b7f36fc09a8e189e673b6c70bc3bf1da138562a592629b5b151c3174d8d8bd218ca61fc4ad0942223a424c59b01321082420c34303a920de3c1882d8d9e0b82407c7510fbf08042a047bf817a02bc0ea87d88f6701c403b87b317da103c6414649817a02bc42492b50f7e1f7c30c864903aa203c1e183bb18fe12143ec480f8c3249c23ffc89d19011ec622c88368c9302f43df80af03aa4ad43ef86191092018c030805f00aa1ec493e882d1c36384c61b8d87084e0bb406c811f0246385c8038e230532192479947df817a1efc05781d5256a01846d68c3f1b1a04d40988841101e34fc24287df0ffe0b9c36786ed1c2a0cf26c6cdad017a1efc05781d524fa030405e805f0a063632737c0130006424261fc0bd0f7e02bc0ea80c11cde))) (q (q (ReplayFast.packedGroup 6 0x2f5624385d50c3d2f36408845909ca204c2cb881d104244ac7f3876f11e3168c2dc47d58ff60ae43ea48df8be618ca469c4870baa186a465c8210b46232c3fd807700e201d413086bf0e7e164a465c599103a20848958fe70ede16ea452c1fd232521a614f823290cb00b400d821083a70d440e9480383ca08c2400c5c12356181a3fac0d70fd11fae22285b48fd339bc92c47e583be48ca3e4c4f721351ece2d285a316bd1d9e18a82671f350da61b48cb30ece32da1b4cc3906d11ec690885ba8d43076c14b8220841f099c2a581e7041d1a7e2ef83750d1314d401943a38bd20e8a2d7c36507e20f5a2d6c56b2495160e0f68faa86ab38ec11d8d2c869715b411943058886049e269850081fb03f409342f185e20c1446981ff11bd0c160fd81fd11e10bc645c88cb040222ea0c9c5ad018e16ba0a6c5a50c6a1e9c36e875305e617342b0411b8d3e1a9a078c04b013502fe2ae92508023017c08d80bf002203c41e283c324be377a08fc13b1b1503c602f8c270782497c6124055827a3042008c05f017e1ecc08d80bd015e0184012801700aa00440788c151822497c1aa9091039e047c19a835102ca219460c8e15182618bc7c685471ab22f82078c05f018202bc0128017078603c4230811f1b12378c1cd83551b5903c606080af08ce0f0c078805f023e362420b83550c5d03c606080af08ce0f0c02f80bd015e018408f8da71b12378c6768e152122073c30c8e611b360cd40b28f8d1b710046008813b002202fc02f80f117c205b40dd805502120304057818f187e119c61240f1817e017c5e6849f0f66046c008925f023e309443284590c3239844528c19029a03c43e4816f02ff40dc303414d90ca017c0308c15004a005c1cd854b182608dc3f540f1817e017c3d9925f184a219430c8e611832116404c880305721faa02ac0bf02360304057805507060efc233886880ab4a6402f80bf0236004406080af060a304460f8055184a11846ba83ef08122f84611803b02da10b41b38d190cbe1a2437b83d7096e1fa460780f10326053202ac0bf00be018460a87b302360044213886508b2037470a8c130082076c1a58c1905160bc45f0817f00aa303c19181670f910bc622c801102da097c1788c3e860b4a6402f81090786497c2c141858cc61a841024055860a02bc02f8055002e05fc04f809b181e103c0c280f1184630441b381931fe10c1602f807500e6305c1828c0e8b0749ec6c4411f80be21a41df83c31ba102fe0088131017e1ec43d9811b096a186492f8bd4817f004409787b10f66160c008811b023e02fc00881310f66160c3d8811f24be3854628806118c2186405e80af004a005c1aa92992122073c3178e61066a05942a38c771f1a0e6c20b8bf2817f0304057806100aa04c46198c3b1aea02fc5f18c35007638bc23083ef072631f22c1c11f002204c42c1469d89ae0fb22c1d25f19650e8e7ec8632823f0044097811e8743076c3f2411f8236109c1e187b10f66047c1d090ad18810e860578025002e424494c835507420e6c31785470b32027c5fb43a186860d440308017004618bc20b840d0b2e166c5f38bf717d62fbc5f890b90c32160c06f828b03420bb403b8be50ab208dc055411f82361ec400880ef0f6600ec3fa8025002e008c1d0909125320d541a8862f07460e6c1f7859b2172433c06983c300c201546338c7b023e315a1d1c0d30786018402a85470a9a319c6568c7b18ae0fd408f43a18786009400b8c410c321a741cd854707420e8a34ec44f1f521a723fac7b102361ecc1e18dc10fea0e4c40092991882186434e48018c5e185c1aa869d8786162c620435586aa42421d1c017004a0e6c0408c410a9639846188285186a097c401845310010e8629b80710786018494c8c331882152c1d18c31186a076c145823704be081434e8ff723860e841114dc18182009420683e698fb498c08f8c3087470d4c180411f83b60a2c11b87b50746198c08f910490e7469428f47f588aa116443947d9848e1af48e240bf817e1864881927906a51efe11d87f48f6300440988011026600440978c3d00c2318c3d980bd015e497c65781d506861ec464747b38022046c02f87b318360f0c92f92728f67004409887b3023631fc1dd925f19091ece00881090f7e0184008813118b2497c6428dd71892076c6458dc1004a005c3d9839b0a8e31f23d9c01102620fbc3d980ef02121f6408d80bd015e01540e7816518fa105c2068bed1906034c044836720d5375e00881090f7e005c01280110262322c2a5839b00464a0c63ec061002204c462c81090fb24a6463e862e9b830184008813118b204243ec80bd015e00ec021804117da31fc62490731aea405c3178c8503aa31f61a48c7d0f630bb43d84d75818202bc85d46a38d4608121b5c3492275046e1b5801100be018c08d8d698262370208dc11b00220dac098806300be04fc6ec4d59882e0e6a6a8c2bb067935260c2862e987f11643e4417f815e005c0bf8c3e9a5b08e47224d1982da033c0444c3f8636026a614c5d5091130262a78c078bb212321b5c0631902018c6148ca5023712d430c8f2880230304057846702360044031836b190231fc1dd8c8486d7004408d836b00c632a45eacc9f077632ca434c05f183e0eec61245158c0e118e8d585b88237046c28a83c90022) (ReplayFast.packedGroup 6 0x7e441b5337809218f492153358212127c86bd0d70c0d4cce27284df16ed383627384df127124f626f8b21127a2b82407c80f0f0534f648789411266074427981c51a7a38349778116a663139c2f287950d2e4cbe08684e702e706fc0b9440596fe25042028a3ca65b128c2568b46a61b2514470930d12994cae0918d9ea46713c49195329840207fc4ae516d821a06f48b6532789e64ba2992d32509c2137c5c05325976213945bc53239f6248a2990cbb509be2efa98fc20103fe259298ec4f709e22e7298dd31b1762138c4a1531b89be139c49d531994f61384547414980d6052298bc095262b0e54210531380fe454c0198373084205f42465311862a0c441538254a61f2b9426f8adca61b17a41009268960f2c1c58484e116352c1e26f84e5160d256e100895aa617173c5f15157890e123424f81090c02455c3c1527f863a121c246849f021205f430083150f060b5c93f530982964c1e1928312a56f17843238fb1090e123424f8109256e4ad2234c4690c011016274840497c73ec43a582e517c614fa349c2d9021a1a4c0bb53059ebe1802981c475090e3f241b99301809e0e6a97fc10923e14bf62e985e7206a18040fc90d6a5f707ec4e652f983fa25ca202c795010a1a5c38e840502ee2f8e1c18be2a5ef2a7427388f4a5eb4bd449584e512854bd627484e717014bce97991f0a00f036c1d0493d864e3d3c80387810a163d4c7e24925927a13942738924a5e704247e452f189d2232249ecb7b09d224f2475c8eb14f613a447748eb89ca139c47552ef88ea4bb6028804d0919457e27887350f4e35d47e6814b22bd45de2f291769ee30c9c7b84fe98b5648647f491bea5d713dc974509ba1360952326c64d0c053e867d08606a36346c491352e9a4323fa497150d383fe434a4a9c20103fe254a973c5d71ff615fa84dc53121354b7e36b92dea5cb13c473152e38b5617c431952a585b24a92970c4f7172d4b7e2e482e0a5bb0b5c18752db82960c4a96cc0e101354b5e2798632a4c71c943c051578d9e3f9c93182e2a15b149c2d590ac872f155c2a8839722ad4b568fb82e6a5a717a495a52d1a51a470a967c325201d4a4e9498f4ea59b466431a52cb8bca3cca964c201258f0b641704bf7863a2fda91bc37f246d4b1618c918c859703ac1655177a2ee189a961c32720c545b6193916ca57f07e417052bd88fa058426b519383fe464a95cc43907cd4ad62f29130a5670de422083e6906f20dc81652b1818e0cca1bbc3770f594a7e0d381ab06254a662928f859f0a14f2949c2d9106d48b6292922ca523102421c848708ee11d41f652838872119a93cc5fd0afd49ce5d784a3172549ae30984b4a4d3435c30052638b9a165292fc07f1e9a121c244837324b3044c01951a5a34a2eda928c5f309ee403a926d18f0a2d492e1f68439084148fe25884b316a548ce2798b8ea2a70e548a9521f863e4632905c48d23fb03dc08b51df8bc2178c55044a7895a129c5cd5007864e401a8e2d2850aad38ee2f68e3aa2b71ccc8ad51b582120b8a012c025236945868b08a9ca38717d41938634a37305540c551b581820fb22f5c5270bd61dec8fe51ab9f961e9a8d2c5a51fb545d60748466a2e720dc303516d8da247c28b0cdd7152945768f88af2a1f7160429690fa85d7160417551559fce451e3b785b8a283186461b513f88b216e2795c4f71e5515e62c08578a25717c4949511f8a4a2042882d1930b7608dc2b045799ff615e287dc5fd0ae93cae1d28f2a9f6f048c7db50d78afa1e0a867cf53187d42ee8dc8c86a173007c10847a18f421802856c3a50abd426e0f38554a1230e946b6507b8b463f6a839c051084141ae95a8f4ea06f164c2d190178ebe1ea431a5007a28e3d3a7f9c3971fb308242aa4fcb8f0a40b27d5c5a5237d3d5e0fc82e69e671c648ba4f29929a252449984f30b4a0e8a792c29d05a53ae62798a8a9cab178c72a4e6194e62a8c54584591e41396e2e782e29cab14948b04e3b894644c2717c0d920f538960ce8ff28f3f03443cf48838be2220a3dac36524991c0e0d187028f3703643cd41d381ce074a01ec03d0f6938569348f249baf168c90f4dc1833e48fa6dcc0d321ad36b607591b49b4f11b48b94d7589be45526acc31d22d934b614982468f2f10b43cb478f852a1e3a3c3c05d0f0d34662f08f5698fb07bc118420f80a2083a2d7c4250b5d0d2e14f834a860b06cc182403b8076346261fc3271f8930e60dc90068ef303343bc4c178366447a40ec4df09ca21ba208c41104de305a3e6c07100ea1f3c3dd881d0f99305e5f98c17013d308e1f483e708ea307e1b9848c982f007400f8255018e0f9a608c55d0fd1303e0ae84d897ef057426b85dd06292fce05980b504aa00c41f346938d260b8a5f7c4570a2d2f8e084848c90271f544098be31145226603b888d1e922262409c813226a1c6c8be4be380ee01d45f1859297cf07947fd4be38bca44fa409c5e500ee01d4409859710f22f3689f85929027204c2f288ab227e232e03b80750b252076895820122821da2409c81d1026166c43c912b0a4a1d943a588110fcd207603a80710402098c36288198bca189a409c807225614943b2874b0fa620460ff853c8fab232c3ea8819102201dc03885990b3620744108813070a45748954819979a20625f0c4ed2299)) (q (ReplayFast.packedGroup 6 0x5dc1ee8083229a11d426b814b0bca0f4451e8bc5177a2504202820108c60e0c3ef87570dae1ce608682e688c711d45ab83df229a250426b815f257a123490592ef008e2e6c7c081290e72102c2318e631cae0f2462a446388c624f41e483bb189d24f66cd84991cb11ce6210846701d603a439c92c5164d1ce615d81bd1c0d118e72984991b3105de1ee8083229a11d426b85e507a21ce40bb838307260dcc95983e708be11143b08b8b167643ec22c8b6d1e422e1a0bbc083229a11d426b83dd0e72052c2f2848d090e04240bb817388c61e5434b874902e6118c24f892908ae145c279893282ef020c23a914d09ae0f740bb8738916713cc7e8417788ea121c4598597093e1234084814b0bca191c3ca87530d2e1d2449e817701021084227851709e628ac2278475091a04242f286471f6245e412f82e6927b165c246894d24160bac48e9231129224cc29083a5110522ce2cb84e7129a0bac48e89491266228622c880f8be216942798fa68e73052c23a85e507a228f45e284050b2e0e4c5ab920b05d64bbc5e08193230a2e6c2d283a51cbe11ce0fd89d087bb020c8a6847507ba45cc23983830e72139c8d2473991c22514407891c88e712342438473093e04242ff930c8e3b080429fc5e924450f76041914d08ea135c0a592bd0bca0f441ee84050a7e0e0c231817f0ec212b459d453f8106453495e847509ae052c1ee83d10bca101495b846389ce139449443dd80fe0f841ee84750726121c24f848d0212118c239c4e7256d118e1c985970bfe3ca429691c687bb11d41c98487093e12340848597114217a41ee8033008e48c4210852d089e2f0430185a508c50f761c985970a62471a041c3d107ba020c23983e907d610e4018801f042614fc999871d146a2ecc5bb8b930402115c2798e628e3b1794969846d174228ac7e58b6c8a7f17948af8bae88e711cc20683e507060f7404183d10e3a1ce429f8a3517662d3c5c9820108b213cc2508f871e7a3cdc7068613248114fe26f85e525a6191c2e5846d0e962e8451582010a7d1ce65228bc91776080426f8f868e3b0e0c51e8bbd04021f7c3ab86d7258e2ba2239c3dd01061794239871d091a121c24f8739177628d45d9820117262d3c27985f308b23e9c2d28bb70bfa22cc7068939037e1462459cb9322a6044c4598031042604ac9958ae09167009403f83ed006610e40f58e628e73127c27885e507a2137c3ca92d30e9211b428b8459168d1c761e8846b0e3a28d45d98b93040213cc57082d91f5e0b8439ac6cf0e511c7623585e509be4b4a356c7350e563eba239c5e507a22ebc5cd8473219a138c4a0447387ba020c5de8bc508e62ebc5cd84f7090e123451e820122a6044c35683ed0062084c574812b26551ab65cd80c502522ba40918dc70c3237a2239ca3d07ba020c5de8201175e11dc23c83ed1736031427b8ae90252100e091820d1b3d020e041839306e60faa041cf9707a224f439c83e907d6031c2118439088a00c499985e501062eec87d86ac810709542f287931ea61cc47a4808321f62e94278912a81071e5438e87930e6229144598b8b08ae13c490d8d7508063a8c2e3847301060214712900e8e7324f479385970bca1ce45dd82eb0d5b2edc3c985f10b4a3d4c35686328e733c9c39c848d021217943c987310c8e3ec41e88e5b243540f639587348e73165c0128f9700fe0f4423585d50bb2177423b85550a9e0fb406380b50872111484d84210092026c7a69243063a07947ce830f0afe052c0be8325099a123c39c86130f563eac5e54f278b2e3e5c26f8e0d17760c7492082eb176e064c2d2903d05d62edc2ec854f1726184c7938b4e927b17941e88baf178a24f48afcb7f09c22e6c866c46d0f2a13dc866493d8b2e0bac5e08baf1f2e064c2d2893ca07b121c9898f2b8c26153a49ec2eb17822e6c7958b5687bb179493f83dd127a0e0c8af84df207a191c3a585e9239a1f7c2568b5aa07b137c81e515f946a2ecc5a7880f895a203c303493da4fe0f7449e4fcb8402115c972493da5964adc49e92cb063217941e885dd24e63f2c8af5273a4e605fa969c7950e72486a965c4df146a2ecc1008b930bda488a8d2d32d25a524f696584df24e624f21eed27f07ba469497e503da07a28528d2c59707260c648d2848d090e042424f91c726270e4c2468597004a176c298838126220fb407b80c508724c4c0b151a58b2e0e4c18c80251f2e01fc1e8846b0baa17642ee84770aaa0fb47cd80c7018a10e4222814b020a426c210931702fa0c3c7a6848f064a079424f857f0c0e1e0c8d2873309be13321eed27f07ba4bf61f5933306fe0dcc95b51c7a38e15521eec59707260f741f6837f0702123424385550212127c8e3c1f921ad0f761c98597087210841ee80b5004a01fc99b848d090e0424023849f25fa490c04d811302fa471c01953378726165c21c8421016a17fc2ec93370aa949fe93f9172a44740b47b087830b9a20b28b9ca3d177a0804911810926720e0c8b95339840246cc3ef85c9254d45ce247849f173645cc2f685cd1ec149fe5d785e524fe0fac5bf837f06e613843238fb115d20b642f782e32262042424f848aa4ff165c93f83ed0062007c1c0820b206949fe2cb85e90726031c05a84392136108457488370bb2123493f8047013520de16c8597206a) (ReplayFast.packedGroup 6 0x2e6e23585d50902174430d85270b022eb21fbcadb171a2dc4246847908be2d2c0958455024637741fb8dd0810728bc15d808315b52e469468634927b28bc2f48b8d15b60b645c88109127a0b8a5c8c2d9091e127c300878315bf1b3c17081fb138d224644888950b2e3ea420f844f0102025446f903503f216e43b786c104ca238615c89c691bf1764298852f24b2123225ec4bd072611cc2f2831d0b46237c2d1839309c228745b384f70be618cc3d289450d9e0b644d884bf83f60b8225ec47315be009425e85e5063a168c25f88df8e7a1e4c3af8f530e6223845b384f711bd23862d183d51ec623842c78245064a172c189814b1eb512fe2d185e509c24c945b384f70be611b431987a50f4e1b3c56482d90eba14842938b7d0b024afc2a944bd8bca3ea42cb841f01ca2dd422782d10b4612f40be8b27097e17cc5ce44bd897a47825bac43f08cd12fe98e8fa6897b12fc79a84bd1bf512fe25d84bf1c052c9e247848d0c26462256fcb2707260c742f28adf0b46179450e8f33205a34642c1878316ea0c9412c86cf048a4b741704b878ee21e143014b27804a2c9c2f28f330bd20c742708ac905b2180c2d185e90f061e045ba86cf1ea60914171863502120c9424685dd061d2dd62d187830f023f9c7a9859309763632593c5e91f52113c519c6030f12193c4784583a35a40b2239c0250bca28f45d78a33178a160c1c98b7f09c2189c36b8ae905b211cc1704b0785ba177a2c1c5e5063a2e6c27b85f308da2c1c593863b15d20b4416c8b7f09c21e4c8078f651ea61cc41928521225618cc2648bc10b3e052c2c085fd0aee160c1894b07973613dc51e8b0716fe13843c98f53187e2ba2583c2bb0b2e3ea4175844f178216942de876d1ea6470c5744a338bca28cc5bf8adf89c23cca519c5e91f52180c22787890c9e25245e0852d106e2ba24a4c5a50b7124ce2bd8577125311247c54025863a01fc0128443060a140425cc0c303723eca168c5972481020e8e183272519009604183d1229a3e5c1688025097205dc1f4844521f6375c5119327146512e601282d1229a020c25c8a370b4640b43c4864f0b72116450644b987a2375a012c2d1229a3e5c18e80830bca0f44012817707d2111487d83a30972139439e87930ebe3d4c90c8adf1722168c2fa92d689732d949938b7482ef0c742cb8393125218bc2a786132522121c247842102fa05da1d1c4df0971009604182d1229a0c742f283d1004a1cf4313875f0c9e1b5c25c85a3179a0e8c2c783eb0b9a0dfc1b9848d02120b94266c2590b7512e63c987310e7a1d7c2788d752436052c2e585c70b2a403c1229306804b009427284df07460fac9928ac70062007c1bf83730bd20b6492f848d093e04248fd43a3863a168c1d185f512662e542798fa708b22d421d1cae3159e13cc25183a285a3453418e808307a20b4425c89f1145e133451284c788da13dc8cb84c6899b28bc2708a1d0b2e24cc8c68a3e8973453404184b90999243e27b8632899f17bc30144cd8bca1e4c3988f530c4e1b5c39e875f063a0f4426682d9099e243a2bcd1b50919133e16c8597072624a495f8554899b133456d44b9810645341688f97063a17941e884cf231a165c1f483eb018e10e422280310af2251416c85f509722e345b88bad1696115479044b989c212e45be494595b61384564494183f24042267c4cf03f645344e384cf010645342d183d109c225041f483eb264a2d9c05a8445003e0dfc1b985e909ee027c8ab825d1a45133e8a684cf17622b6c5c682d905c224f636b878d0c09133e041914d0b460c7403f83d109c224f4192894107d22d9c063846d09ee3ecc8cb814b099d2506041914d0b460c741e88597128217d44949035106e2e7498e8fa708da465c267844f02964c5c86244b9a432149c974876509721d724a0caeb15a217a427b8d8d0f4e1e147a28600927b24f416c85f50c6a20b43d2493d95d63d147ed4933906e24a62ec931285a3453418e85e507a20b445178a0112662874270873d0f261d7c7a98731125124ce2cb83930c5e18f41758a2525d628ea168d14d063a17941e882d10e7a1e4c3af8f530e6224cc58d84cd8b46164c470858f048a0c942e5831302961332499c3d10bca0b4439e875f229a1e4c3988f53063a24a62c988e1048a0c94499490f85c60fac084837f183d0b468a6831d07a20b4449e82bb121e0c9c494490f921e0ce249ecb1b160e2c442cb839309ee0bac9748b2492670c4c0a5832715b6369c568492995b61384564859707260bac56892eb15cd243e37686eb1fce3d4c470c5a30b1e171431a42d1804a0f4431e862f0b2e4c941f483eb160e17a406380b5088a00c400f837f06e6168c15d809f05a2497c24691571a22127c084825d24d1118e2f286470e7a3ec436182e504c602048f3440b83f64b1a202c5ef25690f7638c86ed067905de2ec85dd06fe3e6c1f585970aa905ce01982db0d3d020e041914d08ea135c0a585e507a20f740bb840502e60e0c20593310ec224a2205c383081a4cc4470894d128a247422c87df0ea21dbc7a592c5121d05ce2028083229a11d426b814b0bca1234243810902e6020c23a840509ae052c998808308ea1234084840502ee0f7426b92bd229a23844a689452416080448e92ef126634f422c84f30632398c205918c880b)))) (q (q (q (ReplayFast.packedGroup 6 0x17e42d08f35843a1582795c44309f93ca60ae910e88030f5420046ad88da13bc35690469e4f178c94c4f21855a4912777c64f0de13a8e080812a9cc701ac6574e61857e27e272fd03d1e911cb6688872d1f5d396e15c85ba9cb30e0c9424e578b46160a729c3d10706106271bc2bb23ad3896279912a9c1b012c0c64e0388da13bc7d74dfb8b46470a6e8c08f09b5227e18a889f0621366e2f88b449b330aec2dd4d218e4a1db2500cd2114020afc4ae4d2185760ae44cb4d118b4617d43194c558b462f0638c907c964f110c1f34b07855a3fea46fc2d9128120de29685528d53071419e46778c4e1b5c17085c9226119d6354832c829b17d40a6463f8b4634622e2c2d90bde0bca25cc0b70971131e03c807f015a02ec8ea404394660c3a012c04307260c7431f845f0b8a0e641c8802509f6131c0bb838b0c92020c79b847f090a47bc58384c90c223baa31fc0430c7e171623a914d02ba136c22185c48c7f0094021839318a90e2e22b845914cd04465458a55022211b47d7417d8a4e16842c84111952613bc5454043863a20dc021408f8886140a021cbc1011e00942638043010712bc2528a68808700945e0808f098e05dc27d845f0086121c0888b271e7a1164041411188be131c2c08619032605f40c98a7f08ae2a8c2d28eee80872f04047831d08be009426384fb0a6e17542ec85dd08ee11e41f588df0a9e154c31487d51f3605540948b27010611640088f311e1a378c02184810c35010e02c836502ca47bc6bb804301de044433a86770c7e1bec0ec838b1e9a0fe40248d20964f29fc5498a8b08ae13bc79e48df88be131c2c08193076a39840bec08308b2168c79f817789e613c4541408394f2299c534808314d5023e2cb82d102ee2c9c7d4841f022a05f4047848708ce184c06088df0a9d131e5478a8514f62a6c98c83d5098d2f060128bc118ab344469e8c550bc24c640bf4d3d896212ac5424d23863a24f418881ab031134465538a9515020f548b04c5594f2307e2f0817e97832f040be8bef896a121a0bec597063a17642ee8477206a3e6c0be8896978312d42474a7989ca137c53c4bb786220c4c03e8a32973701ec03e8312960f0c74519803302b24c4256fc4ab09662d02519c2db05ba00ca50dc4e517dd207640e881291bf165c29788df00f2225a4a0c5e51f7524f60c4818d01c20752041c45707aa020a470c4e509be2b1a44bd24b083d2246072846690db0a7412a4025863a009441bc47523ca45340ae84db088612e4281479588ae139480045c5872614561b983e6804b13ec01244c985b614c42ef43a387aa375a041c4ef22b63d22012c0250726020c2f283a30992117c28a85c509ca1cf43c9864f1ea61e54407c4f30be6168c31947958b4644fc59f45c587320e441c98b7910da21c459985a308b22d9427984a11e7e3cdc0c9847f0a5a17f458381728a2b179427884df063a1cf43c9875f1ea61cc42e244c9804a0e4c04185e5266613245bb8b4f08ae2e4c283c79509e612847ca44c98706179418e84f10c4e1e4c3ca86d70e621d242838457243a3efc04081bb0316063c0a581091cb61322283c3931676116428b84a116d90e8e0128393010622441d185150a0d15e62d18d8c8a2b12c42f284e502fd141e44b8b330b46116428a44bd8a4e16ac8cd91be8747137c2f2831d07460f540bf84a3095a2cc2012c579097a020c2f280250a0e168c40784f30be618cc3d287a90e32193c27288370b7a1164599483789ca286c15c89ae901f179428385a316ca288c27284570e7a193c2de82b91375141e5dd933316ee1e4c3ca845717263d4c3a484f32256145c5db849f0b0217f417586290c350096012831d0b2e0b447d4841f089e01e404a880f0b46141c4708649106d238657185f51f4d141e2f280250b2e3ea4227880f0b4613cc8f080251f52165c20f808f16ea025403c82d10a0e142c5ca8b2710fe3f8446f8f2b1c6d20de46f8b27206a05f4862480f97760bac5c9880f176d15e6041802509e2137c2f2831d0e7a1e4c3ca875f1ea61cc43a48579106e17162d186330c7217142e3c5c7064a16447ac824525b518862c08620906f20dc22c8457167520de26f85e50f261cc427886270dae11cc7ac814b0f2a1d2418e8fbf0a2e06ec24f8189090e04242ee82e3062217249674579863a165c7d4841f089e145c24f8487091e17642ee817d1f3640d225ec0830af212f42f485e51122168c41b8d8d0f4a1e9c38c878509ca180444bc4a316c920de27985e516ca139441b48918bca4ccc41bc4b102fd173e0e5835c8af3009404185971f52107c22784bd0af217a45194579812a01e444b88df106e2b82295c5a51f4d12f626f831d09e217a430187830f021b3c3998f530c6e0c942398f5902960c442ee92b688e711ac2e7857887ef13cc58742f585b217bc4a0408388e612f451785a301060e4c5b88b4b08aa2b6c16c82f515be1dba17ac8e10b790af62ea847f0c35020e2d18a2f112600942f2831d11222dc449e8bb1171a17cc0418b1b15b60b645cd848d07ee11ac39e86270f262d2c7b292070c9e1b5c3298f5308aa048c29582e105ea0bdc31985bd03f60cac27c82bd24b52e6e16c8b8d0246042431d8b8d0be6168c2f282e30da61b3436a864f1ea61a1431a83251736121c24f8143169606ec22a91d106b9) (ReplayFast.packedGroup 6 0x4600884f310b94bf6098812f18814be662c855d19014bae7ed81f9048a09f2882c5230f4a1e9c3d487510ea6193c88252e58b324b766038554a5b70ae42c148618022218281ac09922413fce2cd8ff281a3165c81a403d81a200f289ac4e522694a9e2cc92a6a3bf17948ef45198bc61462892c1972249324611c8c90a31f145c8c78636a5a7178c38c52d185920b1c06452cf89c2191a966c2a32379358e6b18c8702623712965c07900fe107a95fc07b00fe136a95bce15196d29e653c9318a56b14bc1c8854e9a4728cc6918032a54f14c41038550a54b00cc0ac8bb6a54313cc800489f8356227a69bcd37186e4a8460152998726108293fc39108ee1232939c07b00fa0c52937c62b031d34ee03f8d3aa2af06e4188415b82b6455a934c0510a9d36e601f8db89bef00b46fb4d3b86e600ca08fc11f1a76302c09a8d2e823f497c08f8c26a4bf04bc0988c3c84931634124525988ea2fba925d31d172a13cc5d846d18da20b82921cc871d4e08ec73f415382a606240d48106a2c717d48b1522387c2106275bcc771d620efc75b521d9d923bc43188ef4a38f11f40ad91c724372c9c26d51c789aa135c1f3815b1f11348e08981591a45359e8e38d66a36b46d4624926f1c712b7e2588adea41707ec11f51fb8202177a8dad1fb2369118621e8460a41313b426a5207956616ac55851fb847a08dc62c51f799163aac8f3c23b1d05475e7108c8b026a37228eacf4d0066044c24451d1813210728e3d1c71b990cde7648ea7066e387a8e3c131191d46d6736926f18dd46be36e87a6a35703e407d85de95db17a45764fbd9f7a470a8d2c21d1f3d466e15f928ea2e70afc8b0c45522f1457e4e9821d1785456e046818aa2af11f426b5047a08e29728a9c57d0edd2cce22c84571665451e8d58d8ca1d30cbc874509b8b463e9a31fc3270c7d3eb62ee915302ba3eb283bc5252449411e27b8a5a9f6709147d9503d82ba136a814cea71dd216dc77a501188ee0e342434fb387a216527d6c5dd23ca3ecc26d4f658a4a163a704cc491b2e04d47044c9787aa0e1464b4d3589ee34d27afc2a1066538ee19383389b3f168c8d686069a6b11b47d64be38ea2451a5c9c2bb17212bb62f985f515b128f63878720946b17cc27b846d205218ca518d2cd1fb528ae19386551f5527262f08e3a8e5317ec277846d0ef61ca2344c5330d11256e1c6848c90e746ac2bc47a18bd21e820c1c1830a791f6614680df1fc51d7690487808a270aec7a5851306791cd616c85f50eb91c4e15c82428def410422e45cf8dee197a0c1c7550305171e14487d8897317bc952417f8bc605fa1b6c6011ebe47aa088c5cf019100961b68111004a2a5c25c8bab15ca0b6451c8bbd172e17ec2d184f70c661e9436784bf139913e669a876c89d70c9c2d192d0898b0b8c39a849a86db04441b68a9b15d20b6451e820105c21b4c35a89d116ae118e15c806b04850db625c85250bc604441b6846309d628945688a8516ce08042fa82d909c2191c2628f6489d714942f185f308da13dc7b48a7b143a2b2410082d920ed118e5478a2f15b6080416c82e10da61d5423191ae86db12e429285e302220fbc1b684eb10e62792275c1110a4a13ac5688a8505b2080417086d30eaa20444de44eb822212e41f7836d0be613dc4ad811109720fbc1b692f913910db629285e302ca2a3c5178b8d15b608042f982d90b4628ac27585c70e261d943d3858f1a220b8427c86cd07ae0db42e84a2b8bc6171c3234873944a21cc4f849c9950a404427b913090e717cc23684f722ad1cb61938ada88c72dc41c28b4a880702540c74111804a044425c9233080617942318bb317422bb426f846d0e321ca63948fae88c70c7401281110972100c91984fb22b6118c26f930f171e28c4091820d139207ec6cf44638bca40f49198c54880748cc3968a908223009418e8111097213ec23184df10e62e4c5708a3509e608048ad840290e7044425c846309be14944398a23159e080416c82e10da61d5440889ba90e713cc2f9846309be21cc4f7895b840244c2439c46309be256c279852508c6137c2e387a72135171e16c85e322be13162358be288c7178c3238fb10b8e45cc2318a2b25922b5a231c4f10bc61e4c39887190f4a1ca418e846d208e3d24439814b098a09142e684631f5e27d22e3c31d0b8e178c3238fb122c2288c9648acea2c3178c38c87a522c1256e0ff895aa2e72b849648a34a2c313cc84d515f85b217ec3ae4111897205dc08884df1526426c2d187a90c9e44fc5354111a022178c38c87290f4a18cc2d181111525455e16c91568e5b2a1c54f8a5308da1cb28add19d025600b416e9310a2af474c68851318b4618cc887d00b23d5426e688909a898b137c3c987310e321e942f99021208e1314192814b05ae0c42439d0472612408231cc45710e5171e26f85e30e321e4c3d287310e7e13c429285a30c72171c31950cd857e16ea862c7190dda354284dcacf0be618cc2d18ae0a0fb168c2f98bc0a07b17cc2fa8ad288c708042315017987e3ef67de92c6a02317cc2fa8a4c87ef13c41fb500fa02e3f6e29285909f9714947ddc5a30b213e6e0ff8f9a897311d40ae831d22b2136c25c808e9f670f845194f9ba58e47dc8f54f9584023d8e95391ea8ddf3f0c37782e29eb71b3c3404f598a4e)) (q (ReplayFast.packedGroup 6 0x109c06e834b19c20a549b0434b83da079413d834b19bd4d8e1a08ccea6c3017403a82471ffe19b40ca935f825233029aec5b719c14d6e2db8cd8a6b30364036535787862f7a957c075255d4d560c881991e3233727f7c23b17bd304606f829904760f0c60840018002002c7f753538ad6337a9a8cf8119ad4d3618e818e9e1346746614dbf832204b26c3c55d06c610d41d74c9b8b324a120b6c16d19360f0c784416d87760efc657416982da05a2692ce1f186e04e46c34ce9827204fc0a08d2499cb0c6c9a6425d99ca097412c8ce899cb339412d8d949ae736fc63f43f9a6a235cc1fc8cd8a6a30ff41f88cd6a69f3944741823919154d367c981b1061d408e811833aa6974d2c0e281bf117d4d2e4cb81bd11914b2e4b489531331366e2f98d9a8c73139431c48778b2e21da44ac07900f6430a43bc393259521c644a887709be21c244ac4e109ca22529a4c0df0d7133ce6798c3ea68f01e403e86290c560a0a916c25d04b635125f5c5e3245915d62eb85db0ae91e7e01a879e97d32fa49a38be504b22faa9a3c25b04ba311a9a2c0bb016e140a846c07d00f63112634c07d00f60c6c1894c4586320c4a3c3c787211a37025f4cbe9188a097c63443978b2e0e5a9a1d29505c94b6e2d192daa683165c2a753278a5a4c9a603c393180e034299fc4e90e314ac69588502a62b024418d859b05060a1412980eb262a00ca982d305244d04461918110a67b108420e838307a2460299dc31b2676094c021533b806605845db4fad871a0f84890436b82ba3eb4861836b06213f662cc83991fb14ce614180e301394cde298820701a14cce2cc914307260264424903525224ccc44b926b25694cce1c98849206a10e404c831b229a0574855818aa653139c38c517f88b229a2416d17f105908960ed82390449472e2f791cb258d4bee4b98a9703fa279251cd32925f628e27fccff913794cc62e682e082234b44088532b81be0b127f6cfed0a7519d614b82ed0cea089a887d10f23153cd62fc8f349d973a0c6e482ed1d95482e819920a9a630ac46985327a00615fa992c1fd23d54c662bf931783e23ff2989c2531f25432600e90c8a623011c051530f808e00cc08980a2a5d707fc29f52cd8b2e0e4c2a752a38b321542944c4550b813ace1e48eb2a2af0e4c2434e7388964b32724c1b322ad3906720928918ad3906720823b04723922720ce41047a39ca946c05700b20174610528b8c5a062a011c0310052008c00e831d0085360e0f28d829b1b13c46c651e98bda13bc7d1471186ca0f643888388a033013c2434b8788da47a2550c44b203105b60b68aa1170d155e2cb8556a43303dc07d84d6a42b16942f88fa682db05b45c34c11886a30426f6c0cd00d933fe21d83b699e74a2c90a4b8799fe059c6794aa182d637b24bcc9d512f208044b24a5383f607f455049f3970e17024edc9db14a607ec4f949db83fe07f44ed51ffa3fe0322908d2a3028204d46e251d3a3a6050409a8dbaa3a7484460c4497a3a6050424b5211826e31e28e9cc53026e304a8aad2ab05c94526015839aa24746ac08b50c7a13e0322861c3210315409e09b8bf8936b12dc0b146fb80361bea4b0c1b7025924fe4da808512c1084e02880330722084a35cc1dd04b21ae237dc02f073519a637d8668921b24fc0e2890ca04314b4813500383da0a947fd4101902a08cc08080c3025124f649e81a90311003600680130f393f367d582bf25193efe1b98b269f6b016402d82f69e670c6426b84db08860dcc8748bb69e470ac42e044b98bca12e2109c05104253b2631482ea9d1f176426b84db07022c9a31bd1d30c6d38062d18be323d5252622a83850fb316e4908853a8d7706942f5c4292245160e7a684868abf10a40d287d889831d643d4442f88aa25220f1c5a30bd21784293902d1a32451c2c192db0f061e240d282bf056a0b047f387590c9e452490c85910abe15844a4842f00ba0d9c10e867303c61c542f58f3309820fcc1eb41e383c61aec1234d7981be10a47f14d318a4a1d543af92eb0a79223e8aa858e910f014469d487f8aba3b823fac28b0fe921862fa8fb51f89217612880249067069c03d80e9200519be02b866e902b07c411847bf8ae60eca3aec07d054a0322324c1a3218d143622b8fbe892f04d46ce44699cfe0bb4764401781ae01b2008c017096a21840088648817b17cc7da9020802f125c00b80c1017a140c234805f1bce32d40988d78892f21fc430850d094a005c24b450d802e030405e85030a1a125e24b888e8a1b2184031805f09e6221c6f381311a61125e32484699f922172079c15d0bba0c4200bc0c1017a140c430930f10ba192400b8815111e20cc07981091f9a3a3c3d240f3906612c43ae4017a61e217406080bd0a06005c06080bd0a06221c3248861015e018402f80f3094a3a746f381351c6a07541a887bf1d8503ce031805f1b8e3bc424a8ede802f008400b90c30042005c08b88610946017c6f38887026a17cc43084a300c23a7402f8de700c63c8c24b850d017a02bc71a81d502f20cd4700819b01e611a40a7868f0f421b8c14b832c88d3128c2f984df08d14c3e06080bd0a0611d4010801722b2045a986c4e50e314c260ae9307863a0c4243fc4b110c11d76030805f1d3a0bb46f3450d8f420bb43ae850c90bb218427984f110fd) (ReplayFast.packedGroup 6 0x83c66a85b1198201640538073033608946648787199a37049b385590152337424c84330ce61c1c1d780131fde1e72054c0270f0e33340548021035e4d9c84f80c90b62083c66a8cc102a2109c3464151804e1e1c66680a9004206bc9b3909f019216c4660819b00e6016405380ed0cda1a2c34781508f0f1e1c67085b11982008401381af05461d9c84f93750191427e3c38ce10b6233040cd8073041e335402c80a708461114225843f0ce6335c66e8cd90e0e43026e0c78719c216c4660819b00e6083c66a8059014e33349b3909f0ce61c1c6e08445089610fc66b8cdd19b243061b3849926ae0ea26e0c1af0f0e338466680a9004e00846e0509f999a02a43c38ce10042009c0d784231b8342cc0644929a1be3372347c4b7213d1a368d3937281534d9c3c38ce1044a33242d88cc10336083c66a80a701da06bc06382af0552334466582ed0d1a1a3c0a88433096e02a23c3c225199216c4660819b041e3354053855d086a1e1c6e08ccd26ce24a45ef82ed271a33426e0c787018e083c66a8225199216c4660819b01da06bc14e82a1199633440ef82ed21a21e3c66e86a70d1644440a84787841e33541128cc90aba16c466080ed0042009c0d78dc1019606d40648cd9087a10e466e878719ad37061078cd5086a0894664855d0b6233040cd807300b2029c33886731fd61c1c4948dc1199a3fbc05f801302460eba6e0c5b1198208946648929199e0bb466881af270124a61078cd5086a16c4660819b014e01cc02c86730e0e19c47f5822519921574381c0ab0452004c1d5806b17bd1b8e1078cd50b6233040768021004e06bc06581b50192336421e843919ba1c0c66b4225844a00b4118422599be15b4112468f8b623304039819b01da029c02c86710dc619b434590ed21820594892833503a23312112c20f19aa338421a85b11982066c0398059014e03b4017802d035e1a3c66693671ff619b4063868b02a212dc1f68cd71b8202a2107c5b1198200bc10781a321b23372107c5b11982083c9c58cc9199e0bb46688bdf271208942ac80a7035e4e344948ccd27030d041994929805e24a4670802f0b6e4e029c6c2a1054e3334665936704764aba9c5c2250ae6337a9c4c02f08463e2a9c2ccd12346332a873c5b11982008401381af21ce03ac668908305da3322870c30b1995089601783b4841f00bc1da90e1088e33742d88cc10846068c21d8cd9036a029c2208cd700ee01643388feb0ab22f7c66f857319921f94113822508f2332c11d8cc7091a083c66647bf8f7e337a696cd2d00d9005e11d80171a5b000c110467d8cfa1f92347c29f06051a3634786e30d7a1a3480a81df05da34b411082b721814e067b98cd8a47b335c2ac9184a22712dc1f647678042009c0d780cb036a032421f8cd88c8b495412a45b1835e04b2053c0a7050e0c0e0168ffa8153141466e40a7850e332414c8ce10b62332414c8ce1088a335c2248cd506ce112c66e80210522332c1458ccd052e334405480a701da00bc00d802714660c2c1818cc31b821a343b38cc703b6191401b8bdea1e700c41da50d1853212642ae923c853710ac14d900c9efb3344784c1a1198206747844cdb853a444a00bc23b002d0a5614a81a503323344662936321e50a5621a829500ea43447be855d19b53df603a8295086a01740da86730e0e0f0c0d78f7ca1a301740da86730e0e0f0c0d785591efb4e040968cc084970a7c167825708861e4466b90710dfe3ffc8018ccb052a16341254f7999960764124c29504911e462ac879119b721a466447918ab21574670844b1ef11b967f587e483df3e0466a41af97be337c0d78cd51efa33842b58ccf0dca4e120dac0d917bd06be0f78cc90f2233040da8cd1052e06440d78cc300e64de466c81a9198a037402d8bdf0786109c806870119b643442ae938919c143463f483ab04720d8c6638ccf19be43446695389818a030c82e50e58776439266dd37919b21e4466081a9198a06dc66e851119b60f042488b408f234dcc9bc8cd9084e07bc66481a7035a06ac5ef8cc319ba334406c84990f214e1e1bc85aca6f303140588466a227099c889536781ae2f7a0f7c1ef01864de218bc573045d07be6609371198a06ac66881ad19ba07bc9b3863119c107be66281ab034e07bc0f68316a6cf030c9b3822ea70b336c8d48141035233127bed3851efa33129c2c135198206d466881b70c6233729c1c37b09193df67be8ccea6a310d4218935119a94e0624c83ac9efb031405880c31efa33342db846719b14dfe801807519954df613382cea6f7036433753799ff600b409550a181ce42829bbc42506ca0f6294ec2ad19c2031c06186310a063372007c1a100b20bb4004900d0cf64054007822880130024005929ca47b08a433e923ca3f703fc8fd537581ce4dce6629371826a2f7a9b7d0df19c14db609a935ea6d712649af5369846a4d9e2b68cdea6cb01d4149900ca6c3469c21384250856335466b8ce126a646128cfc375233d4ae60d1819f1e123302878c5b719990d2e8d38bdf26ae08f401b9358805308ac0f781ed03ca09ec18d830f21e207b40f2831b0506166c0f78f9304f6332c1158559006200b40148061031e058c25b834b19b203ac84c92b923fe337466b843f02523384660858d09320f6a1a5c1ed005a331412b8ccb03b2))) (q (q (ReplayFast.packedGroup 6 0x345ef80c119b20f0c0da8e6f0c82338405f8cc907a2092c22640c1801a108c06380c10176337c5ef81af0026440c84c843919c20b3c66e8cd7063e046c01c803719a6331c2a58273231a162a08dc25722060814664811b198e336c665858d0ee9046e929811b039908161b38205075e1bfc7ff822d20063de2102c009035e4daa0e6c25724a6076c35382051ffe14dc2c58249243e09a4665415187864d62093c12719a100360a88cc90ab2003484a8ce10aba33548c281cd19b236b427f9121059907360068f25039907669b68cc4839b337c006909519c20544664855d19aa15648c28cd717be332c0e68fd719a507362c6844f086200e41e483f90e2214dc2c3400d82a233242ac8cdf001a43e41678ce1018e157466a83b319a6161c8c281cd19b236b42cb841e839b2f7c1e487b2801b054466482c70ab2003466a855d03263382006c559035e0734223800d08923382006ccdd26c600320e6c063019200ac1dc41518ab2337c14f9089046a054466c9103059e0c7c14185990b0d05462ac82351996064c670815119aa2f7c14a879119b9054614f8020824f0d146624125999a331c076c29d26f902a616782570491029e66a8cc9051601740da8423001206bc2db8ce1088a112c66b8cdd00ee0d9c9ab92b9201a1c049b583a8814b33842258cdd03b201740da842303ca07b46638ccb04b24ae42e3402199be43cc18b401397be004c6628009035e4db2009c0e916e9003e1b885ac801b18c466840098b6233041078cd50152330c0048433085a109c66e8cd719b2134c7ba9372801316c46608021004e06bc0048cdd001e0034670844b01921a3400980658d1e3312009c20f19aa0a946649357004e00840068ce1001233747398ccd00ca2f7c3fa85590b62330405380590026003c0a88225000a068486f8cd080cb003467082a51992002466e8021004e1a3c6628e7317be08ec666400d8b6233049b9800f001233740068ccd002616c466082a519920544053820f19aa1574382400d841e33541528cc90aba002466e800f02a2004c2d88cc1014e00840138fef001a0654662909717be304466c400f80260a94664820f19aa16c466080a700ca02940938ce10aba003c66882a1054e33346658fef0b6e1a9466c86af0e0e47046c38cd707ca334a052c0c700260a94664800919ba083c66a85b1198203b405281b526ce336466690e705460a740928ce1199619fc2ae86e4824f004c1528cc90b62330405380ed055e0aa46688ccb03420bb4849406580260a94664800919ba02a466185b11982029c07684d319ae01dc032812719c20abc66881a120f1049e03280a91986002466e84d319ae12dc00982a51992083c66a85b11982029c2ae800f07b633442c682a7199501960638013001233742d88cc101da02940da936719b2333487382a3053a04946708ccb0cf21c3c3244013854a33240048cdd041e33540d78013036a4d9c0a88cd9199a031c87382a3053a13f46708ccb0aba1f9494086488027083c66a85b119820a94664800919ba00840138013032a06846628cd1039a2f7c6708065212e33646088ccd237a0d149244065818e42aa009c2a51992083c66a806519a2004c15082a7055e33346658ce100ea077c2ae8fef24b5004e10a85b119820a946648013199e0194668820f19aa002466e80a919860164053866d1ffe049c10d82191fde33341a0830b1996091c12b82cc84370a9466480a91986029c95790e0824f15642ae936e8027002466e812700263384112844b20ba089a032c20f19aa16c466082a51992016405382ed00263384112900d0cda196c80a8227074a0e9c0328d2d17bd01961528cc90b62330402c80ed0436190c0328bde844f16c466080a700b2403480a8701054a3324107870319a9004e09382a51992002466e80a91986083c66a85b11982016405380210aba085480680ab0e0240547f78229199a004c85283ab26ae336210ac00919ba02a46618021004e06bc03b8cd70886134c8634127801233740548cc3035e031c10a8077024e335a10ac215199a0a9466485b119820164053900d202a089c67082a919963fbc7f24227841e3354053855d1fde089a10ac2a51992083c66a85b11982016405382a3053a3384665855d00ea08543f242a58012337418182a519960ab46708075014e0a7c66693670b62330402c82ab19a2068433987150c92031c0d785048c9302a4661820f19aa12dc269879719ad073622590aa82a3008401381af019606d4064843d19b10026016800919923ff46688009199200b494e8ffa801316c4660800905da19f4668400982a233341078cd5039a33842ae86490b6233040d18499014e03b437180090cf519f60a88ccd041e33540e68ce10aba19240d79381199d19261078cd50b623304076829d0542332c66882ed0cfa1922382c00f19a2333c1a09042839b054466685b11982068c1078cd5093202a466180a701da06bc1518767044a19ec34782ed198a33441a280e702b20732112c0a9198600bc112468f8b624dc4660415182a22f7a345c55d1fde00320a8d3670b6233040d1820f19aa12640548cc3014e00bc11d800d0aba338466f8151044b01dc66b844502c20fb20a8c5b11982029c0d18ccf041e335424c80ed0cf604d48d482ed198a33441a182fa801b1c1400683ae8153) (ReplayFast.packedGroup 6 0x1734290839301a20b7c246407b8b321552033cf83081500ae18e802a80cb0e0c1e8903480c712d48ab405f847a0f3a015d159207a392404740218b36009200bc095072a107a009c59b23a1002e21481a50cd50026190835c800b037488040018b6233045ef821f000a00040738ccd0512332c1478ce105164da46644005800200149b08064800b16c46608bdf026a33140028ccf068646a417d8cde800b16c4660800117be00ac5ef8005047a08ec03d8cc703ca3322002c00101962f7c02b85b1198233440d0800b201a40543358657016a018c669800919920bb40558017004215640338151000900262d88cc119a206845ef80570002032c005866b0cae018c66980b3001206bc9b68cc517ce004c663400b99a216c46608001016602bc004807500ee002c6658cd700be331c0f3888719a601ec03186571fee02945f38cc8814b0bb4110407b800202cc5ef823b1ff63322031c00117be00240d78029234e076202fc5b1198233445ef823d26fe332417687da8027000405a801280573334073821e804300040658bdf00ae33648d380eb198a4494666401386961efc66a400d83ca467a002c3b319a9000e2ac83ac800300040098cd900063354031800d0b6233040d0819b034633446618cdd00f635bc9ae400180263364002800319aa00340108cc905162f7c11d93670056334c01c83c90cde000403b923c8057000c66a8371000633547c5801319b2000c66a800d08924d72014c03907924d62009c01300063354052802919ae33840018cd5087606bc031805f0056468c665858d004233240ef800d05162f7c11d86a50d4e3ffc126405f8052335c03b800319aa10ec0028063001a0084664828b17be08ec9b381af014e4abc02f9384814f000c66a80a58ab233fa02fc005001a0084664828b17be08ec9b38009035e0814055402b99a206940cb8cdd217e3312014c00303dd00169a88ce1000633549a991b68007000c66c8005001206bc9aa8cc5025233040d190bf19b9001600481af0252000c66c800500263382002c00d00423324660800319b20a2c9b384350d1612647bf8cdc80070e74006802119920a2c5ef823b26ce06bc60880a70786109c67087e90ab200a4665807d0552032402f8cc100561ebc02b900d0cde001480a800302460882015c1a1014a3342014c02119922f7c006823b0516109c9b383c30fd215646088ce1073a029c004802919a20abc01580a5198243fc03d8cc3033e415466e40a5834624a2015c0211992077c03a842717be0f0c006828b04764d9c02b8009035e403400290150442048c9af4029804233240ef8075084e2f7c006828b04764d9c02b8009035e3c248069015040a0882010c00d00420ab4670935b20ae0086030800d17be06bc0108cd9200a335c0158cd5005208f45f38cc68057008466c8061035e10ec064802b19be15cc88340298042336403081af0052337421e875d0192332c00980ec8053008466c800d001206bc0098ce100520a3c1b3842d00ee4d9c5ef8057001206bc8068701014a4dac1d740a5851e4d9c03b8bdf00ae19cc38a85a108be0fbc1ec402983464d7a010ccdf001a00842b6935c8043008466a800d056206bc878822f014a48aa006cccd19be00a40068cc9053e00862b98020801b02fc66c8ccd0052018c0d780a9001a10ac2128ce119ae0a8c03f80c8801b02a46678ccd0052018c0d7800d19c20a8c84a80c906824232006cccd001a03046658291017e33640da8bdf00ae046c03a900d202a1f94054802900c600240d7812519ae01fc06482a1040a3342092c0c119960a4405f8cd9036a2f7c02b811b00ea19c435e81df0b1a093208dcccf199a43ac7be40a98182332c0ef829117be02fc66c81b5199a00a402b80c70846111c220844919ba335c67092b900ea19c435e80a881832f7c06082390249030605f8cd9036a33340148063001a06bc08d90870182108c22384410892331c66e8cd719c2076c03b925305323fac0e6879c823702fc66c81b5199a00a4031800d19be2f7c02b81af199601d414886a5202a3fac093811b0192108c223867119ba07366df923b1981046e665807f0fde046c66b4127999601d40da8bdf00ae0a8c1508ce119a23df414d411b8ad603b6670858d0fe103060768ccc817f3334014843b08cd00a605f802908cd02fe0148cd5001a06bc66c80c119ae046c665807d210e420c66481cd00be33045ef81270f360a5c05f4127832a0684093411b99aa00345ef8cd90182335c107821519920a4408d879b1b7e330210ac029035e018414f91fe841f030466b8cd519b2083c81f8cc8841f00345ef90710dfe3ffc0ef82910f3642546708f7d04920a8482d40c199aa33642138bdf036a00a402b8009035e01fc8418cc90182073466582d3212a0a846708cd11efa4d9480a878f040b0bb49af41cd835e49dc843411b884e2f7c0da8057199e0d046688f7d05da4d9480a87e481832f7c00481af199e0d440ec40bfa6c63342014ccd5018e02fc1678bdf035e03041398cc7047233244348029045903060638204817f003466a8bdf0182336405f90f9212a111466b90710e0e19740a88037198e09cc0e640bf884633545ef800d018233640da83c30c8239bc0638ce1017e332408d8cd70886337414a8ccb248e081616981cd86a6333a08dc42319aa)) (q (ReplayFast.packedGroup 6 0x2a9e2f789f2898b048c16c84c49547305411b8c12842b08548e98141026e125c11b8c14953f08e46d14a9b8b4236620c3c09f030d2a4e2cc8f6c9517048c6c54a7f8ea21b3c99888108d7b0b6435e4a73864602642cd828488d311a46e24a638bfa187a1ecc5ef07b1295611d8cb492ef08f463149658396456a494c04f1c19041623a81048aeb176c2eb85dd0af63c842ba48f3842e0bda452c5970726302241bcf591a4216ea410c5a10b1f163c2dc41e58a6207942a8481f87ea1de23ffca3925f51d060bb8741151d1fd6038807719ed1fc621283f508ba410404547ef80ea01c403b8d0a8fd33d3424647d9892a124c75d47b19b861ec46da47bf8bbe1ebe23e87ae8f6316dc6e547af88f600ca3cecef50b6e3a9a3cbc965057626723c8d103018e1c1a2c8c6030f063f9c1ec82590b211e3e27292f0838702d40e1478798f616dc6594775834635e23b3c44507cd1d7603990088e8f2aec57383a515a11d0627b8a848b1f0fc42c7473586320c3a399cf4f1eaa470a395cfcf226605f238ad22d00011c4603a828920191c1e07584668e0b2b7c2528b588e0740cc121437786ee3eaa37fcadf169212bc5ce46e78132166c44b46e5848e15fa371d1570bb203420a4c4af02911b7e15f90d28d7b17bc6b5401980324522357c52d00f51a1e06986868d4b301409c8d2a8d1f0cec81d902c8d1b168c8f0468b81ae1ae2343c3f5084a192a33fcd3f25fa363a33ec297052639aa33ccf9b139519de22c845516e10bee2f882fa8ce717cc96b466d89c22e1a2d3c02d0b4d19261f893768c83109c8724605888e42aa2dac0351bd916c6222906c843f060410f422182f208822d6c31d254916a62f286768b4f006c8e3458d8be634d228ec5e50e69145e099925e8a0b139489744ff86e24e0a27ec43b0dcd13e659f84f316950ec67c083b10839134e0708dce899717842f28a94893b01347e3449b822e013c444433f80960dcc207839a85530cfc1a3862e82db0aa489b40ab815605b41e283c1077a3262055c0ab09360f2c1e38ca289373bf41e68c94815702ac77f444d8ffe3b6a21ac11502261a221d4c2ab04650d2e158844f0b81047654d8eb9153629cc08e8a63038a11641d4851d06961d1a1fcc4f3231d0f767b7802487530ea4545439d857e0f7208eca9b1516129454585f3153613cc08e839d154e0fe421a84e7229a23ca21ac39d183e2a9a1ceca5515162a6c279844d14fe139422b85170e823d4c7128aa30be64b5c2cf87450e561d0c3a881231f5e12742e5839d21f610d2226ca8b09362a4c236844d14a9126e52a8a8b0be62a6c279811d0246113423584d7233a379c6f4861924011136545863b153613cc7d7872b0e8a44ec7e8802111e511261e8847524110fe654585ed1536128c54984df089229fc30091e90f06113c3998f4907a23ea41fc444995362a4c26f8457089106d609181b488932a6c54584a323d22a4a220c5a523c110d654f922514e510ce273864687cb16dc19e41c38162140a08eca7315162a6c25284fb08b2047455384b50c0a1b7c3c187890f021e2c27287510e161c9c3a48a7f0a3a11d4444915707062a7c1e7853b026a172c24d411d94e62a6c22c811d0386140c21e8a7312ee01ac64286191965070e5398a9b08b202c40db8f7f07ca29520a7ce330c32387208eca731536116425284fb096e207c41084330a0602c40c881ad036e06cc82f8f7f1c62377c6fe8f3b038606fc08e814f0b4e16a47fa443394e62a6c22c84a5087a398c4bb4431835a42a21fcd2d3153d0f960918dc30c32378a1edc5a5220a44aa1ecd1ad0c050ebe29680d0875701ac1e743a9895229ca1a5c64f069617021d3c59b22850e1e2918f3486cf1a1c397434b857e25da055c0ab1e350a565388a5914920a544b543178b4616945e543039c46372c09a8c8c85f7149c2d58560841f0ae410742df8b462f8c913425d89f216e2030c5a500c10926124825d19cd02a627080a883ab039c0ea429b85362552153c21d02460bda10dc12304350a6e15386cf0dda27ac14d89f9057e38ea14dc29b054e1b4c3ac875513d6277c50a911f14220b7c7ac8a1285bf18ec2fe861b090a20da157c4f31f5d0a6e15386d30eaa277c157829b03fe47ac50a42af854e1b4c3ac89eb14263d6450a42a793be4bfc4f542a583fe4b5440842a389ce235a150ce131b4a04d462c429d8a8e161a14dc58114210a561938fcc852307fc1254089807e0e1c33480888497179439e86270eaa1b5c125424d84021d44367824ba66214f2124c08104ba364c12f8dae848f0df47c542299a22402c91342278316011c0c442258b6a423c187422181ee069c0b1421f81c2011c04e421b821a050c7ad91f0843329e410c8a3516662a3a10cd17f1509085610a8219186a08e47084219847a08dc61942159c0e30c411d8e04841f16943d888a4840b115c2dc41ef8ea21b3c914853c83bf3a847348239197d07666208511197507361ca848c836b181c0a186850f1506be18d827c833701ac6454127805e007c08b412580fe110c8dd411b8c5218b41ac40ed9b8635840988c848183358c0608d29027e306a060c1390266300a05fcdeb197a04c46bd40af996a32e43188c8e815705b41e48ca481530f548cb84ca80c3148c3ec400d80c20032053d2111a4902962d085b8811f) (ReplayFast.packedGroup 6 0x17bc300878b0d0a048c0da8147021208f48b889709563139c60f495392a62664501840b14c1254e8f5852992a64b2c0fe89dc8973149436c85ef0bc20b6425c90a31f6a14a44c9434b869629ca395cab11f9e16843958789048a193c771827c8abf157c2dc4dc588b2287246ad1f1021a23526d1c45916f51916095812d233a404c07f802d018619121b6c36d0a4a4c140fc83831b45370627291ec830f04b48ce9031016206a40c348ef837a23ba6dfca5b23ea24226c9ccc504a6495a2e8c5e10ba24a4a0a9c12b025a03fc0a945d18ba241aa665cccb124114e66c988f688e74a4c1c1853908e536be2f2933e9803480c6004965863e25921edc5f107b50e5e5a683968b4f00bc2d34b4d8a5e2d323fac0730fe9256e23b895a99bb02b466e4cd7a57e335a002c199000933860dc92b099b701e466d4675834219d2634cc6919c1010e5cd80429b5b17dc85645d180821b6416c8fb50ba1368e49e8fb32069364e0e2890091df071447748e78e66239a372c5d50dc9363e7c084189b0f3c5479683bf197d361624185de8a5311c429446a7a35e462a321c2451f25174608585298db2048c7dc82f703b60a5c11186a70c8614a423785d08e67168c399409f8162027a6bdc6290c5609f242ac68910a935be095903108f2122268cc12d202606a41ad49198b2e2462665c4df12452dd61e8859291f7138c46f4157a466055a461c15f09b5058e16e81628313062427384e915911e3e3c789b109ce230a0c4c8fb09ca2402046c32302b216b40c68f93031202341a49249199511262bc84490b25143e3c98f53187e0c9c2879062969f0e446664b4d871e4d0259cc52d24ce0dc4499465589ca19543394a118726117a48ec1bd121924661c9918922ad055e9708baa813f07241908157044e027c8614861a65a2d5a42ac4750bbd06ce28181b309b5210e2ec8435091120fe6e18135190920be80c84888d1f17a426f84f11f4512ee0dc80c88673139c536412f825e0ce481687830f121d447f3864f22de12ec50a871d023904be417902d0f023d4c3c4864f0f063f9c3a88257067204bc18c83350bc21a3c38c883f0b36353448e84e716ad20fe41f8b3b09d2247241fc5e90b4621cc8d891eb1f96462c7b285bb0b7210a40ee832b01be0fc442a85c6905f40b43c4864f0f063f9c3a88339025e0c642f0871909762d5c41584df0b3602641b58b4e897717a42d18873236247ac2dc8f65008a12ea415cb5709ca2cea3e0c45716711e8617e8ef28d77168c102468f905620bc6b785bb1a32451c2dc828d01be1aea19cd02d06722af21ecd1f512310ce63c08f530f12193c5ad916f0b4634442dc850916a504be6bd812f205a1e0c3678339120e47d452c4339a05a1e3437a87810db23d4c3c186cf0bde0c9c8e18c3f108247b48c5868f067210dc08e8199239647c42e2816f0f82401a097c7a11af617bc0978843107e2964430832b06522c0438e902d0f12193c3c187510b4621cc88f8b7507b104be81687811ea60c9c2f7918b025e0472430d02d0f023d4c8c58b00825f40b43c083270db21e0c36791f122c604bc34747a19af62bf41938a6f05b228445a6914d09da1e84430813719e528466bd8afd14de36142708b371b0e284415d928f09ee2d0a6c3c3270bde2d6c2d1918b1f7a1eb40fc86f514e60ac471d4d85864e17849288b429af72af46bd88f9149240b48b7871d0f1213a44f58ab5063635bc2cd8c8f158135ee55e8d7b229a13b46b791469af72ae4524902d22de14fc38e878909c207e44f5864f156a29cc7718d6f8b462b0227cc4f909e213dc5a04d6b8646358e04c818a817b048c05e4d4d8b46323a6a2c4e72071086e0df84a5043534fe3a7873f1fb534ee15f89a09a6b33142444d31a432126a59ac90709ce2bea0e6c8f909ce2aea083c107039a00ca48bc8f909c62ae2489c91309d2139c59a4913922e13944894d2d81664452695c04b05a9125e24b8c311c1604e46c24c31892e30c2694d11b06b534962db8c8c9a474c0c794434b86962122239c473097113162fd84c4941b283c26f8a0c9a4329b42728a6699ef0ac45394c9580960e6a49ec32319291fa6853827c8f6b467449e46e58bb2177437244bb89761ed2050c0e30141004600887e88f7f00443df47af80221eba24ec011093910d60088434824b0044092468980221a22443c011110d0446008811099c3004499d436b80220daa66fc01122a13376008931499b7004498742138022084a2c1c0110b05010e008804299b300449684cd780223cca419c011106533560088e728b5b00442d64cd38022348a668c0111a75333e00890e8999b00448ea4a33802228ca5dbc011176d05ce0088172872f00441cb469f80221a7a665c011244133260089126998f004484b40c980220322019c011006533160088f4c998707049364cc1837a0cf265ec3d517d5328e3da85b89933166c90f4c958b3602641414c8f8c9e34c42dd4c7b863e0d7a61acf131e0e130c6fc40a3873248c424640478146484c023848c81e70c74079903c9823177481e4c09863a45aa602c2bb12a91c166a88eef1b311bfe38286fe8ca3194428f4c0180222fdc8ac82530f5d2f8e0738f2497bf47ec09441b5895606d25c3c1091ad52dd66bc85b89697399c65a82391d39053610e814c967f353460082391a89))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e5a0fbc5df03ee33124cdc99b1925317e1aa8c5f046e31d249dc2bf127534fe69f91ea9c1f400c6d44da190d2002249dc2b9140d24ae6d0893b09c224aa6d0c4e909c62de2689c8b909ce2572558c4cf24c63d622fbcab115b217dc5784ab18bf217ec5d34011a2d2004246ccab1239a139446c4c799c1e368409a8c56929b25342738bc4917f3adc68988be912f225c25a8c78928f251c2738bbe9b4711546d14e0d929613a45c44e0b8bc64192703c45908aa248a702d27b2535054601b81509a871c546a14dfd8e4a1e4a2b0c5230ac11ed62dc844f0f691cb63968b1a97d34d242dd4ab39f4a3662187c30f066606c618781b1062908be063822e849309240988be88cff19fc5598c0c9bf346744b0914a9bdb10846f5d283083d1efe00f803100fe1efc1f44de9a67209f2585cf43161537562718dd389ce2dc26e8c5e31f092ea65e284f3175131e627d8c789b7f048c6f54dad9ba2135a63cd24b1de131de1ab90c298e701ac4d74aaba0fe1c1a4fdcaab1569239e4fd88e691ef23dc63983cb079a3ac2639cc77078e31ca47bc8f718f10a7e14f92449b3f02141324d33898632b233fc67f027604d4699489d913a4ada557caaf1855344e1e483c31d5d33965fe823717fd2ca65948ce507960f1c6594ce5993e0f347864cb788b211544d84c619c4e327c09a8dd4896712cc25789d298bb377c6e98c26973b13cc4d24b299e223ce41e48cb696172cf422b8b5895674bf46154aaf9bc60f246ea499b98560bb4633487190e2266a555c457157526464c88c58912f225c37f4a63890e21dc6624a479932162a502c63b14c5225e56f889693fb39fc09c8da48cdf317c1de8c5c819b4dec33780cd1a2521fe181887f054127ee4fd8c6107963a224fdc3cd078e31724cdcedd2582321a4c8ce79078639f24bbc22d1ffa0d724a9c9532552314c11d8e4692a739c44bb8e3e928b399c761823d196923de7598ebe91cf318c74583c91d2923866318e8b077e3a4246ac0b30186073a467d067039d0df61be8f89048d1e8e3d191ea917f31cc1dd8c74913b3854754482181d6445a3c3c787197d09762d1825c889b11344108e171909225e25784a9173921c64388c8507823202438c3c5257520a622f80aa904f322c77683c31dc1208644e83bb18fd03967c79174813731048a08c3c80230044603404989ca13842748934802321dc1c9859724fe225c0248011266e026c05a80e507da3ea23dac7511fce489c7298f6482cf11d40b3837309b51d6627184e1124516b653992171092004c0f3807d00a20dcc2d64571a54e081c129857103ed1cce48084e315b51cae47089448c9b01f403c91dc8c8b060c467464382ba3a3a31fcc0707264cdc10480108c030b5c32145eb89ca40e22e8c62d25b917168f28870897317fc2c444ab8b3218f47b64339867223a2231c5a324090db62368af8869714947f6419b8b2e4a142ab416788ea486c8a540c1818212cc2558b4701823d1431f80c1096612ac57b40c182ce0304559898b0c0e1e3437a926d038a2ba2060c19b0182059c2f786010f021b643c186cf023a47d41a588ce818300940b3811d0bde18043c186cf23e20424060434b864e17120cdc5ef0c021e0c36781671336066c502840b02390bfe2cb838f2445066e0b3899b0bde18043c4870b0f061b3c0cd811d23e24b1c08481f925ca301c1c18b0b06da2c020cdc99b0bde18043c186cf165204740c1c1ff258d059e0c1816703360d2c4a882bb1b3d066e4bd8a4713d207ec30387890d6a118c55441838336060c0b386070f1a1bd425c926d05fd14e62cd8d4c897306f429c42ff930a2ac445e419b8306059c523897b11ee04340cd8aaf0b32181c86b878303f236bc18d8aab075e1caa0c1c18305fe059c2e8834b0971174617f86070f023d4c3c281670bc24b3c1a5898317c215e225cd33312fd060e17f816703060d2e15f8d9e8307181c3c4864f0f061d444c385250306489c0fc8383069625fc83b897c85ff059c4bd86070f023d4c3c4864f1052209c83d85a31b3e15e414681a50b720b042f5419b8a4a07fc0c141678e66066c0b385ef0c021e0c36788bf11aa12e20b3c19b0bde18043c586850f061b3c2ff82ff117e17448fa8a5900d636fc0918145028e306c0b3919d18591746483806b1212048c60d8645025604b407f8ce48b8b17bc963864d046e1712239c2b913f9066e399819a836b4ccc01240c18bfe0bfc19187b5096a03020cdc19b036a11ca25cd2db13b911ce2f786010f023d4c2bc84ed229a411a0dac5ef0c021e043c186cf0f121d640da86d90c9e0b6420591f1258e04240fc8c0708e627e44fe89fb0246115417b82370b8111ce2ff82ff064616646cf82b1236a400c13e436d80d611541e741b58bde1f744b4898f132636b42e8419b83361ccc25c419b86da17bc30087830ea2489c367819b08e60e0c8f5878d0dea06d415f8cc111cd06d62f786010f0a178445d896f0c8e138c0da419b8bde18043c186cf0bfe0bfc0cd88be897326642ff82ff03350db639985ff05fe0db40cdc12f0b16066a1b6c5ef0c021e0c3a886cf12a61e243278fe70f021f744cc89690a4a47ac913836d0406264441084b891ab102c46a48bf92d247d445f4dcf825634da66fc1150226337a6e5c84919a2004a0dac5ef0c021e3437a81bd067a) (ReplayFast.packedGroup 6 0x21ce2f1930c90db42141ac47f983fe07f44ef47e78a4a168c4a4406585be019444747e383fe3c9a38acdeb08bd0006000871504be354a3dac12709fd1e2e093895a8d1f18a4316835e896341f45b143b19f020ec420f4049809212c22e5c4751b59128e4ae84a312b114a610085288963172c2588dd28a53178c34742818a6e14a203ec5a3023901e603e807905011dd612980228eb3168c3da4095812a41ca399c485031d1a3e32393231ba1171e39987590706101c34785c70b3617a48848a7303f246ca3acc4070e661a3c2e390350dc22122399c68f080e171c81687830ea20c8444a919508060424089873307060e349138033023a15f40fc825312791cce203868f0b8e17fc4249195206a4a442408bee8dc310e48ba4403822a100a347c04503f214fc02281f90bd21a3a322c031217114e6963811c880f030481686450b8e0c7c3c48539080d191681687830d9e047432286e1030645bc27389d08dc32ba4273916e8c8b240c08e902d0f061b3c32245c7a05a1e047a987890c9e1e0c7f387510bd20cd42c886e10a4a47ac2d188731cae462c7dd85b901be06940ee84290d72171c88f87f88dc3164481687830d9e04744fa818312c5164681687830ea21c7408e852523d617a42d185908d8f1ccc27384df11fd1a3e7b08525023917ae2d283868b970124665455f8726298a258c4df0eb1041e4ad8106894f01643ba44498bc63fb21b5c31d06d50fe619a891c865b17cc1fc41ef9a623f220c4c6c70dc20cb204fc86d008501162c7902d0f061d44022809f04ae0cd402f84b10892157c0ff91eb0a8207bc1c18109094e45c40c44449a05a1e2432787831fce17a4224902d0f161d242e584570bd6129c50d868f211517ae794914d09da3efc50d849f1111172e97589d0896340b43c08f5309622dec5c185a30af23634276914d16e512c6816878b0e921e047a984b10af213b48a6815689632ef422b84b10d1e286c5f08bb28b1f101c2f4805f124a40e22afd02d0f023d4c3c4864f0bd226dc3f387e32316395c43985a30abd112629284492361140e185928a855f39242814045855e40b43c187890ea23f9c327811d244e47ac02284b314f621cc2d184f1227e328c7b244b3a05a1e0c3a892271fce14943c4864f0893168c2c742af80be0aba203c8dd09650abe53e8449152d027e02f85e111b2027c8168783080e25744ab8dc112a1027e02f88d90bd240b43c0872712021c740fe8f610b96027c53d8a4b055e29da04fc5e911b240b43c1871d0f021c9c2f58a51127634f4542858d013e2a3a49dc8eb25a5240602f88d912024bac4f0490180be23642f485eb1201027e23a809f02ba36b2480c7ff0a7e279246cc901205a1e0c367893b11b2287a49dd02d0f061b3c2f485eb0ffe2a5c9638ae492470ae413244078e3a101c4b94901939a11244d948dda2de4bac47548d994fa102c56547f181a61fc20c4cb7f167606245bb48619bd20c2c63444a7894e2182400c16102cd1e3e1aa8c5f189d1c2e2ec8cdf091916a6244882f23f9147e2c492a2880f4c344b6405f80be030428f85990642101a28fc02500bd12b62729178889313948b744079eda4d1c1d5839107320234129827d0552010a046ca33199a00cc242808c880b3f645a743ab80f6337c972418988b21a3a02fc05f1e8a017c24f83ab0bc217bc30187830312101425689130e3110162f786030f061b3c2f0892323e204247e48c74831317bc30187830d9e017c24f83ab23da4bcc024405f8b521664060831f0bfe47141cc8de920060e0c22f84b30c0e1e24385805f03122b242038ab48313181c3c4870b0b521664060831f0bfe47141cc8de920060e0c22f83ab09660624202840788b20f3c400823d047638f20c4c05f0c0e1e047a987831fce16a42cc80c1063e17fc8e283991bd209145bf84491c29017e30387830e1a16a42cc80c1063e12cc02f81890a3e24ec30387890c9e1e0c38685ff08a63c8c203451f8bfe2aec22a851e80bf0eac02f84059226101202fc5ff0b520eac2cc91c50c0e1e0c3c4870b0d9e0e0c25985ef258e115402f89f2875712cc06085a9063e23ac1d58a4b14a229247a884ad08a61e0c38685990bfe147e28f8800875734f41d5451f8562101a1d5c5ef0c061e2438584b30b5216642ff91c50706147c4748e070755147e3c785ef0c061e2c3a488eb071606fc28f4407850a09f40409003080e3964720478f8bde180c47584b30b52030418f8a7b0f061c342cc85ff1c462004158828504fa020480184071c820e0c64d45a98b52236415885e10f1e12b448988dd13f645e246ec4ad122647b23c7c45f096616a446c80a105621e3c46e89f11592240455d81fb08aa021468148dd8bde180c3c186cf081623723c7ce1114a2388c55345a9896616a43c748d9896638c42d488d911bb2374256891323da27aa46ec8dd13e2287427491ec91b317fc15c81fb05fa390a2d4c6070f061b3c2d48e3b11b2307a71dc8dd13e2287427484049c631784475878f1c22388c8bc82b913be12b44f24e2388aa0e2c53648d9831217bc46c45a983f6102c0c485a88f1f23ac60f44b38f1e17fc71184b323da25f2711c78f183d385e7278c87047a3a9a70acb7115921d648f64e1194f612b45334dd58a1216e263acdd50e3124ee4898c1e9167129445947979276)) (q (ReplayFast.packedGroup 6 0x2cb455b8e7d0196195c38f806d08ba16dc8f383fd1d0a003c73b4b4198b200d402b8e6d00e22adc73e8429165a032c1fa87f108ba096c38f8e6b0eba002c6f7830b1ce900160388ab71cfa3a042148b41000a015c62c4b41965a2adc73e80cb0e3e11741fa8f811cf52cb659680b516822d0e8658e7696832adc73e8b3187923162596cab713212c960b68e6a960f0a8409d90591a9d2bde0588a6895e337bc8ce8da4956f31640748aaf9c26294e0588a529487290c1504aa5890a353a534ce1318b2294e150813b14871aac6a740658a4a026499e844f00c929062fc83270b4a2e42505c125198e004a4ebc5a31baa15e24d0c1931df126660fc8cf6924704ec12145138dda1dbc28949158bfa186a487c253006522c648a831b121e3d74458863c921f243c491494b848a2dd2491c8b117862cb45c48ba7038a129431c48b1954a248c4a58af10bca245445889991786139c31386470dae1d2c5e591f113ae042488f863f178d266655289230bca38347c1892312962a948fa8af09247245418f8193133202c4062815503922f0c6b18b8908ca115c48a892302aa311411a8bc324aa177457883171d363bec1768de5036e456479f84f1177126665e5899912462f0c6eb8bb9261205742ee8dac9333248c48a8af107a203cc5e58bb907aa2e24009844f178625e62fa84f12135248e57883250bea2f2c18b918b0f52193c5e1913f16c109768c587a90c9e403c8878be904b9245618b8a43004a252c5e184e713ae2404487c5e51549217e20581fb0da61b0c491485b8be6168c48747ad864e25f2392ce951d7e08ec657435586aa254a377c4f3249a19ca25dc43d0975092609186ef0c321bd412490b720623294714813b1ad91bd67eb83b519fe00bc0958c5c8ddf1bbc7eb83b519fe00bc0958aae8ddf092485b90311c5635c409d8ca88493376c30c8dd8800309240008d428d4f007487e4621896e13ea30ec1cb019115de2bb89788b7b045466245778aee294c98f89e68aef27545298a408a2f178428b454f8bfa188229ec2530049145e31392df20710ffe27981ae867b17f430e42f38bea0bcc8d78fc485eb0b6419386ee855b14b42c085fd12662f9c06382ad1f1643ea12cc7b303bd06be0d78a6883c70ae410e920b081506be0f181af0049078e48a82f5168a16942f289a1035e282c48084e7168106be17a8b45134206bc57b82590c762d240f18b4684b30ffc5a18599035e3e4457b41af85ea2d142d281af1f7a2ada0d7cd3b035e17945a382f5168a149c6cd817d0ed21d7c8ec86f50f520cf4319850b168106be17a8d9b07fe2d0c0d78b91064e2ada0d7c24503f20ac412c8a0b0b3206ba1ffc2f5168a148c5a389a103fe14f43a787251eb22ada17ac3ff168629a44d082910aee2bdc53483ff1686153c4d081ff0c76145c17a859f074e2d1c59887a307e638022bbcab705ea167c53491c30f5a1bd43d386dd0f4a1b3c19382d92046458a2a7c3ff1331145e4d08a0b14d20ffc5a182f50b3e09343b78e5a87ff0bd42cf885f10b62adc28b8a0b13420ae453485e503f6102c36986cd0dae1b0c3278f5304ca17d431a86330c4e16f419481a508520ffc28480d31ef5145e55b854f0b022d2426787830d9e145c0fc92c714d1145e2a785810a2e2d222a7c599156e14b417a92a30a9e4a9c0fc8a6923962d242fe8b0716710bd64d08b4714d21a9c15c8a0b156e0bd47cd8b4285eb2adc2bb8b4914d20bd428b45778b3214b42fe90fb0b022ba4175857717ce031c86546a7968e29a435385a31cae16ec5a4876f0bfa1d4488f8b430a5a40aa353cab7164a2bdc534821720060b645a385a31cae1a9c2dd8b49064a1dbc3b887510d9e1acc39a911f081608fc2ed8b43141607e457446a78bea1a9c1794b25968e168c15f85bb0eda3d4c8e18ab6933304bc5a4495f92be2662501c5e30bca29ba4ccc9990572280a530c5990049243610482070065124e65284931841040e2ef81eb0206221a140c281259629840fd8a02801318ec00443f9921a0fe40df8b24969f08dc6384ae98b024a8a21ac43509192b2e6418c89098630b2553c09504212a7e2d08c8e947b168c57945af892a28f42d74a1da19246823ecc56b236d1e660fc80d181a2017a28bc3af00bd125621283f10f31124676187d91b7a12446db4355943a0d5428b823718be125460a4517989e1254609435586aa08f411d8d90823f04fc64881391a4d015608f8ce9153e145c02a4a9f99d2409c5fd4a1d943a12546ca8a9f1831085610a8952951f3a8c2444a859aaa31ac0988db294fb11cc4ac82bb132511ce15f847294c7031c83a46a59ace1a9409f81331839255e0c789570319292e0ea80c32085227e44f9254937b261409189bc943f49248ba4a1d98be391250dcd39187604c46c449fb8f6a0ed24fad0cb1db927ce22a8dc493e3017c4f0c3930aad112e225909c8c3b160430e495f857e0aec4af49d1874a021468d49cd85062f8c142486d90da0d6a1cbd2a7006608241cb49758b3208241cc91c48a63166429882070aa9258e2ec8fd91989256e093924e92af069c0ea493b9b46115c59b48bf9b1e22fa492d0dd230a0ed41bd84d48833461467f8fd70831247629391d8898317cc97184c1215923661f088d892071694480d1cf1cb523762f2897491b311ec9118f1909a9) (ReplayFast.packedGroup 6 0x426a0bfca4d09ee293a0b6c31904a20cbc1894151843a000a09fcc8d04763ab2081d2f9191903ee0fc902080cf179403340d98b420afc41b40cb859a083406680fb01b2040c38e80cb05760ae44b44103819a03ec06c8103041a0b341808e43057e14fc4ee41038a7e253a06cc28101b20afc15d80fb019a128c15d82bf02fe009468940ff92de07f44f140fb92be036616683010b163aaa066c2cd041a1e5c2bb80cb8602390a05ccec5197e08f473440918c5a18a4694868e807f3a647a0855d1e3d00f65568f59164100ee2e783d6801f0f7422f4005836613ea001c00f1c2600140018e7d00764de40e7403b801e384c0018e7d143e117c74180252666291a01cc11701f6121a001c03d1cf2003c70980050076073c0d48da5035a3a0424c81a71bde01cc0d58e7503223e3c0e888d5084e017401c844f18b2264406c81311a9e443473685b7051a3a1480685b30e02000a01dc039001e384c0c08d4f0076316201ec039089e003c7098c59007a00fc6a78f8101133f84858821e807f316401e8e77001e384c0988da5035246746f783c91f02438c0d78e7b088e3a0426184f30b5d00f601c800f1c26001401e8d4f007704c401d403d8302073c0d4848513f900e60078e1318b200f40078e13007200ee85b8da4807300e401d8e76807b39fc4fe813f209a353a01ccb311a0a003c7098039007a02e487a908d208500f60078e1318b2015c87a803d1496003c709834f06ae095c88c865f1cea022401f867d04d218ba01fce7501a601c401f403d801e384c87a8e750112316402b80d300e2001401e81651b72197c1678287007f19ac0d0819d15e100f60078e13000a233a01ccc591a0a39b401e86f918b239b46828039007b0ff43318779007a16dc12b825b1c722c9474240399cda31641fe803f0cb600e49308e790b6e1f647424089885610a47428cd51d0100a61fe8088801f31640dd813b1a9e40c41504005816229a40078d4f18b2001409880911b49003e05880b3016a33246828c59006a039c014800f1d0200142eb85dd165a2adc73e80ad01f208846f7819f01fe032c0f4849d06c203348fb8211041614dc2a582571cee0ff488c86690711033600280b1016602d46648d0500e2316401a80e71cda2adc73e800f1d0210a459680cd051a0a2473a83071cd5032e05880b3016a3324682807118b200d40738e6d156e39f40078e8108522cb406591b51c7216d4066825f0cb20a3c3308e85103e022c0d18e7a81ff039c73680b1016602d46648d0518b22cb455b8e7d009a013c8da8e391cee16d412f9049223100a6007914b016200a468280e114d100a60148005061a39ac03a83091cea19f40078e81034a0ac412d8c59156e39f40078e81085200142ed85d70bba2cb40658057006a4dec343864b236a39ec1fe81031ced024607f904e80db0ff437b8db8807731640988aa4800b0014007c0b5001e42ac709400f8376384c5838c58800b02d4002800f1cf23a0c3ec83b70dca15ba007cab71cfa3a0422b80b1016602d455b8e7d0a22384c6648d0501ce39b4007825704be096c71c8e6b02da00ea007c0b1016602d455b8e7d0a22384c6648d0518b200d402b80e71cda10a459680cb0ef2198c380865b007216d404882b50c9613d432083ad1cee15642a58586800b2adc73e8e8108522cb40028d0502a2384c0738c591cda00d40078e7b07ea2d043f882b31c5d003e62c803501ce39b40078ab71cfa10a459680cb00da11747178721236a19843bc825704b62c92036cab71cfa02d41f783fd00d905460a88c5883470fbc1fe8e7706e61d9a0a8c1bb14a5003e742800f005339b40738af6801f2adc2db8e7c800b001473c8e81156e39f40718e6d001e00a401dc5b71d0900a67408e7b01c2384c0cc80e31cda316455b8e7d007639ac14480290f3500ee73d80e318b22adc73e80b3007602441359136812331648da81511c7100ee55b8e7d0cae1bf40149070801f038c7368ab71cfa10a459680cb001e195c32e86fd0dd200ec22e85b706c20fbc3b38e84801f0384709819901c639b402e8ab71cfa10a459680cb016a003c22e85b707de3a0c74281a31cd61c4404887010075068e91787670fd615a43df4091816a0d8c036c5151ced00ee55b8e7d01c639b42db8e8518b21df4014c5592165003e070805d156e39f421480cb0e461c7c38081a301c639b462c8ab71cfa02d414782891d0a39ac00783e717e60d84136877d0ab20892007c0e31cda0a24735828f1d0a316455b8e7d0122103c0b68e77236a00a2002ce81000a31640078e7b00da39b40738aae801f2adc73e84290162125439187210cb61be43878661001e39b407180e71a0a384c1fa803b1485003e1478289001d00e68f385b4801f31647418e85165a2adc73e800f1cee00e41f8802906ca19241c4823d1a7d12565968ab71cfa032c22e83f507e2341473b80e31cda0a3c5a24005956e39f474080051a0a038c0708c591cda1d742db806d1d0a3a0c73d800f092a39da3aecc5900ae2adc73e842901961c7c0d1c75d168e0a82036cab71cfa16dc74293871d05001655b8e7d1d0210a459680cb016a01c40028da500b2068c335871f08ba0ff45a14005956e39f47408429019602d405980ad000a384c8508c591cda015c036875d168f46746f74b459d0a003c741406d806a))) (q (q (ReplayFast.packedGroup 6 0x18ec502863f1fae0e742d281af10e2113c28a86d30d9a193c7a985bf1f560ac4192835986320d6228ac0610b5e47c2030c6350a6e18ec31f839d0c3e1754030819d11422b948ab853e80c318ec1c1839d0c4606bc56884590a2a018427684f115a62b3c2a38f6b03dd104e209845e8c93454c72d4267863e0d6413387348c7f18ec5ea45f791c219bc1e583c51d0d12862508f05078a3282250c3bd079632aa117c3b5076e00c4117439d8c76187c2ea839d090d0d8616c8360873b18fc2fb863b0c4628147eb85870a960e7457389cf16aa195c51d439d8c76188c5028587053a14dc31d8a051fae18fc2fb85e50b5e187c2ea84a1142606740cd82d9057225041ce8648894318ec311854b0c7e17dc2f2861f0baa28142508ad5138228a432bc2d903f60d8c72583c51c9d128622c84a109e61e54950864989ce3dac8ab89268c83326422f463f8c760c7c8c186358c76188c50285868bf30ae46cf45f781a217dc50284f30c76187c2f38a71032204722fbca051511173e1d4886906b116be31d861f021230a22d0c4a50659163e3da8f8a8af3178c46e411f8b1e047c2bc81331545163e59f8ce5047a08ec6a04579823e31922b8c0bb0d12112a2b4c23d1c95154e0cd82b91cc1154610e8ac88a87095c2ce42f380d6271a11bc2d9202e0c9c947823705e514fe55d8ac908be115455d898500d62b442548cae8a5f042424a452b89ce27220d5c15d0355145e5a686448a2b17c422c852a84db0e4c008826d0dc51446291818303fe47e227ac2ad20411036296840c8603057418044cf8ea207fc41644bf92a61e3c1e28c5b169e312a1d0c6e30b0d0cee0278127022e4c042a191aa85871c643d286ed0c8e1b741938f7106760b0c1d044b383f20424603805e86030c0444444618c522734937434b8bc60d2a200c4e108010e5e16d839681d303a423044ad8a5a2ba224ac8770c7d0eb62f485f6872f14d42b8419b92d625f416c81af0bca066c02289a5094a2e7405e87ad131e18ec1ee8795133d066e4b588c1035e25f410d89a4808b26ac0cd899f008a23042c784e903f2145c4b5404592d612540fc819b133e26a44d580450fc2145c29f84e1025e268c1d685a70722395c4868396892b066c4cf89a91356017c259812e808b26ac0cd896b008a07e48e5897c833712544d5819b2666230425689a4833725544b589ab0e3a04bc4d2916f09be0e4c4d1819b03f20eb2256c4e7139206ba24ac12f135640b43c187890c9e25ac38e89550b361d644d442ad8b020ab47ea859925690f6658182bb142d0e7622b84ac85c30c848c6419d825e06741ce8ab507b223e424a8ac300be40b43c187850d9e0b8224ac5e50b022afc55d845709ca11021ecc5e509d245bc38c8ac30ede160455f85a5040a2aea1cec97d025e17940da839d0b022afc2d283d913d6326455482bf039a1dca1ecc5e5039a24021cec1b515861624816852d0f0a1e642f28393075a245c32342d18c760b420cec39d158617a430187830f0a1b3c0ce805f156a07e4170873911f10b860fc85e5063a4b3c17382e11572042416b815d1812412c18a419d833a23e408682e703f227c21cec97d073a0f6424a84bd8b2e44ea24ac97d073a0f6417c833d157e10de2d289a087b3179431d8aa91576071493686ed0e3206740e6439d92fa179455a83d90c762aa455d81c509ca0e721eccab512fa17941eb88f9021a13a44a086470e321cf416b8fb10f4a1d7c17381f903f627ac5608599063612f48108abe87af2a4c012412f957a04bc1ff8b52825f04bc1eb86cd1ea634445ad43d787b229ba097cb5307ae2bf40978b5d0c760f7459b893b09ca10dc25281ae886f280c80043d7957a269c15f84eb16b50e8616c91c3187e45dc7cf843703320e8217fd15f15d509761a183a91866318c09e813717fe414460a40d1823a25cc25f8a9d14a22ac454c83d7152e133c3c08f530a5a17bc17f8495063e206c4ba80d109ea29ec31f825d0b4618d4486832501ee2eda27ac4bf153a294453684cf0f12193c23144bf87ae2a5c17f8599243e12521ebc4950b8e2a7424a863b07ae125485a82fe8947465c336449d8262378a24aca5f14a225cc15f84eb0239103e54f873c87fb17e42d283fc881b17f42c08b390aa50bfe012840d14be0c6420782ff153a18ec03e89e512e60ae408e85bb0ede1d449928a97217a16045368a7b08be23ac22a8bdb22c1103e4b98a9900fa04744f28a511eb21d4c3b88e5a881b01f44f28705004a23ba1fec32717250bfe08e89e525b625ca12ec5e914da180c3c4864f05fe097453d42ff8bd2180c3c08f530f12193c08e85790b4616e422782ff0e810f9e977821087af29ec2d18525129229b21d6c889266a45c21cbcc05131d0e265a68396870f298c87b4363857207ec38184be86c307fc8aa435780d607fc15f824314fe1ac21a7c38503fe4aac0c1430188ea136c2068166859f38ac71383bf18810ad62d186ee8567397c70142a1821a250a147c5251c150a262c08914850f0e1c8c8927c84db013401c425d88c6047212dd0031fbe09f2112d0b720260d72105d2690aa107f6297855483d3276c4b389510402261a0d9c31b050a35ec04b890e8357304418a40658b46166c03241a38b4609720cfd0311d4612320a9d0311d46054a0ced2cd072621dc385419188b2) (ReplayFast.packedGroup 6 0xdc12b8d8b1b9a065c2bc8165066a309c02b80d505c209d41348cef1b6601c404382930cce198c32f86650cb619ac34d85b507a6071c1c28760823318ec1398f6a806f309c01b80351b3a09c467740cf815e045c281832112ce261c0998d6f0232002406782031b3a09cc8c641198a0604644bf40cf815e045c00e83211ade362c281813304ae25fc3eb87db02ca0cd40048dcd032e46344c5827504d233bc6d980cf010e0a4c32f86650cd61a6c22881c70be613cc84d4133841a07a46ce812b0036061a08cc133130902be057820d0a060074091897f0642045c31d8f6b04e60d74099853e815f140c00e812312fe046408b89bd0266002405782c903d236aa057c579003a048c281897f137a04cc22b8639026a32bc232843d087e02ba099c32509ca007422b832c822f01842bc8503003a18ec19a81bb06860d4485b81cb0266045c12b81651b9a36ec146813d1b3a309c0b1817f8f3e33ba0b1c2791a9104f614681651e8e33bc0c08d4904de309c3458a84826742dc0dd8165041a04cc6ce8dcd1b760a347a38cef0302472424741338af2045e09189bd0c7225fa080c20d1a5e352c09181e8803b0074080832112de260416c863b022e270c85e89bf1f2a3dbc4ac4117803a066c08083210c76045c4df91830049045e00e89c3003a1f9c4d64101820209b400e863b02020a244e0896f1302231408691f10da6066c327842f1359040600e896f1302231408691f10da61d544df8101244e270a080c01d12de26040868383111223ec4dd40ff80c2015408f80f9a00648e200ec1af00d603fc08b80f9003a18ec2fe861b0b02040410681ff18a62ff454781331825040664c817f01fe045c0d7813d0a4a3e6c08082a4827b2b5c1a78b6c822f03e407f801d0c7617f430d81af0b0205fc4978ad300d647d416c86d306c61c6c513863b0bfa186c2c081af174232645b48fc9091e11545c78383080103e607f801d0c7617f430d81af0b0205fc093813d260201ac07c8ad305b20d8c64c8a2681f3018400e863b0bfa186c2c080ff021204f41c181af02fe049c980804f022e01ac07c84830efe40c40ff857d255a304c61886b1193246ac2b7834306a209044f6856705da12fa09ec17f003a18ec2fe861b0b021dfc09381af02c601ac09e416382fe222400e863b0bfa186c07f85e50b0207fc4978ad3171e47d42718f82827b314c62683bd078e313c7b98c5081ff007431d85fd0c3606bc2c0817f00c22a1c035813d2062049c3bf816304ba03fc4f18c3105720d44623425d91122a0c08e8c9914ee0fac64b416382fe007431d85fd0c36160409e877f024e2a1c0d7806b2602058c25780d082c7314c64c80fe827b04f400e863b0bfa186c0d7806100d616045438a4d151e123c1c1805517f20d0c352848905de0ba4235834b023904f6030801d0c7617f430d858102122a3c09e811f00aa08341a68f5d143a123a09ec17f0212400c547810900c23f2402a8343069a1cd4189929f02c5047e02a8351023d00e61da8fd7249d00760d7801d02fe01ac01c8101043a018412e83a118c604f40998c33216e3052080ca4d021a23f201cc1af00d600740bf80610202049c1da86a7046217dc10e8a4d11fa2b4425781bf007230f434083510d9e3d5c4a945f78d4e06bc2fb8c6718c6183c93884af0676310c06886e31ff104060358c0b181a12bc3078ad1043a2ffc11981010a2b235402a43a1846a31f439a4039837e052200ec1af151205fc49883a100d6043400e8c0b095e2e6200eca8902fe2b545b5834f173e0b64035863b003a013c08b928716d62a244989311145237dc0fd808517c90076035888b151200e4243801d12c614521d0c17f15aa06bc544893123ea1b4c3aa89fb0c4618d401c889d009a0e8231aca89126204341c18393173e4ab464c8a288c472a242478383072632645cf87df145116fe2a6820c823f047c4a945af88b21f021b0c5a3174905fe0bf863b035e0d8430d85fd15122b542d782d900d614561b18a2886c30d84281c63b07b90d860bf85030b02117c0d7832102a601ac28a80d1172e2d9c1c28455195e3094099836115a114562578459195d140e22f81af16d62e6403584550a2905fe2ac81af02fe16bc28185868b5f18ec7b7845f06d30da47eb8b288a0705fc31d85991ed505fe28183210c7615642ea861b0b0e42f40d7817f00d6117c2d78a2513e614522d7c1fb0b5e087494a840a8b5f17945628ad1057213948b04503891206bc0bf806b0212140c4f682d9043a4d0c0ff8a2722ae06bc50c8455144a117c28ac4af195d140e0fd82e70da61ad438944c187523682249c2850a0609ea0bfc17f0c76186c2eb8a4d043a15642d2814d064a1cd49839309046a0554750901b0e823a7a0bfc55902fe0e7611a8c7d07521cd20bfca4d043a15642c381af05c2151c2fb8cff11cd0186030839d0a2a2934524817f098204720bfc061149a0e7452483a512ce28140bf89251bf201ac24945158c76281430f85d70b5e0e7403085bf06b214544b7435982460d622dfc19b0a2b05340a88325046a1cd21acc3a509521bd46ec90311ad90a9e15383cb078e32c2153cf0b079a3272030c5150c76281431f8fd700c20b641ce85af0c3e179c8f886d30d9a193c7a986d91f560c941ac844f10e20a9c0cd43598b4a16fc15883588a2b)) (q (ReplayFast.packedGroup 6 0x1840348055003a0c840a98039001218ec057828901720d441aa83712602047a05cc05500d20c840a9849700c2007401c80af0c7601541448d2300da183c00c88430df60c8405c85dd105e05cc1b8857f0b3e4904034800902a60d5416a928b0296055405f901b03fe035205fc0d114f2086404186ee817336141ba8c95031d02be03680550c760a747b5406d801200e4034863b0c3617f422f819306d21ecc05c406980aa0c8431d806900da121c2a6862e80db01a402a863b0baa186c2a48f6a80d3015431d820d0c8a476c0348487091e16f46c18f6b04ee079c139803911120fac3f782570012117c01484fb00da3e2c2118007054e23dc52a88e680db02ac0038f17084a10b478e40298072117c02a801d0642054c00484f909523edc39284590a7d001e02a848f00c20c840a98009015e02fc0038cb11d2e08ec760400782ca01b40699119068605e4014865f1b02001c1b2866b1d7a0a2c74940bf9a0e2fd411d8d0e815f3274746823b1d6901b6069806d00520d9471640698c8a00e4028839a80ab01a401c805500a202bc2a590d4815f01a402a863b057a1224353877f0ed6153490f40558c76234c03480610c1e03fc2a280552356418202ac0ff0c7600e44ad80af051204040f7848b1d46015446a8f8f0b661ecc27c80be81ff01a43bf848e815f0a241da882880d3045c247810103de007481880ff024e045c01c80090c7601a424b81ff015e03541da845f032602ac27c87b31b7e067206ac28902ae04bc2548b4a815f1a9c004801d0c7625dc06a831f051202ba034c6a7024e40c403440ff803a03443a084a51bce048c47281bf01fe38d208bc63b0072045c0908133151e04f2099c03900c2045c099863b02420024093930106a6151c209819306d2096209ec009023e0182099c63b00c200e408b8121001217f430d8d6f0676047a090c869045a0a24864411780c200e431d8d6f022e0484307839d05120cec86485151ff5048631d861b057a17f411886a70911046611785fd0ae6186a08bcd6f0012007410a90b71f1e432c1aa410b8ffe06fc1784101820211d427d4101820200e4243816709f5040660b85a881b7333c18840d589821a9c11840b983be21a405c403981aa258431d803900aa0f74218403980720b4413640398c760f7464c820d003a03544b0803901a2002409386a700d2036a06ac63b07ba07bc64c801d0072034425280d505a208341908153001203fc24b89db02461d046f340ff803a018406884a500120d443a0894481ab0074030803901a2129464c800901aa40c4353876b0dc6036c1a888d51ff6254a06dc4a5092e0bc44ed81bf1515035600e8061007203442528c990012035402a9011091e0d447c78f8b07261d04248820d196a08f473340d5825604b40168df701861d047fd8b4a819f165c96240af85e2042c4ed4087a00621a413e40398a0600e435380870abe013437140878a0600e4353801d20624044004877f00d2326424b81fb13b63edc14d406980120074030835111aa3e3c7fd8f8b06a9015e059905680730024244848f0bba3a8c1c98c99041a03fa01bc4a9094a2aea004c01d006e002401c863b063e3d740578109010e007402b898512ce260c4bf84ef0bca1e5202bc057043647c44e386cd0e4e163202bc12312e203440df8e0306ce050a004ca8f1f9200e418f80870012007431d805702460154697810d1eba25c4034816b19de134c24740698d5a034202bc061003a021c4b3810d007234bc0908257066a066c02a8c0b06860d4403486a51ab60a340c482c48073021c00e863b019e2a3c02b8967021a04041448989033600e4848405780c200740048087019e2a3c31d812300ae34bc086805506a20d346dd80d519de442c96c40d5810a097c4b690811b39015e091894f021a015a067c0870012007431d90310d4e049c3b580cf01aa048c6ce80db129e042e10d8a3881b718ec030801d010e40c400486a7024e1dac06780d50246367406d8d8b037e1ffa06dc3511fc233bc12f8dba81ab259c08480090c76007404390310d4e049c3b580cf03d20b9c3698755130e47ac4c540cf82120a24371819b076a336c067897f12a227444c440cf82460d6449f8cee810f002400e863b117a048c043810920621a9c067876b1b3a0bc414488cd06b2066a067c0091192007445e8087021222ec31d831f1eba02bc463846d09de1312057c00909362004444408780c2002445d85e5117a0b6400e8fc9118e021c087810b1192048c2fd87b90f6e380c39482b30e5e0dbc3298fb905ee0a5c0f080151fd6088c2ac855b0492066a043c8bd0246015e6b78d2e8013007400480378952066a004c63b07ae033c281800912da0b644d9801d0bf615e431d8f6b136e149401b8383136e1494224846d060226ba01bc96d05b2007444489af0e5226c2004cd6f015e045c0b28061066a362c00483411b76036c01b80871b3a015c170826f0d7236ca043c33500c202bc1a08dbb04ae05947ef8da9184e0b84145827902fd015e6778dbb03f23e34707827a806f02bc02b844f041a36740048325003a1ffc27285a0801302bc08b8009006e015c281882080af08346ce8ddf08ae1ffa01bc117001202bc6c5816504ae00dc08c8d9d00ae309c17080d504ea09a46778db3010e07740c24057815e045c00481191b3a) (ReplayFast.packedGroup 6 0x18ec90785cf23ee26244e08123044a3722045cc671952157465f407795b205444e2407587064962039cab310b501c654088f5010a279a037c34303a1018624c81ae809f18b420b87328043008402783350181013e010804f0c0617a4010404f809e1e0c03780210b8e22ac030878300de1e0c38687850042178403b80711146141403984330f9d01ce999887880df3f9c46540618f063f9c03b80750b2600842e387830d9e1b040388075107622ac403811d23e212cc131404f80ee01d402787831fce0182027c0210c0617b442540218042022c03b8075009e1afc39f80618b262142027c08b00421f7402787fd00e201d415c82608043013c03087fb00c20084027807300e206f408681710d2e1bcc93687d280c3008403880750576451436186f119810086010808b0f7a013c3dd807700e201d48a286bf0e7e02ba027c06f009e01cc03b889300c21a443988da71109018603780ab0116213c0398071009e224c27180608157008403b807501561cdc3af80af8b261f3a055c04f00421f1c03980771b4e1f12037c02101561f3c010804f00de1f1a055c4e7009e01cc03b80ab225a1a4434c87311aea206440b40ab809e022c0398077101621346ba873b0d324cba037c0771bad013e010806f0156013c451802100ee01d42c985a30ed23f9c34c876f10ea02bc86687b8815f01cc03884e900c1013e05f80af0172013c3e140af8f9e21e489691292269013e03b8075225a1a5434c875f009d02ae037808b10a2211c04580b9109d01be010808b00ee01d4037884f0f7a214427385930ebe45f4405406f88ea01bc055831b05ba05847248dac815701bc2cd808b015e02ac6708c68815f0f841c688c311b101be01092bd09aa034c03780af0f9e228c0e084e7225a1a4434c86971ea61d34379863307ca146a037d2bd09aa0f8403780d481a74af426a83e100de034c06ac5e70be2219c0558a3310a9034e26a92bd015e228c279888c815f0f8403b8075206e0c9463480ab812e166c977839519ba37b2030c1bd02e90086010883d0042208c01088a700de018440480ab09ca137c43d889b013235647d6815d022a044c01440ab8042179403b8075116a39544569333227221ea030c0210116214c038807501aa02ac369402181160084012404f8b2a170c3134021822203fc05780d300423cac027402181a6008405880c507da0dcc034404f81fe044405780d300e601c403a804f19e233e412885b119f60ccc3188cf4809f02bc1ee80ff00e201d4027830b242e34240ea80fd0c2e33f467381371a19013e3ba815901fe044405780d30042013c059885d127a221c034404f82b203fc08880af06460f7401080611092372c04a804f08c101860ac80d307ba10244198061242e16c41868f970dce48dc09485fd0c12182c433823510fd034e010807700e201d420e8d0b0fea0944185901f1a2e347c7bb8118815f044405780ff01a60c8c08b9249031d045e07f807100ee1fd403a8d0b0616345c0aa8111023d034e0698116823f01c403b80751a1641b42808d1f023318c468e411781fe1fd4088815902aa01dc03887f5044234040948ceb026a2fc2069c111015f03fc19181170316044405780d2822f49241f4411181fe057419181018316452c0d685ca81ff044404c80ff1126040427b888481ff01dc07f886f1bae21e2088c0d30126026460084ed0222211c05c8850822301dc03a811110f220c42fa8327206d044689a80b90e2e433c41d410180e621d445180a9112502be05780ff80ee01c428280b90e2e1cc444c40d380ee01d442788a30b261d7c3d48dfb107102be03b88791bae057443740ab8d864512045c08b015602bc44d807300ee35d427880d31169035620587f681a701dc8cb40af815e137c40992c4815f220440b863b106a086c3e38f6b07ba2072055c08b114e224c05783210156138c3e540af912620e43f680d100e2463440984e110ea326442f88048117022c05740ab80e601c406888390d261f2a045c3190c7601dc03a808b01a220e46fc862f110a048c05587cb23ea228c45786d2815701cc038807502ba3ca46bf841119c5022e18c863b1bf218bc40987d509ce13940458c99004202aa05fc4e709ca1f0a057c8b5015e1f4419088a7004a20f42fa815d00e601dc03880750b4602e481b887b064a026407983130b6233ea05cc07700e201d48b28504815f208c45384e70bca01dc03a8bcd116902ae2cb87cc811701dc0388075106221ac42c845f08b2048c6ee8ced082236c2041c32f11aa49d2036cd571b6a04c4637403b81a60fd401d808a80d3026438a884880c303ac22f859b0e2901567028a1a8073414c1424029806628cc989401d99b21a3a00cd2ed042100263ba8024800f18ec01c845f00322224030801d068601540e484fb091e04541908b9b0b06087c0bc835100da121c7b5847700d200241f5859d0fea095c13d9003049e00a45a58111054e108c003401d80da18ec02a8019111201a400e832102a600e400480af08be020c27d849703fe035409781190155020e27d845f01a21d04041838b1e6d02be03480550032121c24781150642478c2c1863b098214f492b406d80aa18ec1eb401980aa18ec03680190a8e3daa00cc0af0c7600e4090900300d201541908019219225dc7b5859d04f6024c0c08d34815f)))) (q (q (q (ReplayFast.packedGroup 6 0x14440cd41a380c2028402292c5034627e418d8afb09ca139c26f8af5120e2be4080c09902ba04020d1c19b0b4a0afc2dd876f0ea2464c0ba40618b4a068c03082bb0336396c0fd87710c921c14359892280c3028402292c500c22aa20eac7a90c9e396c0cd41a3814201149628a590b4a066c72d876d0e0a3d4c895850b01a101860cd85f1043a169472d87710eda1b743a98f531e6a158c89585cd00c20bda050c1a30b3204bc050859b0336047441582908347066c05081a303aa04bc5608a1503c60b642058b5f0d9a1b6402281af055a048c2fd88f3081907560d180a1008a07fc0ea8ac1142a093496482b9041e217c358876f0da62d7c040823f1cb617043aa82170b3e113c40885410a420e0c93c8f810835075629b859c83470474050c19b034605d409785970c5a18a48c185a3008a07544ef8a670572396c3b887531eb229c42c08a61122623a4480808517ae02845e941d5834604bc2cb862d0c52460c0ba81d50d9e102c5048daf004a235a0eac1a3025e165c31686292306168c3b78e5b0b72282422b8a0e8347168c0cd81a3149207fc88f8e010f461d543a8876f1cb627ac2cd8ab507e645f20d1c19b0346168c2cd87f923d61d443b78e5b1f36277a0d1c19b0bea3e6c53381d5034613b484d83f10451075629285a31c46223a0d1ca6707a20f548a78a6a833b17c42d181a3220a46fa066c38b01a10116022812f03d20674066833902d74ccc69040cd808a04bc0ce859903d203340ea933312ea017c2e28adf03f2081c86b896302122fbc0b5914283ab011409781e9033a244c43b81e0833b011409781e9019a40b43c186cf03de009448981d5002204240ce82e683df07a4022812f01a2348426f839324b229aa0f4d16f0199078699b896300c50116066902d0f064b4c0f080cd205a1e24327878303d2166c3ac804483d340b43c08f530f12193c2c88a1513ae283a022c04502390786066902d0f06178438c882b019a40b43c18751244e0e0c48987890c9e1e142c881e1064606bc5f785ed0bba077e2d181de83c3283c35d8a08808b4bac02241d58546283a066c0cd14e900862f28a2b004103362f280cd167a2d8c0ea8b510f9206ba0eac1d5123e03340ae847502ce2fba0cec1fb008903360ea891f019a0784097806516c503360f0819d019907860ea891f033a2c0c99983d916c613ac56141df8eca1e9c51841d5958606748b68b02833b2d645b1819d123e139c53a85e50e321e9440781ae833b07540978b63004a01940128b6316b22cf41d18b51033a45320eacb63004a4ccc0ef81d5004a06745fb894b181d077e5ac875f0f522b0c1ff8d1083ab2d6459e83a316a1071e22190aa833b06bc0ce85dd09da2d640e3815d207a1bfc0b68965024a35ac59e8b0b09ca0ad45b141838d9e060c0cd419d863e392453a81af09da071c0ae819d1b59071e53a891f0bca2d6427384b0833b2d8c2d184ed035e17cc31987a708d606740e388b10a4e147456141c78b320c6c5b185a309da06bc2f986330f52193c2ee85d90baa071c22585bb0562075418884d109f5075618d825a838f0c6c2ee82ae833b2d8c2d184ed035e17cc31987a5025e06743a891eb16c506760ff8044802b1a8c00a4197996e066a0c4c27b0001061e15080d0830b35dc24e8cb2830317fc3d0417f890a373a0bac19d149105ce7a9880e82c7058c0b980c1116105ce0b18b15151205fc5b5817303f227040d782bf25121dbc36792c715a905ce0b98175173e16644458185073206040c38931031218547b64189864616640aa92a70c5e185c666418782fe2dac27481af02c62c5454485e522e627020c2c175173e06bc0b18b15151217940bf8b6b02e6222c1d58931138213a48b9418182e60c6c4e081af02e605d45cf859902c601ac0c08235208906060d7816302fe2dac8da838708aa32120bfca8902fe1b5c3c686cf0dda05d45cf817311164cdc4b19157072612540b18b15266624c418d83a70302155c1c48f9901ee06f489e83108303127c3098607116105fe0b98175173e125408491f115a905d64e08163162a2a241ab81ae82af0934289815682e728a44e08a8903f606bc0b18b15056e01ac12186b70eee0d842dd416393822a245d2817502e6058c3f18b9e82c70c7c0b1863b230505ce0b98a890bca218c5144175951205fc0ff817482ff05cc5448f6302eb2e7c5cc81630c76139c272893116d60c8485e417395120b6456a416382c62e620b8c48d02d749fc046416382d62e7c45881630bd240b43c4864f111605c45b58393266e4ccc4b18931090e139c24f91cc82e31aec5d241639452058c544416b91622a2481687830ea227040ff91eb1749058e12b802502c5059616c85ef239607e402f8b87180d058e49885e5205a1e0c9948b9882b3186465c41578402092a0aac39103f90006000894f12a222e44ac821b12b905462cb92988043008416141438042129a005c021001504f60108ff0826f00846bc4133804219aa090c0210ce100560108014823f008433d411980423f8a08bc5a3148904461ca8cc4810f200c04340ffa17a161a07ec1fb0bf1035619e86292041034e6528619195102fe25484af171902e603583cf099e1c22057c379070215fa055d20f086e02ac18f863b241e173c90685d71a32475c1a28ecb1312099c9a740ab863e) (ReplayFast.packedGroup 6 0x3ea05cc0bd001602e456d80d917560d3c4e340d995b60b6401e832101b218ec0059183145e04344e340b9817a139405c8101017a002c22984e50bca141a080c03d01b218ec1908acf171e26ec0339183144502e605e800b08a60364003849f070a02e44dd80bd0016114c06c8007093e0e1405c84fb09e6260c05e800b08a600f4190815307de048c07dc45f1bc102fe226800a817b036431d803d0642054c1ee8ac716e22d9422f812316663094639800a8093012458d800b0092116458783f70be6426c5904049809225c405e90cd0eda3d4c0688673150502f603e804981f604040e2800b009207e405e8acf0be613cc09b40bd85b20c9c3684049807a040405e832300920cd40a28acf171e0c9c17a8fc3021202fc37641458202002c0e285f309e633cc09bc19115c10406005804917560d5c4e340bf90e62d9404c895714e5012602480bd93de28bc16c8327017a288a024c03d06464ccc2cc804905b20c9c0a9800b08be02fc08081c5017a2d9422b84e50ca1040601e80bf01b22e3433b81231b86377c30b8f6c8093179419a872b15b62b1c0e286390092143207dc25701f5036606c80c101b2171c09b80fb01b240b43c4864f007a4ccc0808b7116ee2ccc478410181b240b43c4864f028a04045d7414581b240b43c4864f09ca115c35d908b15be3e8209bc03d004a2eac06c85e90c061e243c0864f1ea603642f4803d17661aec72b918b11e22dcc1588325089e16b206ccbbb01b22de45d8845711e21db47a9880f172903ee012803c81b303645da81b50079036607d876f007a036404c802481b304dc06c8629267a2eea09bc44f11e22eea097c31d039246e207dca950142272a06cc3dd0079011622a800a807b04bc09b803d138e03440228b1b01b22eac39686de81b3011458d80d101f64b1c20581f9145e12b45d780d9175903ee0228b1b0d9e1bb43969024807b03ec2738137025e01140a285e522da26541488067163a27fc0a38b1f1bfa00f20a3c045095a07e458792c7164205cc3664145808a29744b88741233504de07d8045149e2ab43638adb1306179413f8cc2825f011426580fb01822b8c5918bb12636070496140fb926a24e4022890b0b46231c15f86a90de2193c89f800a814307fc53f40458142011407d8bb515c62a5433c8bba81f701140508a9515c60b6407d8a371396002c086c06b06c503ee02280a101f62de449584cb0e7a193c5dd810188c6002a07dc52f008a028498d8ae311be2a52050c0a101f6059447680d10a562a0a07dc5e911fe351456d40a1880e2b745488937021a1af2022c04500162a0c5678b8d125a47d40df810d0daa1a140a489ba808b002c003849f014201144768a4f037e22cc09187450d06051c0358970808b028427985f309f6001c31d80fb0212043447f8123063204bc30c88c70202011449b893903fe44c2097cd191b8d04062f28007093e18ec033879511b642d449040fb8016001c24f80fb11fe048c8f886d50d0a051403588c681f7139c45981f50e8502860058007093e034449a8adb021a47d409186d50d0a0bcc0a2404987ee13cc2878ace808b2294024403780ca009200ac3c70017002c02280a12589002e00a8afb006e002c097890709ce06bc27985e3155217d45e085a31601002e050804509ea002a01bc015108a002c02285fd014200dc09782eb0b0214b4105839119a6079459c4037802a2aa452c82d90bca17d457d8b010a4a168c0d784f3101e1d8c3d283d10ef63ca41b64015802a011401b80d105b2002c05081af026e1b3c08092c701f604ba09bc3270db63ee2080c015006e060c0684037802a002c0cd8327008a02848cd82bf204a13ac37686f10d9e193c01b812f204207e429c4037a5a614242e040159576071400a8abb035e05d427980370a31005600a8abb039a139426f8323156a040455c4015957627ac0ba81571491002e05081af0016490400a400b80162d540d784f3008a2afc31d8aff14e208dc0cd4015801629c455f8b550436246a005c16f02fa16ac2ac800b0346064c0b5400b82fa04dc00a831f001602840a6812e8347002c0cd817d0a6e1c643ad8f5902e905f6005811d0bca05bc59d844108ae2d5a0b7c045026e326400a41378ab20a540cd813705b205bc36d875b234a3d64580416f8bca002c38c416b88be17940668bdc829b178c207413780162b043f18174802b005409b82bb066a002c2ac81930f66066c48082cd17b104de00a8335001616942a989df0bca1dca00ac01513be03440d785a503aa389200ac015033601140d7863b001615640508137141e38943d5874911663dac46b41378bca1ecc48040618b4a17c43238fd325a647845e087530ede06942b085bb052e04da00aca5913f2002c2f289030335002e00a8a490336018409780150b4a05342f583db050e0ca43a987710b7616e4160850908520fec22e871f101a002a030c01500c2277c0b581e2802b068c16c80610142011400a92c513f20c9c42085a506ee1e947de81bb0d9e07e4171829b02de235c42b8a0c802b068c16c80610be218940508045258a0c6c0d781e103d21e943d387a90d9e1b743a992c705c63ed4020882b1eb23f9c293877b153e05f4238846f03ba00520f4c8411c4a2bea0f0c1a303c64ccc0f041e3814201149628b35064e05340cd41e1825e)) (q (ReplayFast.packedGroup 6 0xe40468714825f0264097815d1ad605b44b28a0b019208a403440f7845e0f4472a4087810e12aa057c31d062606e419940a3a5d20872043c31d010e057407b9183268a028c221822f0bba088410c8311121a00a41a483470126124a051c0f702ba05b44b29345063a032406d8ccf215604bc2ee85db05ba0b6c189822704d608bc668807a810f188400493330146021c22f82170416087c1ea8f2f046e08d40df80c700623fec057421f842e08c20dfc445046d021e2cc831d043a083c0c9808705fa000c77b807709de087a051d33301460874060c20f0326094a051c31d0bae49cc2e985990baa028c1cb81bf018212145f7425388be085c2ac85891e8108c60ee897903dd08461338ee481ef057418e806902b600f403f85d906fe1664014890d12521552034c15d0461008e07b89b4802f166c263806906464ccc0118211154e100c370801680473dbc31d859b01320c8c16d82530072008c0d88f5e852b019c07942938496392a146c04503c90a2662b8e6504963972143cf0f04963c1213fc06b189109d67258c4904963932071c35f0c5e038c13a809084f332ec6998c2e84ef38cc715824b188109c62d1800884db35dc6ae85b71af9099e77584c31be9098e25286ee84c3092c77641ad835a444212fc4df09c2077212ec159026d002e1cf800a84b70eec005425988b6002a127c3c1001509361df800a84970f0c0054249878a002a121c3cb001501ae035800a84831164005423f877a002a11ec3cd001508ee1d2800a846f12dc1f44235896e0faa01ec4d7007908c626c803c845f136c01e422d89ba00f2114c3df0079057e0af803c844b0f8c01e422387c200f20b0c161007905760ae803c844311ec01e421988fa00f201dc4250075036e18c80da840f22fc00541c18636227a0c8c1c1001217d40c8420387aa13dc251419183ea03442798191001506fe2028486830f3eec8cc918a82ab03f40aa4183901e00220b9c067030501d603a820702e6080a03ac00b040e012410c800900ea168c29282df0a76460422c874f0eae0f440c38f530dae453c17184ed0b9218ca0b8ce1b0c3238a20b7c2cf001504762428d36817307ac00c402b8a0e002a004c16f00561664004863d228500ae0158049001206fc193811d0dbe05c2024c0490171061e024818680e301240384077809201da10fc04905fd087602488b0843701242bb421980924bda10bc049161508560248796841f012418b420b80924c72103c0492635080e02492f483ff012443e41fd809220920fdc049115107d60248a8c83df012456641e9809228820f2c0491501078e0248b6e83c3012458641dd80922e020eac04911a1073602488e2838b012453241c18092295a0dfc049165d06ee02489d2836b01243f941af809228fa0d5c049140d06960248aea834701244fb419b809224420c1c049137106060248a2c82fb01244e241778092279a0b5c04911e90556024899c81f701244c640f380922412004c04900120bf444b402b80922bca004c0490012253408e8049005605ac05c400982de0024049811518110026024816f063e22dc00481ab207a094c3d74009809205bc0ae816d180213b44b28bc5116e110c0928ccf1ad62e2c22b9215001222c2015c04902de22dc5e281771716115c07d815d0c86169c0b68af30bea0554298807b1ff603cc104847b180240f40158ba9203a4acc2eb8fa70afe0c5a0aac15d12ca0c7c4948cd708f600a207dc04902de05f408e831f0b322f140bb8b8b09ca17943238fb10a5a2bcc46f92c7021207e407d8fd902aa21820bec049178a05dc5c5845709ca0c5c2dc864f22fa04720bbc04902de04742979333129a17943238fb122b905d61e4800a82e711d40314171809227620b7c11d00922bcc4ec8049004a25340338a4482d70a444ec4167809228f208bc049022d05962cb838f03f9056e0ad803c82b311d401e4157a00608c41d48022829b0afc4f440f38b4e4794486400982ba05b498480f3001231142ee85d70bb616c47fd9159089602bc8558d6b164d0526413800a828f45c401e4145886a177a034c06914e503ae20f842108721c1a034c59b228624f4129808d109203ac034408d871a023209bc4d5007904368a5803c81d3002c30280e90899040602890d481f7059c8b840b9974617cc8ef8bc9017203ec4a38bbf09e6315205cd1df017103ee08080fb1655040601281010b3602641b54101977e2e142728ba3094a2e1422b8bc9056a2e8a07dc9d501f60c9c57740fba04a2f243758f53231617cc5d1409580720a1404a88651b9502361ca808c8183258c2cc8171248102f676a8ecf098637c2050c00b1622116405e8b1314b60304582899301421dbc2e082b108e603ec27384df121200f490b8a7303ce0f9a07dc0bd16260a4452d40bd817a2c14060ca5b0bca2c5c00584551622139434640bd817a2c5c2d1859707260bac0c984190016264c05e806b1b0e3b5c2508158817b030458c40b9a4962f245d1932120f9017e355812908f21232024c05f017a02e402485ff096a09b206cc3b10876224205cc0b900be02f602485ff00162b7c22f82fd096a42ec2a58ef2817306d4024405f8092017c1d784b913c1012606085c70bfe48fc2c584b5030100f6024803d0642054c05e83ef001613ec05c8a4f01a22a0c0bb812308a6) (ReplayFast.packedGroup 6 0x121423f803b039e3e3c85781a70352163c01e807f01d900ee003847f090a014c2c086190c760cd42ac83211ed6012c0c6919d0076436c2b98f810ade04dc00182db07ba0c2400c8077190a370c7268ec7047219d203bc0cd1aca01dc27b809080ef31246cb81311a8d00ee0038321090a160430c805308fe18ec7b5804b031a467401d8c99041a03b403b8293189101de12087fe8077001c19084850b021864029847f0c763dac025818d233a432400c80ed233a160406680771806306c6408c4917da043c04884990016322431083051906150c01d409184823fe203bc24b1ad2357a025c417067e012c0bd822f073618841b8808680a7001c30c863b00a6121403b8321014d01de0038053090a00742c086190bfa01dc18f80f10122159404e90ca8123083408e919d02d20bc413a4077800e014c00e85810c3218ec8c680911eba1bec0bf4053803a001c30c863b017e3e04052831f1eba0d6c029848101c615bc05681270612436403b40ad863e0c240c54053800e18ec30c801d014a0c7c02980a781c6063a029c63b000e18642fe801d017e15cc2b280a5063e31ec246858f231a038c2ee80bb04e609a402981f6814b024489d409d818a2f7c69b4077806601da00ec581000e186431d80ad016602c405a809d090a02fc7c0858f06423dac01b801d01c6106c2ce409d800e18ec30c809d063202d405880b3015a21b401b835a813b02d400386190bfa070c04e80bf1f02091c7c5837b026e0c24019409d8c760c6400386191a3217f42c0847f262e03b404e83090616177c29a8019014a0d7c8da81cb01c20622052c0e70239027605a90cb08fe02b404e810d045e2a8498c85db0a6a041c611409d816a432c058911100ff01fc1b9911280670844009c0bd02ea2b2a006c38d072a32642cd85fd0c5e193430a8613001a12240098033199a03d40524013805a07cc0f5869f127a48d2006c59b0c5e184c30a8c990c9a0e542fe85dd08f204440068d930b3619341c6811102b211e404e80b3018e119c8898013025602960e880a6813b079c2ee830e801b193400681ed04561fa2043c21100ff2b2c1258edf1be6130c76c407b81b2117a03cc4f702c5016e1308c8a805301d40ff81fd010e193c8be401f81e6007c198831b02be0c4c00480c520da091405880db0bb6175c2ee802900ea08bc01e83d100b63954024405b80f6147c86d9326803f03cc18d801f058e0cbc128827d05fa046a00fc02901e6064402d85d70bb6007c06f80790bba491403f80a501ee027406440a58bb6175c2ee8cd9053e01fc04ec5e500ea04dc276844b01f501fe024800900ea0f4483792b30afe083c5f5407780fe08ba00fc119003e016c2ee802900ee03dc064809d044a029413d407782ca01da07bc0f3223a00242ed85d70bba0c6c03c804901ee35ec13d80e106ba0c24117803d07a24acc27692e92632087207bc5dd005201d4122830d01ed046600f80f300b6064416e85d70bba00a466c82250bca01d409b84ed014603ee1d6820f178101de02d82dd0bae1774079831b0b36037c00f8223045e04dc186901d04fa0d4c66c829f0146111c10e820f0b0a3cb411d807681bf0e9c2cd82dd0bba0c6c51981b3012e33641418229014b0c3411740798bb601e40b28ff3146501e600482170322179401480750d19016e0c880090052168c02d8079009214942f2802900ea0c6c8be82910e321d7c3d281870bea03ea03cc5e500ea1abc8f08393042d016e00480f3066a00a418d8257043a149c2f8816d00b601242cc80090b46179403a85bb056209f4122807880b7087429385f102da168c0ef874b0ea6067417d91eb014a16ec408888300b60a2c99580df084e1b2c08c901506561a82030c1b500c105b63b7876d1fce3d4c0c340f3832200a403a85e50c8e3ec43c9873f0e321e94079831b0012059c8f940f380ea03cc010819a82cf173416b85c9030d0576147800882b70904068414b890a061209ccdff1e7a130c798412f9b863ba409c8c84815f00b416d8f9d03ce06c44da40a9847a3202051c0c7248a15c2046ced1190a093476d4079843a01e40044087840a07ea03fcb270079019e0d28067037501e6107891c80d3216c004406583ca07d41018008807300a4012403783921872014c31d006e0574014859b01320f7431e8c7700f204ba014c08700920024292803702ba178c5768065064a00a4034822f09da11ac2ee86371f260914807819105b2059a014c065064a00dc0ae803902da259400483d100fe4acc8378fe9199e08741128443011a056c2ea85d9005249742bf40658072002401b815d063a0c442ee822f007a02341e884ed014500e601b815d063a18f48a1803906260c4413785dd031608bc0e3803c807300dc0ae831d007209bc18381c1031500e6192800902ba0c7418a85dd0bae176c117803d07a24acc0578c391fd20aac2bf821c806f00dc18e80650b3602641ee863d18ee01e401c4065806e021c024825f0012168c0328cbd03b901960048087009214942f183a303c611b42f981830f4a3f9c3bd86011f7500de0438049006e01940044037829600dc0ee820b0152002201bc0870092052c00480370012137c1d185a3146a078a046c16d063a08bc01e92b320de2c9c22180310a664b9c157403981320f742cd831d1ad6259463b83490b5a))) (q (q (ReplayFast.packedGroup 6 0xac00780070642004c0a98005029e378c09a8cb2800b002431d80070032004c01286110642003c44a802b07ba3e040a98c6102ea32b433f83f102260454240801f00620df4002825d00420764184899b159100c601882db028a0ed200fc0090c7607c44bb4005a1ba028c002400f801200940098343211a001c3088019001e007c2ba81450bb215ec8018734803f0024007801f0c42004c00c863b1f0200dc01083dd09f900de0048007004a1844009801902f2123427f85d90bba03e4499400f803e18840098019001e3e0467f83b509fe05e4010c279186a05d409c400f8012007c31d800f0041007e00c801f028d008600980190c42008403c839d006d00e60ba824b1e0500de0c9803f011616940ba8286804b002400980ab004900ae004863b001d004e00483210c76007400980ff08bd004e0048007064218ec30c801d003202fc7c083b721ba0ed412e84ff00260d7c83f8a930b0d004e05f8f8102f2004c036402180423274658825b194d0086010817504963c02010cf0b049a3c7200cc0090642463453080090c760f7400480070df6104c23f803b0c2202e401583210072054c2ce8019018e4914720819702950066004800708fe00ec30880b9003200ac01c8321090a47bc86585750d3e024c9a6827b04a200da00cc4130012001c01c8fd700560c840a98485007a00640c98021026209b2015c0090076001c242832106a200aa020cfd70042052c12089bc807b0024003803b00720c840a98485068619fa00cc009000e00ec308847f007220547eb832102a6121424f863b008e002e9468815007a010c0f98c67181a30ac4cd8cb3192600640778747084e068414b8c5704b2047c02081db001604f2023cfd702a642f40c9808b133632cc2d78ae680874a3401e8c67181a30ac4cd8cb3192631b40778747084e068414b82590242047c7f5823b0fc900f606980088077002401c920f1fae104c0a440398012007414e402b831e013c6954029801217f42c0833d16723b22010cddb0496378a008cee123ee1e4402d40098012004407940098022008401481e1035600ac1c981c50bca028401c80750c8e1cf43c98fb10ebe193c7a9806902b2051c047800902123eec2d184cd05cd00a60108011035600a401c819a805300440e284e922fa1b0c0aa40218052011401c8075007600a4010828c805300ec01c807500520794010c02103dd00a6021803b007201d40148085007a01c2021c03900ea07340b585e504e238da014c03900ea00a40bb803d8042068a014c2bb007600f40ac8039008e01d4008802917a22f3c69682ca807b00ec01e804309c2078c00485a300e5010e01d8065007600f42f2873d0c9e09c46cc403d830205dc0f4846d0bca13dc04e403b802200ac2cb8393007201d401d817722fa193c10a82cd0b82113c103403b807a193c015803b03f20ebc10e8a9b001100f6378803900ea1cf42f2816b037a354201dc2bb00561b0c32782651e96020422781508057004401e4029837a431200fc15902f2072c086822f00be0492008c061063200e403a8011032200a42cd84c7005600ec00f825d03f2070c7bf8fa9216201241c1815c807700242cd85e5007201d401d83af0092353439e403b801200e403a81f9015e00ec10484b50abd00ae01c80290f160f440308039002200a42cd84c70012064403a83190056014c114820b00c60ebc0248e55048a010c15486c880c700e403a81f9015e331403180090bca0124292864726163d9a029c59b098e00ac5198009007201d488982af003e04340fc8161121a00ee79380488057166c1ca8097084203ac21c8285222605649764029801200440c883190bca00e403a87930e7e1c643d286270dae2bb42d1816700522f04276820b04ba04340b0801f07a207e47b282e50092042493f890c802300ec01c80750022179403e4011807201d400880d100ce06ba008c03900ea0044120802a802300e403a86270dae004402481f5030208047c380770706042402940118022175401c807500c20ebc8b381f902120b9c03ec07d02b601fa03bd1df009209048f0852900f9014e01c8075091e051c24f820b04824002008c03900ea022401d8039063201841d780770ed6004201dc03900ea00ec2f2828d00fa01fa01dc07500a6029401d81f501a201f432a403b80ea1c643d286270d8a019c01d80fd030605f2052c181035e045c32a409d9ed20022048cc871da6093476e40898012012410d8f2680ff07d413180d080c3018410e858900fe0302029c05303c901fe25a891880c3087403f819104ae477c0248335007201d403080750522012203fc0490a46086c6e8803900e901de057815903d5017e0618fc08077073401d81d480a707a40b981ee807b03cc065403b80ea0a5200ec01d000e117c64c8aab0c76186401d831906bd00ee22f83dd01c90076003861900a6007401d80e9007a02fc7c0804b0392017c076806d890205e41088136807b014c003801d0076186407480bf1f0200f42408137009605e4009404b9f1e163a01ec03b00a61604003801d0c3203a405f857300061f6431d8335091a11e40ac86e5209e01dc7c78d65041a3dac12b827300da0a2c01e85b7027d00f60a187b08077001c30c801d017e3e042b987d900a618ec20d8089091a1b941ee8f8e803b014c00e80070c32) (ReplayFast.packedGroup 6 0x3c000800508be00fc02b80490022005c10687ff1c110046010804f17ce47da007c241001600fc22f8011001e001400482bf00363aaa008c2410016009400280130011003e002800f00560904005803f08be01ac00e8c6f1ede0ae402a400f801e0044091806b183500460048005000200b40128241002a002c0248d3723ae120493580b91ede004200ec00924d6001a008c0391c110006002800108be002c0088157000500060028023000203444c289cf003a16941fe8a411f7a26644ae4023800a0024120800b0027004c00dd26b07b9004e02491d68003001400483dd02ae49ac9a7800123ee145c02183b88023011401282410aa22df2002c0130012008c00880b3016a08cc1db801b090a00cc05f8005007e00ec8da91f7009a151401891228037008c69b40118026008c69b80090046049c242801b076a02fc002803f08ce10fc008803a802700240118027005234dc09384850efe00cc6b98043236a00ec0028013186d00ce0048023024e12143bf8f8b017e001401f91b50075009e0118d370037002435384851ff602cc063858f08ce02fa00ac52d00424b32009cf7302ea002a008c01300a500260048043007e002c01a801521960042009c003027e040c2ae9264801b01144d882bf004d0026004800d00ce002a006c01319fe117c03183930b0e3b841248c8a801300b400d86290066004c004856b00f6002c02d823d1a490026016801b0c5618a401980410026018c004801100164de478c803708be1054142800d190215a475240378026004400593791e32018c3158629004a10541428037001b0924644800d18dd00de752800d1dbd00960cb845f001500263228051073600241064013804a00b4019801b0c5218ac00980371d4e1e74005937908be01ec78c80911de200240064037808600fc005803580ca27d400a4013804a00cc2b58edd002640bc032800a80270094019856b1dba01742b680031d4e0a2c643809100ca035c005843f26f2117c8ba917b1e320fbc20a8e1f1dce3bc468a8199085a003401a8012804b012c77881c300be01a40128ef52052070c02f8025268a3c6425d8cc7036e0cdc1198469006d012e0258043007e0184005404b8326012c0b1806d09da01bc70b8fdd243901be921806d89e6273a025c19300d9003602584f3001901b62d28ef480d3017c8c34067802a01947eb80a91db900560338015047a31fa033ced302ea321a032c24f0496321a031c0631902090c7664063847e092463f406180c2321c0ba824b1da60ecc76e4061802a08f41278c7f0766320202dc00b047a31ba008c23d049e3202000c001002100360008a00801300340044017802e002202ac0010299014e00083f8809f0354004404b800229f2024c001143d011e0008a4a8087000453140418a9e002201fc0010f2100f619e8008807700049a5403980020a0201bc001240d00ce0eb800880631834004402d8bfa0022015c00112f5009e0008b08804b0004169402380020742010c5810011007e00082cc803b00044cb401b8c3e002200cc00105f1004e12b864a801f0004050400b801e03b4097800b1f021214046400b8002002c70e800f01da04bc0e89249090201b40bc81ad045d003e000800b1c3a06a4094802d004e006c0178cd303a1002e6428141027620fc7748d61090a03d405f90551f024674108810c800f01ac64540058012127c0b7861902e2026c1268e1880030024000800700261864308800f000a04ac096802d018603147fd90cb252d00160048001001e001c00986190c2211fc002800b1f1e23540259245252d002e004800f000e004c30c84850cfd0006004800f0002002c209921e80170024000831f000e003c7eb80130c321844242847f000a127c31d8f5d102a460c08086fb02560064720867f008201bc00540198012001c0098001063e18ec30c800f1eba460c37d812b090a0d4433f4001803241a40048007001e11fc0098611003202dc30c8fd7018608cc9bc801d000a02c407880c5090a39042d9801f000242dc13b8787027609b200cc009001e4b142098009000e003c00992c50b7e0c647eb86190c2211fc002802103a60d0413b801907220e64264809e8043002400792c50b7e0e74002863b010600240098007025a003c30c8611090a11fc0028e410cfe3e3c6648001003f07cc12a401d9bee07ac109401982160a22009c00900260c7c007918d00320a74055401380260066004801d241d004e0078013000a28440728587041a38840858e50802700240078013003a0a7496240138012003c9078fd70291003e0048013028e003c00e80070c3200143108019017e3e041db83b5018a00bc4da803280330024007801f003a004c31d80190b0e117c2e890bc803f19040044019801218ec10684bd08bd004e0048007001e00740028127076a186405f8587019e117a007c319000a067c00c80131f02163c223825d018a003c01080230919006600280e5001200148c6801f0b1e067c31d816f0032117a00fc19f000a3e3c21d816f08be00240028f8f0c7600662cb83a7041a042c63c400f8012001c0028f8f018a056424081050c4200847c0800f00a9004e007801f1e19003e01c8c9f04b632a2002c009000e0c84012801302a6006424f800f00563184002801f04b605d4069401f9e3e093465940058012)) (q (ReplayFast.packedGroup 2 0x1400489bd00363722000c0010006007401e400380220004002800d003e0c8c12b804700160024035801d000e34dc60d8c37090a01640ca80dd017e31fc2b9856b00060c0c21582990266197c88c90ef17d90036008800b001e001400a801300d600346374015841a1ffc13f40138646166c04c80948023) (ReplayFast.packedGroup 1 0x64000812d26f20004095802f025a03147c58ea312c2467434e8087045900060078001004a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29189 : (runProg 6 (evenMask 217) (s29189,get4 s29189 0) p29189).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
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
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4129 := (m.poolC true [19, 26] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5961 := (m.poolC false [3, 10] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 51] [57] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6681 := (m.poolC false [39, 51] [57] 0 0 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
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
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h52 h54 h56 h63 h64 h68 h76 h84 h90 h91 h93 h100 h106 h107 h110 h112 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s29189 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4210,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z882,(R Z5240 u112 112),Z882,Z882⟩,⟨(R Z1945 u54 54),(R Z6737 u68 68),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R (R Z3092 u52 52) u64 64),Z7392,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z247,(R Z4591 u107 107),Z247,Z247⟩,⟨Z1126,(R Z5371 u90 90),Z1126,Z1126⟩,⟨(R u106 Z2166 106),(R (R Z6841 u28 28) u68 68),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3433,(R Z7594 u28 28),Z3433,Z3433⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4959 u91 91) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R Z5594 u100 100) u117 117),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2451 u112 112) u127 127),Z6940,(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3645,Z7800,Z3645,Z3645⟩⟩,⟨⟨Z689,(R (R (R Z5093 u84 84) u91 91) u107 107),Z689,Z689⟩,⟨(R u65 Z1704 65),(R Z5736 u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2694,Z7179,Z2694,Z2694⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4299 u90 90) u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z938,Z5266,Z938,Z938⟩,⟨(R Z1976 u110 110),(R Z6757 u68 68),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z3121 u122 122),(R (R Z7451 u28 28) u52 52),(R Z3121 u122 122),(R Z3121 u122 122)⟩⟩,⟨⟨Z297,(R (R Z4658 u112 112) u117 117),Z297,Z297⟩,⟨(R u71 Z1163 71),(R Z5406 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2247,(R Z6862 u68 68),Z2247,Z2247⟩,⟨Z3491,(R Z7632 u52 52),Z3491,Z3491⟩⟩,⟨⟨(R u12 Z500 12),Z5004,(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u126 Z1542 126),(R Z5628 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2507,(R Z7029 u52 52),Z2507,Z2507⟩,⟨Z3690,Z7826,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z5129 u84 84) u100 100) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1768,(R (R Z5803 u107 107) u117 117),Z1768,Z1768⟩,⟨(R u56 Z2826 56),(R Z7213 u52 52),(R u56 Z2826 56),(R u56 Z2826 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4422 u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z5301,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R (R Z6791 u52 52) u68 68),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3318,(R Z7499 u52 52),Z3318,Z3318⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4909 u84 84) u100 100),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u56 Z1201 56),(R (R (R Z5450 u91 91) u100 100) u117 117),(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2306,Z6884,Z2306,Z2306⟩,⟨Z3528,Z7724,Z3528,Z3528⟩⟩,⟨⟨(R u12 Z564 12),(R (R Z5038 u112 112) u117 117),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨Z1637,(R (R (R Z5673 u100 100) u107 107) u112 112),Z1637,Z1637⟩,⟨(R (R Z2586 u52 52) u54 54),Z7082,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,⟨Z3758,(R Z7848 u52 52),Z3758,Z3758⟩⟩,⟨⟨Z774,(R (R Z5160 u84 84) u107 107),Z774,Z774⟩,⟨Z1823,(R (R Z5843 u112 112) u117 117),Z1823,Z1823⟩,⟨(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R Z7250 u28 28),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2904 u52 52) u54 54) 56) u64 64)⟩,(R Z4075 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4486 u100 100) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5346 u90 90),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R (R Z2078 u100 100) u112 112),(R Z6813 u68 68),(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3373,Z7557,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z362 71),(R Z4933 u117 117),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5484 u91 91) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u62 Z2356 62),Z6900,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3606,(R (R Z7752 u28 28) u52 52),Z3606,Z3606⟩⟩,⟨⟨(R u93 Z644 93),(R Z5068 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1659,(R Z5700 u100 100),Z1659,Z1659⟩,⟨(R Z2635 u52 52),(R Z7132 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3801⟩,⟨⟨(R u1 Z827 1),(R Z5197 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1902,(R Z6714 u68 68),Z1902,Z1902⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7284,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4144 u84 84) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4247,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z909,(R Z5247 u100 100),Z909,Z909⟩,⟨Z1951,(R Z6743 u68 68),Z1951,Z1951⟩,⟨Z3102,(R Z7401 u28 28),Z3102,Z3102⟩⟩,⟨⟨Z269,(R Z4603 u107 107),Z269,Z269⟩,⟨(R u7 Z1132 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R Z6845 u28 28) u68 68),(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3441,Z7607,Z3441,Z3441⟩⟩,⟨⟨Z440,(R Z4982 u107 107),Z440,Z440⟩,⟨(R u93 Z1485 93),(R Z5601 u112 112),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2456,(R Z6972 u28 28),Z2456,Z2456⟩,⟨Z3653,Z7808,Z3653,Z3653⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5097 u84 84) u91 91),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1735,Z5745,Z1735,Z1735⟩,⟨(R (R (R Z2717 u84 84) u100 100) u120 120),Z7197,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R (R Z2717 u84 84) u100 100) u120 120)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4319 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z943,(R Z5280 u107 107),Z943,Z943⟩,⟨(R u7 Z1986 7),(R Z6761 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3201 126),Z7470,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4668 u112 112),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),(R (R Z5431 u91 91) u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u12 Z2251 12),(R (R Z6867 u52 52) u68 68),(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3501,(R Z7694 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z5008 u117 117),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u63 Z1571 63),(R Z5639 u117 117),(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u57 Z2524 57),(R Z7043 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3718,(R Z7830 u52 52),Z3718,Z3718⟩⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5134 u84 84) u100 100) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1787,(R (R Z5812 u107 107) u117 117),Z1787,Z1787⟩,⟨(R u63 (R u56 Z2834 56) 63),Z7223,(R u63 (R u56 Z2834 56) 63),(R u63 (R u56 Z2834 56) 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4434 u107 107),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1046,(R (R (R Z5315 u90 90) u91 91) u100 100),Z1046,Z1046⟩,⟨(R u71 Z2022 71),(R (R Z6796 u28 28) u68 68),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3326,(R Z7520 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4914 u84 84) u112 112),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1222,(R (R Z5457 u91 91) u112 112),Z1222,Z1222⟩,⟨(R Z2318 u61 61),Z6888,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3546,(R Z7737 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),(R Z5047 u117 117),(R (R u12 Z572 12) u28 28),(R (R u12 Z572 12) u28 28)⟩,⟨Z1642,(R (R Z5678 u100 100) u107 107),Z1642,Z1642⟩,⟨Z2599,Z7090,Z2599,Z2599⟩,Z3762⟩,⟨⟨Z787,(R Z5166 u84 84),Z787,Z787⟩,⟨Z1831,(R Z5858 u117 117),Z1831,Z1831⟩,⟨(R u57 Z2941 57),(R (R Z7255 u28 28) u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4094 u112 112)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z4518 u107 107),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1106,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1106,Z1106⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),(R Z6818 u68 68),(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨Z3380,(R Z7566 u52 52),Z3380,Z3380⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4940 u90 90) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1353,(R (R (R Z5490 u91 91) u112 112) u117 117),Z1353,Z1353⟩,⟨(R u62 Z2368 62),Z6906,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3613,(R Z7759 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z654,(R (R Z5075 u84 84) u90 90),Z654,Z654⟩,⟨(R u1 Z1674 1),(R Z5719 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2644,Z7147,Z2644,Z2644⟩,Z3809⟩,⟨⟨(R u65 Z845 65),(R Z5209 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1921 u117 117),(R Z6719 u68 68),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7290 u52 52),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4267 u90 90) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5252 u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1960,(R Z6749 u68 68),Z1960,Z1960⟩,⟨Z3107,Z7412,Z3107,Z3107⟩⟩,⟨⟨Z289,(R Z4622 u112 112),Z289,Z289⟩,⟨(R u7 Z1141 7),(R Z5391 u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2194,(R Z6853 u68 68),Z2194,Z2194⟩,⟨Z3451,Z7614,Z3451,Z3451⟩⟩,⟨⟨(R Z465 u42 42),Z4989,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R (R u93 Z1496 93) u125 125),(R (R Z5618 u107 107) u112 112),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2463,Z6991,Z2463,Z2463⟩,⟨Z3665,(R Z7813 u52 52),Z3665,Z3665⟩⟩,⟨⟨Z705,(R Z5116 u84 84),Z705,Z705⟩,⟨(R u106 Z1746 106),(R Z5791 u107 107),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7202,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4327 u91 91),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z967 u84 84) u91 91),Z5286,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1993 7),(R Z6779 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z3231 63),Z7479,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R u71 Z320 71),Z4704,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1182,(R Z5438 u91 91),Z1182,Z1182⟩,⟨(R u12 Z2261 12),(R Z6875 u68 68),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3509,Z7707,Z3509,Z3509⟩⟩,⟨⟨(R u12 Z548 12),(R Z5024 u107 107),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u93 Z1582 93),(R (R Z5654 u100 100) u107 107),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2542 121),Z7050,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3733,(R Z7835 u52 52),Z3733,Z3733⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5141 u84 84) u112 112),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R Z1813 u100 100) u107 107),(R Z5821 u112 112),(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),Z7233,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,(R Z3927 u100 100)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4455 u117 117),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u93 Z1051 93),(R (R (R Z5320 u90 90) u91 91) u112 112),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u56 Z2033 56),(R Z6801 u68 68),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z3337,(R (R Z7529 u28 28) u52 52),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z337 7),(R Z4919 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1232 u120 120),(R (R (R Z5474 u91 91) u107 107) u112 112),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨Z2334,Z6892,Z2334,Z2334⟩,⟨Z3566,(R Z7743 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z5058 u84 84) u91 91),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1649,(R Z5685 u100 100),Z1649,Z1649⟩,⟨(R Z2608 u122 122),Z7102,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3776⟩,⟨⟨(R (R Z807 u76 76) u112 112),(R (R (R Z5174 u84 84) u112 112) u117 117),(R (R Z807 u76 76) u112 112),(R (R Z807 u76 76) u112 112)⟩,⟨Z1871,Z6081,Z1871,Z1871⟩,⟨(R (R u57 Z2948 57) u61 61),Z7267,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4524,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1114,(R (R Z5358 u90 90) u100 100),Z1114,Z1114⟩,⟨(R u57 Z2099 57),(R Z6830 u68 68),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3388,Z7584,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z392 1),(R Z4946 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1361,(R Z5501 u91 91),Z1361,Z1361⟩,⟨(R u63 Z2404 63),Z6920,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3617,(R Z7763 u28 28),Z3617,Z3617⟩⟩,⟨⟨(R Z673 u30 30),(R (R Z5080 u84 84) u90 90),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u65 Z1689 65),(R Z5725 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2648,(R Z7156 u52 52),Z2648,Z2648⟩,Z3828⟩,⟨⟨(R u65 Z853 65),(R (R Z5215 u91 91) u112 112),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1925,(R Z6725 u68 68),Z1925,Z1925⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7354 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4287 u90 90) u112 112),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z919,(R Z5259 u107 107),Z919,Z919⟩,⟨(R Z1971 u110 110),(R Z6753 u68 68),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨Z3117,(R Z7445 u28 28),Z3117,Z3117⟩⟩,⟨⟨Z293,(R Z4635 u117 117),Z293,Z293⟩,⟨(R u7 Z1148 7),(R (R Z5398 u90 90) u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,(R Z6858 u68 68),Z2207,Z2207⟩,⟨Z3458,(R Z7625 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z493,(R Z4996 u100 100),Z493,Z493⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5623 u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2477 u64 64),Z7011,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3672,Z7820,Z3672,Z3672⟩⟩,⟨⟨(R u7 Z714 7),(R Z5121 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u106 Z1758 106),(R (R Z5797 u107 107) u112 112),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u126 Z2816 126),Z7207,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4343 u91 91) u112 112),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,(R Z5292 u112 112),Z973,Z973⟩,⟨(R u71 Z2007 71),(R Z6786 u68 68),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7491 u28 28),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4904 u84 84),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u56 Z1195 56),(R (R Z5446 u91 91) u100 100),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2296,(R Z6880 u68 68),Z2296,Z2296⟩,⟨Z3519,Z7714,Z3519,Z3519⟩⟩,⟨⟨(R u12 Z555 12),(R Z5032 u117 117),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5658 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2570,Z7077,Z2570,Z2570⟩,⟨Z3739,(R Z7844 u52 52),Z3739,Z3739⟩⟩,⟨⟨(R u71 Z751 71),(R Z5146 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1817 u107 107),Z5830,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),Z7243,(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2899 u52 52) u54 54) 56) u64 64)⟩,(R Z4051 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4471 u100 100),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1077,(R (R Z5340 u90 90) u100 100),Z1077,Z1077⟩,⟨(R u56 Z2047 56),(R (R Z6808 u28 28) u68 68),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨Z3352,Z7547,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z341 7),Z4926,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u57 Z1239 57),(R (R Z5479 u91 91) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6896,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3572,(R Z7748 u28 28),Z3572,Z3572⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z5064 u84 84) u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1654,(R (R Z5691 u100 100) u112 112),Z1654,Z1654⟩,⟨Z2613,Z7123,Z2613,Z2613⟩,Z3784⟩,⟨⟨Z811,(R (R Z5188 u84 84) u117 117),Z811,Z811⟩,⟨Z1894,Z6529,Z1894,Z1894⟩,⟨(R u121 Z2961 121),Z7274,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4130 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4539 u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1121,(R Z5365 u90 90),Z1121,Z1121⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6835 u68 68),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3424,(R Z7590 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4954 u91 91) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R Z5590 u100 100),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R u63 Z2418 63),Z6929,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3635,(R (R Z7768 u28 28) u52 52),Z3635,Z3635⟩⟩,⟨⟨Z679,(R (R Z5086 u84 84) u90 90),Z679,Z679⟩,⟨(R u65 Z1698 65),Z5730,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2662,Z7167,Z2662,Z2662⟩,Z3833⟩,⟨⟨Z864,(R Z5235 u100 100),Z864,Z864⟩,⟨Z1931,(R Z6731 u68 68),Z1931,Z1931⟩,⟨(R u57 Z3033 57),(R Z7375 u52 52),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4189 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4226 u112 112),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z884,Z5241,Z884,Z884⟩,⟨(R Z1948 u54 54),(R (R Z6738 u28 28) u68 68),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7396,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z263,(R (R Z4594 u107 107) u112 112),Z263,Z263⟩,⟨Z1127,(R (R Z5382 u90 90) u107 107),Z1127,Z1127⟩,⟨(R u106 Z2171 106),(R (R Z6842 u28 28) u68 68),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3434,(R (R Z7595 u28 28) u52 52),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4962 u91 91) u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u93 Z1475 93),(R Z5596 u100 100),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6954,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3647,(R Z7801 u52 52),Z3647,Z3647⟩⟩,⟨⟨Z690,(R (R Z5094 u84 84) u91 91),Z690,Z690⟩,⟨Z1712,(R Z5739 u117 117),Z1712,Z1712⟩,⟨(R (R Z2713 u100 100) u120 120),Z7185,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,Z3859⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4307 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z940,(R Z5277 u107 107),Z940,Z940⟩,⟨Z1977,(R Z6758 u68 68),Z1977,Z1977⟩,⟨(R Z3123 u122 122),(R Z7452 u28 28),(R Z3123 u122 122),(R Z3123 u122 122)⟩⟩,⟨⟨Z298,(R (R Z4659 u112 112) u117 117),Z298,Z298⟩,⟨(R u71 Z1165 71),(R (R Z5408 u90 90) u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2248,(R Z6864 u68 68),Z2248,Z2248⟩,⟨Z3495,Z7679,Z3495,Z3495⟩⟩,⟨⟨(R u12 Z503 12),(R Z5005 u112 112),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R u126 Z1546 126),Z5630,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2509 57),Z7035,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3691,Z7827,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5130 u84 84) u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1771,(R Z5805 u107 107),Z1771,Z1771⟩,⟨(R u63 (R u56 Z2827 56) 63),Z7216,(R u63 (R u56 Z2827 56) 63),(R u63 (R u56 Z2827 56) 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4423 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z5305,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u71 Z2018 71),(R Z6793 u68 68),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3319,(R Z7512 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z330 71),(R Z4910 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u56 Z1202 56),(R (R Z5452 u91 91) u100 100),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2310,Z6885,Z2310,Z2310⟩,⟨Z3531,Z7727,Z3531,Z3531⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),(R Z5040 u112 112),(R (R u12 Z569 12) u28 28),(R (R u12 Z569 12) u28 28)⟩,⟨Z1638,(R (R Z5674 u100 100) u107 107),Z1638,Z1638⟩,⟨Z2589,Z7083,Z2589,Z2589⟩,Z3759⟩,⟨⟨(R u12 Z776 12),(R (R (R Z5161 u84 84) u107 107) u117 117),(R u12 Z776 12),(R u12 Z776 12)⟩,⟨Z1825,(R Z5845 u112 112),Z1825,Z1825⟩,⟨(R u57 Z2935 57),(R Z7252 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4079⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4490 u100 100),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5348 u90 90) u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6814 u68 68),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨Z3375,Z7558,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z363 71),Z4935,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5486 u91 91),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u62 Z2358 62),Z6901,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3609,(R Z7753 u28 28),Z3609,Z3609⟩⟩,⟨⟨Z647,(R (R Z5069 u84 84) u117 117),Z647,Z647⟩,⟨(R u1 Z1663 1),(R (R Z5703 u100 100) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2638 u52 52),(R Z7133 u28 28),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3803⟩,⟨⟨(R u1 Z828 1),(R (R Z5199 u90 90) u107 107),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1908,(R Z6716 u68 68),Z1908,Z1908⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7285 u52 52),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R Z4145 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4263 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z5249 u100 100) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1953,(R Z6744 u68 68),Z1953,Z1953⟩,⟨Z3104,Z7407,Z3104,Z3104⟩⟩,⟨⟨Z270,(R Z4604 u107 107),Z270,Z270⟩,⟨(R u7 Z1135 7),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u106 Z2186 106) u122 122),(R (R (R Z6846 u28 28) u52 52) u68 68),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3443,Z7608,Z3443,Z3443⟩⟩,⟨⟨(R u12 Z443 12),Z4983,(R u12 Z443 12),(R u12 Z443 12)⟩,⟨(R u93 Z1487 93),(R Z5604 u117 117),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2458,Z6976,Z2458,Z2458⟩,⟨Z3656,Z7809,Z3656,Z3656⟩⟩,⟨⟨(R Z702 u110 110),(R (R (R Z5098 u84 84) u91 91) u117 117),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R Z1737 u42 42),(R Z5748 u117 117),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R (R (R Z2718 u84 84) u100 100) u120 120),Z7198,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R (R Z2718 u84 84) u100 100) u120 120)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4321 u91 91) u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,(R (R Z5281 u107 107) u117 117),Z956,Z956⟩,⟨(R u7 Z1987 7),(R (R Z6762 u52 52) u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3203 126),(R Z7472 u52 52),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4679 u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1172 71),(R Z5432 u91 91),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u12 Z2252 12),(R Z6868 u68 68),(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3503,(R (R Z7695 u28 28) u52 52),Z3503,Z3503⟩⟩,⟨⟨(R (R (R Z543 u76 76) u91 91) u107 107),Z5010,(R (R (R Z543 u76 76) u91 91) u107 107),(R (R (R Z543 u76 76) u91 91) u107 107)⟩,⟨(R u63 Z1572 63),Z5641,(R u63 Z1572 63),(R u63 Z1572 63)⟩,⟨(R u57 Z2525 57),Z7044,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3719,Z7831,Z3719,Z3719⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z5136 u84 84) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1788,(R Z5817 u112 112),Z1788,Z1788⟩,⟨(R u63 Z2836 63),Z7224,(R u63 Z2836 63),(R u63 Z2836 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4435 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1047 u29 29),(R (R Z5316 u90 90) u91 91),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R u71 Z2023 71),(R Z6797 u68 68),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3328,(R Z7524 u28 28),Z3328,Z3328⟩⟩,⟨⟨Z334,(R Z4915 u84 84),Z334,Z334⟩,⟨(R Z1229 u84 84),(R Z5458 u91 91),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2319 u61 61),Z6889,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3547,(R (R Z7739 u28 28) u52 52),Z3547,Z3547⟩⟩,⟨⟨Z599,Z5049,Z599,Z599⟩,⟨Z1643,(R (R Z5680 u100 100) u112 112),Z1643,Z1643⟩,⟨Z2602,Z7091,Z2602,Z2602⟩,Z3763⟩,⟨⟨Z798,(R Z5170 u84 84),Z798,Z798⟩,⟨Z1833,(R Z5864 u117 117),Z1833,Z1833⟩,⟨(R u57 Z2945 57),(R Z7256 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4095 u112 112)⟩⟩,⟨⟨⟨(R u12 Z161 12),(R Z4519 u107 107),(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1108,(R (R Z5355 u90 90) u100 100),Z1108,Z1108⟩,⟨Z2083,(R Z6825 u68 68),Z2083,Z2083⟩,⟨Z3382,(R Z7568 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z370 71),(R Z4941 u90 90),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1355,(R (R Z5492 u91 91) u112 112),Z1355,Z1355⟩,⟨(R Z2370 u42 42),Z6911,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨Z3614,(R Z7760 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z657,(R (R (R Z5076 u84 84) u90 90) u100 100),Z657,Z657⟩,⟨(R u1 Z1675 1),(R Z5720 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2645,Z7153,Z2645,Z2645⟩,Z3823⟩,⟨⟨(R u65 Z847 65),(R (R Z5210 u91 91) u100 100),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1922 u117 117),(R Z6720 u68 68),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3020 57),Z7291,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4162 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4271 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z915 u90 90),(R Z5253 u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1962,(R Z6750 u68 68),Z1962,Z1962⟩,⟨Z3114,(R Z7413 u28 28),Z3114,Z3114⟩⟩,⟨⟨Z290,(R Z4623 u112 112),Z290,Z290⟩,⟨(R u7 Z1143 7),(R (R Z5393 u90 90) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2196,(R (R Z6854 u52 52) u68 68),Z2196,Z2196⟩,⟨Z3454,Z7620,Z3454,Z3454⟩⟩,⟨⟨(R u106 Z473 106),(R Z4991 u100 100),(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5619 u107 107),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨Z2469,(R Z6996 u28 28),Z2469,Z2469⟩,⟨Z3666,(R Z7815 u52 52),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5118 u84 84) u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u106 Z1755 106),(R (R Z5792 u107 107) u117 117),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7203,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4334 u91 91) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z5287,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1995 7),(R Z6780 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z7481 u52 52),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4713 u117 117),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1183,(R (R Z5439 u91 91) u117 117),Z1183,Z1183⟩,⟨(R u12 Z2262 12),(R (R Z6876 u52 52) u68 68),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3510,Z7708,Z3510,Z3510⟩⟩,⟨⟨(R u12 Z550 12),(R (R Z5025 u107 107) u117 117),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5655 u100 100),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨(R u121 Z2547 121),(R Z7051 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3735,Z7837,Z3735,Z3735⟩⟩,⟨⟨(R u71 Z746 71),(R Z5142 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1814 u100 100),(R Z5824 u117 117),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7234,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z3931⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4463,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u93 Z1054 93),(R (R Z5321 u90 90) u91 91),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2041,(R Z6802 u68 68),Z2041,Z2041⟩,⟨Z3339,Z7539,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z338 7),(R Z4921 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R (R Z5475 u91 91) u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2336,Z6893,Z2336,Z2336⟩,⟨Z3568,(R Z7744 u28 28),Z3568,Z3568⟩⟩,⟨⟨Z626,(R Z5060 u84 84),Z626,Z626⟩,⟨Z1650,(R (R Z5687 u100 100) u112 112),Z1650,Z1650⟩,⟨(R Z2610 u122 122),Z7107,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3778⟩,⟨⟨(R Z808 u112 112),(R (R Z5176 u84 84) u112 112),(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1874,(R Z6093 u52 52),Z1874,Z1874⟩,⟨(R u121 Z2955 121),Z7268,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4123 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4526 u112 112),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1115,(R (R (R Z5359 u90 90) u100 100) u117 117),Z1115,Z1115⟩,⟨(R u57 Z2102 57),(R Z6831 u68 68),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3390,(R Z7586 u52 52),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4948 u90 90) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1363 u28 28),(R (R Z5504 u91 91) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u63 Z2407 63),(R Z6922 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3618,(R (R Z7764 u28 28) u52 52),Z3618,Z3618⟩⟩,⟨⟨(R Z675 u30 30),(R (R (R Z5081 u84 84) u90 90) u112 112),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u65 Z1692 65),Z5726,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2649,Z7158,Z2649,Z2649⟩,Z3829⟩,⟨⟨(R u65 Z854 65),(R Z5216 u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1926,(R Z6726 u68 68),Z1926,Z1926⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7355 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,(R Z4181 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4288 u90 90) u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z921,Z5260,Z921,Z921⟩,⟨(R Z1972 u110 110),(R (R Z6754 u28 28) u68 68),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R Z3118 u122 122),(R Z7446 u28 28),(R Z3118 u122 122),(R Z3118 u122 122)⟩⟩,⟨⟨Z294,Z4643,Z294,Z294⟩,⟨(R u7 Z1149 7),(R (R (R Z5399 u90 90) u112 112) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2212,(R Z6859 u68 68),Z2212,Z2212⟩,⟨Z3472,Z7626,Z3472,Z3472⟩⟩,⟨⟨(R u12 Z496 12),(R Z4997 u100 100),(R u12 Z496 12),(R u12 Z496 12)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5625 u112 112),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R Z2478 u64 64),Z7018,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3675,Z7823,Z3675,Z3675⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5123 u84 84) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u100 100),(R (R (R Z5798 u107 107) u112 112) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2818 126),Z7210,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4355 u91 91) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z976,(R Z5293 u112 112),Z976,Z976⟩,⟨(R u71 Z2010 71),(R Z6788 u68 68),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z3303 126),Z7494,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4905 u84 84) u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u56 Z1197 56),(R (R (R Z5447 u91 91) u100 100) u112 112),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2297,(R (R Z6881 u52 52) u68 68),Z2297,Z2297⟩,⟨Z3522,Z7715,Z3522,Z3522⟩⟩,⟨⟨(R u12 Z557 12),Z5034,(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5659 u100 100) u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7078,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,⟨Z3741,Z7845,Z3741,Z3741⟩⟩,⟨⟨Z758,(R (R Z5157 u84 84) u107 107),Z758,Z758⟩,⟨Z1819,(R Z5833 u117 117),Z1819,Z1819⟩,⟨(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),Z7244,(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64),(R (R u56 (R (R Z2900 u52 52) u54 54) 56) u64 64)⟩,Z4055⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4477 u100 100) u107 107),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R Z5343 u90 90) u107 107),Z1079,Z1079⟩,⟨Z2048,(R Z6809 u68 68),Z2048,Z2048⟩,⟨Z3353,Z7548,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z342 7),Z4929,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5481 u91 91) u112 112),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6897,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3574,(R Z7749 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z632,(R Z5065 u84 84),Z632,Z632⟩,⟨Z1655,(R (R Z5694 u100 100) u117 117),Z1655,Z1655⟩,⟨Z2629,Z7124,Z2629,Z2629⟩,Z3786⟩,⟨⟨(R u1 Z814 1),(R (R Z5193 u90 90) u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1897,(R Z6681 u52 52),Z1897,Z1897⟩,⟨(R u121 Z2962 121),(R Z7276 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4131 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4547,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1123,(R (R Z5366 u90 90) u112 112),Z1123,Z1123⟩,⟨(R u121 Z2126 121),(R (R Z6837 u52 52) u68 68),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3425,(R Z7591 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z422 65),(R Z4955 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R Z5591 u100 100) u112 112),(R (R (R Z1443 u76 76) u90 90) u91 91),(R (R (R Z1443 u76 76) u90 90) u91 91)⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6931,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3641,Z7790,Z3641,Z3641⟩⟩,⟨⟨Z680,(R (R Z5089 u84 84) u91 91),Z680,Z680⟩,⟨(R u65 Z1700 65),(R Z5732 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2663,Z7171,Z2663,Z2663⟩,Z3835⟩,⟨⟨Z875,Z5236,Z875,Z875⟩,⟨Z1935,(R Z6733 u68 68),Z1935,Z1935⟩,⟨(R u57 Z3034 57),Z7387,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R Z4191 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4227 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z887,(R Z5243 u117 117),Z887,Z887⟩,⟨(R Z1949 u54 54),(R Z6739 u68 68),(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R (R Z3094 u28 28) u64 64),Z7398,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z267,(R (R Z4595 u107 107) u112 112),Z267,Z267⟩,⟨Z1128,(R (R (R Z5383 u90 90) u107 107) u112 112),Z1128,Z1128⟩,⟨(R u106 Z2177 106),(R (R Z6843 u28 28) u68 68),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3437,(R Z7596 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u65 Z431 65),(R Z4964 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1481 93),(R Z5599 u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6961 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3649,Z7802,Z3649,Z3649⟩⟩,⟨⟨Z692,(R (R (R Z5095 u84 84) u91 91) u112 112),Z692,Z692⟩,⟨Z1724,Z5741,Z1724,Z1724⟩,⟨(R (R Z2714 u84 84) u120 120),Z7188,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4308 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z941,(R (R Z5278 u107 107) u112 112),Z941,Z941⟩,⟨(R u7 Z1981 7),(R Z6759 u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z3189 62),Z7463,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4666 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1167 71),(R Z5410 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u12 Z2249 12),(R Z6865 u68 68),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3498,(R Z7690 u28 28),Z3498,Z3498⟩⟩,⟨⟨Z519,Z5006,Z519,Z519⟩,⟨Z1553,(R Z5633 u112 112),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z7038,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3696,(R Z7828 u52 52),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5131 u84 84) u100 100) u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1773,(R (R Z5807 u107 107) u117 117),Z1773,Z1773⟩,⟨(R u63 (R u56 Z2830 56) 63),(R Z7217 u28 28),(R u63 (R u56 Z2830 56) 63),(R u63 (R u56 Z2830 56) 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4424 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5308 u117 117),Z1023,Z1023⟩,⟨(R u71 Z2019 71),(R Z6794 u68 68),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3321,Z7515,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4912 u84 84) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1203,(R (R Z5455 u91 91) u107 107),Z1203,Z1203⟩,⟨Z2313,Z6886,Z2313,Z2313⟩,⟨Z3534,(R Z7732 u52 52),Z3534,Z3534⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z5043 u117 117),(R (R u12 Z570 12) u28 28),(R (R u12 Z570 12) u28 28)⟩,⟨Z1640,(R (R Z5675 u100 100) u107 107),Z1640,Z1640⟩,⟨Z2590,Z7084,Z2590,Z2590⟩,Z3760⟩,⟨⟨(R u12 Z777 12),(R (R Z5163 u84 84) u107 107),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨Z1827,(R (R Z5848 u112 112) u117 117),Z1827,Z1827⟩,⟨(R u57 Z2939 57),(R Z7253 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4087 u107 107)⟩⟩,⟨⟨⟨(R u12 Z155 12),(R Z4494 u100 100),(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5350 u90 90),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z6815 u68 68),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨Z3376,(R Z7559 u52 52),Z3376,Z3376⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4937 u90 90) u91 91),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1312 u28 28),(R (R Z5488 u91 91) u112 112),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u62 Z2362 62),Z6903,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3610,(R Z7754 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z652,(R Z5071 u84 84),Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z5717 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2642,(R Z7134 u28 28),Z2642,Z2642⟩,Z3805⟩,⟨⟨(R u65 Z840 65),(R (R Z5201 u90 90) u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1919,(R Z6717 u68 68),Z1919,Z1919⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7286,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4265 u90 90) u100 100),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5250 u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1956,(R (R Z6746 u52 52) u68 68),Z1956,Z1956⟩,⟨Z3105,Z7408,Z3105,Z3105⟩⟩,⟨⟨Z287,(R (R Z4607 u107 107) u117 117),Z287,Z287⟩,⟨(R u7 Z1137 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R Z6847 u28 28) u68 68),(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3445,Z7609,Z3445,Z3445⟩⟩,⟨⟨(R u12 Z452 12),Z4986,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u93 Z1490 93),Z5606,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2459,Z6978,Z2459,Z2459⟩,⟨Z3661,(R Z7810 u52 52),Z3661,Z3661⟩⟩,⟨⟨(R Z703 u110 110),(R (R Z5100 u84 84) u91 91),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u106 Z1743 106),(R (R Z5789 u107 107) u112 112),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2735,Z7199,Z2735,Z2735⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4322 u91 91) u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R Z5283 u107 107),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1990 7),(R (R Z6769 u28 28) u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3208 126),Z7475,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4687,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1174 71),(R Z5435 u91 91),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2259,(R (R Z6872 u52 52) u68 68),Z2259,Z2259⟩,⟨Z3505,(R Z7696 u28 28),Z3505,Z3505⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5021 u107 107),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1574 u29 29),Z5645,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2535 121),Z7048,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3722,(R Z7832 u52 52),Z3722,Z3722⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5139 u84 84) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1790,(R Z5818 u112 112),Z1790,Z1790⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z7225 u52 52),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4439,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z5318 u90 90) u91 91) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z2024,(R Z6798 u68 68),Z2024,Z2024⟩,⟨Z3333,(R Z7526 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z335 7),(R Z4916 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5462 u91 91),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2320 u61 61),Z6890,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3563,(R Z7741 u28 28),Z3563,Z3563⟩⟩,⟨⟨(R Z620 u29 29),(R Z5052 u117 117),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1644,(R Z5681 u100 100),Z1644,Z1644⟩,⟨Z2605,Z7096,Z2605,Z2605⟩,Z3764⟩,⟨⟨(R Z805 u76 76),(R (R Z5172 u84 84) u112 112),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1836,(R Z5961 u68 68),Z1836,Z1836⟩,⟨(R u57 Z2946 57),Z7261,(R u57 Z2946 57),(R u57 Z2946 57)⟩,Z4099⟩⟩,⟨⟨⟨Z164,Z4522,Z164,Z164⟩,⟨Z1110,(R (R (R Z5356 u90 90) u100 100) u112 112),Z1110,Z1110⟩,⟨(R u57 Z2095 57),(R (R Z6827 u52 52) u68 68),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3384,(R Z7578 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z387,(R Z4944 u90 90),Z387,Z387⟩,⟨Z1358,(R (R Z5495 u91 91) u117 117),Z1358,Z1358⟩,⟨Z2401,Z6912,Z2401,Z2401⟩,⟨Z3615,(R (R Z7761 u28 28) u52 52),Z3615,Z3615⟩⟩,⟨⟨Z663,(R (R Z5077 u84 84) u90 90),Z663,Z663⟩,⟨(R u1 Z1677 1),(R (R Z5721 u107 107) u117 117),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2646,Z7154,Z2646,Z2646⟩,Z3826⟩,⟨⟨(R u65 Z849 65),(R (R Z5213 u91 91) u107 107),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1923 u117 117),(R (R Z6721 u28 28) u68 68),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3021 57),(R Z7297 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R (R Z4163 u84 84) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4278 u90 90) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z5254 u100 100) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1963,(R Z6751 u68 68),Z1963,Z1963⟩,⟨Z3115,(R Z7421 u52 52),Z3115,Z3115⟩⟩,⟨⟨Z291,(R Z4624 u112 112),Z291,Z291⟩,⟨(R u7 Z1145 7),(R Z5395 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2198,(R Z6856 u68 68),Z2198,Z2198⟩,⟨Z3455,Z7623,Z3455,Z3455⟩⟩,⟨⟨(R u106 Z484 106),(R (R Z4993 u100 100) u107 107),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5620 u107 107),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨Z2472,(R Z6997 u28 28),Z2472,Z2472⟩,⟨Z3670,(R Z7817 u52 52),Z3670,Z3670⟩⟩,⟨⟨(R u7 Z710 7),(R Z5119 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u106 Z1756 106),(R Z5794 u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R Z2744 u54 54) u61 61),Z7204,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4339 u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z969 u91 91),(R Z5288 u117 117),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1996 7),(R Z6782 u68 68),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7483,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4715 u117 117),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u56 Z1189 56),(R (R Z5443 u91 91) u100 100),(R u56 Z1189 56),(R u56 Z1189 56)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R Z6878 u68 68),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3512,Z7709,Z3512,Z3512⟩⟩,⟨⟨(R u12 Z551 12),(R Z5029 u112 112),(R u12 Z551 12),(R u12 Z551 12)⟩,⟨Z1606,(R (R Z5656 u100 100) u112 112),Z1606,Z1606⟩,⟨(R u121 Z2548 121),(R Z7058 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3737,Z7841,Z3737,Z3737⟩⟩,⟨⟨(R u71 Z748 71),(R Z5143 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5826,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7238 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨Z88,(R Z4469 u100 100),Z88,Z88⟩,⟨(R Z1072 u117 117),(R (R (R Z5323 u90 90) u91 91) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u56 Z2042 56),(R Z6803 u68 68),(R u56 Z2042 56),(R u56 Z2042 56)⟩,⟨Z3341,Z7541,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z339 7),Z4924,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5476 u91 91) u107 107),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6894,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3569,(R Z7745 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z5061 u84 84) u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1651,(R (R Z5688 u100 100) u112 112),Z1651,Z1651⟩,⟨(R Z2611 u122 122),Z7114,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3780⟩,⟨⟨(R (R Z809 u76 76) u112 112),(R Z5181 u84 84),(R (R Z809 u76 76) u112 112),(R (R Z809 u76 76) u112 112)⟩,⟨Z1879,Z6149,Z1879,Z1879⟩,⟨(R u121 Z2956 121),(R Z7270 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4527 u112 112),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1118,(R (R Z5361 u90 90) u100 100),Z1118,Z1118⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6832 u68 68),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3412,(R Z7588 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z415 65),(R Z4950 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1364 u28 28),(R Z5587 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2408,Z6923,Z2408,Z2408⟩,⟨Z3619,(R Z7765 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R Z676 u30 30),(R (R Z5082 u84 84) u90 90),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u65 Z1694 65),Z5727,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2660,Z7163,Z2660,Z2660⟩,Z3830⟩,⟨⟨(R u65 Z856 65),(R (R Z5218 u91 91) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1928,(R Z6728 u68 68),Z1928,Z1928⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7357 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩,(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4291 u90 90),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z926,(R Z5261 u112 112),Z926,Z926⟩,⟨(R Z1974 u110 110),(R Z6755 u68 68),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R Z3119 u122 122),(R Z7448 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z295,(R Z4654 u112 112),Z295,Z295⟩,⟨(R u71 Z1158 71),(R (R Z5401 u90 90) u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2214,(R Z6860 u68 68),Z2214,Z2214⟩,⟨Z3488,Z7627,Z3488,Z3488⟩⟩,⟨⟨(R u12 Z497 12),(R (R Z4998 u100 100) u117 117),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5626,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R Z2479 u64 64),Z7024,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3677,Z7824,Z3677,Z3677⟩⟩,⟨⟨(R u7 Z719 7),(R Z5125 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1765,(R (R Z5800 u107 107) u112 112),Z1765,Z1765⟩,⟨(R (R Z2821 u117 117) u120 120),Z7211,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4363 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z982,(R (R Z5294 u112 112) u117 117),Z982,Z982⟩,⟨(R u71 Z2012 71),(R Z6789 u68 68),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R Z3315 u112 112) u120 120) u127 127),Z7496,(R (R (R Z3315 u112 112) u120 120) u127 127),(R (R (R Z3315 u112 112) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4906 u84 84) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u56 Z1198 56),(R (R Z5448 u91 91) u100 100),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2299,(R Z6882 u68 68),Z2299,Z2299⟩,⟨Z3524,Z7720,Z3524,Z3524⟩⟩,⟨⟨(R u12 Z559 12),(R Z5036 u112 112),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5661 u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7079,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,⟨Z3746,(R Z7846 u52 52),Z3746,Z3746⟩⟩,⟨⟨(R u12 Z770 12),(R (R (R Z5158 u84 84) u107 107) u112 112),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨Z1820,(R (R Z5839 u112 112) u117 117),Z1820,Z1820⟩,⟨(R (R u56 (R Z2902 u54 54) 56) u64 64),Z7245,(R (R u56 (R Z2902 u54 54) 56) u64 64),(R (R u56 (R Z2902 u54 54) 56) u64 64)⟩,Z4071⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4478 u100 100) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R Z5344 u90 90),Z1082,Z1082⟩,⟨Z2052,(R Z6810 u68 68),Z2052,Z2052⟩,⟨Z3359,(R Z7550 u52 52),Z3359,Z3359⟩⟩,⟨⟨(R u7 Z343 7),(R Z4930 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5482 u91 91),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2347 u125 125),Z6898,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3575,(R Z7750 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u93 Z635 93),(R (R Z5066 u84 84) u112 112),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1656,(R Z5696 u100 100),Z1656,Z1656⟩,⟨Z2632,(R Z7126 u52 52),Z2632,Z2632⟩,Z3787⟩,⟨⟨(R u1 Z817 1),(R Z5195 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1898,Z6685,Z1898,Z1898⟩,⟨(R u121 Z2963 121),Z7278,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4139 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4548,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1124,(R Z5367 u90 90),Z1124,Z1124⟩,⟨(R u121 Z2128 121),(R (R Z6839 u28 28) u68 68),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3427,(R Z7592 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4957 u91 91) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R Z5592 u100 100),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91)⟩,⟨(R (R Z2449 u107 107) u112 112),Z6934,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3642,Z7798,Z3642,Z3642⟩⟩,⟨⟨Z683,(R (R (R Z5090 u84 84) u91 91) u100 100),Z683,Z683⟩,⟨(R u65 Z1701 65),(R Z5733 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2664,(R Z7172 u52 52),Z2664,Z2664⟩,Z3837⟩,⟨⟨Z877,(R Z5238 u107 107),Z877,Z877⟩,⟨Z1937,(R Z6734 u68 68),Z1937,Z1937⟩,⟨(R u121 Z3046 121),Z7388,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z4239 u117 117),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z897,Z5245,Z897,Z897⟩,⟨(R Z1950 u54 54),(R Z6741 u68 68),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z7400,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z268,(R Z4602 u107 107),Z268,Z268⟩,⟨Z1129,(R (R Z5384 u90 90) u107 107),Z1129,Z1129⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R Z6844 u28 28) u68 68),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3439,Z7605,Z3439,Z3439⟩⟩,⟨⟨Z436,(R Z4979 u100 100),Z436,Z436⟩,⟨(R u93 Z1484 93),Z5600,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2455,Z6968,Z2455,Z2455⟩,⟨Z3651,(R Z7806 u52 52),Z3651,Z3651⟩⟩,⟨⟨(R Z700 u110 110),(R (R Z5096 u84 84) u91 91),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1734 u42 42),(R Z5743 u117 117),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R (R Z2715 u84 84) u100 100) u120 120),(R Z7192 u28 28),(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R (R Z2715 u84 84) u100 100) u120 120)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4317 u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z942,(R Z5279 u107 107),Z942,Z942⟩,⟨(R u7 Z1984 7),(R Z6760 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R Z7466 u52 52),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u54 54) u61 61) 62) u64 64)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4667 u112 112),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R Z5413 u90 90) u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2250,(R Z6866 u68 68),Z2250,Z2250⟩,⟨Z3500,(R Z7693 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z5007,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u63 Z1560 63),(R (R Z5634 u112 112) u117 117),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u57 Z2518 57),Z7040,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3716,Z7829,Z3716,Z3716⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5132 u84 84) u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1779,(R Z5809 u107 107),Z1779,Z1779⟩,⟨(R u63 (R u56 Z2833 56) 63),Z7222,(R u63 (R u56 Z2833 56) 63),(R u63 (R u56 Z2833 56) 63)⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4427,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1044 u29 29),(R (R Z5314 u90 90) u91 91),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u71 Z2021 71),(R Z6795 u68 68),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3325,Z7518,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z332 71),(R Z4913 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1210,(R Z5456 u91 91),Z1210,Z1210⟩,⟨(R Z2316 u61 61),Z6887,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3545,(R Z7736 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z5045,(R (R u12 Z571 12) u28 28),(R (R u12 Z571 12) u28 28)⟩,⟨Z1641,(R (R (R Z5676 u100 100) u107 107) u117 117),Z1641,Z1641⟩,⟨Z2598,(R Z7085 u28 28),Z2598,Z2598⟩,Z3761⟩,⟨⟨Z782,(R (R Z5165 u84 84) u112 112),Z782,Z782⟩,⟨Z1829,Z5855,Z1829,Z1829⟩,⟨(R u57 Z2940 57),(R Z7254 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4091⟩⟩,⟨⟨⟨(R u12 Z156 12),(R Z4495 u100 100),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1103,(R (R Z5352 u90 90) u100 100),Z1103,Z1103⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R Z6816 u52 52) u68 68),(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨Z3378,Z7561,Z3378,Z3378⟩⟩,⟨⟨(R u71 Z368 71),(R Z4939 u90 90),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5489 u91 91) u112 112),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u62 Z2364 62),Z6905,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3611,(R Z7755 u28 28),Z3611,Z3611⟩⟩,⟨⟨Z653,(R (R (R Z5073 u84 84) u90 90) u91 91),Z653,Z653⟩,⟨(R u1 Z1672 1),(R (R Z5718 u107 107) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2643,Z7141,Z2643,Z2643⟩,Z3806⟩,⟨⟨(R u65 Z843 65),(R Z5206 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1920 u117 117),(R Z6718 u68 68),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z3018,Z7287,Z3018,Z3018⟩,(R Z4147 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4266 u90 90) u100 100),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z913 u84 84),(R (R Z5251 u100 100) u112 112),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1957,(R Z6748 u68 68),Z1957,Z1957⟩,⟨Z3106,(R Z7409 u52 52),Z3106,Z3106⟩⟩,⟨⟨Z288,(R Z4614 u107 107),Z288,Z288⟩,⟨(R u7 Z1139 7),(R (R Z5390 u90 90) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6852 u68 68),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3447,Z7613,Z3447,Z3447⟩⟩,⟨⟨(R u12 Z454 12),(R Z4987 u117 117),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5617 u107 107),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2461,Z6989,Z2461,Z2461⟩,⟨Z3663,Z7811,Z3663,Z3663⟩⟩,⟨⟨(R Z704 u110 110),(R (R Z5115 u84 84) u100 100),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1744,(R Z5790 u107 107),Z1744,Z1744⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7200 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4323 u91 91) u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z966 u84 84),(R Z5285 u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1992 7),(R (R Z6777 u52 52) u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7476,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4695 u117 117),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1175 71),(R Z5437 u91 91),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2260 12),(R Z6874 u68 68),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3506,Z7705,Z3506,Z3506⟩⟩,⟨⟨(R u12 Z547 12),(R Z5023 u107 107),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u93 Z1581 93),(R Z5648 u117 117),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2541 121),Z7049,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3724,Z7834,Z3724,Z3724⟩⟩,⟨⟨(R u71 Z742 71),(R Z5140 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1791,(R (R Z5819 u112 112) u117 117),Z1791,Z1791⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z7227,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4443 u112 112),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1050,(R (R Z5319 u90 90) u91 91),Z1050,Z1050⟩,⟨Z2030,(R Z6799 u68 68),Z2030,Z2030⟩,⟨Z3335,(R Z7527 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4917 u84 84) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5473 u91 91) u107 107),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R Z2321 u61 61),(R Z6891 u28 28),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3564,(R Z7742 u28 28),Z3564,Z3564⟩⟩,⟨⟨Z621,(R (R Z5057 u84 84) u90 90),Z621,Z621⟩,⟨Z1646,(R (R Z5683 u100 100) u117 117),Z1646,Z1646⟩,⟨(R Z2607 u122 122),(R Z7097 u28 28),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3775⟩,⟨⟨(R (R Z806 u76 76) u112 112),(R (R Z5173 u84 84) u112 112),(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,⟨(R Z1844 u52 52),Z6057,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u57 Z2947 57),Z7262,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨Z194,Z4523,Z194,Z194⟩,⟨Z1112,(R (R Z5357 u90 90) u100 100),Z1112,Z1112⟩,⟨(R u57 Z2097 57),(R (R Z6829 u28 28) u68 68),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3385,Z7581,Z3385,Z3385⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4945 u90 90) u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1360,(R Z5497 u91 91),Z1360,Z1360⟩,⟨Z2402,Z6913,Z2402,Z2402⟩,⟨Z3616,(R Z7762 u28 28),Z3616,Z3616⟩⟩,⟨⟨Z665,(R (R (R Z5079 u84 84) u90 90) u107 107),Z665,Z665⟩,⟨(R u1 Z1678 1),(R Z5723 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2647,Z7155,Z2647,Z2647⟩,Z3827⟩,⟨⟨(R u65 Z851 65),(R Z5214 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1924,(R Z6722 u68 68),Z1924,Z1924⟩,⟨(R u57 Z3022 57),(R Z7322 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4283 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z917,(R Z5256 u100 100),Z917,Z917⟩,⟨Z1969,(R Z6752 u68 68),Z1969,Z1969⟩,⟨Z3116,(R Z7444 u28 28),Z3116,Z3116⟩⟩,⟨⟨Z292,(R Z4634 u117 117),Z292,Z292⟩,⟨(R u7 Z1146 7),(R (R Z5397 u90 90) u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2204,(R Z6857 u68 68),Z2204,Z2204⟩,⟨Z3456,Z7624,Z3456,Z3456⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4995 u100 100) u112 112),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R Z5621 u107 107) u117 117),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R Z2475 u64 64),Z7003,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3671,Z7818,Z3671,Z3671⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5120 u84 84) u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1757,(R (R Z5796 u107 107) u112 112),Z1757,Z1757⟩,⟨(R u126 Z2815 126),(R Z7205 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4342 u91 91) u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z971,Z5290,Z971,Z971⟩,⟨(R u7 Z1997 7),(R (R Z6783 u28 28) u68 68),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7485,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4716 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1193,(R (R (R Z5445 u91 91) u100 100) u107 107),Z1193,Z1193⟩,⟨Z2295,(R (R Z6879 u52 52) u68 68),Z2295,Z2295⟩,⟨Z3515,Z7713,Z3515,Z3515⟩⟩,⟨⟨(R u12 Z553 12),Z5030,(R u12 Z553 12),(R u12 Z553 12)⟩,⟨Z1614,(R Z5657 u100 100),Z1614,Z1614⟩,⟨Z2560,(R Z7072 u28 28),Z2560,Z2560⟩,⟨Z3738,Z7843,Z3738,Z3738⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5144 u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1816 u100 100) u107 107),(R Z5828 u117 117),(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R u56 Z2888 56),Z7241,(R u56 Z2888 56),(R u56 Z2888 56)⟩,(R Z4049 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4470 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1076,(R (R Z5325 u90 90) u91 91),Z1076,Z1076⟩,⟨(R u56 Z2044 56),(R (R Z6804 u52 52) u68 68),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨Z3351,Z7543,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z340 7),(R Z4925 u100 100),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1235,(R (R (R Z5477 u91 91) u107 107) u117 117),Z1235,Z1235⟩,⟨(R (R Z2344 u110 110) u125 125),Z6895,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3570,(R Z7747 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z629,(R Z5062 u84 84),Z629,Z629⟩,⟨Z1652,(R (R (R Z5689 u100 100) u112 112) u117 117),Z1652,Z1652⟩,⟨(R Z2612 u122 122),(R Z7118 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,Z3783⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z5185 u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1893,(R Z6525 u52 52),Z1893,Z1893⟩,⟨(R u121 Z2957 121),Z7273,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4129 u84 84) u91 91)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4528 u112 112),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1119,(R (R Z5364 u90 90) u107 107),Z1119,Z1119⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6834 u68 68),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3420,(R Z7589 u28 28),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z418 65),(R Z4953 u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1365 u28 28),(R (R Z5589 u100 100) u107 107),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u63 Z2413 63),Z6926,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3620,(R Z7767 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R Z677 u30 30),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u65 Z1695 65),(R Z5728 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2661,(R Z7165 u52 52),Z2661,Z2661⟩,Z3832⟩,⟨⟨Z859,(R Z5220 u91 91),Z859,Z859⟩,⟨Z1929,(R (R Z6729 u52 52) u68 68),Z1929,Z1929⟩,⟨(R u57 Z3032 57),Z7367,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4297 u90 90) u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z932,Z5262,Z932,Z932⟩,⟨(R Z1975 u110 110),(R Z6756 u68 68),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R Z3120 u122 122),(R Z7449 u28 28),(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z296,(R Z4655 u112 112),Z296,Z296⟩,⟨(R u71 Z1161 71),(R (R Z5404 u90 90) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2242,(R (R Z6861 u52 52) u68 68),Z2242,Z2242⟩,⟨Z3489,(R Z7630 u52 52),Z3489,Z3489⟩⟩,⟨⟨(R u12 Z499 12),(R Z5000 u100 100),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u126 Z1541 126),Z5627,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R Z2480 u64 64),Z7026,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3689,(R Z7825 u52 52),Z3689,Z3689⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5127 u84 84) u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1767,(R Z5802 u107 107),Z1767,Z1767⟩,⟨Z2825,Z7212,Z2825,Z2825⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4421 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5296 u112 112),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u71 Z2013 71),(R Z6790 u68 68),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3317,Z7497,Z3317,Z3317⟩⟩,⟨⟨(R u71 Z328 71),(R Z4908 u84 84),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u56 Z1200 56),(R (R Z5449 u91 91) u100 100),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2304,(R (R Z6883 u52 52) u68 68),Z2304,Z2304⟩,⟨Z3527,Z7723,Z3527,Z3527⟩⟩,⟨⟨(R u12 Z561 12),(R Z5037 u112 112),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1634,(R (R Z5672 u100 100) u107 107),Z1634,Z1634⟩,⟨(R Z2585 u54 54),(R Z7080 u52 52),(R Z2585 u54 54),(R Z2585 u54 54)⟩,⟨Z3756,Z7847,Z3756,Z3756⟩⟩,⟨⟨(R u12 Z771 12),(R (R Z5159 u84 84) u107 107),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨Z1822,(R Z5841 u112 112),Z1822,Z1822⟩,⟨(R (R u56 (R Z2903 u52 52) 56) u64 64),(R Z7249 u28 28),(R (R u56 (R Z2903 u52 52) 56) u64 64),(R (R u56 (R Z2903 u52 52) 56) u64 64)⟩,(R Z4074 u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4479 u100 100) u107 107),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R (R Z5345 u90 90) u112 112),Z1088,Z1088⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),(R Z6811 u68 68),(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨Z3372,Z7551,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z344 7),Z4931,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1309 u28 28) u30 30),(R Z5483 u91 91),(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u62 Z2351 62),(R Z6899 u52 52),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3579,(R Z7751 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u93 Z641 93),(R Z5067 u84 84),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1658,(R (R Z5698 u100 100) u117 117),Z1658,Z1658⟩,⟨(R Z2634 u52 52),(R Z7130 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3789⟩,⟨⟨(R u1 Z823 1),(R (R Z5196 u90 90) u100 100),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1899,(R Z6713 u68 68),Z1899,Z1899⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7283,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4590 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1125,(R (R Z5369 u90 90) u117 117),Z1125,Z1125⟩,⟨(R u106 Z2164 106),(R (R Z6840 u28 28) u68 68),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3428,(R Z7593 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z427 65),(R Z4958 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),(R Z5593 u100 100),(R (R (R Z1445 u76 76) u84 84) u91 91),(R (R (R Z1445 u76 76) u84 84) u91 91)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R Z6936 u28 28),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3644,Z7799,Z3644,Z3644⟩⟩,⟨⟨Z686,(R (R Z5091 u84 84) u91 91),Z686,Z686⟩,⟨(R u65 Z1703 65),(R (R Z5734 u112 112) u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,Z7176,Z2665,Z2665⟩,Z3854⟩,⟨⟨Z879,Z5239,Z879,Z879⟩,⟨Z1939,(R Z6735 u68 68),Z1939,Z1939⟩,⟨Z3071,(R Z7390 u52 52),Z3071,Z3071⟩,(R Z4206 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29189 ok29189)
