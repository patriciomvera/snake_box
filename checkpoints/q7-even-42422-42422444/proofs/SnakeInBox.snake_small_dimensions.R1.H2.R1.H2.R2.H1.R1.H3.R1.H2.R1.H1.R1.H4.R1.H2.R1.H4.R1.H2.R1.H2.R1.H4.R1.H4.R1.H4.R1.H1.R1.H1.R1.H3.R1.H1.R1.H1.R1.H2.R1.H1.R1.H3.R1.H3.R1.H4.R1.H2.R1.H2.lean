import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s22808 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 8043645209526441345082) (lf 57349) (lf 57349)) (node (lf 1450157) (lf 1130511271360757822) (lf 1450157) (lf 1450157)) (lf 14832853197) (lf 837768490630152203)) (node (node (lf 3288604689) (lf 9150666036628746534988) (lf 3288604689) (lf 3288604689)) (node (lf 16711622837) (lf 8781541974282720559126) (lf 16711622837) (lf 16711622837)) (lf 127008828350631) (lf 8412490002516081475612)) (node (node (lf 18143888187405) (lf 1130500272888872972) (lf 18143888187405) (lf 18143888187405)) (lf 11953940561512599404548) (lf 2040053) (lf 8412535047308448284716)) (node (node (lf 125905692565637) (lf 134700912672800) (lf 125905692565637) (lf 125905692565637)) (lf 696403) (lf 3326223) (lf 8043735278220454035508))) (node (node (node (lf 1089541) (lf 8855446063959214129210) (lf 1089541) (lf 1089541)) (node (lf 12550840499) (lf 1130534361507938372) (lf 12550840499) (lf 12550840499)) (lf 778271) (lf 1035930175722176523)) (node (node (lf 10182981046450943836164) (lf 8486511200076538052698) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 137451504287914) (lf 1071957877390688292) (lf 137451504287914) (lf 137451504287914)) (lf 1621361844068098148) (lf 8264961085922410414108)) (node (node (lf 4228112411) (lf 1103489670777962516) (lf 4228112411) (lf 4228112411)) (lf 125907840311429) (lf 1153058410180837560) (lf 9150503889449974857772)) (node (node (lf 101166882275492) (lf 1130507971215212582) (lf 101166882275492) (lf 101166882275492)) (lf 119311307530437) (lf 3227943) (lf 8855464075059188760628))) (node (node (node (lf 188423) (lf 9150539929242110165056) (lf 188423) (lf 188423)) (node (lf 1098979476296319140) (lf 138003608305758) (lf 1098979476296319140) (lf 1098979476296319140)) (lf 6913040483) (lf 1117004865827602443)) (node (node (lf 117110136348821) (lf 9150621013826612281444) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362584112) (lf 8781650074967428808752) (lf 4362584112) (lf 4362584112)) (lf 925807) (lf 8486421093999130017820)) (node (node (lf 123158188531868) (lf 1130525562327777302) (lf 123158188531868) (lf 123158188531868)) (lf 6107553867) (lf 7382745150) (lf 8855473077860397006892)) (node (node (lf 26941055082509) (lf 1130514568553513002) (lf 26941055082509) (lf 26941055082509)) (lf 8120901717) (lf 3227975) (lf 8412580088802280210486))) (node (node (node (lf 81000833945388945089052676) (lf 8265096220299510841420) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 9076626847213796245654) (lf 101164465209356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 55531914428452) (lf 1080987063388209163)) (node (node (lf 14564139169) (lf 16443179016) (lf 14564139169) (lf 14564139169)) (node (lf 13624713411) (lf 1071978764487688286) (lf 13624713411) (lf 13624713411)) (lf 6577340466) (lf 8855464061865049227292)) (node (node (lf 55528894341157) (lf 16845176858) (lf 55528894341157) (lf 55528894341157)) (lf 13758980237) (lf 3318163) (lf 8855274923874838855732)) (node (node (lf 1450151) (lf 1103503966308384816) (lf 1450151) (lf 1450151)) (lf 52232909905947) (lf 810733698323546123) (lf 8265123229802647207990)))) (node (node (node (node (lf 286731) (lf 9150449853951027707962) (lf 286731) (lf 286731)) (node (lf 1974449) (lf 1103503967247908926) (lf 1974449) (lf 1974449)) (lf 15101304989) (lf 1116991671687872523)) (node (node (lf 1812127763) (lf 9150566961834990714964) (lf 1812127763) (lf 1812127763)) (node (lf 2039993) (lf 101166478606362) (lf 2039993) (lf 2039993)) (lf 1108016365720846502) (lf 7527082315773431414812)) (node (node (lf 17594132365324) (lf 1130514566540247052) (lf 17594132365324) (lf 17594132365324)) (lf 15369543875) (lf 16712130791) (lf 9150422824656682041388)) (node (node (lf 1324114368157466630) (lf 1103489671851704356) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 6107586627) (lf 3293463) (lf 8855392017465150701620))) (node (node (node (lf 4630585349) (lf 9150611983537613340730) (lf 4630585349) (lf 4630585349)) (node (lf 12282388643) (lf 134703462809670) (lf 12282388643) (lf 12282388643)) (lf 1835231) (lf 954868679756480523)) (node (node (lf 14295408787) (lf 8855464095949909688410) (lf 14295408787) (lf 14295408787)) (node (lf 35738356211743) (lf 8781505954281794551846) (lf 35738356211743) (lf 35738356211743)) (lf 7382777898) (lf 9150404801462079504412)) (node (node (lf 1318945) (lf 137998642249748) (lf 1318945) (lf 1318945)) (lf 6912794691) (lf 2056429) (lf 8855392013067104190508)) (node (node (lf 12349472932) (lf 1130514568285077542) (lf 12349472932) (lf 12349472932)) (lf 9003002017000365523092) (lf 3162411) (lf 9150666023434607001652))) (node (node (node (lf 1188959098322862084) (lf 8855419045659984740416) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1098979476296204436) (lf 738667307118723080) (lf 1098979476296204436) (lf 1098979476296204436)) (lf 811043) (lf 1035944469373550603)) (node (node (lf 3691241495) (lf 134700106678280) (lf 3691241495) (lf 3691241495)) (node (lf 106115691389089) (lf 1071975470918910040) (lf 106115691389089) (lf 106115691389089)) (lf 16175194343) (lf 8486457122796149047324)) (node (node (lf 6644080675) (lf 137999849668634) (lf 6644080675) (lf 6644080675)) (lf 119860459299010) (lf 17248952545) (lf 7822239241346715402292)) (node (node (lf 26391299260428) (lf 1103512761998884906) (lf 26391299260428) (lf 26391299260428)) (lf 15101272277) (lf 3195211) (lf 8043699250522946633782))) (node (node (node (lf 112711552966797) (lf 9150539935839179931724) (lf 112711552966797) (lf 112711552966797)) (node (lf 12416639157) (lf 855785093665898508) (lf 12416639157) (lf 12416639157)) (lf 1099004218327990436) (lf 1117018059967332359)) (node (node (lf 118759605141654) (lf 134703328296968) (lf 118759605141654) (lf 118759605141654)) (lf 14161600707) (lf 2007251) (lf 6715425585324827770924)) (node (node (lf 12148056227) (lf 1103478676466827296) (lf 12148056227) (lf 12148056227)) (lf 5302214727) (lf 3227913) (lf 8265006135112823734324)) (node (node (lf 1564843) (lf 1103512762401538096) (lf 1564843) (lf 1564843)) (lf 51683154083866) (lf 981870486713761803) (lf 9150566945342316298294)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8486457139288823463994) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16174817457) (lf 1103512763341062206) (lf 16174817457) (lf 16174817457)) (lf 1826911) (lf 954863182198259723)) (node (node (lf 12013707411) (lf 9150593983432754987092) (lf 12013707411) (lf 12013707411)) (node (lf 34088820293674) (lf 104465953177626) (lf 34088820293674) (lf 34088820293674)) (lf 9076870067985174806694) (lf 8412526031313100505116)) (node (node (lf 120957017759884) (lf 1130534357749841932) (lf 120957017759884) (lf 120957017759884)) (lf 14295867589) (lf 2039929) (lf 8412580083304722071596)) (node (node (lf 1499303) (lf 134701181108260) (lf 1499303) (lf 1499303)) (lf 14698569923) (lf 3178785) (lf 8486484157588052852788))) (node (node (node (lf 4630814725) (lf 8043699256020504772672) (lf 4630814725) (lf 4630814725)) (node (lf 1482805) (lf 1130525565817438282) (lf 1482805) (lf 1482805)) (lf 6510329944) (lf 1035933474257109003)) (node (node (lf 10537312389) (lf 9150666044325327929434) (lf 10537312389) (lf 10537312389)) (node (lf 11732417495893935570974) (lf 8781650069469870669862) (lf 11732417495893935570974) (lf 11732417495893935570974)) (lf 16175177933) (lf 9150422815860589019164)) (node (node (lf 53330676293661) (lf 1103473178237517846) (lf 53330676293661) (lf 53330676293661)) (lf 15436669122) (lf 2007277) (lf 8855419034664868462636)) (node (node (lf 10994520700901422022666) (lf 134701315325990) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 6376071191) (lf 3178801) (lf 8412553067204515938358))) (node (node (node (lf 106507) (lf 8855446067257749012544) (lf 106507) (lf 106507)) (node (lf 34088551858214) (lf 101164465094664) (lf 34088551858214) (lf 34088551858214)) (lf 15504007363) (lf 1026940568519524363)) (node (node (lf 10805764245) (lf 134700912082952) (lf 10805764245) (lf 10805764245)) (node (lf 1153027620231119008) (lf 7969885257028256448574) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 7584202856) (lf 8412697168098940895260)) (node (node (lf 11476967587) (lf 138001460477978) (lf 11476967587) (lf 11476967587)) (lf 14631395522) (lf 3162371) (lf 8486322028001467220020)) (node (node (lf 97318390243469) (lf 1103486374122078256) (lf 97318390243469) (lf 97318390243469)) (lf 1777877) (lf 3228009) (lf 8855355989767643299894))) (node (node (node (lf 112161730035853) (lf 8412724216084984234060) (lf 112161730035853) (lf 112161730035853)) (node (lf 136902151184567) (lf 8781505939988143390732) (lf 136902151184567) (lf 136902151184567)) (lf 57731273482279) (lf 1117024657037197319)) (node (node (lf 85231410240267290920763402) (lf 134705073340424) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (lf 1613893) (lf 2023635) (lf 8412526040109193527340)) (node (node (lf 12148121765) (lf 1130507970812559392) (lf 12148121765) (lf 12148121765)) (lf 7449731143) (lf 3178765) (lf 9150449850652492824628)) (node (node (lf 1958079) (lf 134703463465030) (lf 1958079) (lf 1958079)) (lf 121510733439179) (lf 1080949679992307723) (lf 9150593966940080570422)))) (node (node (node (node (lf 1335443) (lf 8486484160886587736122) (lf 1335443) (lf 1335443)) (node (lf 3557187619) (lf 1103503967650562116) (lf 3557187619) (lf 3557187619)) (lf 6510338127) (lf 1035927976698888199)) (node (node (lf 29139004465171) (lf 8855473099850629562452) (lf 29139004465171) (lf 29139004465171)) (node (lf 105015911276715) (lf 999907975236206618) (lf 105015911276715) (lf 105015911276715)) (lf 66528037642341) (lf 7084369465202851627036)) (node (node (lf 2214846487) (lf 1103478675661520916) (lf 2214846487) (lf 2214846487)) (lf 14295801989) (lf 1153058410315284696) (lf 8265060173910305767468)) (node (node (lf 11879637157) (lf 1130496976098770982) (lf 11879637157) (lf 11879637157)) (lf 48384216547396) (lf 3195173) (lf 8486511179185817124916))) (node (node (node (lf 11074183301) (lf 8265096213702441074752) (lf 11074183301) (lf 11074183301)) (node (lf 3557179412) (lf 1103503968992739416) (lf 3557179412) (lf 3557179412)) (lf 15101321377) (lf 1008918473160097803)) (node (node (lf 14295408773) (lf 8855473106447699329120) (lf 14295408773) (lf 14295408773)) (node (lf 12819325111) (lf 7305766430581369323562) (lf 12819325111) (lf 12819325111)) (lf 15906480301) (lf 8412580074508629049372)) (node (node (lf 12953329821) (lf 134702523662358) (lf 12953329821) (lf 12953329821)) (lf 1777861) (lf 7449862207) (lf 9150593961442522431532)) (node (node (lf 1417261) (lf 138001058709546) (lf 1417261) (lf 1417261)) (lf 48384015122454) (lf 3309887) (lf 7527136373262611120182))) (node (node (node (lf 1155085) (lf 9150611986836148224064) (lf 1155085) (lf 1155085)) (node (lf 135802505322663) (lf 130854232637448) (lf 135802505322663) (lf 135802505322663)) (lf 57731139264549) (lf 1117012562409111563)) (node (node (lf 14564139159) (lf 137999849668616) (lf 14564139159) (lf 14564139159)) (node (lf 4765294659) (lf 8781623065464292442182) (lf 4765294659) (lf 4765294659)) (lf 1153054011731837104) (lf 8486511165991677591580)) (node (node (lf 8338730055520019054755) (lf 138002265882650) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5167988748) (lf 3227907) (lf 7822257255745224917044)) (node (node (lf 1062946280693907596) (lf 1130512369932877872) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 16711950553) (lf 3252619) (lf 8412670160794827784246))) (node (node (node (lf 1140957193) (lf 8855464088253328293964) (lf 1140957193) (lf 1140957193)) (node (lf 12953526453) (lf 7305766419586253045782) (lf 12953526453) (lf 12953526453)) (lf 61029808365607) (lf 7084324429206577840156)) (node (node (lf 1286173) (lf 138004682096648) (lf 1286173) (lf 1286173)) (lf 46734412128261) (lf 1859795) (lf 6863008545114027376684)) (node (node (lf 15369412773) (lf 1130514567882424352) (lf 15369412773) (lf 15369412773)) (lf 16175079629) (lf 3211535) (lf 8412634130898297126964)) (node (node (lf 62126769446929) (lf 138003608961118) (lf 62126769446929) (lf 62126769446929)) (lf 1126020867820241098) (lf 1008900880973791239) (lf 8855473083357955145782))))) (node (node (node (node (node (lf 155653) (lf 8265006138411358617658) (lf 155653) (lf 155653)) (node (lf 12953460909) (lf 1130512370872401982) (lf 12953460909) (lf 12953460909)) (lf 14832853149) (lf 864790088797028363)) (node (node (lf 1204243) (lf 8265123246295321624660) (lf 1204243) (lf 1204243)) (node (lf 1581241) (lf 972859989864153110) (lf 1581241) (lf 1581241)) (lf 131407143297191) (lf 8855211860285916020764)) (node (node (lf 17594132414484) (lf 134702523580428) (lf 17594132414484) (lf 17594132414484)) (lf 11953940565910645915652) (lf 2007269) (lf 8486322023603420708908)) (node (node (lf 8412526040113556504708) (lf 1130534359092019232) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 6107603027) (lf 3195157) (lf 8265096207105371308084))) (node (node (node (lf 872488965) (lf 9150593969139103825978) (lf 872488965) (lf 872488965)) (node (lf 12148170915) (lf 1130514570432561222) (lf 12148170915) (lf 12148170915)) (lf 15034212570) (lf 1080966172666970123)) (node (node (lf 10182981059645083369476) (lf 8855446081551400173658) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1564735) (lf 7231979450987862016036) (lf 1564735) (lf 1564735)) (lf 7449894987) (lf 8412535038512355262492)) (node (node (lf 6375596059) (lf 1103490770289606676) (lf 6375596059) (lf 6375596059)) (lf 125908377182341) (lf 2056411) (lf 8265096202707324796972)) (node (node (lf 11812520100) (lf 1103489671985922086) (lf 11812520100) (lf 11812520100)) (lf 9003002018649834406084) (lf 3260711) (lf 9150611980239078457396))) (node (node (node (lf 319495) (lf 8265123235300205346880) (lf 319495) (lf 319495)) (node (lf 1098979476296319124) (lf 1130534363252768862) (lf 1098979476296319124) (lf 1098979476296319124)) (lf 827491) (lf 981901273039798283)) (node (node (lf 117110136283269) (lf 9150666049822886068324) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362584096) (lf 972881985465417790) (lf 4362584096) (lf 4362584096)) (lf 7584211047) (lf 9150503880653881835548)) (node (node (lf 1335331) (lf 134700241584150) (lf 1335331) (lf 1335331)) (lf 6107521091) (lf 17249018097) (lf 9150620983040286703660)) (node (node (lf 26391299309604) (lf 1103500667370799146) (lf 26391299309604) (lf 26391299309604)) (lf 8120967257) (lf 3293511) (lf 8486367065097252634678))) (node (node (node (lf 81000834017446539126980612) (lf 8412670172889455689804) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 9076653869361651826838) (lf 855760899175301132) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 130307497435301) (lf 1117015860944044043)) (node (node (lf 101165808402580) (lf 16845832200) (lf 101165808402580) (lf 101165808402580)) (lf 14161584323) (lf 2023669) (lf 9150611967044938924060)) (node (node (lf 55528894275589) (lf 138004682096666) (lf 55528894275589) (lf 55528894275589)) (lf 112713566560397) (lf 3350935) (lf 9150422829054728552500)) (node (node (lf 1564849) (lf 1130525564072607792) (lf 1564849) (lf 1564849)) (lf 52232909840411) (lf 819740897712504843) (lf 8412697182392592056374)))) (node (node (node (node (lf 286739) (lf 9150503897146556252218) (lf 286739) (lf 286739)) (node (lf 12953460909) (lf 1130525565012131902) (lf 12953460909) (lf 12953460909)) (lf 14832804045) (lf 837769590141796363)) (node (node (lf 3422773267) (lf 8412724220483030745172) (lf 3422773267) (lf 3422773267)) (node (lf 1531963) (lf 855777391849848858) (lf 1531963) (lf 1531963)) (lf 1071983720075411622) (lf 7822230220953321111580)) (node (node (lf 88521223348365) (lf 1103500665357533196) (lf 88521223348365) (lf 88521223348365)) (lf 117111747289283) (lf 16712130743) (lf 7822284272944942678060)) (node (node (lf 1324114369164140550) (lf 1103492970386636836) (lf 1324114369164140550) (lf 1324114369164140550)) (lf 14698586323) (lf 3195163) (lf 9150539922645040398388))) (node (node (node (lf 2483134469) (lf 8855473085556978401338) (lf 2483134469) (lf 2483134469)) (node (lf 12282388627) (lf 1103512763877933126) (lf 12282388627) (lf 12282388627)) (lf 1827034) (lf 981890277923356683)) (node (node (lf 99516339626131) (lf 9150612001129799385178) (lf 99516339626131) (lf 99516339626131)) (node (lf 4362592311) (lf 7969885243834116915238) (lf 4362592311) (lf 4362592311)) (lf 7382581290) (lf 7084387479601361141788)) (node (node (lf 35736342749213) (lf 1130534358286712852) (lf 35736342749213) (lf 35736342749213)) (lf 6912860231) (lf 2105589) (lf 9150539918246993887276)) (node (node (lf 1400875) (lf 1103500667102363686) (lf 1400875) (lf 1400875)) (lf 9003002018649834291348) (lf 3195179) (lf 7822257256844736544822))) (node (node (node (lf 1188959098322862084) (lf 9150566950839874437184) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1499191) (lf 747674506507681800) (lf 1499191) (lf 1499191)) (lf 15504023779) (lf 1080980466318344203)) (node (node (lf 10256632915856606773254) (lf 134700240912392) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 106115691323553) (lf 1071978769453793374) (lf 106115691323553) (lf 106115691323553)) (lf 16108085478) (lf 8855392004271011168284)) (node (node (lf 2886000675) (lf 138000118136858) (lf 2886000675) (lf 2886000675)) (lf 13691871426) (lf 17248952513) (lf 8043600170231632674868)) (node (node (lf 97318390292645) (lf 1130534359763107882) (lf 97318390292645) (lf 97318390292645)) (lf 136904298930389) (lf 3277145) (lf 8265060179407863906358))) (node (node (node (lf 94568470126724) (lf 8265123241897275113548) (lf 94568470126724) (lf 94568470126724)) (node (lf 12416639157) (lf 1071957875780075532) (lf 12416639157) (lf 12416639157)) (lf 9003074083391570215076) (lf 1117018059967332363)) (node (node (lf 118759605141652) (lf 134703462531080) (lf 118759605141652) (lf 118759605141652)) (lf 15235342531) (lf 2007219) (lf 7084360466799689891884)) (node (node (lf 15369281699) (lf 1130500274231050272) (lf 15369281699) (lf 15369281699)) (lf 6375989323) (lf 3260681) (lf 8412580087702768582708)) (node (node (lf 1958059) (lf 1130534360165761072) (lf 1958059) (lf 1958059)) (lf 51683154018330) (lf 1008892084880637963) (lf 8412724203990356328502)))) (node (node (node (node (lf 1204357) (lf 8855392020763685584954) (lf 1204357) (lf 1204357)) (node (lf 1466419) (lf 1130534361105285182) (lf 1466419) (lf 1466419)) (lf 6510338139) (lf 1008906378532012043)) (node (node (lf 14161191059) (lf 8486529211176512684116) (lf 14161191059) (lf 14161191059)) (node (lf 34088820293658) (lf 111063023042586) (lf 34088820293658) (lf 34088820293658)) (lf 62129454243941) (lf 8855247889082935050268)) (node (node (lf 120956816359564) (lf 137998641610772) (lf 120956816359564) (lf 120956816359564)) (lf 15369609413) (lf 8121024600) (lf 8855301941074556616748)) (node (node (lf 1892519) (lf 1103512761596231716) (lf 1892519) (lf 1892519)) (lf 14698569875) (lf 3244321) (lf 8855419039062914973748))) (node (node (node (lf 10000375941) (lf 8412634137495366893632) (lf 10000375941) (lf 10000375941)) (node (lf 29140480991253) (lf 134703731245130) (lf 29140480991253) (lf 29140480991253)) (lf 53332622901280) (lf 1080969471201902603)) (node (node (lf 12147990677) (lf 8486529217773582450784) (lf 12147990677) (lf 12147990677)) (node (lf 106115691405495) (lf 855785095679164458) (lf 106115691405495) (lf 106115691405495)) (lf 16175177901) (lf 7822284264148849655836)) (node (node (lf 53330676293649) (lf 1103475377260806166) (lf 53330676293649) (lf 53330676293649)) (lf 1630405) (lf 2007261) (lf 9150566939844758159404)) (node (node (lf 12550774955) (lf 1103512761730449446) (lf 12550774955) (lf 12550774955)) (lf 5973270551) (lf 3211569) (lf 8486340043499488362550))) (node (node (node (lf 221195) (lf 9150593972437638709312) (lf 221195) (lf 221195)) (node (lf 34088551858198) (lf 765702099425329160) (lf 34088551858198) (lf 34088551858198)) (lf 15504007331) (lf 1035947767908483083)) (node (node (lf 12416376981) (lf 137999446966280) (lf 12416376981) (lf 12416376981)) (node (lf 1153027620231053472) (lf 8191246185913173721150) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 62129789796400) (lf 8855419025868775440412)) (node (node (lf 12013838499) (lf 138001863180314) (lf 12013838499) (lf 12013838499)) (lf 1679437) (lf 3187075) (lf 8855256909476329340980)) (node (node (lf 130304007577741) (lf 1130507971886301232) (lf 130304007577741) (lf 130304007577741)) (lf 16711885013) (lf 3309929) (lf 9150503894947532996662))) (node (node (node (lf 918828892453707908) (lf 8855446073854818779212) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1515703) (lf 1071957876316946452) (lf 1515703) (lf 1515703)) (lf 61029942616135) (lf 1117024657037197323)) (node (node (lf 85232590831888008332066826) (lf 138003608223752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (lf 46734412128323) (lf 2023603) (lf 8486313016404165951532)) (node (node (lf 11611185285) (lf 1103489671583268896) (lf 11611185285) (lf 11611185285)) (lf 7449862223) (lf 3195149) (lf 7822338320538517733428)) (node (node (lf 1450033) (lf 134703731900490) (lf 1450033) (lf 1450033)) (lf 9224371956933029675210) (lf 1116978477548142603) (lf 8486529194683838267446)))) (node (node (node (node (lf 1597587) (lf 8855419042361449857082) (lf 1597587) (lf 1597587)) (node (lf 3557187603) (lf 1130525565414785092) (lf 3557187603) (lf 3557187603)) (lf 778331) (lf 1035927976698888203)) (node (node (lf 46732801122323) (lf 9150621005030519259220) (lf 46732801122323) (lf 46732801122323)) (node (lf 1126004372998078634) (lf 1071978764487606298) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1621357445551800420) (lf 7527091322972686172188)) (node (node (lf 4228128799) (lf 134702523645972) (lf 4228128799) (lf 4228128799)) (lf 15369543813) (lf 1153058410315284664) (lf 8412634126500250615852)) (node (node (lf 12416508069) (lf 1103478676869480486) (lf 12416508069) (lf 12416508069)) (lf 48384216547348) (lf 3227941) (lf 8855446060660679245876))) (node (node (node (lf 13221666949) (lf 8412670166292385923136) (lf 13221666949) (lf 13221666949)) (node (lf 29140413874196) (lf 134704670769240) (lf 29140413874196) (lf 29140413874196)) (lf 141302345490593) (lf 1026932871938015243)) (node (node (lf 14295670933) (lf 9150621011627589025888) (lf 14295670933) (lf 14295670933)) (node (lf 105565935583414) (lf 8781505956480817807402) (lf 105565935583414) (lf 105565935583414)) (lf 1080994217999302828) (lf 8486367050803601473564)) (node (node (lf 15100813469) (lf 1103486372377247766) (lf 15100813469) (lf 15100813469)) (lf 14497136836) (lf 901214) (lf 8486529189186280128556)) (node (node (lf 26941055131685) (lf 1103486373719425066) (lf 26941055131685) (lf 26941055131685)) (lf 51682550005782) (lf 3350935) (lf 7822284278442500816950))) (node (node (node (lf 42333143932933) (lf 8855473088855513284672) (lf 42333143932933) (lf 42333143932933)) (node (lf 7010591510958326464662) (lf 999903577189629960) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 57731139018789) (lf 1026943867054456839)) (node (node (lf 12416458901) (lf 138000118136840) (lf 12416458901) (lf 12416458901)) (node (lf 5033730115) (lf 999907975907491910) (lf 5033730115) (lf 5033730115)) (lf 811091) (lf 8855446047466539712540)) (node (node (lf 1351717) (lf 134704670638106) (lf 1351717) (lf 1351717)) (lf 42336164282380) (lf 3252619) (lf 8264979113515059462196)) (node (node (lf 1062944631225090188) (lf 1103492971191943216) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 2040025) (lf 3187075) (lf 8486457137089800208438))) (node (node (node (lf 3288473613) (lf 9150611993433217990732) (lf 3288473613) (lf 3288473613)) (node (lf 12953526453) (lf 7969849206241004863510) (lf 12953526453) (lf 12953526453)) (lf 56631493189671) (lf 7527046286976412385308)) (node (node (lf 18143888236565) (lf 1130494775330652172) (lf 18143888236565) (lf 18143888236565)) (lf 55530505150469) (lf 1859763) (lf 7822239236948668891180)) (node (node (lf 15369281669) (lf 1103500666699710496) (lf 15369281669) (lf 15369281669)) (lf 1974497) (lf 3244303) (lf 8486421107193269551156)) (node (node (lf 1369129474381414416) (lf 16443179112) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 1126021967331868874) (lf 1008900880973791243) (lf 9150620988537844842550))))) (node (node (node (node (node (lf 286725) (lf 8412580091001303466042) (lf 286725) (lf 286725)) (node (lf 16174686381) (lf 1130514569895690302) (lf 16174686381) (lf 16174686381)) (lf 15101305045) (lf 1035926877187244043)) (node (node (lf 1543675923) (lf 8412697198885266473044) (lf 1543675923) (lf 1543675923)) (node (lf 16711688377) (lf 8781623039076013375510) (lf 16711688377) (lf 16711688377)) (lf 135805189808295) (lf 9150359765465805717532)) (node (node (lf 17594132414476) (lf 1130507969470382092) (lf 17594132414476) (lf 17594132414476)) (lf 13758931139) (lf 2007253) (lf 8855256905078282829868)) (node (node (lf 1368103) (lf 1130494776941264932) (lf 1368103) (lf 1368103)) (lf 5704933395) (lf 3162391) (lf 8412670159695316156468))) (node (node (node (lf 1409359877) (lf 8486529196882861523002) (lf 1409359877) (lf 1409359877)) (node (lf 12148170899) (lf 1103503967784779846) (lf 12148170899) (lf 12148170899)) (lf 15034212570) (lf 1116994970222804999)) (node (node (lf 10537312403) (lf 9150593986731289870426) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244535) (lf 8781505953182282924068) (lf 35738356244535) (lf 35738356244535)) (lf 7449698347) (lf 8486322014807327686684)) (node (node (lf 4228112407) (lf 1130514567077117972) (lf 4228112407) (lf 4228112407)) (lf 8412670172895966150788) (lf 2056379) (lf 8412670155297269645356)) (node (node (lf 12349391012) (lf 1103490771497566246) (lf 12349391012) (lf 12349391012)) (lf 9003002018649834406036) (lf 3309863) (lf 8855473082258443518004))) (node (node (node (lf 581639) (lf 8412697187890150195264) (lf 581639) (lf 581639)) (node (lf 9002839869819446395028) (lf 134706147213416) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 843875) (lf 1008922871206674439)) (node (node (lf 7822230220957683957892) (lf 9150666050922397696102) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35738289045536) (lf 999903583229689918) (lf 35738289045536) (lf 35738289045536)) (lf 909415) (lf 8265096193911231774748)) (node (node (lf 2617548835) (lf 137999446966298) (lf 2617548835) (lf 2617548835)) (lf 99739700883462732043010058) (lf 17249018081) (lf 9150666019036560490540)) (node (node (lf 26391299309580) (lf 1130525563669954602) (lf 26391299309580) (lf 26391299309580)) (lf 66526963769429) (lf 3342663) (lf 9150449851752004452406))) (node (node (node (lf 95118293049477) (lf 8486457149184428113996) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653868811560468630) (lf 909804095509053452) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1099008066820260036) (lf 1035953265466703883)) (node (node (lf 118757994446996) (lf 134702925594632) (lf 118757994446996) (lf 118757994446996)) (lf 15235326147) (lf 2056437) (lf 9150620974244193681436)) (node (node (lf 10773132750418740527108) (lf 1103473178908606496) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 13758931085) (lf 3178761) (lf 7822284277342989189172)) (node (node (lf 1958065) (lf 134701986414640) (lf 1958065) (lf 1958065)) (lf 50033349713947) (lf 864776894657298443) (lf 8486484158687564480566)))) (node (node (node (node (lf 548883) (lf 8265096210403906191418) (lf 548883) (lf 548883)) (node (lf 16174686381) (lf 134702925938750) (lf 16174686381) (lf 16174686381)) (lf 14832803997) (lf 864791188308672523)) (node (node (lf 5570256915) (lf 8486511196778003169364) (lf 5570256915) (lf 5570256915)) (node (lf 34638576115739) (lf 909820588183601178) (lf 34638576115739) (lf 34638576115739)) (lf 1108012517094375590) (lf 8043591149838238384156)) (node (node (lf 87971467526284) (lf 1130525561656688652) (lf 87971467526284) (lf 87971467526284)) (lf 125907840311491) (lf 16577781943) (lf 8043645201829859950636)) (node (node (lf 12282290339) (lf 1130514568150859812) (lf 12282290339) (lf 12282290339)) (lf 14295916739) (lf 3277083) (lf 8265123228703135580212))) (node (node (node (lf 2483200005) (lf 9150620990736868098106) (lf 2483200005) (lf 2483200005)) (node (lf 12550824099) (lf 1130534361642156102) (lf 12550824099) (lf 12550824099)) (lf 1843297) (lf 1008911876090232843)) (node (node (lf 117108525670547) (lf 8855473103149164445786) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362592287) (lf 8191246172719034187814) (lf 4362592287) (lf 4362592287)) (lf 6577274922) (lf 8264979100320919928860)) (node (node (lf 53330676293663) (lf 137998775828502) (lf 53330676293663) (lf 53330676293663)) (lf 12027736546106338197510) (lf 2105581) (lf 8265123224305089069100)) (node (node (lf 3020251171) (lf 1103503965637296166) (lf 3020251171) (lf 3020251171)) (lf 6376071251) (lf 3244331) (lf 8043618185729653817398))) (node (node (node (lf 145136138895364) (lf 8412724209487914467392) (lf 145136138895364) (lf 145136138895364)) (node (lf 34638307680295) (lf 765688905285599240) (lf 34638307680295) (lf 34638307680295)) (lf 15369789635) (lf 1117009263874179083)) (node (node (lf 12282159251) (lf 137998775795720) (lf 12282159251) (lf 12282159251)) (node (lf 869299194036617376) (lf 130854232637544) (lf 869299194036617376) (lf 869299194036617376)) (lf 1974385) (lf 9150539909450900865052)) (node (node (lf 3422871587) (lf 138000520839194) (lf 3422871587) (lf 3422871587)) (lf 14631403723) (lf 17248821441) (lf 8264961099116549947444)) (node (node (lf 97318390292621) (lf 134702523875376) (lf 97318390292621) (lf 97318390292621)) (lf 15101272277) (lf 3318163) (lf 8412634131997808754742))) (node (node (node (lf 112160656171140) (lf 8855419052257054507084) (lf 112160656171140) (lf 112160656171140)) (node (lf 12953526455) (lf 7231979437793722482700) (lf 12953526455) (lf 12953526455)) (lf 1099008066820014244) (lf 1080990361923141643)) (node (node (lf 50031738724379) (lf 138002265882632) (lf 50031738724379) (lf 50031738724379)) (lf 14161633475) (lf 2056439) (lf 7822230229749414133804)) (node (node (lf 99517413499043) (lf 134702523744288) (lf 99517413499043) (lf 99517413499043)) (lf 7449731147) (lf 3293449) (lf 8486367063997741006900)) (node (node (lf 1564839) (lf 134702926594110) (lf 1564839) (lf 1564839)) (lf 50033282596890) (lf 1026906483658555403) (lf 8486511180285328752694)))) (node (node (node (node (lf 1335429) (lf 9150539925943575281722) (lf 1335429) (lf 1335429)) (node (lf 3691421747) (lf 1103490773510832196) (lf 3691421747) (lf 3691421747)) (lf 6510338139) (lf 1026920777309929479)) (node (node (lf 14161207443) (lf 8855464092651374805076) (lf 14161207443) (lf 14161207443)) (node (lf 34088820228122) (lf 909831583300042778) (lf 34088820228122) (lf 34088820228122)) (lf 66527500755045) (lf 9150395794262824747036)) (node (node (lf 990879889489035404) (lf 1103473178103300116) (lf 990879889489035404) (lf 990879889489035404)) (lf 13758931077) (lf 991336) (lf 9150449846254446313516)) (node (node (lf 15503646887) (lf 1130534359360454692) (lf 15503646887) (lf 15503646887)) (lf 46734814781461) (lf 3277089) (lf 9150566944242804670516))) (node (node (node (lf 11074117765) (lf 9150503900445091135552) (lf 11074117765) (lf 11074117765)) (node (lf 29140413874196) (lf 138002266128458) (lf 29140413874196) (lf 29140413874196)) (lf 6510329888) (lf 1116998268757737483)) (node (node (lf 14295474325) (lf 8855464099248444571744) (lf 14295474325) (lf 14295474325)) (node (lf 12953575611) (lf 1071957877793341482) (lf 12953575611) (lf 12953575611)) (lf 15906676941) (lf 8043645193033766928412)) (node (node (lf 10625756950164884652048) (lf 1103478675795738646) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 14564253893) (lf 1941725) (lf 8412724198492798189612)) (node (node (lf 102815948431523) (lf 1130534359494672422) (lf 102815948431523) (lf 102815948431523)) (lf 6376022039) (lf 3244337) (lf 8855274924974350483510))) (node (node (node (lf 352267) (lf 8486529200181396406336) (lf 352267) (lf 352267)) (node (lf 30239925518358) (lf 792723697592205320) (lf 30239925518358) (lf 30239925518358)) (lf 1035953273856082082) (lf 1080983764853276683)) (node (node (lf 12416458903) (lf 134701180551176) (lf 12416458903) (lf 12416458903)) (node (lf 1153027619828400288) (lf 8191327250706466537534) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 7584202800) (lf 9150566931048665137180)) (node (node (lf 15235063971) (lf 134703462531098) (lf 15235063971) (lf 15235063971)) (lf 42336231399437) (lf 3195139) (lf 9150404814656219037748)) (node (node (lf 792728653582860428) (lf 1103489672657010736) (lf 792728653582860428) (lf 792728653582860428)) (lf 16711950553) (lf 3342697) (lf 8043735279319965663286))) (node (node (node (lf 253969) (lf 9150593979034708475980) (lf 253969) (lf 253969)) (node (lf 16711622839) (lf 8191210134026410508308) (lf 16711622839) (lf 16711622839)) (lf 61029942616103) (lf 6641602571436743295004)) (node (node (lf 85232590957989897477251082) (lf 16442523656) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (lf 55530505150531) (lf 2056419) (lf 8855247897879028072492)) (node (node (lf 15369347237) (lf 1103490771094913056) (lf 15369347237) (lf 15369347237)) (lf 1843405) (lf 3244301) (lf 8043699249423435006004)) (node (node (lf 35737416605713) (lf 134704671424600) (lf 35737416605713) (lf 35737416605713)) (lf 1126021967399051474) (lf 837764092583575563) (lf 8855464076158700388406)))) (node (node (node (node (lf 1597603) (lf 9150566947541339553850) (lf 1597603) (lf 1597603)) (node (lf 3959873587) (lf 134703328591940) (lf 3959873587) (lf 3959873587)) (lf 6376087631) (lf 864793387331960843)) (node (node (lf 29139004465157) (lf 9150666041026793046100) (lf 29139004465157) (lf 29139004465157)) (node (lf 137451705688242) (lf 1071957877122252832) (lf 137451705688242) (lf 137451705688242)) (lf 1621361843598311524) (lf 7822239228152575868956)) (node (node (lf 6375612447) (lf 138001058529300) (lf 6375612447) (lf 6375612447)) (lf 125908377247941) (lf 9445854497302812229816) (lf 8486421102795223040044)) (node (node (lf 12416589989) (lf 1130500274633703462) (lf 12416589989) (lf 12416589989)) (lf 46734747664404) (lf 3162407) (lf 9150593965840568942644))) (node (node (node (lf 13221798021) (lf 8486457142587358347328) (lf 13221798021) (lf 13221798021)) (node (lf 3557064724) (lf 1103512765085892696) (lf 3557064724) (lf 3557064724)) (lf 9445746397716005191840) (lf 1035940071326973963)) (node (node (lf 99516339626117) (lf 9150666047623862812768) (lf 99516339626117) (lf 99516339626117)) (node (lf 1581121) (lf 1071957878195994672) (lf 1581121) (lf 1581121)) (lf 1957999) (lf 9150449837458353291292)) (node (node (lf 123708011454621) (lf 1103489670912180246) (lf 123708011454621) (lf 123708011454621)) (lf 1663051) (lf 901182) (lf 8855464070661142249516)) (node (node (lf 26941055131661) (lf 1130507971483648042) (lf 26941055131661) (lf 26941055131661)) (lf 1777753) (lf 3195205) (lf 8043645207327418089526))) (node (node (node (lf 42334217805837) (lf 9150620994035402981440) (lf 42334217805837) (lf 42334217805837)) (node (lf 9076653869361651925158) (lf 1071961172301299720) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 57181383442500) (lf 1026943867054456843)) (node (node (lf 14563942549) (lf 134701985955848) (lf 14563942549) (lf 14563942549)) (node (lf 5033746499) (lf 8781650087062056714310) (lf 5033746499) (lf 5033746499)) (lf 811059) (lf 9150593952646429409308)) (node (node (lf 29140078338083) (lf 138003608223770) (lf 29140078338083) (lf 29140078338083)) (lf 5167939596) (lf 3260675) (lf 8412553066105004310580)) (node (node (lf 1062946280693858444) (lf 1130514568956166192) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 1794139) (lf 3219847) (lf 8855392018564662329398))) (node (node (node (lf 2214731785) (lf 8855473095452583051340) (lf 2214731785) (lf 2214731785)) (node (lf 1515701) (lf 8191210135125922136086) (lf 1515701) (lf 1515701)) (lf 61029808136231) (lf 7822194192156302082076)) (node (node (lf 18143888236557) (lf 1130496974353940492) (lf 18143888236557) (lf 18143888236557)) (lf 55531042021381) (lf 1728691) (lf 8043600165833586163756)) (node (node (lf 99517413499013) (lf 1103503965234642976) (lf 99517413499013) (lf 99517413499013)) (lf 16107962572) (lf 3260687) (lf 8855355988668131672116)) (node (node (lf 1369155862660481040) (lf 134706147819630) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 15101305051) (lf 1116987273641295879) (lf 9150666024534118629430))))) (node (node (node (node (node (lf 548869) (lf 8486367067296275890234) (lf 548869) (lf 548869)) (node (lf 1581233) (lf 1103500668712976446) (lf 1581233) (lf 1581233)) (lf 15101305037) (lf 1116991671687872519)) (node (node (lf 1812111379) (lf 8855419056655101018196) (lf 1812111379) (lf 1812111379)) (node (lf 16711688377) (lf 999890383049900058) (lf 16711688377) (lf 16711688377)) (lf 1108016365720846534) (lf 6715425576528734748700)) (node (node (lf 15944663597068) (lf 1130512367516958732) (lf 15944663597068) (lf 15944663597068)) (lf 14295802051) (lf 2007221) (lf 9150404810258172526636)) (node (node (lf 1324087979878400006) (lf 1103478676735262756) (lf 1324087979878400006) (lf 1324087979878400006)) (lf 745555) (lf 3277079) (lf 8486457135990288580660))) (node (node (node (lf 2483101701) (lf 8855464078357723643962) (lf 2483101701) (lf 2483101701)) (node (lf 12550856883) (lf 1130525565549002822) (lf 12550856883) (lf 12550856883)) (lf 15034212570) (lf 1116994970222805003)) (node (node (lf 12147925139) (lf 8486529214475047567450) (lf 12147925139) (lf 12147925139)) (node (lf 4362592315) (lf 8191210143922015158310) (lf 4362592315) (lf 4362592315)) (lf 7382777930) (lf 8855256896282189807644)) (node (node (lf 6375858207) (lf 134700107366420) (lf 6375858207) (lf 6375858207)) (lf 1630279) (lf 2105595) (lf 8486457131592242069548)) (node (node (lf 12349472934) (lf 1130512369261789222) (lf 12349472934) (lf 12349472934)) (lf 9002984002601856041108) (lf 3326247) (lf 9150620987438333214772))) (node (node (node (lf 1188959098322862084) (lf 8486484164185122619456) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1098977826827436180) (lf 138004682096744) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 811075) (lf 1026937269984591883)) (node (node (lf 1237015) (lf 137998104625160) (lf 1237015) (lf 1237015)) (node (lf 4362469408) (lf 1071964475802632260) (lf 4362469408) (lf 4362469408)) (lf 909391) (lf 8412670146501176623132)) (node (node (lf 2885984291) (lf 137999715434522) (lf 2885984291) (lf 2885984291)) (lf 120410282221763) (lf 17249018049) (lf 7527091336166825705524)) (node (node (lf 24741830492172) (lf 134701583761450) (lf 24741830492172) (lf 24741830492172)) (lf 1549304248956297300) (lf 3162443) (lf 7822338321638029361206))) (node (node (node (lf 112710479093893) (lf 8855392030659290234956) (lf 112710479093893) (lf 112710479093893)) (node (lf 106115288719541) (lf 1071933684510310412) (lf 106115288719541) (lf 106115288719541)) (lf 1099008066820260004) (lf 1080989262411497483)) (node (node (lf 118759605059732) (lf 138001460477960) (lf 118759605059732) (lf 118759605059732)) (lf 13624729795) (lf 2007267) (lf 9150666010240467468316)) (node (node (lf 11611185315) (lf 1130496975696117792) (lf 11611185315) (lf 11611185315)) (lf 8707854107422429315212) (lf 3211529) (lf 8043645206227906461748)) (node (node (lf 1400999) (lf 138000521297968) (lf 1400999) (lf 1400999)) (lf 51683154083914) (lf 954848888546885643) (lf 8855419040162426601526)))) (node (node (node (node (lf 548899) (lf 8412670162993851039802) (lf 548899) (lf 548899)) (node (lf 132504104607917) (lf 138001460822078) (lf 132504104607917) (lf 132504104607917)) (lf 14832738461) (lf 954863182198259719)) (node (node (lf 10134659219) (lf 8855446078252865290324) (lf 10134659219) (lf 10134659219)) (node (lf 34638576050203) (lf 101166881308698) (lf 34638576050203) (lf 34638576050203)) (lf 1108016365720617126) (lf 8264952078723155656732)) (node (node (lf 120957017759892) (lf 134699570495500) (lf 120957017759892) (lf 120957017759892)) (lf 125908377182403) (lf 136356019617974) (lf 8265006130714777223212)) (node (node (lf 15503515811) (lf 1103500666968145956) (lf 15503515811) (lf 15503515811)) (lf 14295916691) (lf 3293467) (lf 8412697181293080428596))) (node (node (node (lf 4630683653) (lf 9150666026733141884986) (lf 4630683653) (lf 4630683653)) (node (lf 12550824083) (lf 1103503968053215306) (lf 12550824083) (lf 12550824083)) (lf 53332690018337) (lf 1026926274868150283)) (node (node (lf 117110136283283) (lf 9150621008329054142554) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228341815) (lf 999890383721447462) (lf 4228341815) (lf 4228341815)) (lf 16175177957) (lf 8412553052910864777244)) (node (node (lf 35736342732817) (lf 1103469879702585366) (lf 35736342732817) (lf 35736342732817)) (lf 15503777987) (lf 2105565) (lf 8486484153190006341676)) (node (node (lf 3959791659) (lf 1130525563401519142) (lf 3959791659) (lf 3959791659)) (lf 6376071239) (lf 3309867) (lf 8264979114614571089974))) (node (node (node (lf 145136608681990) (lf 8486511185782886891584) (lf 145136608681990) (lf 145136608681990)) (node (lf 34638307581975) (lf 792710503452475400) (lf 34638307581975) (lf 34638307581975)) (lf 15369789603) (lf 1008926169741606923)) (node (node (lf 12215050386) (lf 16844537864) (lf 12215050386) (lf 12215050386)) (node (lf 1153027620231119024) (lf 7453376422963449479230) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 62129856913457) (lf 8265123215508996046876)) (node (node (lf 11208532131) (lf 134702925594650) (lf 11208532131) (lf 11208532131)) (lf 119860459299010) (lf 1157561459784024256) (lf 8412535051706494795828)) (node (node (lf 95119232770189) (lf 138001058758704) (lf 95119232770189) (lf 95119232770189)) (lf 16711885013) (lf 3211625) (lf 8486421108292781178934))) (node (node (node (lf 112161729912964) (lf 9150566957436944203852) (lf 112161729912964) (lf 112161729912964)) (node (lf 12953526455) (lf 8191210129628363997196) (lf 12953526455) (lf 12953526455)) (lf 1892455) (lf 1117019159478976523)) (node (node (lf 50031738740763) (lf 134704670638088) (lf 50031738740763) (lf 50031738740763)) (lf 15235375299) (lf 2023651) (lf 8264952087519248678956)) (node (node (lf 125905692565667) (lf 1103486373048336416) (lf 125905692565667) (lf 125905692565667)) (lf 6375989319) (lf 3326217) (lf 8855301945472603127860)) (node (node (lf 1958055) (lf 134703329247300) (lf 1958055) (lf 1958055)) (lf 423388398255423514) (lf 1035913683047514123) (lf 8855446061760190873654)))) (node (node (node (node (lf 1597573) (lf 8412697184591615311930) (lf 1597573) (lf 1597573)) (node (lf 3959857203) (lf 1130514570298343492) (lf 3959857203) (lf 3959857203)) (lf 794719) (lf 1026920777309929483)) (node (node (lf 1220629) (lf 9150611997831264501844) (lf 1220629) (lf 1220629)) (node (lf 32438948806682) (lf 999903577189629978) (lf 32438948806682) (lf 32438948806682)) (lf 66528037642343) (lf 6863008536317934354460)) (node (node (lf 2214846491) (lf 1103475377126588436) (lf 2214846491) (lf 2214846491)) (lf 15369674949) (lf 991320) (lf 7822338316140471222316)) (node (node (lf 127005875298467) (lf 1103475378334548006) (lf 127005875298467) (lf 127005875298467)) (lf 48933972254741) (lf 3178789) (lf 8412724202890844700724))) (node (node (node (lf 13221601413) (lf 8043735284817523802176) (lf 13221601413) (lf 13221601413)) (node (lf 3557179428) (lf 1130534361910591562) (lf 3557179428) (lf 3557179428)) (lf 6510280736) (lf 981896874993221643)) (node (node (lf 12147925125) (lf 9150612004428334268512) (lf 12147925125) (lf 12147925125)) (node (lf 12953575607) (lf 7231979454286396899370) (lf 12953575607) (lf 12953575607)) (lf 15906676909) (lf 8265006121918684200988)) (node (node (lf 10625756967207516225552) (lf 1130500273559961622) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 1777863) (lf 1153058959936815324) (lf 8855446056262632734764)) (node (node (lf 102266125508770) (lf 1130500274902138922) (lf 102266125508770) (lf 102266125508770)) (lf 6375923735) (lf 3309873) (lf 9150422830154240180278))) (node (node (node (lf 614411) (lf 8855464081656258527296) (lf 614411) (lf 614411)) (node (lf 105015777091735) (lf 792726996127137800) (lf 105015777091735) (lf 105015777091735)) (lf 1876069) (lf 1117012562409111559)) (node (node (lf 14563942551) (lf 134701314785288) (lf 14563942551) (lf 14563942551)) (node (lf 1597507) (lf 972886378143219782) (lf 1597507) (lf 1597507)) (lf 7584153648) (lf 8412724189696705167388)) (node (node (lf 15235113123) (lf 138001997414426) (lf 15235113123) (lf 15235113123)) (lf 5167988804) (lf 3219847) (lf 7527109350565335220276)) (node (node (lf 1062946280693907620) (lf 1103490772168654896) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 1843417) (lf 3285391) (lf 8265096208204882935862))) (node (node (node (lf 9961593097067841011718) (lf 8486529206778466173004) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 16711622839) (lf 7305658333195195957270) (lf 16711622839) (lf 16711622839)) (lf 57731273252903) (lf 6715389547731715719196)) (node (node (lf 85232590957989897410068490) (lf 134706147213320) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (lf 55531042086981) (lf 2056371) (lf 9150395803058917769260)) (node (node (lf 12148056197) (lf 1103492970118201376) (lf 12148056197) (lf 12148056197)) (lf 1974477) (lf 3162383) (lf 8265060178308352278580)) (node (node (lf 62126769446957) (lf 134705074077790) (lf 62126769446957) (lf 62126769446957)) (lf 1126021967399051466) (lf 864785690750451723) (lf 9150611981338590085174)))) (node (node (node (node (lf 106663500726404) (lf 8412724206189379584058) (lf 106663500726404) (lf 106663500726404)) (node (lf 12282405043) (lf 1103512763743715396) (lf 12282405043) (lf 12282405043)) (lf 778319) (lf 981886979388424203)) (node (node (lf 46732801187861) (lf 8412724223781565628506) (lf 46732801187861) (lf 46732801187861)) (node (lf 137451705688234) (lf 101166076461092) (lf 137451705688234) (lf 137451705688234)) (lf 1621361844068098150) (lf 8043600157037493141532)) (node (node (lf 2080595991) (lf 1103486372243030036) (lf 2080595991) (lf 2080595991)) (lf 117111747289221) (lf 1121531563521802424) (lf 8855355984270085161004)) (node (node (lf 101166882275492) (lf 1103486373450989606) (lf 101166882275492) (lf 101166882275492)) (lf 48384216432660) (lf 3211559) (lf 8486529193584326639668))) (node (node (node (lf 73735) (lf 8855392024062220468288) (lf 73735) (lf 73735)) (node (lf 101716973625493) (lf 134705073422430) (lf 101716973625493) (lf 101716973625493)) (lf 1859683) (lf 1080976068271767563)) (node (node (lf 117108525670533) (lf 8855473108646722584676) (lf 117108525670533) (lf 117108525670533)) (node (lf 35738356162593) (lf 8191210149419573297200) (lf 35738356162593) (lf 35738356162593)) (lf 7584211047) (lf 8412634117704157593628)) (node (node (lf 15101075617) (lf 1103490770423824406) (lf 15101075617) (lf 15101075617)) (lf 6107537483) (lf 770110) (lf 9150611975841031946284)) (node (node (lf 24741897609229) (lf 1130512369530224682) (lf 24741897609229) (lf 24741897609229)) (lf 6510288981) (lf 3162439) (lf 8265006136212335362102))) (node (node (node (lf 80999653353768227677749252) (lf 9150666030031676768320) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 9076653869361651925142) (lf 765688905285713932) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 57181383442468) (lf 1035951066443415563)) (node (node (lf 14564139157) (lf 138000520839176) (lf 14564139157) (lf 14564139157)) (node (lf 13356277955) (lf 8781650096957661364312) (lf 13356277955) (lf 13356277955)) (lf 679987) (lf 8486529180390187106332)) (node (node (lf 55528894275619) (lf 16442523674) (lf 55528894275619) (lf 55528894275619)) (lf 13758980293) (lf 3293443) (lf 8486340042399976734772)) (node (node (lf 1450155) (lf 1103500667773452336) (lf 1450155) (lf 1450155)) (lf 52232909905995) (lf 774704900767711243) (lf 9150539923744552026166))) (node (node (node (lf 3288473609) (lf 9150621000632472748108) (lf 3288473609) (lf 3288473609)) (node (lf 16711622837) (lf 891795196571336726) (lf 16711622837) (lf 16711622837)) (lf 495452590436827174) (lf 8264916049926136627228)) (node (node (lf 15944730714125) (lf 1103478675124649996) (lf 15944730714125) (lf 15944730714125)) (lf 11953868503918561476612) (lf 9224480056518695862450) (lf 8264961094718503436332)) (node (node (lf 125906229502117) (lf 1130525562998865952) (lf 125906229502117) (lf 125906229502117)) (lf 1728595) (lf 3293455) (lf 9150503893848021368884)) (node (node (lf 1369155863667154960) (lf 1103489673596534846) (lf 1369155863667154960) (lf 1369155863667154960)) (lf 14832853205) (lf 1116987273641295883) (lf 7822284280641524072506))))))
set_option maxRecDepth 524288 in
private def p22808 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2c1c5a44b2f8a462cba5cfc5231406282c58383e314092e764bf83e313892e665cc89ca97370d4c1a64b37966e258a1a1cb5914350036147800d068603da4e7c03f139d2e6629c89c4946f2c1c51845c38b8628b41b48a36972f15dc03b4b95859228125b0c52306d60dbc5b04b938a460dac1b78a05160e280a5b1cb6314612e462e0832c971f11f42d14b8d894a2812126c24d09c115fe2bf81888b13093c2c44b8b894a26f22e2c2ab0b892e2629185250f7a0abc4004b87807e2e1a2b4c1b10ad216b22dac9090b69013e01f804e970f009c02341cb9396072c4ca4b85859227025afc03f16692d262528a30968f0afc0ff4589807e16242e685a5030e002c0028b468b1300fc2b6858916bd2cc61b98b30920f241c0c545c58a46149415387ac8b73004403b8b490aa916be2e685ae839705440e542b18242014c158458f8b761712158c2b101e216e42e6858e8aeb26dc14789d2839714940e581b680bf00fc03c805f009224242ba4b83870e2e0620983e896ff229c19f887696fb01540d84b7b854e0b025bcc3bd087907460e8855296ef17342af4b75842e08e25b9c27304b92dc615582c08ad317642b4804696df07fc26684ca96db105c29f4b6b940a0db45094b6985060b3a5aec95316b300a40254b55892a1452149c21d055e0a4a2c1c5830bba159a5a9c21705252cde4a584a512b12bee1c184e0937f2bec467498d842e08da2d4c5db0b5125fe29189c1160e26fa49bc0431676062c23e89be924b164c484c5d90ad116fe0218025008d15ce2ee85728ab72cdc0fe45578a4625244ac847d160e255a03ac075098a2caa2a9c03500d501d6595807503da148c2a98b0716ca16fc0f48999138a252c4e0837300ae24240218b65138a1494091855700ee2ce42bd82bd0ab60aec2d0824b0315155e5b289c507c6048c02b80430aae01dc484c07f11b5155e0dc8057008615e42bd85570ab6162c2e485a10312002c00780f3068a03e41a9805d00e223f22dfc553165601d40f685bf094a01545b28523160e25644d48a310246052c1b98b5300fe23b2483cb5d0b41231e09e82d48b7f12942df47418086168a2dfc1bd037606e402a8523160e24244d4898d0086168c01a859f0b42155c2ad858b0af606bc2918b0712b201ac5b280f914620dcc091807701e20204043897916aa24922b0c07700c215dc2ed85708aa707b44bf8b2b00ea24dc0f4856111fa26644df807b06e2236c0118b5b009606242b2800f0aa616fc1964561926e2d340f684ed09ea124459580750a462d642b0834d06ee231c0de84c10e81231e4bf88fb120e231c2d1837116b52d6603f807b118d24de0f6807516562d6416485618b86158403f84a511d9170e1b68371144515864bf8561094a288a2b0cb690b4616945ad856111da170c49b4b69894a26a22b1c5c500ee158c2c04b5b8b3a16942a985610aca170c4ce4b5983da07a44bf8b2b00ea26644df88db06e201fc16489c105ba0cb42df85c30aa615842b285a5009600140c44b3f8ab6279e2bd8076939f01dc2bb857b0aa6156c2b285c1133b2d64025497f808601144d3425792fe095c4fc45a38296062203ac1ed139e168c03a493785ba0cb22d1c8df00fa25ac12b81a68593148c59f4075939e01d40f6899d008624dc0f489b70296237c03e896b059225340c3808916b6168a4e7c1ed133a2cac4f381e9136e052c02189cf129a276402185a10ab615ec03b812316ca278a4f3c05312990b26292824b05920aea4e7c18908ea279a164c2c9139d2766291836d06e2277458389d896cf2bdc4b54b658a4610aa5b1cb07144d2d864ab8b0712b12d7e0238003019516ce02f81fb0ae617742d94b5d8bb215ea5adc587019516de2b085b69283047c091894096b3001c1964b5780a601544a54b5582162cca2c2c5db0b092cd60238077166a15922c6c5d70b192d4e021852500ee2ce42bd82bd0ab60aec2d0824b030d2d0e5a1859c96a3176c2ce4b4f8bba162a5a6c52903d207625a5c5db0b7d2d262ee85788b23164409a4b478196011c5a2c5851687176c2b24b418bba160a59fc36106992cf622184a68aff169403b85610afd095e292825705920aea59dc14b030d2ce60fd8b3780ee16c459ac5db0aed2cce019806a9663148c1b7836b165f28b45838a36965b05e45824b2b854614f2540c5050622102c1d14a7f950229dc23a8a7e846b025c0ad82349647141c5914b2983e60b02593c3c30a2d2c961c0839a9647087c1214b218a02150c28d45198a02150c28c4b1f8a0209dc28f415382a6007a58ec2a31637104429f4b1981661404110828104852c5e1c383e8962b04c41614b138a8e1404142851c9623140428c4b0f8a06119429a83a2961b0aac1284b0b87020e62584c29d03d20a82583c2e706a12c162838279048121f6582887d0926126443f487d9102125443e4b0590f621e424b88768a4315142904001800a00040c481fd0b3a176c2d842a18a4a0a822c3c5d70b0d0556110824082a7054c0aa84fe9607151c2904b018a12147a57fc41508692bf6280852095f723b41f188f295f3141c0bc846c86930b841a44af78872109a1a4c35f06912bd6207853695e70cfc1f34af1867e12aa577c33f07d92bb61e183c1111d2bae1c6838f003d2ba610e82a505212b9e2098ae5870e0f9a571c1f70385) (q (ReplayFast.packedGroup 6 0xd0c08b8053007e154c02480ef0e5e23ec262804900a600fc03b85770bb6159459785c900951cbe1a1855313962d9439748fb80ee15dc2ed85b10a4a095c2bf824b028617140db81b903f50d0e08b8053007e154c03b857b0bb216842bc85dd0b56162c2bb85db0aca012419388fb06860a3c4d08b8f07c10d0e27684f5092203bc02985230a4a03dc07a88190016021c07c84c5036224ac1a181b9037a00ec035891091f7154c08b804900a600fc29288fb134226f41f0847d0afe050c2608937836e06e42ad48fb8aa623ec483c9b516ca26ba47dc0ef0aa613b427a83270922045c029803f00ee15ec2ec85a10aee176c2d880490a4a23ec48384cd0ab607fc0dc85c5036e092c0a18186920f13b427a8327092203bc49b84c1120d24de029804916ca290c5c28a4691f70c9c2918525139624dc23e82af1031154e08b8053007e23ec4cc80770aee176c2b2855312e3280c1998b591401154e029803f00ee15e42ee85ab0b160124077828f01ee03d400580f9036206e40de81bb0aa623f601f80770af617642d085770bb616c459d88fd05562dba213c9a704c9045e090811712e2109a47dc999009203bc029803f00ee15e42ee858b0b5626a44d0828f01ee03d400580f9036206e40de81bb0aa723ec2a98984935315ec2ec85a10aee176c2d8803f1676168c125846f08ee132c26681ff0b8a283a4ccc04903d626f4090899880930034024807503e20126006804916ca15d2024c00d13a604840f58049136d1eb6147824f0f591726029803f00ee15e42ee85c90b1603bc010800700060014011834501e626a4488835301f206e403949af8a7226ba4d4c053007e01dc2bd85d90b4203bc59c8187049617122bac9d313d614e44f1404980a600fc00680770af217742c585770bb615940d580ef0aea01224ccc053007e01dc2bd85d90b4215e42ee858b0aee176c2d8856501de26644de89dd009611bc0018005099603dc0c384cd054a07fa483c523098a22b2006c1e100191cbe29c85c18a46289c5d089c488f710ac52189c50b822d22213c1210246282a006c1e30019095e4838076811710ac505400d801a03bc29181e507c2022c5018b07140a077c5c5408b87c2268429184f509da1494193847d0922206426081df115a26f410281af0e5d0036291800d0856022a0e5c523084e095c2e1408b8a4607945988a4306e20db451b89a8801b2d940f289c10242014c01f81e500ee148c0458327160e00345d1808c801b0484029803f00ee15e42ee85c90b56162c07781cb165e0a3c0a5800d068a03d40d8835300ba03e40dc80711221022e077852309ea13b429284911352022c23e8819051e023629c81df1389022e2bc85dd0b16048407780530a4614940e5828f01ee2064046808b08f61382024c04901ed277601f80770aee176c2b2804b000a15fa4e0c9af0a7226d24d4ca270a7228b24d3c0d504b926760ef89bc92e3148c57b897092cf148c1a849418a462d9a486c52315ee077c4b3490183be272a47ec03f175115a6291842704af0dd41a640ef96ca03ba0e5c5770bb615945c381ca849b0da40f589c081df148c077841b049a2c1c513856911fa170450589011282045c12b4901948624041b88053007e052c23e857e8b8323f402981210b8123f603c8b948b83290c2918b07144e0dc401f80770aee176c2b885c113c60b241a0890c8b83148c5838a43144e0dc401f80770aee176c2b2857b0bb217040f08a43144e0dc401f89af08fa26722b4c0ef0836290c291824d160e289c1b88053138a079c4d7847d11fa07a450581210ad123f620d89c500fe077c4f145698a462c1c4e78a26849b03bc20d8a431462093403f89e303be15a2126c41b1462093447e8a0a920307b44d748fd81de078c03a424d81de106c521824d03ce15a2126c0ef0836290c1268569894a2712126c41b135e03bc521836d00a6048401f83e503be278c12684cf148111e625184e0849b01dc2bd85d90b4214942ad81b9036e050c2bf818708f209321a0c1bd17360d022b0c477148d0f865958a12868700fc5ac8a208683008c03140ef80a600fc29180ef07c20d040f58351138a0b8450d80290592243403c81e503de278c4d781bd029615a21a0c3e100a600fc51881e503de07c40f589e3135e282c4e2807f029604842b08a27068200fc03b85770bb60ccc2b283428ac30da42bf847714810f86029812303ca07bc0f883e1173e274c4d08b85141d0f860f581ef03ca0f841f1812300a6148c4d48b07069a0b241a882d711fa24041bb803f099611bc4ee8561134d277601f836f167e2772480c07f00f224024eec03f172123f61f1812300a600fc47e897f00f2008c1b78b34935307ac0f781e5007e27044ee89a900fe052c51a8b8514460ccc50b8029009615942ed859d0b46061c238824c970b01fc1b78477139d15860a584cb08de10742bf404980060122077c0ef0ac207c45054561851e07ac4e240ef973a03bc0f88b9e81df2e741f180ed01de014c01f852306de07c45c2856114092e761478ba703d62e725d4c46f0afd2e9e14783e301da03bc029803f0a460dbc0f589c111fa15861a6807900460d4c2b04b95859224325c2ca0b120a0f8c5ca48fd938a23f41f18b84974b280c5098b0717192e665cc89bc8b03160403b4ba3894a14e45184ba19486) (ReplayFast.packedGroup 6 0xe92332c1f70389177604f81068bb70bc41ad45d98782145a2ebc1790481175610b82968ba7170433645d180ae01441ac45cd80ae01542df45cb84f209222e4c20b059d171e02980510b8b04c408245c382520b422e0c05700aa12bc33285bf888612b22dec38307d90db602b836d0aa516ee20083e48b6700dc03645ab85ba16722d2c0290b4701fc39745a1881204522cec32d00921cba2cdc4b906cd16661fc842702811656092824f019503be077802088470f7421142eb881a14da174c2eb05d213fa2c8c477009a2d0c0104413882604d22c5c21f048115de03c85768aff102c29b457d844e0a822bdc08f019d15e620583a48aef008c3974575842e0a422b8c5530b210b961b2806e85c70b9417184fe8ad3085411b45618a862bf22aac1650aaa16b2131c07b005607042b0425b84b613cc131456180a216ca2afc0430afd15760228b5a80bf014402f45598a4a2c22046c1190119013601f804c81e3014c078406380a2018a079c05301e503de02980f6865b0114196418b8086062a065c04101950d1602b834480c30144030446b8bb211aa2abc5d90ba115562ec859a8aa7176c5cb44678bb6119a2a8c5db0b8d14862dd85d48a3f17342e9451d8bae172a28dc5d70b2911a62ee846889ef17742de447b8bba1662008c55f002111b62ae801088d7156400844698aaa0042233c551002111960218b3a884f140429043fb8a022c021fcc50116050fde2818466848b141c12242478a0e091a14ec52505390e9628283a487eb148c1fa43f38a460fda1f2c52307f10f8629183f28757140c23243a98a0611b21d3c50308d10e8e281846a868714141d543418a0a0e9a164c50507450a7e28283a88487141c12142498a0e0922120c50704810a6e280851a851f140428f42578a021472126c525053d072e292829a8363148c1fd41898a1214620aac50702a9000e00188f2830f12e40eb411781020afc0fd40f58a5e0b3a077c01116ee1692046c085019501d600188e2801b085c2704009800623b400481e703de0032004c0ef00120232023c3e509c10026291842b001201d2010c043031100260f581170012148c57b80210006011c4df80d501e9045e291842b022d01de2be8076822f149c01082d30006148c29288db11be234c4df828f039503d627b84ed0a4e09741678116801b000c00688da81df000c467408d8006239a045c38715e500860ef802080eb000c47c853911e5012e34b82ab0d550036001800c808f13dc27682650006148c29288d9119a239c4df87ac804300240f2800311da003625288f88013236c001c00303da00340048003004201d2006c00303d207c4077400983c6000e0018951011a000c291800d0012079c0f780f50a462c1c0018957000600fc4a68b5712c601fc1b880770aee176c2b2896705c22d72004c523000603d4291800d160e000c4ab808d001a008419e8003007e258c4a689490aae0dc403f89dd16b600240c440218a462c1c001803f03d6259c1708953129a255c4a4894b005201fc02585650bb6167404585a2801b06c4164824d03620234001896301de25344ac89571292015c1b6802116ca0032010c07f000600fc29280770aee15ec2ed85d90aca1684010892d049e095c0c384bf028624da010c07f0006008404785bf12250086001803f170e011c4a380210052054400f82df12a509360d8824d0593079c077424d811a06c419385c30006148c4b18959129203d423e80570006253403f89ce836307bc04680030a4625644a4842b000607ac4a5814b00ae253403f800d12ba2d8447e40f58236003457b8944811b000c4a885230856079404640ef80062cda046c00312c614e44ae408b88ee2582024cb4b0ac90036093895c8007000c00681f100e900360f18003800601fc03e800d01160784024800300f20034046890507c20b245c6408d809206ac001800d00fa148c0468327160e03bc29c84a50b822bdc4bc40ef8a46000c29280ef00920a3c03f820909aa206a046c5250a4603bc024828f001a13d42768491103213144da856114590126001807f001a01f4024808b928215d2024c99d000601f4486800d011a2402006c1e5000601fc07789d30a4e09340f2800300fe07bc03e896b09ee13b42134003801a000c03a81f10007000c00680ef0a46149c292804901162cc407a81b1051e131c5218af705a6260c0e5c2bf100106c6001808b1662148c5b58a0b160e072a045c1ef0006148c0d88b93011506c6077800d0a4e06c4126cb69022d06c627b84ed16e5045e2e28b888093000c00680ef00922cc407a811706e20db45b2852316c5045e29184f709da149c1f089cb1486079c57b82d313060afc5b98b8881eb27644f54049800607ac024897f06d62d944e2404986de09342b489c480070034001807503e2000e2a98343022e014c01f804900ee15dc2ed85710a46000c1f084a5140a0b241a089048007154c1a1811700a600fc024800303ce01dc2bc85dd0b56162c0778523051e03dc07a800b010e03e40d881b9037a06ec2e4853908f517264958911132a00e4035455380060d0c0f3852308562e621a1c1ef0007045c029803f0a46154c03b85770af2176c2ee85650b160d0c2e48ba5022e014c077828f01ee000c397c03f008d17261a1811700a600fc03b85770bb615944b88553120e))) (q (ReplayFast.packedGroup 6 0xea2604c5bf120a2252603c4db095930160ba81dc820704c40814c0383d61362600c20f16d12ffe04f866e97fb082c5b44bfb8262217a1cfc09f073d2f9e2df8784978f0e6c5bec4df04710a5e25684dd08860a5c3ae4b5980fa04d2031c02b00c5052e021814a968f13045be43e382460f8a32fc13b0cbd276601389d887df0e1c1f74a3781022d1a4b1c405146d25661ff8bc692af0a1c5ac494b892619b2046c04101192526029852300ae2564583895700aa252c0f3894903d6258c27a84ed17cd2fe611081ca970b02cc5c24bf197e201ba5fbc34d06960e2c170829e97eb0d345f9c34b05da0fd25f8c01706952fbe1fa8bed89fa0a825f5c05300aa17525f4c44509592f9e23e849107d92f9605a829e97c704fc21e4be185ee0d6a31dc5d10c752f7e04b823c8c77015c02a863b095e12d431fc9050c7d18ee2e6863b0962244c3334bdd844e09725edc28915f92f66144829a97af142459c4bd589f612325a2cb450e5d1676110829c8af715ec07541178376045a2aec59d0ab92f4e01c80c4904b126424b882497a30bdc4e74bcf85ee26a21dcc3c107020ee25e6c40507492f2e20d808a80bf226c17b887e8047008c02f46818cf61a0417b867c97931cd417b8722978f0e2c1fa4bc588a6007a5d9c4090a922eca5e1c21509c1167e23e80208b13167c0104125824a16220a5c055029611a25e0c4f9053d2efe205831d132a0a7a031c1c100c52ef62578b6e95d306bc5744bbb89862ee6155853c976f04c421b4bb582c208f25d9c4b30a6d2ec622583f6891f152c5c8448b891e13bc245455f828a157a1a2c2dd06892ebe1c1839893832704397459d801e00142ce4bad895e0eaa180c30109ee159a5d5c2a316d92b762858271166d2b6e25b8536956316d40fe4aaf898614ea556cadb155e2ab42398ab095b72eac56d847515b92eae23b847d15c12ea6155853e974f07cc0d14ba5842a0e042704ba3880614da5d0c4b707512e7e225848c8abb15740104b9d89f213f40ac4b9b844e0a721f1c3e301ed2e6604a80ce972f09bc1684b9581da0fa25c9c05d02112e462928536971f153429b4b8d86620cea5c5c3cf15012e2626e823a970f110c22e4b8584d62c8a5becb6b09b6129a5bcc4db072a11825bbc5350222043c019806e96df112c1d54b6b882a0f9a5b3c4b900d207625b2c3090636007a5b1c2ab05852d861e6894496bb0dfc2704b5b812e08ea5acc54707a6095a5abc3d90c912d260b081c2967f11142704b3b88060fca59cc283166f151c14d4b35827e0b52598c21d165f0abc4ee4b13827e0b42584c2f708b92c0e17b8398960312bc29b4af7867e2b9a523c0ed1705290e25e853c94830abc29e4a3787920b2251ac215047128c604b8112945b05844c64a278886117a511c33f094d28861ff8a129437025c11c4a17867e12b2509c38b07c916ae01183690b55283e1c1841515e5282e09c82d0940b04ec0884a0388222806153853e93d700dc03749e3898a14f24eec1af052127660a2816493a702dc12449cf888611824e5c1f7058127160dd8b7c8b07100c08940a1872e1cbc2c180a0938311a42b349bf807a007a4dec147037e2df24dbc451136b143427f49af86e211cc19649a980ba0d724d3c4a913430a8c0d581ca83a7074c037499d8566261611381ca883b1074263853a9307103c034811492cf078c16a48cd87b2109a2e1c2a30b8519be1c083bf073519b6220845e8cbf0f64204843c8ca7082c16a4649850a0fe2140c2810c7b02cc121463182e20902302c0bb04f6090a2f7c40505911706260853c87db244c33685c107da0dec32f45c1877a26144b5865e87db014c02885c10bde041c04b805707da0fac32489450ca50fb62e085ef07da19bc0298051020e025c04f86310c0a13cc2edc281048517064b3865f0812260c2e0865300a6015c02885bd0c92233454082c90bb618f24b3c05700a617044b349998592265627c83aa930717044c18652930b0fb41ec866e93070fb4337897f07b2197a4bfc05300ae0faa4bcc38b150125c61c582c88b83100c29183ed0cde1404489866d0a86170429b463187da19bc2e38b130c6125ae20b843092cf0fac32949618a4614da4aec5430a6d254e0b081c692a31374230494d962213bc1fb43ed87da17643248517080a0f0c32f43ed87da17643248517077a23341d24947882a10ca4a2c3ff07160e921f7c41b07dd25061c5829e852b0a9c14a493780a20154332492d80d2044a495c54b04221362486c3c50a2d240618b834291c7152429b4621882214ea30dc2150556094a2e9c31d07450fb62e98653012e014c02b80510b7a0fb4083864909be238c2f745d38c36244c2e9461b921a2c9c32f809707fa014c02881070bde2404310861b0a7e10441fa491380ae0154482491189321452486c09706fe0e2c324890787820e6a482c4c10955186e15183fd0a460a7427582270a6e186c2a682ab0c6124060298055052e0a4c14a82170c360a8c15386050c62099c47ec54d027a0b4247dc40307e923e618b8b0e91e7113c00f43eb882a0faa466c05300ae0dfc1c588cc91db152c10882d491cf152c29b48e3818208e430248df889e113400f48db87160f8246cc2830599234e02b80550955233e0948b78919b0fb43294819877a145a400c0c1048d1eb61de8697816a) (q (ReplayFast.packedGroup 6 0x12f436082ef189119ee19e867b0d020d5a344c1610ad119d633a8c03067a1a225e4c4f316711a26344869117270bdc2df835b037e2f42442c40317dd016e601805a8e7715543a1405b80b60a5c442873b013e0cf44838877867a15545da887b191e21da39dc09f067a2e4c643873f0aaa323c39d4b9398f60cf438d8721167a155425e871d1892233e177834a910b221419e890706f6027c486823d02c221c2442c37b110a243438c4885813e243411c8bc91931016e601805a8aab111426284a680b70fc463d828b067a093415082a309e613ec2aa888500b616fa2aac9e30f3e155429e488599222cf42aac4bd090d016e17b835b17a2017402d81470aaa26f21f8c3f11806079c0d58c7b067a16fc5f484ab11261d7625e848a87e3300c0d58c7b067a0fc43ae88850a96233c5c985bf095a12ac5f4843f097a312436f4b938b7e1b8a442c3f10a961d746018884919f100c5c9488583560cf45c983fd080616fc48686d68ebb300c0d5875d110a06ac19e8c26910b31ec19e88848ebb079c0d58c7b067a233c3ae4c07844e0acc14e4bf38a1a2f725c9cb9109d20fd2483c05d06b1233e04f81ab095a136c483475d895616fc25e848b19090fc660181e7035631ec19e875d07e217642df84ad09561b8c21f8445097a100c460849109e20fd21f8c75d180606ac19e85d907e216fc42c43f1852e176460181ab18f60cf444280f903560cf41f888cf07fa3062467c09f0356149419e895d0b7e22dc5c98549119e301a1f8c33d035616fc04f813117e614cc1f88b93194e2fa460383bd0312042402e873a994f16fc2928a350f9a12b4113850b087e13fa5c9c73f172621ea442c8850b7e12ac2568c85097a10fc6244ca582c2328e02e81c6994301741ad4c0398060d2a64fc13116c5325e10681d698ef28d43f84297852e31dc0d98c96993b06542464c9b841a31d264cc4df0739325e1068c9583ae324e0ec817300d932463bc877b098a2cf2647c189077a2f1a22ac2ef08a9323615182c09917056c11b4c8987260fd2643c2f706ad32165f4879e96fb2df41ce4c83813e0e041ce4c81877e22da63fc381160531f62928227136d31ee173834a98f313f414e4c7788062fca63ac17503ad31ce10a8c71870e138214bc29706c231be10681d898db17742f54c6b80a601442ee4c698a8e2ff2600c54b180130b63578c651859319e14181a098cb0e341a84c63883614fa62cc3d118b1316e20a853e98b306d43578c5b15d6102c1648c5907492c7e2858b1e98b7005c1a84c5985c202a400f4c3d898230be20d853a985b102c1af82c8917f0b8445f4b8187a60e92357c38b0d5d22fe1e982c88d5f0f4454042978d5e0a5c45f8c5917012f9e04b8b749703313c0d5833d185922fe35781b3052e06ac19e8c63185e2f9c62788bf187a2e025f3c1ab067a313c5f34c2f8d5e1764627833d03560de462d85bf0eba30bc45b4c5b989e06ac19e875d18b50a46153829098c7083c2a581e902720b4a62cc069081e06ac19e84ad09ba3162630c2150475317e151853e98bb04a41614c5b8b7e22aa62cca1b0225315610681dc910b16fc3d14817832a122a368c0a502250a5e35781b303560cf414b86d1102e313c2df8905112a1b8462a8826902f06ac19e8c4f0b7e241445446d183560cf462785bf0da2205c4078c590d8d205e627833d035616fc36881eb03ce2c1c40b8be909161b7a40bc33d035616fc62a833d185e0de440f46d1910a1b4462b881698b303b42ea475d8a861d7262bc09f16e90a5e35781b3052e313e1a88c0385de313a3aec1df18050a5e0d5833d0b7e0a5c3ae878f01da1a4262ac0ed0b79314e24b851498a30c4c5b74c4f85c20eaa626c3131815312e0988108980b082c6024c498a12121a623c4c1098a2262622c4c1098a1e92621c41b1751310620a8ba8986b1054219c131086530be1c18b6a9847027c0844c1b870230d25c0c5bf10752576280895c92c30e0c5c046af92c21aba604c381120d25861a3840100d2044c1fa839303be07740a88039003d15ee2bd80e8917f16fc40746af88020fd427484f907261abc45f834703560cf46178c08917f0d1c0d5833d12c215242a18c230b7e225c593888a8d5f306c0f3840107ea0e4c27c84f109d20d1c19e8c430d5e07ac61788be987f130429d48bf835616fc244890517d222fa615c41708651abe1a386af184730ac611801e91cf0a9c41446af8a46100447381ab067a0de42df8c450d5e2ffc40f82a718811abe35782a7187d311635c8bff1099310e1a381ab067a0ddc6178c2c984705446114c418aea207a61fc5750d5d30be6158c2f003d25862008960987b0a9c2ba4c3b877e0e6261cc2a716d930be0a883f6983710041fa839309f230bc1ba8c1a986f24144614c35813e241a60dc1b503560ddc1a3833d183630d46044c1b86ee0d1c19e8c1b186b30ac00f4c1b8b7e306c337809f120a1b82619c09f146930c604f839a985f10041fa81b5072613e41a381ab06ee0cf400f8c2b185b16fc25584c10f4130ae1908c2983020e8a613c09f095a309626e823898470d7c1d14c218dce027c44e4c1f898614f260ec15b0479306e2df8905116930662df84ad11161b5c26e8c17813e08e260ac43f0959304e20b8aae9823027c11e4c0f8262303615382c2980f301c1cd4c0b82ea) (ReplayFast.packedGroup 6 0x352e20a853a9a9334cc685c0370225026e6858d290ab213cc04d852d16ee0a6c0708b109a8f1314222853d19ca12a26a2cb650755350e2608bb89a830f6c0c44d3f8336123269ec417197934ee0fb84d29a730c6c1d34d0d844e156203bc1f500ed342e0238c8f8852323a665c1f70982135264cc34b07c9323e2018c8e889306ac2544047808e11243ca8d250bb21e02224cd25008e11243c58d290efe283c3ce4baf85e22eba224cd29008e34942248657078a156427d8415175e0bc45d68c3f1a3d195e68a8772889334942ec878287331ddc686879b05f312bc04dc5591a1608b41178b64808f34a4091804710de22946928889077e32643f48381042a196432b845707320e6c59f84e105e20be4179809b115e11245de84691162173c260849d09a1326632c865708ae149411389a7115e26d41bf839905e22ef445884c1086e10c426a84d1023a10640408c99093933160c7848c808f33140238383077e32cc43a4047998a2ebc1788ccb12c215641138a0f008d332e43a833f1a1a332c5de88bc998b349466288908247048c5938d250bb2220a091cd290bb2048a078c4af176100b62b4802d042a2f0c22480f0894712bc1d44123894634540914d37827234d614180ea9833089c577c41518312196151829c8947048c69284150a7632f426088650946219a091cd251a6a2182078caf309c22bbc0918447010e03c269acd25067e34342aa888f111a128e5de831b0612346a023c7d316d6105410a8047094614ea078c0f10b1a11b2699c06f022534c626084d0936b140c22589b4864305ec1d44067881e12d400b806706420d42697c21504a134b64528383112134a61898d289a5734640e54d29896a342a693c4fd0ab1349618b8d109a47111425f84a89a43064c2464d1f8efa34543c94d1d9a320a7268dc5591a3308b4117801e86a30d441b34d1782f60e9a68ac33f16d52e462068b90934f111426289a70a79344e2608cac9a23103405a83d1068533de28681950896122226fc37f09be33da687c33f0aa90fc628683f0874313c41d08b108cf70acc33d4d0d89822bc467285c09a17321c1d54d09997608da683c33f06ad341619f89051a0706ac67981ca9a030dfc1644cff812e307267ec3171779314625a8c5099f7140c25a8af496d710545b584db095a14fc672c1ab19c933e65d58ae699ef286c14f4cf595ce33ce15185c095cf142c11381cb03ce2b9a5c8c3d3172133c60fb8ca899df0a8c5f94a318476071c02c8a3099db13e42444c9183ee3242671c15b074d33761df896a99a707dc26a4cb988960e9a637c1c10479316618e84b5197d0d3e170834e989f05ac5754bed896a0eaa5c8c0b5068522fe1e98648869312cc5c8405b8692016c671834d08160d4417688be95cf09dc5ee434999c632e46718349069915f60b08cce8693334c1a4879d19c61e5419e8ae6869315f402d8ce30691205e3f4873b8d121cca2bec05b0816334c6718c4f0e7631645f68c6f053e025c2be881718ee319620a8ce50a7d1cee632873b06be102c164829f012e205c63b83bd176f10542184817946a1fa239dc33d167a12f45838bb705e2273c0b088170e752ede113848f0816149416483bd0a0a0cf41a889b719ba332c5db8ae70da9313e6698ce3067a313c4558ae7116d33ae0f381ca997f113c1d54be5997e15621a4c40b06920d441768be4891f1414258840b091d334e6718cd3069933a626f8b6a99cf09340d584ac99a7334c02d4ce585460932669ccd30a2d31be258836318dd338e4ac805a999f08ec667846099c3025c0834cdf812e28d266ec55510b9336e227816b07ed3366227816f07ed335e17889ce8b8b01742e24cd584e62fca669c3bd18593346170834a999f0bc404b829e999b1de402e86f09997155445d4cc987a20e92663ca350a2e025c1de83a4998b2bdc4344c4f895e313a661c4e1042a1f2a660c44317861bfa65fc4f3090d25464a8823695eb149457a4cbd898a14ea5f9c19517e532ee10981ca99730de41a6435b81fe0d6a65bc2130541016e02d8377069932d627984fb090d32ce20d8af299630f6c57e4caf89be08ea138c227133a0acc285827103ce09725fac3db0c91016e02d84b117e932b620b853a97eb14d45fa4cab878a1e62654c2c719520722479c3a907ee0c844794b2985462ca2654c1010479329e1e1888a993b08441674c998aae279a648c131058d323e44283f509fa07a414e4c8789f61562642c44b1893143464e4c27882e306662f829c98070aac5b64b7982c2304243bc5430ce9016e1bb805a8d930a8c0e546bf8cde22da340c9a10a7919ee1378bdc8ceb142c13a829a87e306545b94297897a129a02dc3f1110a016c14b868b0cea300c3634675867a15543648c7b167a12f4245818512560654359867b0d390a5e601805b052e19d2039c03500e519d619e8c7b0cea1554340890710c621940b08b3d046e12f410a848b032a1f1a340c5550e4a1c9c59e84bd09161a04495870a8d0306140ca86fb0cf7085458646758dda241c3b9405b98060a5c1f8888500b6176433a833d0cf61a044ce86bf17261b8c2aa8bd70dbd1afe35f88770d36110c0b08b7917851a0663d833d0d022e4c35c86e30aaa140436f834b0a120bb41778c7d090e1a8c360c4bd17711a0663d833d0d861afc59e85550696)))) (q (q (ReplayFast.packedGroup 6 0xb428b88b68afb111425442fd85e20cea030cb27008e0e84016806105fa15f427e8baf1156105468a887b091e1cb661f88c285fb0e84016804710b215f411382fd0fed15f61d0802d008e018432d8aef11550e862ac84fd074210343d68517005a1dd42ac82210f3a13f41d0840d0e72084c2be43a195f62c643ba8559044e323c1d087230e5a0e0c66043a187422ce257dc4430eea156411082130f06323c57d878c90a304e44354775964e1dd22bec4430af91dd60168775088615641138b910e0e2144639873297231dd4030840d0886156410984fd0af91dd62ac822109fa00b43ba8baf0f292e062288bc496d7114c6624b198a2e0182573c2f11a012b8e185829e8e2713043894a3184da255e2a58c9c906f09cc0d2483182c21dbe11e8237012e13743b7829e8e6f1cdc14e465b87162eba23cc16902ee007a0c4c50d032a1144197848c813707c40f6848a80c300b40238061116e225c04d84fd042613ac27d865b031222ac1c18b6b08f2352a0c4c40311f60f942088cbd187e14ec46088c3097a062463d8be48cb7011c0168061116e026c11387f710b20bf64288ba9082a22aa04dc061005a011c61388b680c300b404d865b0e721e740308161044e15a43f8406180c200b432d809b0f3a110c17e8d2d1786269c3f888bb0cf7267428681e70cf50bf6016873902c2301c14e88370fe10186016865b0e72026c3ce8161106203e44298a2717a215a43f889a7139e0bf403081ab0572072a435c28311d9196e435802d1062026c6138213044e196c436c3831a3d01860b0895315c6070c24f807b00c215cc2e7486b984e214627e8bae906f0a8c2018215146214fc0d5841117dd06262a58188906300b404d878b0e5605842b48d0d0fbd1f2e12882c1030a2e9a3bbcaf310f519b624a866c8e2712642ed465b902e1e522edca2709a606ec5a343a182c20a2e4e78271872e08f20c4c4b115e900b60c483a1008e00b41388713111509c6016883703120e84023802d04e21fac44f838307321e5c10a8b3f17ae22ca016c1890742011c0168c8f0eee227a016c1890742011c3e588710cba196c07c828b0fd620c44458851113e176c3cb821504720e1c016485183120e8402387eb1062222c206886c906306241d080470f9621c432e865b01f20a2c647889f07060e643cb8215005a08e23e5c3a1008e0624292840f1a0a22d467a81890742011c3f5884d0a4a103c6828d4311691dde57387378546318a158c22719d62f720c4cc8f0742062413882b107321cdc221838708362bcc66187768e6f110c3c6872d0fc2058410a87cb081a1cdc27042b18742323c0c482711632103c2928d0510620a2c07c82bd08860e1c20d8c6309c2255c1f4821b042a0ac2418c4430f1a1cb43f081610f97085427088310e6f0e044414189991e0e8458c87370f96089c57382a3134e318c3c6872d10d6333c450816117a206241e788828f970e8458c8c8f088633e43e5872d18861bfa3e5c3a1191e2c6439b844319f221440b08b910ad22f2c3e548519a9a1e3239bc3a11632323c207873715ce0a8c20785251a0a318c66747378a4a34144288b810e6e350c37f4b81970230f45c84d4d98861d32428c843187a214267cc8430ed231cc3df4ccf8b82228a5c8c78d0d121f825c0c7ef0d121e6a59cc6890fad255e61f879a90db0e2c5c04831842a2f0c1bf8cce8e27103441843a18742105c2a3853f05461c4a41bcbaf09e22ce2418c95709e22e023e4c3bf18fd1c4e1438a0a8743323c023871307421f2441884171a2a14fc15182ab15ce1f32418c4170a7e0a8c1558ae70fc51f264198d1510890e861d08775882a110c1c3853f09c20a8c109829c87432c6468980470e26323c41883a1082e14fc15182ab15ce1bf21d0c7c91a9a150c20b8ba90eea20dc2068b9107422e023bacbd102c20efc3ba483799f21f523e4c86d082e150c5d486750f9120c63b3883110921c340b08417197a2f444238837079e06225c9c33f172509fe13f828e9a9b105c5d48d510fcd1dbe17884608e27011c292840f1a0a1c4c3b78cf91a99354662f8ae69a9b105c29f82ab0a7613043fa476f882e30fc42b47139a1a323c212876f081e14946828b6d05460a74126821303561c4c1558d4d0e0a2b062608b468e27105c6a68c3f0e251dbe6868b19082e14942078d0516da0a8c12681df03d61dbc6a882ab15811dbe61f876e9aa32ea43744d4d82c228c25c0c0b5170134a650d810e9a3f110c2704ac18ea613040fb8ac09a0b12c44ae4baf885223ea2edc2210182176a5a3c44309512cb606980d5021d284e1888d108f03103450947758f1e31fc3ba465785d20cc228cc2f11759011e6478046873308842ac412395da145a023c123008d026e110827d0c79011e04d8399008e1e346a888a4808f0e6428c80470e66195c17c88b08caf08842608cd3165a212a28ccd250136354466e8780873334a428c8399008e21d417c82211a0a22f21ccc09b1aa20e6228cc5190cae011c1108b2c8caf2fd428ccd291a4a146432b8869067e2d1c17c889c8caf146420a8baf05f2195a5d7c519008e10545a3833f1a99195e1c18af31101146604d8d251aa2195c2ac84f309f6354c68f8519175a0ef45d74d53882a30fa6a8c22104fe175a6a7c179074d353641a8ba9170a1f4a04dc2310135) (q (ReplayFast.packedGroup 6 0x1321b1c363064916ce1b285b29b730ccc50e4db7827e21aa6dac6dd013e22426d9c5030a0214146d8c897113a124c44d47cb842a0aac2b4815b0f9536be0ad898c9b57140c2828dab1b5b125c24c88929b57140c2828da9912a369e24a88989b4b08240c881a69b47075c5948bf89ae707cc6b942eb8a0a0baa6d0c1b5054105fe0bf8bb09b3f05d46cec4b707ed366e205831d0591366610c82388ebf1bcc0d7875e9b2f0afc1314d958a0a148c1ff85369b270f341a14d8d80760b226c5c4c10951359e25b8d66975f12d41d44807881a0a7a2c5c2690b150d562788bae8603201c15787c280f300a416d8355060201e43974cb184da06860ca81a09917102c1a14c5386be3342627c1bd03f5157623b855c85bb0b741b4832c96ab10141e680eb01ca0e941378b98966f16dc51b4aef80aa014c52f41d1896e0eaa0e6c1d1039a056254fc8b311260f14460492b85ce0cc22c4c4af1255010e020804304a9052e0a58588922314b40eb471d8966075a38dc0bb04911c6603f8ab10e5d1c5e48887210a2e244439083c10e2e0f0c38c8405077a0dec38f8499092e1c6c38e844b062e24041d38b0f0172313a488c2891962151438c85430e3e14bc66e8717079e0fec147871d09e2124c16483170e35233e647801f014e090a35bcaeb0d6d1b1613e82408d6f02ec1e883408d1f13e446783e48cdb148c201895c87f31adc54f83f90cda1a3c36e89110d8a1b6a488c2850db308440d446c58db2130c1428add166e1a84279853d05460abc35681cb03ce0692347c66d0db22a7c3478c530db51a3e2578b550dad19b654f83f90d6e19b42598211095e19fc36b868f035119b635b8a9f07f21b6c5eb86dd0cda1b5c22583a7062e1764362466d8dba126428a86dc87f31adc0ad8aef0dae0fe436c8bd70dba19b448886da8cdb14b425982110cfe1a3c33682ce8d1f09b413c86a10d121a3a336c2111b150fe64a586db191619b436e83f910ee364c3474c8b850a2d5436e4aef8a5a05e43478aef042a085c35086ad04da0acc4ce81df059d2bbe0bc8c8b0d1d0fe65778b3707f213cc06e82429b1707b40d34d87835615d254fca9f0d6d319e0bc8d80953f361c33f8d8b18ce1b6c54f86dd0a2a314c24c86d917621b5a54fcbd7050a2cdc36c84f309de2c141fb868f0dae05842498a9e98cf362c108854b09b207bc6334d8b82b6363436c8d950db6152c1088d8b0dba2d5436b84d902f212f4347853d054608dc10a82cf04da1a826c5c2111b1536566c686d902b6314c36e8d9512961b5a6cac15b02f21a3c56e8d938ad21a826c6cbd70dba145428b8d8d0db6126436b8b6f062e0f043624d8d8a9608446c64d9184da363e0ca81a696d308442a58b689b0f082c6c386d71b161b7428a8b5509321b6436d854b1b1b132426c4d8b97ae0a142a386d9059e0a8c60f86db1b1307c426c448389060cea6c3c20b02ea075c6c386dd0a2a0fdc22586d9092e1b6c0f5892a9b0f0a146c2c1e70341360e1338b229b03099c2c54d73888635cc22f4d7f841e152c1694d7d86c20df25acc2db006211b25a2c42f023a2d62050c0250141023603e808d004a2d126bdc12908691a5e20686969af3103405a8cc89aef0f444a24d75862e2eb2128c21d054a09426b9cb4702b606ac0eb4d718966152c10784d89adf01b40ee4d6d862e2dba2cdc0690b35302e25b8c0a8ba712d42e9406380f6018a32fc5450cbd35ae2018c8899b312dc66c497187fe25c2637cc6f058d29a60de8a689ad308340b881a89acf05d45d84d658756336c5b24d63836609326b0c3cd17990b160fb82c497c70f345f14d17845608a4225818916ca345c6134203840607726afc0cd04c13576226830f0755356e153853c9ab3096c0cc83f709f613bc12f4d5784e606a26aac50d0919354e0168d518a4a238a6a6c0b516c1352e0dd82c09a5b0c3c1c6829e9a3f0a9c62d4d15895e0fda0a8c151036d343611082429a0b06bc2ea4d0185c2007a64ecc9d0ded33e620d8417114933d64c6881c99d706bc0e34ccf88060e4c64c4bef8a1a309c27f4b97972e2fba662c4171045330e012872e9983098404a84fe993b06bc3b140ab8156007a647c223044a007a613c229184d0b9601b82e4984f08ac00f4bef90120abc3e24883882e220a5f2c4c51059238e20488e2978b02cc1244baf89fa09725d3c3c50f55220e20d88828fff1ffc15787ba972f0aac15387b68127100c1f240918122024c27f459b881e166a59cc2a7183d2c6624a84990f490e861d0802d08122c6459c855897271e54045877e97231d0c0b087a6967313f434b4b19805a0f341d04afb805a153409e865a95df09e447643a18a2e0e82436c47904810f7e03e872e874300b41bd85590742089c11084eb042600b420485250bb612ec29b8aef07be2bec436881695f71dfc37b8b930f292bbe01684fd081223ec1f2843b0696044400b806e87bf2274444844309c2130459e83df187d0e8601684f307411dd63a281610f51196e1598b968bb70dd401643d58556272a1d0c54507aa2c42030c1ab168d011e24984bf0bb500b63ba83bd0742011c030802d116e196c27e821304421e5c11c80970782222c20683a48f5b061406382548cb70e8402380610f5a196c39b889e8f5b1dd41d0804700c200b445b83c111151dd61d0804700c2) (ReplayFast.packedGroup 6 0x272c39a426984d22c9c45a84971165207e59388b484d306542868189164e207c41b8797043e09a413082451ce9023e10f8d831b02023c1304e759cea033400f4e75831a05a40d2424582ee09126c0c4791b0139ce540887c906f26340ad88369ce314d41644e6f8506259a695c2b51a5539b61418b3498b70abc62d4d7f854604a46bf48d9827e2362734c2c3025239a2735c3cd0a92101421e4e69963610f26eac0691ba92cd62a68b3489a713042694967827a259a6b2c2831bfd091e1518b6882fb0f346b2416d853e091c1c7838d02fa05b400f4e67831e2e72732c0cf01cd23f614188fc8443088413e86309ae7027c5924c7982c236ea0edc4b900d2076a269cd7309a52d162598b44812731e40494dfd89fa024a47dc88511f606d41c94b13861637f2055c0bd015529f62a68b12918f1534463424794fa091a6d5c4c5168d25061ff894094fb13f414f43b3876629f2685c069097207725dfc0b31a192a16060880709fa090a53dc3b715091ade1d98a7a8c0b00ec685427b8c0a13f413d8bbf0d6d21ae094886a8d6f36ac46783070d6d2efe1118604962312d45df4999862e0f3c588852d0a5e2662731c40d068523e627784f1079e23e2730c3c307821c8a72fc1e703ad1e3620b841b0f19397625a8bb094cb014402b8a6495ab0f24202834295a72bac14f4ad185ee0d721d9c3b3076e0ec456843b395a60ecc56a4cb5865e32d272dcc4f068139660f381d89cab148c27f83938726395272bc13b0812043a72ac391003d394e13d82cc9ca32bb445e83bf1139000603f80010e312ac603f8ab10b49393e0f880f48aff14142bf4e4d80b6236a725cc1f0e8539263a1874509261cfa718c4b71c6233645b2480189fa0e341c78479100129e61d783b114f1391e27984fb091139161c58e43879a2f9c5e64e41831a069271fc3d1191538f621f82f11bd938ee2088ba881db03b41494e3982ea083425185b303b938de26782c09c6338c41d54e358036005c0624e3191be06041d4404b9c62012a719c16702e6007a718c2a7055e1a62408c813092e20426a2c4fb04563512717c4c510792fee45e8bfb0dcd38b607d8c0c9c5705d42514b53854e2d4a70cc4fb09e6079c6d9c1eb0911313e05480b9003d249601489248b770d1c2dd407b80f6313a5aac13f16a90e8622b83a0868b0da41a24dab87a238625f1c54d17c5313625c8c4c9a73152c69c4ae388162b8a5e0c27d17812c1e6d58db295df083c38e48db87fe236a036c10b00d913b60288aee801313b427a84cb091a148c58381f1001133061158cc09c5314242444c9b896e326a0a9c03902a5389e05f80ad170116662cc857a9c4b0f045854e2389660baa57ac02d09722bd26ffcdff1ae1388620b8a4c9603140c5804e1f84ee2fca70ec38b1af1386e1ed8bda9c3302e418c83409c2f065c0ac49678a9a259c47e4e15860e0b2234bc3cd0d2d384e25c82ea9c23025c0874e0f84da23f2706c5091621382e1ec8289084d2b6e2818ada9c130f645ed4e0783de069a5f1c40517c5381625b820b18e937be2a58dee9c07130426288c49c0301740e44dff83e2255a6fec40b05912b0e15d8ac2961311045844dfb8a7e145c6fcc42f058536ee6dd845e9bef13142be4563808a158a12ec25d0911372608c8134968b150c6e44a0b84de282a492cb45124a0f7a6f0c087014100ce0888033021d359613e840501760e9427e838d071e378269cc4b31b2901b6019806c8ac70b641b88562978b09f45e24c55896605cc62a43219aca336c46f8b65064109ae2258d38848b087c13580b7048937d601c80e69be705c42c54df18a5a0b3a450c417114137be10782ce99170c446454bad862e0d0427c8bac9bdb12dc1d14deb84fa35a26cbc2f1067a166a2d3ccf90a75097627d84ef04b912160808d9686c30d845f843dd87ba10aa240c481090a13fa003c5a716a2163c2b2832d000e01325a1c07f009d26fe08d855291cf01544f3418b9686062a171c2e3137d07f60dd81fc900b10e421447b391ce21623d8c7b10f820abc40247b185560a9c3d8430186020aac15387b2974f2e5c401c803054e1ebc1558ba690071ffc1e287bf8f7e0abc4014de991ba0afc4724de790821af404f8770935f1c2c38783c50e290b6616c89ae9bcb017c4604de3948a28a423e89b0882700f41924363806e140c28282e106c5047e299850509d20f8444189f681e7047c2c6851b082603ca515cde308ea11dc5154de3936611cc4d247af854e0aac3d74bdb8a862f6a6f0c4790489288e2228a228db30a0c36c4ddf854e318a65bccb7046d377660e81a49bb711642704dd986262fb26ebc313175d375620781109a0b03b46824dd3894a0d62675c05d19d53746135821f0bad373e1398dcd832a0692611c05d1845372e18b8cb8920310141e48900980b12dc6024dc9841a13626e3c2a70b8129562228a48949f111425f8a49835e12a20e0c3db163d06f60e081bd149206ec52741bd837a06fc52a4bd5895e136252bc4f317a9294e1fe83e4949b0abc29f41c1949a294c0e08a5691e712d44794bc182e22f124aec4b312b9174e205831d1782174a6e2c1db03be07722ddc3910b7530a625b83231851370e03681da9b83113c0b785d28437086c04c82389b7f2c643cf84970f4136f60f084889b77137411b40498092))) (q (ReplayFast.packedGroup 6 0x5741a186b90a2e0dec55e86d686871a2433c8517157a0ef433f8549080a22620aec0f7028b0dec15e8b2707f1041607b814b06ee02c434d86a30cee058428b83bd139e08f4178809712e22b5434f8af70d4103de07b814b06ee041410a846f099a072424d85cf0a2e08e41de80970132027411b894506f60d0c0a2815d1a5e0aac3884343842a010c3e5862f106621144268469067e10541c483e683931a2438b8689042a145c11c83bd012e08dc4a2845b08b213841bf8bcd0f961c3c386833f06b60faa082c21101ee040610a8caf046d03de33e837708de1334058810109361f3438086170c2a1f042e78521043601745a781c9058e3034161810503ea0ab407b841d0b010726098837b0fd504060588101164e0dec37f410181620ddc0a5867d02c2145c11e8237077a025c26e846105e20d0c08081f309920642080c1c91c02040416387b88cfb052c1bd80b10cfa1a2e59387ea8cfb02c433e8c47131a183c37c467d82c208444e782f1047a145c04b83bd068606441418e4e8c230f444b8460f856a2da20a5c3770bb2052c3c2868b0dda1dcc058874916621d64307851706f62c62307c9a908b6328c0d582fb856a09320a5c5d90162052c34e86c70d1219f20dec7bb162a1f5a0a5c5d906ee11bc26680b10296126c43187250fb2148402e82150ade08e404e8071009a1f2c52882831075052e2ec837708de02c465b814b0ad21f2c385414b84361bec3e387bb0c22183c0b0805d12a607240fa89cf035606b40f982fb05ea01c44e0814b149629440cd81bc996f17641bb8211195e15a405886fb0f8e328c0d581af196e1eaa657c15b167d311e0ad86d8967f0a0c0d4470b8e16058441d4b198eca2af43c14b0f842a2cfc1bf8cc6959312cc71c4ac783d6325255ecba9055637e255ac4b90afd0b961e680b505ca398a550c179178922661558e688f231f043518b150fd5168638086a313521f32172c13b05ca16823bdc09f195e30c2393ce190481118e1868bec86ab357424b877b067e1e4215bc317056d097e1fb825f059103360ad83f6816303340588d1703a50c0e67f83f6856f0f244b183f704bf0e341c7816a83a70c5c1e88b8d089a0e3458740e98bb21e22066c355016209cc07484b719b2367c1908d4509de0334679825e81d317641aa84971b1e09cc26080e9099602c4393830306360c4c593888d056e20f40fb8abd1132118c0e981a5154229ac0f381bf156922661398321019a078c6ac4303892e09cc0588457158e32b452c8029111a01341eb8567171a13dc16b8302910f10245c7435581d2363c2658ddd0bb22264623827307ae0dd44338ac9088a343c443853d197a2c642aa83fd0546104423f833d030a0d541f04ddd81d2048a6c7c0b11a2f33dc0f8850d032a345c5b948c784da082c4634d8d844e269a6afc4b7171d1d8627d843f095206bc4d387609abb1df419f879282d705ec0b5801e99b72ec466d817b003d0fde1d383a909f239c2074c37b01d10c8e6278d6082a7004c19183f71aba140c1d584f909ea13bc0a94893815a201a074c0e9016212bc1908273019a029440c80e681d302c44498273095e0c84066881901d12f7618b83d117b933361e1880c97e70f0c1e08838812302440734bdd9aba0eac27c844f1cb50fde1d483f70646237a4cac31d132a366a074c14101d12ca642a88331a1e211258cc473075e14ea348cccd0d212c0e0988a31882e10d24bccb27116522b61e1884e91530ff429b48a7856628c2449c26f1b4920ae29f8b6d104f106c44f425b81a2096a412c54b1be2136227fc3d10912122c27c845308a20ccc72d43b9864e0ee2061c3e10a6613fa057c0c3015d1e7e205830b863e0e94164830b189d0c7e205838d15d6313c18f8342853f114c14f46df881a13e471383a4853f13e42288c4f074909766c683a4832314d429784d882a7054c14f40b1816209cc6d240b18dbe0adc058849904ba125442d85110dbe0f5c3cf889902fa2c64412882b104e22b40c884f1179639ca413c27307ae10145b0838b12e20c1c627818d034a056c3b74825892a12647228ddf11591e7e058825d07020f0436f851116060dd443e46df8162125424c825d164e22e2174cb270f350986174833a81631b7c13080b10f4205f441240b184c2144412e879f0dbe02c437082b710ae22a420d8a01104e0e1c1eb8c1b112a06442788a8115e621f23cfc6df0f3e20962ec88948f3f1b7c130825d0a2209cc1eb80b10dc225e45b0897110fa0c1c627818d034e06940f9815b02ce380439e40af815e007a36fc49704ba02c436f82610f3e0ade136813f056d1e7e24b885504c20f5c1398d5f114e106c50088251b1e1e7c60d8893032213c45e68bf312c506461398191034e2ca45ee4d8f82fa17644494d5f84e609841eb84970a2e0f04449817d16c225c43cf8bf3812e0c1c627818d1bb92e561c3841b172909760ca82731b1e14340f181e504b908ae1158d5e816302c41308bf304c204ec13983d701d6025c05a8c0911292fce24b813b04e60f5c0758097016a302444942d184de259a15bc54d056e0b42058c26104e604ec0ca850d03120f5c07580b1014a309c5c08b73106f07c4244473584de09a61038d8e84c309a459388b5092e22cc33d8497116609cc42681950a1a06241138bf304c20a8c06681a51c66) (q (ReplayFast.packedGroup 6 0x2c41e1820b0f2e040434543898a2e0ad4000838908d210a44ac83c310e62f2c451458187861fba2abcd130f2d0e261c484950a430f0c45a441d87821f621aac3c111290ad600081bd802a145a0b3c167037a0dd415a831107a22a041c68b8c856b313415a41bd837a0d541fcc31718150d560b381bd07f20f240e3835505e2107417ac0010a2221f417a8356883b0e2c529435587922e341c6896285eb000417a80b106aa2dfc24c885b0f961fe21fcc51700020bd41c4849912f10e261e188b885eb02c424a8497083a1e820dec167071205d460582f10b6606f429081f300020bd41fc452183aa079c0d142f58162389440882a70ffd06f61c48c0b02ce33645b284b702ea06f417a82a303e60fe600082c107f2125c2ec883e87f3176441e416787f211a40b344c989e213e4690446987a238fc54080a9071a13221c7c4f116d62baa0b3c46907f2059c197833312c62b541c784c99c66132227fc23916ea08543da44c989e2313c0c78b9d03d613fa24dc1b51ccd059e2348517077a0fe419d8319060e126c24581e50346059c7198aeb0152358224dc3f90a2e0ef419d831908d210140c7835a88d300041be441d90ae1f2c3fa43f99ace0e26000851702e70f04025806581621f7424c87d88097012c24c883f0f961e22025c7850f9620ea00acaed093201da000c04b041a0004259801500ca0bd40b38aeb1af1005602584b3041a0ddc563804b06ee083400084b303220bd400a817306b72bac66483d11c2a313a000c3770001041620b88268003012c0828bc10096000417cc20d096605d417a4001809635941bd80010a2e0be41ad84950f2e0f143c242f980960dec28b80010966083417a815b016201dc24a85690685000628b83bd00960414032820d0966071c000840305ea059c1c983e48003012c28b837b08de083425981b9099a02c421282f905760bd44018389157e2b1452d819b00022a9a17cc2f900950e261e0888285f313240c981b31c8e0a82032c06518a904160258ac902090bd672f81a2856b145c03b849501ed04160258105096608341bb81b3192904160258d65020a012c1bd8deb05690416025837b06ee02c46b2820d0966325426481e7032210a408285170782220c401853e802b00540b38d6e839312cc6498aee837b006c0098d1c835b016c1f940f787860f0444640778782329a025c04b00ee03dc0a9c4af081a35d418b815309f2224c46f40f786f601dc0258aa101ed051620d88a081ef01dc281804b095e354c05880f7037a145c40181c880ef0dec02582f501ee145c0a2802d00ee387417c882b1af21254456880103590be61e182f8828b0bd41bb814500950be605882f885eb012c17a8bc502ee09f41bb80b30412069c0f781911a650bd6025837b005a03dc42882b580ee145c05881c98a7a13141a181ad0569071e63d8c53067501de05887b1092a0c02025c37b009601dc084c4af17b901de02581bd02a206f407b804b06ee01dc084849507f21dac59483ff161d042607b804b06ee145c0de8077035a042442a41ad957a1f2c3cc410981ee0ddc3b681c90d7501de07b80b10212125435187010fd61f343c886170c2a1d3c3e08555197a303c09885c5055a086c1b583e3058e163403b410987da1fcc3a887c30f9e1c0c3f686190d4a37ec10d805d02c2380409882ad038e04244e781f5086a06b404e82f5083216e217cc7ed092a1faa025c04b05f20e221fcc4c517710e2628b81bd009602c407b8389092a13142228cbd0a7a12a415181ab17f20fe436b888b0fd630cc3cb43f9878a10bc3ec8b6310750e262888a9f06860e241cc835a8713144434487cb135d0d6e655878686871fb41e287da8097145c28881bd016203dc5d3853d098a14445d3853d056a012c58a85d911190ad642783c51c5d06f614181358422069c0f781ed104903de09a80f71a2235e418c84f115d60ccc5b5415d81822a141218319060e323a0a2c40d1a2202d409c80bd93d60452055c0bd02ee05a40554105891631ec082413586f603dc28b8145099a057401680f908de02c42888ba70a7e14f416182c106e610bc08e8081026a164c2ab849b0b9a15c41e08644817b090412480bd191d02ae0558c8f0485051642880f6820b0f842788cec81ef0dec0de8105028a03dc05885170732012e02582c30a7e10bc350867f16621ab20dec105028a03dc05886790d322cc41cc86aa828b0dec07b8399028a04140a880f6828b0ad408280f7016206f428b82bb16e213345d482ab157a14f45b18373010204ac1bb8071028a17ec2fc855a828b09f40a28a69156506f60588517100617640de42b5820a03dc0ae815184fa05420aecbf30a2d054605d83d1028203aa0a5c0bb1aed05160a88726820b03dc13c82110326069a07bc0b101ee31445de82f1020a05140a5837b177a0bc467e85171c4a2c620a5c0f7099216220a2c7470d0e26a4374410581ee03c40ad8cfd016204142b485d90d39041607b80f102b62ef41788c5119fa15a40ad80b118221bec4d487c681ef052c07b8145020a0dec28b815d0dd62af4377415d964e1da45988ba90eb6104402d88db0f1905160a280f706ee05741bd8b270ddd0576082837b02ba2cc4307875a82bb057402e8c471946374c656415d96622da415a8756820b0dec0588b270e9903de07b814b020a) (ReplayFast.packedGroup 6 0x2502056c0bf015a237a0decd8503ad063e0d78daa830f12bc57c4185863a2eba0bec15111e5056600d8cce82a31134231414980a62992091c38d15c503ce04480f2821b02044df40f780ae2d62077c549069103ae059801481d309f40b8820b1b0a061a063c1930402067a057c34b144100ee01d8324814b02bc23c8248813b09f464780e880cb000428a404b82ea010e10581a8802b048c207810c800302c404e84970002010c00a85d90fb5005602580150086031c09d8c511ace395c0528b770641012e05880430002052428b404381de0056000809d093202c400a841d0a2d005600a8001013a02c424c817d0086284c6a68d790f9a1f8c1bf8cb2802b02c404e84990d16000628b80010096010c68883191af22bac27c84f101ee284c70e8015013a125c24c83c31166063c24484bd0f2e21c444f856915e2056c0d58b9c8097000405d827b07a2005413e80eb02ba050200ac001079210140be8043016a04ec11040018002145c07b801500ca010c07b80010bb239bc02541238272043a032c0f7000201940de40eb84fa03aa032c0f700ca027207bc12301df03dc6b68535062e03ba091c12301ee359c0aa8043005a145c73085d916623332086c13900de043207bc155008603dc18b840d01dd03de04e8497024603dc28b412382aa010c204809d07ae04ec72b80a5064214b421e8411187d027600080b1013a16040c2815902a2027400081231af20dfc17482150a2e14842708459046d06160ac8151013a000413e815d037905660a88d25024702740914151813a010c091827b02a103a6467801910d9027600080b101d209440588001030a010c0748233013a1d4c05a8ad51ac20bc418c830702b20e3a119c1850086000407480b1046609462ec87dc846702d448040e987ae0614021813b081203a405a822081d300040c2804301d2085450d8e568443039459680ea830b06140598e56830b05540be80c70002145c2ec8da706a905560bc86c509f6088c1128b651a9d031e0218233008609540aa806587ae1264058800104a2031c032883b030a0f54392418584fa05c411081a5030a203a063c27d0782031a0aac25507ae02c4021815504a309f409f857a82ab09f4000851706aa0f04032883f04a21ca457481551025094613e8171044206944098185830a09420aacd0d02aa029c0ad8479053f273c19782fc818f3024585809705e2039c19d80c70771095602182b50467112c13e81671a9e175c1848c8e82470004091417382ee02dc2e541598792101414f85050fea110c4e7815b02c21c140b9823909fe084c2928233064612040da81588467126c5754173812e08cc5ae8d6082cf05ec135414987860f043eb4145812e2502080c3d701d503361e183c10f05027605887f5092a1fe2021c167008612d404e8819132902760b3804306262fb4226843f1bae056c000837518a20404058817b013a125c06686f3188a362c66981ab0ebe34ac3b640cd8ad21a943ed83430ef502760ad809d0dea1e946228760813b0274365890d0db502762b487ef0fba0f143bd404382ce010c066809d056e125c18b8c3f028a35b429a80ef9032097a04ec00102ce010c0668101013a1bd43be86931aba241a066c3170c21027600083170162027418b83c90606240204ec5810a2e08541de80cd046d026619e8904808705cc02182f50162026426085c109aa2ee415181f30bb223643b240998bb21d22021c173092e0e9c02185170ad2056c26084d5177207cc1e08b3f0d65010e28b8a35013a02642b48c3f0982234c10a8043075a0ec45e182550292111c07743a785ea05cc08080b10982170426a82a303e6145c1e086fb19a623643dd42f585ea05cc1d385d91a261e0a1d3c2150a2e15a451a83bd02b6025c3e58bf3050606943d680e685eb05cc05882f51a261d3217ac17301620bd460d8d130d410bd668987d682e702c4000810102ce05cc07485170ad2056c17a83c10d950bd61de85030a2230cc3948867166226a440982f10a4a32e41d3833b0a1e13ec32b41738ea61f7460d86a682cf02c40b3849902e60bd41ba84690aae145c1de858888d3344c3f542f582e604040b3849905ea1de43488c3f06b2104419f89590f1d0bd60b98469080a0f240b38101093202c426f8cc7146a0e2c04b8ad505e20ccc5aa84c905e9137e2d082f1098225c461787e288d305cc0b384990852256428b83c3187a227a0b9c10102ce126415a81730de213042e08cd309aa0a8c3b581f311b105ce15a8167093202c42348517146a025c1eb800102e604fc69a44698fb21a8c20e8d7282cf11a40b3800106ea102c18880b10b020ba440f82150ad2137c6ed45818fde16044b5446982ce000408084690dea1df43d086931352017422d835919463574252862112b111a6000810102ce02c42348517146a15a41de8097128a164c178845b15aa14822c9c5930d121c7c68387308b2721e42c986e088d31c143fa86a70fa2058402e8ca306b2129419f853b0fce10444ac4167800204040b383750569059e2d981670dea1df43d084690f11059e10a856902ce058422d868319061ca22d9c0b10fea02c438280650d4e2f3c3e8459393521cf22c4ccdf191511a65e7869282cf225460b86e0820304040b38389841639b2080c1670202302c2d98c0482030e2424c851702ce))))) (q (q (q (ReplayFast.packedGroup 6 0x2ce45b86e302622162052c3bf0fe101ce44882f710e9000e001827d01d2087c286819505fa09141158b81106d00de01b8dc48007000c05980e880570f3c58f40038732000c1bb802a8007059400180e91be6080c0ad81791c06031c6ad882d1052252c417402b873209f403980b3005501ce076800304fa00ac0b28173012e01cc1ff8dd10b16056c6d280a480e703b413e802b043e141c039820302d205e40bb815c80e7059413e802b1be605cc04b80ed000613c427783e5067a326417082031a9e056c0a5807306f60292039c0730aaa06c20aec39302ba39520a5c14b01d901ce460807317d103b613e802b01da02ce28580b281db05cc04b800302ca06fc101815b02f203b4052420384fa162c01541bf817605ce13e8b23005503b61bd8cf901da32f46f240ed939e03b2052c173014906c644d887f03231f2445d41878d7e225a0b9c173030d06261a18880830f118426d8441073a226a0b9cde5129622045e8889c82e3226c1df88ba818f217c42c80c710b9059607480b1816214520aec45507c9048e2618d3a81eb1ebc3df40ed90f6230468788aa81d309f401540c7808e1c52055c065172d023e1e9856080e720a40d7873e805701cc5df8073015603a46b480e9011e00ac1ed8560811f0c240c3402b80e6000c15d80c7003a06dc047812300ca03d401582f105c20b7c29e8be502ca110422e8473159e129455c402b80e6000c06380e900ca0574047801d036e048c16b801706ee0aec07a806f0a7a2f940768165088205c417b845d156e1184536815b005505c641a87d315d21c82047c07301d2000c032815d172e158459083bd09e6023c12141658e862cc43fd40ed898a226a074c07302ca03b4074816507b603b20b2c073018e048a0aac523174503a6074828e824732d431e40f590521fdc598873e81d313cc140408f812e023a063c1e51c0d023e59280e880e70e640398631011e13cc059c3db04fd0276260889c811f01cc0b880b300e605c40dc8003057608c40328b97011e05c4063408f9c06132c5528a5d004e01342b3847b02ca27640a38aa903ce2aea039c09d06f601ca015c06500a22e5c15d823104822a8c1098459005606fc0a3808f0bfa05942cb84e1070a119a076c00301e902760aa809c814b20a446188591672230204ec073119a000c04e87b100ca029204ec073000603b404e842701eb01947018b970a7903ae6d4889c813b03b407580b702b60a7c04e40ed87ae01ca074c7ff054e0aac3d5407381d201ca075c17713a503a61ed8598816f06a40f081a480e7000c05b816902ee01cc0328b9701d20e3a039c003016e05e40398065172e02940bb815b071e14f426089cf098a0c8c02f809d065e05a40bb83930a7a12f429f848b082206640c883f4814b20a43fb821d014903a62dd88ce816f02dc10481a8816f09245998003057601945cb83230482088c0db8249016e03a41aa88ce81d3380c2658aa5157629c40df8e4a814b20a44ee873e811f023c395407380060aec05d871b048605a427e84f3044a01940758b97014a048c074807319f2109454b8a7514de03fc63186d481d70f4c1d2852f04ad03a609183ff17ee0f9206ec3fd191102ce10681a8814f105c45d408f93ba2052036c5231151000e0018279040e2cd2001c39902e609e40368df318ce162c5c28b23043e2b740ad8169014e000c2918065011e03a406e83930166380c43e853d054603d40f984d50649037603681730b1605a413c8b23014e000c074808f15ba019413d8523043e319c0598e0301b903a62dd801e81bb13441a4400384f201b459180a715ba087c2c5842500ca33e400180dd0167084447680b312ad03760368add00ca33e42128279011e132c7018aca811f09e428681950312023a059c1a701ba0964130406d82e60274075806d0b7600741c98429038e06c2036c3a701d6192413d8155016605cc04e806d02b605c4074820306460c7c0768a268407000428983ad1ca103a619780650676335c18f406d81d609e403681ed033e0b2c2bd406d84f20924171820b01d20c64101806d1ca50b8e1d38173013a03ac58283550c9209ec0aa80b305c600041a0832285c70b8c72883ad1c0613421d6c0770e263982171c4250996144c171435589f613cc1978d2081eb03d41aa4367840e0b32075c173013a03ac1d385bb06f903ae1ed83bd075a05c407583670a2e0a8c1c740eb82e603aa1b3c3a702aa0eb40b8842507b60ef41b384cb0a2e0c8c67c8e0306822b821b3c173013a09e4197845106ce090c2798d20875b09e41d681ed03490eb613c836704910e9e13c8134871f33e429f436781ba081c729425b84b60b32171ccf91c062b7a130c1690a0e3604171826086ab10a41fa43499102230c4628b0911390d0e17b889c868303b418f43258dce38043a240ed8926126437287fb115e03b441643198a5a0c62191c745105e2cc43fe431f8dc622ac41480ed0fed02ce0598d36863337c416a806d03d20752189c40b06cd0c0e2028b8e83ff01fc0ff85b50e5d0bf62868b72826f01f409b42f5883622aa01ac5d3063a102c25a8d2d06a200d45698dc100d50ba64db8b8117dd0ad65a98e2d16e90aa6178835c81cf0d045cc80e684ab07cc63a425187862182064c2a90192094a119cdc1063e366a110c44308ba2b9c27040bf863a) (q (ReplayFast.packedGroup 6 0x24a4493853682db110c13e400984da00220accbd7111902b62658acc814f0a94196409983d62d9a030cc210f51017e02f8069081e1b440be405f861a11340e8404982e221740ea882d00be1b9403080491176000c3d3828101310126024837b00c2017c14086e5113607544168c171c06084c340831e81332c5451a815880c301840ea882d0a4a02b404c8ab502e20c740538e2b0a9d029e04c80ad1b820bf41e68d9a80c305c442e80a706f623140308d430ff5018646080a706f6380c030837b1c06075441682271656072a0acc2a30765030629c843481330264053c8bb02e2217402f86e50262029c21a409990fe0dec46281d5105a05c442e8d430ff6089c2608bcb0b8214ec45782a30822072c46d81ab013102b63a1805f0dca02b444d80030f4e0a045bc88c102e221745be8c1105e2056c25188c51c06334a056c74302e2217405681f7118a030408488c08183000c3d3805f0dca2e4411b823d09ba025c23082f1128222bc56a8243117502b600187a70e8605c442e805f0dca02b44608b91195102b6056887f0816000c3d384b5063a32fc060815b02f62f7c56940c1815a061443f40ad80061d0c0b8885d00be1b941a98e01172223041638131117610141e6825e80bf0754416805f02e2217405688c50e8607dc06088c100061e9c5c88b49058206ac1518d0880bf05c40ea882d10ba000c3d3805f02b20e9c1518315060a34720acc87f00be0bc4001816d0f4d017e00187a702b221fc02f816d86ba0d5c02c833f078622bc44d8583012e2df20acc0030f4e05640d0889a82b305c41d680ad03aa20b4292854f1c25017e06088c11a22017a060c3ad018221fc0c881d5105a00b40b681b50356074c45784030d1e05645b28dec83a70cfc6838e3d095906460ea882d075a0e320b6c17103222174646816c8323075441683ad005a12dc12a416d83aa093441640c183aa20b405683ad02e2153c67d40ad83aa20b41d6802d11760ddc43f80ad113603044608e3102b20ee2060c3ad06ee21fc0568191113502b61bb887f075a0754416802d096605c442e80ad11820f0c2df81ab03a6368c060825702d9074e0ea882d078a22bc0e98b1d1c990f161d688bb03aa319441643c3867a0cfc3c088ae834305c41d688bb03aa20b442e83a70546074c0d088ae8773283c45743ad83aa20b41d682a302e2217415583b397361fea1d6c17110ba10240ea882d18c622bc1bd88c513961d0c161812900662c6c47d43a785860b0409481f3130633fc6854399931a056c160857503e606ac38e432d97ce31744c141d5809226340b8885d054e15d40ad83a703e606ac0dd8743073207540ed805903ae21fc25b88c1065a2b4444d43a782e22dec42e432d82e221741cc82d1881a089660681290449074e201817110ba0a745cd84fd0ff638ec1fa417185a205c40e981f11ae10b460b88c0103a509860d981d883a7380c29d81d30a9a029a0e9c171065a2ff20b8c17105a21b943a182610ff60e9c43f805d00061e9c10a81d3050623045c8823b012e0d741e882f101cd074e0e98170874f05c413087fb074e230400187a7042a2e4411d80971c7d0e9e13087fb02e20b4401a8097000628d43d341718092226c16883a7050205c459243a784c206fa168ce6f0e8609843fd802d166220b2130c2d10a5e098441683a7170a1e9c10b81391a510b461d38a0b075a0b441d343ad85462db445d43a780061e9c130882d0733085c37282390502025c1e88945172a22ba196ce031655096e0f38d8304ce077c0f4825a84c309b4130431f984a12a2130c2b3114e231453e8d131175012600187a6801f0c7c35b400784c21e8a002c37108fa001c2cf800f000a0124196439380ca1ff21c7c27f0ded0e360ba802c870b0a146ff435b875e0edc5414249851209220c0c18102de007a063c0c710d10d5655583b114ed0c8e1b78322807b011402b836913cd00de01e80368693019467c424384862bfa1a1c2830ca50d0627a8d9e864b05840018754864701fc2ae431f94f20eca0b6c40d02d9006600c801303050c6618582fd12c50c4e0da8164815b0c5c05683aa861f0b241878c4e82fb336400f818102f90c2e25b844f02de0e8a17ec4f918522baa171c1ab1a450b7e20480b5063a364a16ac31712c50b2e71a8b8c84bf1d0c43f89a905e2097a0d0c3bf176d054662c8151189e2c42004c207032a112c286850319ee00246608d55034205ac16f83ab03e237c214fc50b053614b45b78bb10a4e112c2808195173e330416f816a8503226c04f86e484ff1cac04f868484fb2e1c6cb84a684f7105c61585c30a7d09e629682d484c31ea424987a684b31e741df878a84af0bc40ad89ce84a301ac189424987a60fea122c3c104a1090e07d8b82848300e40c1422b880a0d6a114cb8908bd008e4778023121508967088b748447027c11d421f88160f44185421d86fe15e2101c3cd015d010e14180428393084465841bf827e0a0c1eb857a82cb114c0b2408f8512023a0d8c38d162505e647c899882ef083c0e440c38a46030a006c381001902b627c80ad100d05ce2628a5482d3004c6e140af944225c417080ae82cb08a470b415d97c62884215406d8a9201b20a5c08b10f503b641183bf102903a639583bf0e71031e1df8874814b02943ef40bf9902225a01ac0bf0069) (ReplayFast.packedGroup 6 0x15c02a890517d20fb41bd8e0d0caa0f2c2de864a82ff0524089805300ae05fc1f585e882ff171c0a4814500a6015c1f5862a82af17743144149922605240ab8107036e044c4a4805300ae014402a827512ba12cc1fe83ff0bd602b42ee85bf17d2098432e817f07d909d64a4805700aa19841fe85bf15b6199a0dbc5430a8a19820abc113020e25242e385f112ba33741434149820e25240a289130c66150c4ae84b31b2a0ff43148cdd0c59041e1ef81450c6a044c2f9805300a2041c2e380970cc62d8432685dd0639044e089841d02260c7408981490bfe044c02b80550b7e19ac02f85d10c810526089805300aa0f141ea4113828a382c089802d02ae0524029805704ee2a4a0abc14900a6015c15d8157036e182c1558a94836f0a540abc053036d0526029814902ae06de30e82930c19055e0018157082206dc5008600836f052415d805317d6182c15582748293055c208811300060abc0a481b6855f18745f58602829305240298877052a188c0fb827703be2a3a13ac28915210526029805504ea052430e805300aa0aec30682af151509d60ab805300aa280c13a82bb0c160aac54541b78bee28042fa4157869a07ac089834d03ce014c0db81571c520fb44958357082e113a1abca9b150e11f454c434d82260d84276427580aa014c0a4c2751511044e1ab8149081e3754089805300a2036c5304149869a0d5c0a4434d869a0d5c029805100aa111c0d98a5e888f0d5c291840312ba014c028805514be07ac0f48a6714c6130431982a70c450d5e4a4806900a6015c22385430966388c336845306ae114431c83eb0c6d114622a845086af150c259806900a6015c02a8357151a073c4a6833917411156029805708aa193c2de80ac88ab015c028897f17c2190a228c05308a21972229c447096619b4229844f8c5a014c02a844e852b014c02a829488a7014c02a897f0c560a5430f444780d2174422344518c8e2584328444f852a03d2223c05700aa18fa0a2c14516ae051420ec37b122619ca1f7c05100aa07121efc65900a6015c1f7414587be05145fa897f0cb10f7e0a283c780a6015c1f7864e828b014c02881450a02151c324800304f609841e980ad0c760554636428788060ffc2f3427b8c920ef42a3828704f505160018609078e05142f981d5005905160a2831d800618220a2c05300a20f7c2ff85dd0c9a041c18e814487bf31ac326805700aa34e4482867287ab175431343c797d6189a18ec2f100ae014402a89530cd6328418e8640878b06e401643c38b8e17821dccc7704c10ece3618835026221d21d6c7f7116e22ac62d8828874f007c68c8da085bf246c48e853684670e2c215415d88262e32035cbe30856057461680ae806b08cc16f840b036200d418e84b5017225c403542a980060c1208ac40d086a10c409483bd022a398c02c82a88183030416140eb81d636b46d8438d893201221c2c98d01e90d5e292895d08060d320a3c14713890c96160898d03e6056c6c381d685d70aac5b882c303f20baa18cc37706950c5618b831886071414181430580ca1ea217dcb7d05e2338c11e42eb842a2ee45d48569161a0dcc08e855e853f09b42e4426180ca1e745fa82610f361304175876884c30bec43b87690e9a011c0bcc6c11689011e032879d008e0c143cd8261062a1d32023c1790f2e0c143cd86ef008e1e620bcc0650f3a05e4192874d04ea0a7a192c3050f3601943ce8179062b2f5c6a1876882f31e64182879b097e111437780650f3a05e4056853d09520e0415181ab035e138465d80f4860b019470d879c85f701943ce42eb97721d34130c06503821e72102c20504c10ac60b08cf0854b082c6ab40f5854a0ac4175851710460f6c14480f515850bae1588bf50a2e208a158c3bd00ca208c32482b11042130415280f50a790ac60328e1b10450a9605881c110450a6e153885e850b056c0b08dd711550a066378c4a84b3096438341c982b6072211fc23f17a509f638482a70e29097e29b84eb0395096619287f684af37f4150416d898205b212ac54f05d5090e2818d5e83ab06cc17d41d38546383a035c06b06a105661518b9a826b103c496401d803a005c0c140079b7e001a056c1d3015a056441c40ad83aa074c09a872304861f5c43b888f015a19d46b3852d09a6222a056c1d304861f5c43b888f04ea075444684c30159090e12b888d04aa074c14481350e46090c14d425783a614241448bd91642223c09a87231ace222c0ea852d09a509560e985431776223a0eac1d303aa20e412a82a305560a9c3eb880d10ee089c70f888f03960b8c44641d583a6056609a872303aa056212ac53d03a604d439184bd168a38dc447413583a6095441c8add0fae04d444784c104aa20e429e815905460abc691880d03562f240e5413584aa20e40e98285026909560e98257111e150c001878304aa1f5c155856916e214f40b081f3097a2f54445425783ee09545b887d684ab074c43b8255035e223c12b8891000609d43c1898d1a46056c6e6888c84af07dc00084d684ab095443b81d284ab20340e9888f03ee142c13b82c105460ac2121c1d50a161f5c41c82ab1776223c5218b4483ab31a41c282a3183e223a0e9c065112106860f28dbc821b28dc08685b083230004250418580520f7a066c0cd04b105f603283c682e3))) (q (ReplayFast.packedGroup 6 0x33a012c0d501b2068427384e3091207c44e889ff140e25bc4a7807f01f63782011c0d90a06139c27185010a0a23a447288ef072e20dc07540218016001401081a11336268c46b899f168615945a58083160e0e5c4d58337134a0b640f889b28043002c00284e709c6008c49d8837034224d4465802512762c1c0108337127e11dc2c8818b029a094a011c00b000a07940d085030a02141c01c89d111ca27fc5a1856516a202140038b07072e281c19b80e10046145c024408589ce138c23784890e8207ac4dd403989ce138c41b800b000a079428185010a0e001c5838021066e0384152802388ee11c44758a1512ea0e545e1808c804314040f88001009211d451e8397143d002e002800b0a02140c2838c1d000d002e0f281a109ce138c0cd84890016034c06d802111ba24d44b4899b00fa04940f889d08043079410483370336002c06d80d309ce138c244802111de07c446888d71196068427184eb0a561404282826511ca0b4c6f4824f05260f043e2402183ca082419b819b0016036c06984e709c6122425e846f02b601fc5a185650ad615b45a8851b0b6e00840dc80850142073c01186210a6614ac28085050a0e00e2011c97b0046242c07e895a814301fc4cb8933024a07c44dd408583721d040fd8965057e07c44cf4039887a08f4066402180fe036c06980390a0614042828507003209cc0c1823f028603e401089ab126225946e4842d019a019451a80a48017139c271848908de06844648919124224542d2856516a21d040f58916800b07940d085330a5614c40028db911ea2794014800b02e2168c2b28085034227940698943033626c406d898100fe04945068119007e24ac51981f106da2912042c1a113ca034c4a1819b136201fc0928a0d0107139c27188368017001447a81a113ca01fc6dc8029066e28ec0f2815b0a06141c1cb872f0aca159c5a88b41010600740cd8b8d136211bc0c58021001615a40514083800a23d46dc80290342279403f833714761cbc2b5851d0ace13dc1cb81e501062e3416b82ff06a60df4216817c8107068419b8a3b1b72025c47a89e500fe0cbc04180a1010a250c07283b1100a28fa042c0d503c62602041c0831c6500160f285330a5614c447a833b01be05c400280d9128500165148005033626c2002c1a113ca01fc66185650b0a02140028595148a07c4506420989ce138c69f41e5841223844f7834d13f60ccc4f881e508e607bc4fe41e593de0ccc4f881a1139a140c28281e508260b844f982dd0b1e15bc5a141e58342273403f89ef06be07942d589f2869b06840d3418b8316168a120c5011c05082610481a10a66140c29585010a0a14c428389cd11c227f401481a713f6053c26785a50e3215940dc8b4b04820b6416f89f1066e27d41cb834180ca2272104c1a11c0d07964f78365120502fe0148027131101de03b80be83c703ec4af41df898220ba0d0c06504120dec10384e709c613ac28081e303ca07840ef81a11c062dcc0e58b9714210826103834100ca0824280834d082e22f21a6c5010a060804283841704c2214c45b873900a2272c0b087f105462e6c157434180ca081c28084eb08520cd40f18a090ab22e5a19ac27313ed0c9614e8b96863b1dd411e431b854e0c92064c2ab01920b045d48081083e09aa0a4c405029106d62208bc30c360ed45d44051977601420b7c1b502de370a189c2170472263404b815b149e01245d88cb90a6a12d46a442e39ace3814171804883a7085c0e989dc861f1054184c13108690036222800c848b0efc149415d803a0572063c245018d0bf641481610ec500de1d78a7a803f113466c84b70302007c01b83a885d70dec21442b98366326a157c38504c105ae5dc8ba906e60aac10a82c1058615a45868081023a05aa152c06500910a4e149883f00ca21042608e0b195a02b2149c2a5052632f441e42a586f6105c05642959b5e03c2149cd4100ca2102143c2fd02de0c4a13bc4070682090a13ac003095e1e2c0bd815b0642006c4c68569102a1f7c15c8d1c80a30144175410d80a20432135c0510ae106de0288562832f01442dc417f80a22d7a0b5c0510abd0596028846c82af01442a9401180a2004204ac05108d50246028855a80eb112c281850d012a01d41d58529032a33045cf832f02d501d62258c490a1a025403a83090636309c4da844b0a060cd4048816a812b112c281850d19722ec413583090a522fbc642833501222d940cb8db302c9024604a809081e703ec079414985fa0c3c1d24145800626343ca4135899a044e2378001093d041e26086e6811f025c09a40579ace012202ac77f0d2a017437b405382ea0a92028c065000601540ab8145020e023c124863307da130c0288c2f0c55014602a800302ae041c1e9805700a60144670894480ab015c0a4805502fe171c2fd405580a20154332817f0006044c0db83c304c106de083828902fe015c13a8661036e023c5ed8b210d1202b41de84ef073e146432e42758b8e015a0dbc66110ee184a0bfce0b020d015e08980570bc605142f281490bbe041c43b817e80af044c00185e1028a17940a485df036e15a40fb85f100ae01540ad81610bda305468a41b7822605241f785de82ff24dc2f841578226051402980510bca055c301414982fe06dc0a483c6836f041c2a2814900a6) (q (ReplayFast.packedGroup 6 0xc7c455809f0b4e12dc18188888017001400588b1114e008402480278e6605cc40e4025800628b43ca4021801622c43998005180e20740018795004228b44554021852a2072005c733099a000c3ca8005001622ac0048049149e363440e400b82c2252c4c680490cf62072002c003000a01943ca87e9004222ac39d800500ca002c26083890b4d008e001879518f21cca010c00500ca008c43780210e66000c3ca87e9042a1b54142815104462222011c065000a008439986d500061e5414187e9042a26a4178802311120f441fb823501cd008e04f823b02b602da010c2830095002e002800b00ca22c2005c0650042002c00288ab1aca001440b40218016001403288b1000a1fa436a81091112027c10a8c470475002e001800500ca1e52002c64907b209ec45f800304c21b3c3f08c330159000600282eb00010016010800b000213340d0852b0a62001419c84d90046278450c85a50ada16dc070897d146e07c45044023866e036406f80e1004601fc0128b430ad6009c49f892312ea03cc4aa40279686242403f803f06de0c8c1db8931125e047447381e7126500960128a28804706844eb83b712690016000800506f61404295802306ee008400581a10a661394298833b050609cc0328027069e33e44f08a25147e2824517807f172e0da42ae825f03ce26b2013c00109d2138c1bb84e709d6071c0614025876e250a011c02300010016000800500470684298852b1b11001600283330002002c011802512760ec45034025800a00040d085310a561364199800b004a24f44ea807f024a07bc4d140258002002c1998023024e0ddc1bd803f0342140c28085050052009451d89e500ee031c03f82f70e5e02b42b2841902ad0096000800b0666001401181a1004a24d41d889de804b002c01480010666008c09384e906ee0dec26685330a061414283807f0b4a2ac40bf856d03720dac28f813502ba24ac4c583e108b60412011c50506f60ddc26681a10a0614044f08a39143201dc01481ff00ca01cc19a8abd0149001600081a10a6214ac26c83330042002c26681f1000a278450c8a090b4a15b42db8a3701aa25f2002c001099a002c010837b034214c429584d9000a008c06a896e80470004266800b00420dec0d085310a56136400280230042009406a8980804b002c00081a10042009406a8968804b00a4093807f0b4a05fc2b6836b0a3e04d406a892b12ed008e19980d512e5001619981a100fa00144ea81f1009e27fc59b856c800b068400289df0b4a07c42b68b37140d00160d085050a0e10bc0c28925015a09842b5809f0a3600140698919057e07c448f40218016000426681a10a5614c44e689f7004225b40118025066627bc26c81850ada07c42db8a3713d900964fa89f7075e27c2011c1a1139a00fc266852b0a620cdc26c89f106de07c408689ec8043000401080d713ea27dc299852b0a620dec1bb80d105be0ebc4f8833313de0e5c63d811e804327dc49c83b1076e27d419b89f0801723c400588cb00420ec4477402191e2002c4658337076e23aa005c8e111e214cc295850501b2035406988ef11a210f4464842f015a0ebc1cb88eb066623a2002c11d026d000600281a10016009c01088dd0072068c28185010002230c26781ef11ed0086012800b004e0cec00280210342008c4ef898713aa116c026856d0a3e068c01d81a1130e116c28185010a0a14c4495833100ee276c00b837500f223fc0f381d700dd00ee237803a804700140d081a3000a009c010807f00161cbc2b6851f004a008c23784830226133c4c98a1f08b600ee000849c8047008c00280270042002c28185010a0e001c58380010076133c461871902c2018a01dc00b000a14042818b070a0e001c01180270076018e1388988807b124c1c6403b801614042818b070a0e001c0118027007600f40f78a1e807b0e5c5ba403b800a009c010807f0e5e15942d4814703ce07bc4e44023800a009c010807f00161cbc2b685b7004a263c011803d099e00ea01ec1fd03ce270a01dc1ef1479009e002800b0666008c27384e303de121c013403991aa116c4744025804607bc0118005034214c472f800500160cdc01184e309ce121c0d085030a0200040f38024804f140428181a10a62079c0eb8001004b392412089e9132606ec4e44023800a008a005c005001606840f681a28017002c00281a10326068a005c00b099600140d088f513ca26445068a3f148a01fc013812706e605fa011c1a10345002e20880050342002c0108a1d11ea27944c88a0d00fe008c21c837d06a61cbc2b28567121215442b984f700c6243c6be8a3305b60bfc0128337145200f41a28121162d00960d085330a5614c451d839702e2042c0a080db059d008e0d089e511ea00144c8807f001600844c0872f0ada16dc0d181a113ca283408b81e7138d008605f88e900622352005c333000a068447a89e513222834514807f004e002c21c837d0e5e0d4c1b28567121e15cc031400b91ea009c0d089e50a66140c29585050a62260408d800b06d228cc1b182e106be243c01d848502e1002e47a81a113ca01fc0bf4005800a0ccc0f2819b0a02138c273848d00ca01242658a2b1bc50016002800103ca09cc141800b054613ac2808324801707940cd800b000a079401080d9004600941398b8d0036) (ReplayFast.packedGroup 6 0x2f1c178815b0fee0ef41398dcf0596040206ac9a910f5034e00187a30166029c1c583fd079a097451a87f704e608f40ad8e410455026651a82390fee084c04c89a7009102c605180b10166029c51a87f70177056416140a78102029a059c2bd010222dc0598a30816320a404086e300060ad43d140818142216405880811052034c15180ba81a714fc2088b3b067a22140d58003080606b461b408181422164153853f0842107c0508859054e10b407c866905860b04040826a8163028442c88b7017e2db2050c0030142034401680b10fee09bc09c88290f46085c39f89dd05460d9a058c0d1014200b441487a3042e2cbc39f40a18142031c05888b68143152c05040d1840e39b2063c54d027a0d0a061c859118e2164001873f0f462bec0e98828817f0af415187b301770aac5cd87f681732dd441440b19a26230a053c6e3012e027c5b08896814312cc05040a380061e8a047c2270a4a0a1c4da40638972101c031406d811e2dd2000c00100d90286000815481330004174408d800203ba042c001110d020e0008bb280ff000457a40798002354a039c0011aa101a600088e280cf000463e406380022e3a02cc0010a6d00ae01583cf171613c4147828900570dd450980590d5e0014015831108160f4471f80bb0592025c1bf8063096a12e4032806900ce01cc11e825908b22f0a039c22904b2085411040698f461b8c4148d050e7d018e1ba8311142638fc05c806304a20cf420583d105920dfc357800506920f9a033c2610d2a291c3b1406388160c4410f830b07a20b241bf837500b21abc015834906ee019400283ad088613841f485a70a7e0a340ef405986ea01943578cf907a238fc05c81b118be3472023c83104c100ae2058311005609cc1e88d110c2238fc05c80a90f3e0b240d88351184e063427c8b33039a38cc0cf402b8d5e00ac1ba80b1096a12c401d80b1005638fc04b8003097212c4023804d987a0012023c31d060900ee67c872c80531004002402596f606ec148400b850629f2002c00b17ea00140148843195a002c70d800509822122002c003000a00ec012874a8077000c002803b1a861e4a01dc00b02f2002c00280031c12300c02340058076002c0e0800b000a386c3f34005800a1f84005804d0fca092466e87d4809b001460987e0800b002c144800507b2197c70483fb08221f9c55787e48077300c014800b1c36014445140299c16002a013c2a7073100960e0800b80ca0094455803b004e116c0ad8029009a22c4259820d03ba0164005835d10dd009e01288ab001621bc0028027004a2e1c455404d9a6200ec01288ab00060134425879500a21fa402bc15b1b9e00f2026c03b02b6010c014403b804a22ac22180030f2a002c4378005047a2f44230809711120bc41e88e628053000c3ca800b10de009445580050e66058411b84dd08c2009e17882f71a222222012c003004a009c15c88b105c6212c0128027057222c43ca802900a21fa2014c025004e363402b4027804a009c17c88b0804f00946b38049103a0b8c59c884a804b001439980251162009c40e800306261e52013c027004a17044584027800a0a8c013802d11fa0012013c025116213043998cd3109500960008005095e354c3998005103a009c02480f102b62cc43f4898d170a1e52005c0050076207400588ab00be314439981730091002e01d881d000a01343f4800b1096009439980a70051002e01d881d009a1fa400588b1000a018c598873280c7083c04c8d70809b000400588b109620014207804d0a9614dc031873300d2083c5a6829e80c70004002840f009a002c458854b096214dc01d881d035e28b43ca825b04ce26e2026c03b103a212c1538005004a1ccc1968028804b00ec012881c8077001400588b10bb6008e25880690409002e00280231156017c25a806700760c3468d8733103a002c5d8815b028900ee2608005004622ac02f8733007610fc27d85591492207201dc02317da22aa011c0030f2a008c399828519ea008c2ed80048047008c0018795007a001403484b9007607640ed81f3041606740ad884b131a15a4160881d19de1fa201dc1ab1581008e002816d004500a600187948017293c024400580ca002c014803b009a1fa44588051000901360058065000a1b5401d8029056a207411388b10b82363415183f10091002e705800a8077000c00580651c161e52014c37b00150016002800b00ca382c425400b8016386c0144039836a05aa014c00500520194425402980520194452402980ca1b5467c83088017002c0148039103600144248c0f0da500e6689802980060984002800b01ea210c15a86ce801700a400588a3000a210c001805104c100a6014800b00720014001803b193e1d9a01dc005042a327c4248c17052609246098846801700a400580050f7a1f843f38c91162a1bf4151824d0356348c3f28d6715821f8a01cc0050052002c03287e91096327c452402980161a7c001868d000a1ad402886d28017089c14e8cf30015008611388651629002e05881c111610016010800b01620012010cadd0009002e010838900150086005800500061e5436a8021103a229468988b10966152c1378def0546315c444842519f215d44fc81ab0afe05da010c00b000a0acc00187950daa229c4588227039606ac29284c1168e)))) (q (q (ReplayFast.packedGroup 6 0x1a61ff800480cf0ff4002404d9c360612000c04d060a01a4026830501e612cc0e78005000201341828d6500ce131c07d82a7037204f41308c0d058204cc0968090839f01340e9830480cf01341828d6501f601a46ad80f2809b1334051804d00ce03c452081cf01e5019e26680a30b8213540f98067007613340518b47009a07640e780f303560a9c0f280fb0a5a24440f18c9283cb0a8c153829f01f5076626680a306ea07620f1c0c703b332b413041cf899a028c0e783ff071632b413083c912c609741838b2b1a39073e033803b088603bc1c081cb89c205a610981c880cf05a41828d6700cd05a603481ca80cf072c03382a502322f2c0028175096e1554691833d03560c8412b81688397073c29180f303b20dec1fe824303960c120ecc1d903bf03bc0eeccdd04c107660ec826103ba3594689830483bb09840798c3901f5076e25b815304a907660e780670405075e1308c0f0161073e00280f3039e074e6b2837b01f6347c13041cf860a344c13080f30712072e07d8b390315019e0e580a3039e019c617800481bb269c152406784ee03ec18284b71a8603c429e853b054e104407980dd1b1a0a940338cda839f072c0e6c3051a2609820e5c05f016235941bd806901f6098460780f282d703cc59880f102d607340e541c3968e070c2be803b02b6397415241cd81e6356c07d816b001206b20e5c0a30afa0a92060c17d0127050c29d4069857200ec2218093035601a40028a1706ee0462034cd6500d20ae401d809303562d1c05880fb0966000413081310181024e04d824c80d3026c0e58093000a359407d8525096601a413081cd188203c20e6c09b1735072e04d82b90076110c19e831905de0b9c2aa829d054a13cc14b848682f305e403282608393340c6c541c182320434085811702f60a02064c2ab01920b0a0ddc0030231019e1c88066836b0c6c05c41b181fa04c40704037806e06d40d88a7e836b11cc1ad4037806e29fc1d88ad883630d541d8847515ad05962c38164835b2d1c01d41a3842e085406941a198e6047a0b7c11902c2046a04dc09b06f60a8c00181490a7d026e0f484b3192e0a8c04d89e30549026e6b282a306f60ddc0ad82b902de07a40d0825718f6026a0cfc22f054105be01d816f17a2067a0d0c37b05460d2429f419f815a0a4c58a80a482df05ec1618116829310447268348815f052401d837708860f44057816e82e705ec518810c82df0d240b98005070e022c5e1816f023d06765b680f4833700e408f4193987203ca08ac11701f6049c09a841716ea025c08a416f870e2bcc60c810c8293054c5644035896e0f3401a814904ba05ba0c6cc510075062e6b382a48313089c39b406580ca36d201dc0650075061e03281de830b019413a417f80ca0bf2074c06501d10156032805482fb0194662410780ca041a0bdc065076505e603283b882ef019414d417380ca2e4a0b8c06504f905b6032838e80c30194030416b80ca32720aec0650ee90566032827e82af019461040ed80ca03b20aac06503110276032809c829b01945fd414b80ca380a0a2c0651bcd050e0328be4827b0194303413780ca19c209ac0651011049e0328852824b019442f412180ca21a208fc0650fa5046e0328720823301943bf411780ca20d2089c06511010436032887482170194361410580ca1b72080c0650dcd03f6032868481f701943b840f380ca1d8a078c0650ea903be032878a81d701943ef40e780ca1caa072c0650e89038e032873881c3019438a40df80ca22f206dc0650fe10366032880a81af019438440d580ca20ba069c0650f6d034603288148187019431240bf80ca1c1a05ec0650d7902e603286b08167019437b40b180ca1a52054c0650d51029603286cc801714f4151800a802b019400182110146082c053801500760584052809d0506259c6088106814f01942608744802b0194108809d002a380c225800305f6028a052c0650422027400180a31c06029422582fb002b01941088e030006028c1058097013e041c09c80a702f60052053cbb1197214d425a80bc814b0194001820b0422028c04e8e03014a025c04f8107050609a400940a580ca00ec1058bc701d2058414182690476085405240a389820c12050cd6b000902661c5800480c709b4031401382720a0c07180150026033a040c941000901de1f0800480c70acc53e404992b2001201dc04900c6029c01d882901861fdc52680a700c6216405082f480c71b8c0518063112e027c01d80b880c71b8c01d882900c62e5400240638dc6018c39f8049079a25c451082f106be0352031c049014e0e2442c4049807620a445b8d131186105c05180a710b2018c3fb8cbd131a0724024406380763884414403b80c6029c42c803b0dc60344016403b8076000c3d1809905ea001444b838715e630c443d837500ed00ee04c8005070e0bd40538859010200ec579848f10f502062158be280c7000c0408525014e216400282f5070e018c45b80a90076123c03b8b6d1afe251a054c00505ea052a031c0a710b2018c3bb40a7817e029c17a853e8133000c040c0810dc61e8c0588099112e027c0c3409987a20ffc1c587a30a46251412e809701520262058c0a710b2153409f865b014e06fc42c40a781021b8c05980b10252000c3d180a701a6225c6418c11146a) (q (ReplayFast.packedGroup 6 0xc07d82f102760014019813502d2263209dc003009a0a4c0a2866f02670dec093404d85e2000c09d80050066062c06880ef004e039c0688133095e01341d4418b8316000c1bd81dc831704ec0028033031612cc1bb819f017712cc17882f700762ef41d482a51b5e050c51180ba833f0c6c06c418b82763374002803303160dec1c2418b99ba0bc40ad84a300760bdc0b0811b06f2038a0b4c15b02c2128c01d413b827605a41bd82f119ba000c130810501c62de4608803b02b6128a0b4c0a516060dec056413b800600d4000813b01a20ad4052413b806a000c000813b029a0556042866e829b000c0138000827700d4001800109660c6c06ec37b01e901c603880f480671494019806f0a5a2c0205dc2eb1592028471840af80a6008204dc98d010a08f2047c4d109aa116c131835c811b026403483d105920c1c02f400d8682394463f8b0b00760bc465c800d054901e6032823a80e304c405c40538cf62b746b2899d029606ac02981ac80c30e4c0308c6080bf0d2c09e4035800600d401d802100be01e4000808d0136023c5cd8070811f008c0478cdd0149023e0008417011e0c24122408f886635cc149408d8042017c03c8003015d01e6033808c80bf008404d8035007616745cd824d000206ac1bb805e804300842608079006a00ec2218b3d0a760cf420881c902d213f4638807680f301e4001808e80f3008401a803b0886089c0e44021806a00ec0118101024a0374001800100f2055c1a0802116fa037c1ba815480f300ac08980bb079210145e5807881770494011814d0175037601a803b024a0e4c01c82a8806b01ec01a80dd1b1a062a06ec2310572023e0cf81a0806b0ae41188035044e023c06e4035833e008c29281a1027601a404c8adb006a153a0d0c34101d70a4c6a180ea833f008c000819f013e28d411c81690725067e0c48100833702a4075819b06ee047a0cdc0bf10d6308a0c8c31f035633cc4c241898152014405e416989ba05a20c0c1ab063d048e001812282cf025c72b4133945a00ea096c4110a760dec05140ed817203445ff80f4810b02e404f80d0800b102420680850a6a001409680f501da10c2096c409010a04b429f82a7024e0efc218412d881a021429a800501a228041494085883604b2002c0050a4a008c0168085006604cc09dc13b187a310c1c9413b987a0492099c189000901be011806f0059048e4188304823b03c415580fa82230f7421e406f80b201ba003c305054a001c091406f8812008c088855909fa04f41a5801700de2812088cbcb037601cc011803b07422f2c0b0811105160482088c02305c9043e00180fa80e701cc011807f06f630f4072407380e6020e6a382a480f3026409e8cd10bdd01ce011805900fe000c059840900e6112c0b382b71a66039c04b82fa80e7001402c807f00460dec25d40598046176a019c02300f10016643807f025a001409e84fd053a0a840f382a309e201cc6d9811c800b01fc292812d00b2008c693800508760444019808305423464099806e81072fc409981e91a3901fe011802c80bf110c2df833f0341013e08181171772047a011c0231a4e1a5c011804f004604ec0118409021e025c03f838700be00ec221808304261382041c05f0076110c011852501060a840d58003000206042548b7d013906065608154823b052c29e407f9ac604740278023804601fc0968181053a13f42148004830301fc08ec11d0532156208ec12d054213f427984fb027a0cf463d81f10aaa07b424882a480ff008c02f803b00fe359404d859d1736000408e833f0336045a08ec44319cd01fe0118c3d01be044c19f805f0076110c6748c7080f7000c000402380fe008c6ea81390a9d017e292805f0572075403d818103b6359c152814b088a343c224811c8303359c03d82b900be0a940a58a23088a12a40d58315023b048429e8383054632ec270407d8356359c152814b0af901ee15c81d50a4a04b403d8adb0a9e10ec01981b3033e0a8446f84fd045a04f468081d080f704b403d80a1000a13e4176807c816b12ac19e812d1a4e04f203ec4b7074e060430283a280f704b40c24071824e00e406d404f82763752025c0b51cad00fe13684cb159a0af422b82a5088a012c52c803f027201c453584a90aee15b42db851f00f613540c8403f84da296401f82a5088a092c54e807d009e159448484a916a2119423f853b06de047447341c582b6000c5be82f1197200ec17b816e80ab0154059416b96ae05ac005ce6d002a002a0b5cbe3012e08cc6b041038982044a03bc06900ed03fe015837c80b7046463c811a80ab028c0b54029800202cc0148305139600040598029060a07dc02d8055038a06ac15182a7055603cc4c280f080530dec014405b800202cc02d83050146334a02dc379005302c4130813103ae03cc07f81d30206025c0ec82a9005210544a3896107d20ef410e80ee80530984014805b00ee073c21b41d984c202c40008c910165074e0588261000202cc2e2811881ff075c07980b104c204c400080b303a60764024802901de0614002837f09fa073c02d839b060a03fc16289a10cc90766130830f0161074e05882610262074c02480cd84c2033461541d382322bdc13041cf81320332002c3f5000906161f98004827b0f940024133868e0012096c4030009) (ReplayFast.packedGroup 6 0x29c2e08027800a044c5e5802380d20264091401f98c62db404c8046802736ec0af8163009e086c0cb4011800a0044009840501320f341648c530279004e0028011080a15341e6813f0221004600a837d000a00ac00982111b2200140118027000621441088011029200ec0218261021a04140b0805d003e14ea021c54b0a7e0a8c6bd82d2803f374c651401190a2000c013803b0046010c0088161003e034c67580a8803f008c598817d003d010e086811f1c42036201fc11902de2542013c00519fa004a012c06901321dba011cd650012007e123853e80270a94009801f1aca008c012801f02120012012c0030026007c152803b000a131429d818f029205f2011cd3d01c500860a88004803f00540a58005185e023200ac02b0009004e00283cd00d5004613080f11c4203ca006c09900ed002e034809900bd002620b80e2800b001400580030012018c0df40098012077a005c00900060034266805500f600260058011001200540764011800a004402980090016004c05681051866036a008c01f00120044071401f8012002c006801f1a26041200fc01f0042056c0b0803b0046320c1788cb90105008e004802300190086004800d0042008e68980ac8043002c60880090275007e00a800901ea03440058154801300141c48005003e018c118800502d6007c11e815b002a003426680d702fe375c004814b007d007e0df8004802b085c0098239001600140b580648027344c0064011801608c4073816d0cdd002e00580230022001406380f504160a0c09c8bab059900466d7800b000a082c141813904f206f2005c005001600440ad800d000a0a0c0d481f3002a1352008c011046201fc00680050506004c03a82af18260a92008c011001a00ec4a582a500de001439a801383462d6c0094011800a39bc01d816101ce3374071400d801a0a0c002400d801a0044010801f02b6026a006c00d000a00446b28021003e056c4538db712ae066c151821516da01e2010c00510a2003200fc005001a000c47681291b6e0332008c00d0db20012006c341001a337406f400d86ea044c1a0800d00762f44008800302b900460898341001a00ec5e8815b00860012006c0050006003403e8e04801b0c141a0800501ca00441528009001a0e4c0ad8b31042a08ec03080d502d601fa008c0e5088a37dc0d581af01aa26745d28392801b0d040028cb905e20e04585839d02d63942002c025001a0aa40088005004a00340ab8b7500420352008c025000a00341a081010552055c1188c83146a2f1c0088c1105e20e4c1de803b02b609cc65c814b09960b2c5394011804a003400280e502022de41a0400d800a003400f8011022e000c07d8145004e2dd409a4027800a03ec0a284c1032219bc1ba817880230094002801f004e00440268003014501360268005054e15042088031800600a2008c0330982027c11e853d054e030c60b8c830436366418f84dd0062129c16d80f7002216342d789bd0bba0f8c29d404f83f204bc16340339b8e02e2013c025000a008401380fd020e334a013c003003e009400680270206013c08c809f0321009e00f802700760e0422181ca804f000c002801f1bae056c1ba8c11004d007e0068121004a027400f80210526039c0fb80eb0a7a070c15181ab13090036012800d0526027400f802119a6039a00fc0d100060a4c00280a5056a03ba006c0050982003400f80c30172000c0798c17010a3044641821b04320c7c01882f3012a13542d68146803f170400f84c11772000c0028033005204b4013403385460014012802119a6056405f81811309007e2608353179632b429d812708220f5c03381c7030900360028dc7017a315c0874005800601b402c807300a200140068119044a0362006c08f003e00ec00684c100662f4402b84d0811f01b402c8073000a03bc11280d0803f0034036805900e6014400f8dc701b1007e6e3807301ae05d400f406d80b201cc028800d01c2045c09a800301f626340ad84c100da007e25b84c11b3a0ea400f82f10a76341c050406d81f6263407c808f007501660068059016a01640288117001a001409a84c1035e2bc4255853b067a10440c2405999960032028c00300a20164036800080b301440068059015e02ec221818c8177014400684c1149102be52782a480b301640128171014f029c29e405180b2034466e837501e9003601282a9004a04941a0803300a203540bb80af02262dd44c6815b02ce0032057c0d5042e0cb4148898d1a960392028c0af00fe089c02c8167134e08f40e282a4806703e4012803300a201fc21680bb026e04941c98215019102ee02880730982334c05ac4c100b2045c5e5853d19ca02d2028c0ab004a01442e0812480a30144019800504490146019802501aa04d402880d2809b000c0794033821e009400183051a8603c2012c00301760dec0128261004e00140198192804f098405881310199009605d837b029a009c0268217131a03a401280e681d3263410b8b0b004a03a20a6c37b02d20014019814d01a105a605d837b009a05a40568b03014905a6641813b99ba0412013c37b006a009c09d814d99ba03d209dc14d0175009e01a80bb004e0342050c411014102ee149804d07020dec61d8126809b000c026813b01c200d407d829306ee02ec08b413b809a))) (q (ReplayFast.packedGroup 5 0x8f41dd80870049001e0018013003e106c00a80070116046a003c01f0076106c004838707d200041dd808915ca008c15682ab000e0094014837b084500960208161176a254411b802f05b608640b280ca8047318c00f4013803e318c0088035003e2f2c009401f800a005404640138012005415380d8800f0054004803b000e008a004c011001200d409a800301f6004c01280bc802700140258011000a0054004803500060452004c03b00220384004806f026a000c51680fa8013000c01d8011002a045c00980e101f600ec0b08005080a004405e8015022e328c0d58831000a13f404c8c630d920022009c011017a03840878011024e32b402e8359094a3292004c011017a2e5409a4001800a00ac008801f0026002403780010462001408a82d10009004e004806f000a009c00980c10062104420d800d0132314c4b14031801201bc01380130125009e004806f002202ac0ce801f8012012c0024013801201bc193801301ea007c6564013800a31241e486de8003004c00180010165004e0018009037200141728012803f06543ae4013801201bc079801101f60a9c002803b081a007a004c0030012004401a8001002602f409a8025842e00440028239172a025c0348099074a00941de896b024d004e0048001002612cc0088035036a002400082b50012004c00880350372009c65680dc804f133401382ad0a720dc4018812f086a0372018c4cd008a0244163837b00e1009e02282c1058614f4095812f06e20242009c011001200d401d80270006000401882b501aa00e40698013030e14f2009c03b05460ab40098195064e295c1f84031802200d40198100804f004401a8005017a049409a8b951a260264093807b004b390c0024009802a00ec00880050062002401f8007017a049408b800301f631e40b080251c02133c617400780060044151803b000e040405882a718f2062405c8cd50079001e01d80070562009a003c2a700220a8c08e80f319aa001a01fc011001200c4151803b01c205c407280fd055a0aac05f800301663354009c045054a00f419583290025002601f801106f6002407181b1086900fe00a803b000a00fc0858003016205845e58024807f005401d8043008e000c01f4047802a00c40088117055a011c1bd817a808f00ec0088005022e0b1c0fa800300b604640b781b7185e0092021c9a905e20c9c00283d1067500c60218047002200c45b68132806300ec0028c630a7e01a404c8411106200c2023c011000a038407e82c3162a04a429f80e3082239aa021c0150085008e002804718c6008a023c011000a272c6318069013220c408740438076) (q (ReplayFast.packedGroup 4 0x41be800506760d94008852d1b8a001c0cc8e58800f08040d340058042007c002800d005a001a002c023001613cc14e8021003e009400a8003003207842148005001e0cc400e81a4800b000c00280ce803300840128003035200640678003004a37d40c1814f034d0096000800b003e13bc6ec837c8047005400084ca801f00340078023006e2ab2003c007028100062b080008047001c1804021963e000200fc427000100561fd800080270f6c000401195fa0002006c0070575002e147800080130a24000400797ea0002002c019016d0006000800507f2000c0008011000e00240108116801300140008353001a054c004800a801b001c0088125000a30fc5e584110091001e000800d000a001c04c82d4801b001c00a800d001700140008d75089a002a006c1cd001a0a94002800700020c5c6e58cff01010036003800508de052c22284a7067a1884006400986f600440b9841b185e004c0114007803e001c20d814b0a75001e003800106f601fc00a8009003e00440028023021a07040858c35012e0ef45d640239a1e0a9200fc015083630bc009c001000a022c67e810280132f2c08d4007800200146ef841b0a76061c67e81428003007c20d838700060044009800700de0024000803b18c6377c1f383e905560ab40b880f302fe) (ReplayFast.packedGroup 1 0x12004c010857b003e000407f80210002005400f80050006001c4958333171a0df400d80170b3603147324007803e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok22808 : (runProg 6 (evenMask 217) (s22808,get4 s22808 0) p22808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2960 := (m.upC 56 1 [60, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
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
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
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
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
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
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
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
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h43 h46 h53 h54 h58 h61 h63 h64 h76 h77 h84 h87 h94 h100 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u87 (R u71 Z321 71) 87)
  have u69 := (R u87 (R u71 Z325 71) 87)
  have u67 := (R u87 (R u71 Z328 71) 87)
  have u79 := (R u87 (R u71 Z330 71) 87)
  have u103 := (R u87 (R u71 Z332 71) 87)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u23 := (R u87 Z1129 87)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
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
  have u191 := (R Z3882 u208 208)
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
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s22808 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z5513,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 (R u84 Z1209 84) 87),Z6572,(R u87 (R u84 Z1209 84) 87),(R u87 (R u84 Z1209 84) 87)⟩,(R u126 Z2382 126),Z4259⟩,⟨⟨(R u7 Z342 7),Z5750,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u76 Z1436 76),Z7277,(R u76 Z1436 76),(R u76 Z1436 76)⟩,Z2655,Z4931⟩,⟨⟨Z663,Z6060,Z663,Z663⟩,(R Z1735 u36 36),(R u126 (R u121 Z2992 121) 126),Z5216⟩,⟨⟨Z909,(R Z6342 u116 116),Z909,Z909⟩,(R u57 (R u43 Z2086 43) 57),Z3390,Z5374⟩⟩,⟨⟨⟨Z35,Z5569,Z35,Z35⟩,⟨(R u121 Z1268 121),Z6628,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u63 (R u43 Z2420 43) 63),Z4403⟩,⟨⟨(R Z462 u12 12),Z5818,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1498 u77 77) u94 94),(R Z7530 u28 28),(R (R Z1498 u77 77) u94 94),(R (R Z1498 u77 77) u94 94)⟩,(R (R Z2692 u20 20) u36 36),Z4959⟩,⟨⟨(R u7 Z719 7),Z6138,(R u7 Z719 7),(R u7 Z719 7)⟩,Z1757,(R Z3123 u116 116),Z5266⟩,⟨⟨(R (R u84 Z1018 84) u116 116),Z6416,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,Z2164,Z3501,Z5405⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5615,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1336 u94 94),(R Z6704 u116 116),(R Z1336 u94 94),(R Z1336 u94 94)⟩,(R u57 Z2509 57),Z4547⟩,⟨⟨Z485,Z5855,Z485,Z485⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z7731,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,(R u63 (R u53 Z2827 53) 63),Z5007⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z6224,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,(R u53 Z1885 53),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),Z5304⟩,⟨⟨Z1088,Z6472,Z1088,Z1088⟩,(R u43 Z2245 43),Z3645,Z5437⟩⟩,⟨⟨⟨Z269,Z5710,Z269,Z269⟩,⟨Z1391,(R (R Z6922 u28 28) u77 77),Z1391,Z1391⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4663⟩,⟨⟨(R u76 Z591 76),(R (R Z5990 u28 28) u68 68),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1692 65),(R Z7852 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R (R (R (R (R u57 Z2948 57) u58 58) u59 59) u61 61) u185 185),Z5044⟩,⟨⟨Z882,(R (R Z6288 u77 77) u116 116),Z882,Z882⟩,(R u104 Z1954 104),Z3326,Z5337⟩,⟨⟨(R u87 (R u71 Z1161 71) 87),Z6522,(R u87 (R u71 Z1161 71) 87),(R u87 (R u71 Z1161 71) 87)⟩,Z2308,Z4059,Z5481⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z5519,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u87 (R u84 Z1215 84) 87),Z6590,(R u87 (R u84 Z1215 84) 87),(R u87 (R u84 Z1215 84) 87)⟩,(R u126 Z2390 126),Z4307⟩,⟨⟨(R u1 Z398 1),Z5766,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z7333 u28 28) u77 77),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,(R Z2661 u116 116),Z4941⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z6080,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,(R u100 Z1741 100),(R u121 Z3046 121),Z5233⟩,⟨⟨(R (R Z940 u20 20) u23 23),Z6370,(R (R Z940 u20 20) u23 23),(R (R Z940 u20 20) u23 23)⟩,(R u57 Z2100 57),Z3428,Z5379⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5575,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u121 Z1276 121),(R Z6646 u116 116),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R (R (R Z2452 u79 79) u103 103) u107 107) u127 127),Z4431⟩,⟨⟨(R u76 Z470 76),Z5825,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1559,Z7604,Z1559,Z1559⟩,(R (R (R (R u53 Z2741 53) u54 54) u61 61) u181 181),Z4964⟩,⟨⟨Z758,(R Z6164 u116 116),Z758,Z758⟩,(R u43 Z1779 43),(R u126 Z3197 126),Z5274⟩,⟨⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),Z6428,(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,Z2187,Z3517,Z5415⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z5629,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1340 u94 94),(R Z6717 u68 68),(R Z1340 u94 94),(R Z1340 u94 94)⟩,(R u57 (R u53 Z2525 53) 57),Z4571⟩,⟨⟨(R u43 Z512 43),(R Z5958 u68 68),(R u43 Z512 43),(R u43 Z512 43)⟩,⟨Z1638,(R Z7765 u28 28),Z1638,Z1638⟩,(R u87 Z2858 87),Z5016⟩,⟨⟨(R u1 Z821 1),(R Z6244 u77 77),(R u1 Z821 1),(R u1 Z821 1)⟩,(R (R Z1919 u69 69) u103 103),(R u126 Z3304 126),Z5317⟩,⟨⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z6490,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u100 Z2279 100),Z3663,Z5456⟩⟩,⟨⟨⟨Z293,Z5715,Z293,Z293⟩,⟨(R u84 Z1422 84),(R Z6992 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R Z2610 u116 116),Z4685⟩,⟨⟨(R u76 (R Z597 u68 68) 76),(R Z5998 u68 68),(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,(R u65 Z1700 65),(R u121 Z2952 121),Z5193⟩,⟨⟨(R u84 Z892 84),Z6306,(R u84 Z892 84),(R u84 Z892 84)⟩,(R u7 Z1990 7),Z3353,Z5345⟩,⟨⟨(R u87 (R u71 Z1169 71) 87),Z6530,(R u87 (R u71 Z1169 71) 87),(R u87 (R u71 Z1169 71) 87)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4091,Z5486⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5546,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1226 84),Z6598,(R u84 Z1226 84),(R u84 Z1226 84)⟩,Z2401,Z4331⟩,⟨⟨(R u65 Z421 65),Z5772,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R Z7353 u28 28) u77 77),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2665,Z4946⟩,⟨⟨(R (R Z702 u77 77) u94 94),Z6100,(R (R Z702 u77 77) u94 94),(R (R Z702 u77 77) u94 94)⟩,(R u100 Z1749 100),Z3071,Z5241⟩,⟨⟨(R u87 (R u84 Z948 84) 87),(R Z6394 u116 116),(R u87 (R u84 Z948 84) 87),(R u87 (R u84 Z948 84) 87)⟩,(R u121 Z2126 121),Z3469,Z5392⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5600,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1288,Z6664,Z1288,Z1288⟩,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z4451⟩,⟨⟨(R u76 Z477 76),Z5835,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R Z1574 u23 23),Z7631,(R Z1574 u23 23),(R Z1574 u23 23)⟩,(R u126 Z2812 126),Z4977⟩,⟨⟨Z774,Z6182,Z774,Z774⟩,(R (R (R Z1817 u67 67) u103 103) u107 107),(R u126 Z3204 126),Z5289⟩,⟨⟨(R Z1044 u23 23),(R Z6442 u116 116),(R Z1044 u23 23),(R Z1044 u23 23)⟩,(R u43 Z2196 43),Z3545,Z5425⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5635,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R Z6721 u28 28) u68 68),(R (R (R Z1363 u28 28) u59 59) u155 155),(R (R (R Z1363 u28 28) u59 59) u155 155)⟩,(R u121 Z2547 121),Z4627⟩,⟨⟨(R u76 Z573 76),(R Z5970 u68 68),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R Z1655 u94 94),Z7778,(R Z1655 u94 94),(R Z1655 u94 94)⟩,(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),Z5030⟩,⟨⟨(R u65 Z843 65),(R Z6260 u77 77),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R (R Z1923 u69 69) u103 103) u117 117),Z3317,Z5322⟩,⟨⟨Z1114,Z6498,Z1114,Z1114⟩,(R u100 (R u76 Z2283 76) 100),Z3795,Z5461⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z5732,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1427,Z7008,Z1427,Z1427⟩,Z2617,Z4721⟩,⟨⟨Z620,(R Z6018 u68 68),Z620,Z620⟩,Z1712,(R u121 Z2956 121),Z5202⟩,⟨⟨(R u84 Z901 84),Z6316,(R u84 Z901 84),(R u84 Z901 84)⟩,(R u7 Z1996 7),Z3372,Z5350⟩,⟨⟨(R u87 (R u71 Z1175 71) 87),(R Z6542 u28 28),(R u87 (R u71 Z1175 71) 87),(R u87 (R u71 Z1175 71) 87)⟩,Z2326,Z4111,Z5492⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5561,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u57 Z1244 57),Z6618,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u63 Z2409 63),Z4349⟩,⟨⟨Z446,Z5780,Z446,Z446⟩,⟨Z1484,(R Z7380 u77 77),Z1484,Z1484⟩,Z2677,Z4953⟩,⟨⟨(R u7 Z710 7),Z6126,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u100 Z1753 100),(R Z3118 u116 116),Z5261⟩,⟨⟨(R u84 Z997 84),Z6404,(R u84 Z997 84),(R u84 Z997 84)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3489,Z5398⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5610,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z6690,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R u104 Z2489 104),Z4527⟩,⟨⟨(R u76 Z481 76),Z5844,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u87 Z1590 87),Z7653,(R u87 Z1590 87),(R u87 Z1590 87)⟩,(R u126 Z2818 126),Z4985⟩,⟨⟨(R u76 Z796 76),(R Z6194 u28 28),(R u76 Z796 76),(R u76 Z796 76)⟩,(R u104 (R u100 Z1855 100) 104),(R u63 Z3231 63),Z5296⟩,⟨⟨Z1076,(R Z6456 u28 28),Z1076,Z1076⟩,(R (R (R u43 Z2213 43) u59 59) u171 171),Z3611,Z5432⟩⟩,⟨⟨⟨Z247,Z5641,Z247,Z247⟩,⟨Z1385,(R (R Z6847 u28 28) u68 68),Z1385,Z1385⟩,Z2564,Z4643⟩,⟨⟨(R u76 Z582 76),(R Z5980 u68 68),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u1 Z1663 1),Z7829,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R Z2926 u116 116),Z5037⟩,⟨⟨Z859,(R Z6272 u77 77),Z859,Z859⟩,(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),Z3321,Z5330⟩,⟨⟨(R Z1126 u94 94),Z6508,(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R u76 Z2287 76),Z3854,Z5467⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5740,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1431 84),Z7258,(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2626,Z4924⟩,⟨⟨Z652,(R Z6028 u68 68),Z652,Z652⟩,Z1730,(R u121 Z2961 121),Z5208⟩,⟨⟨(R u84 Z905 84),Z6328,(R u84 Z905 84),(R u84 Z905 84)⟩,(R u104 Z2070 104),Z3384,Z5367⟩,⟨⟨Z1202,(R Z6560 u28 28),Z1202,Z1202⟩,(R Z2346 u77 77),Z4225,Z5500⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z5514,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1210 87),Z6576,(R u87 Z1210 87),(R u87 Z1210 87)⟩,(R u126 Z2384 126),Z4263⟩,⟨⟨Z387,Z5761,Z387,Z387⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z7288 u116 116),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,Z2658,Z4934⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z6062 u28 28),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,(R Z1736 u36 36),(R u126 (R u121 Z2996 121) 126),Z5217⟩,⟨⟨Z915,Z6348,Z915,Z915⟩,(R u57 Z2089 57),Z3413,Z5375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5570,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1270 121),Z6632,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2449 u79 79) u103 103) u107 107),Z4411⟩,⟨⟨(R Z464 u12 12),Z5820,(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1553,Z7531,Z1553,Z1553⟩,(R u53 Z2731 53),Z4960⟩,⟨⟨(R u7 Z720 7),Z6142,(R u7 Z720 7),(R u7 Z720 7)⟩,Z1758,(R u126 (R u121 Z3156 121) 126),Z5270⟩,⟨⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),Z6418,(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,Z2183,Z3503,Z5406⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5625,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1337 u94 94),Z6708,(R Z1337 u94 94),(R Z1337 u94 94)⟩,(R u57 (R u53 Z2512 53) 57),Z4559⟩,⟨⟨Z486,Z5860,Z486,Z486⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z7737 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,(R u63 Z2830 63),Z5010⟩,⟨⟨Z811,(R Z6226 u116 116),Z811,Z811⟩,(R u53 Z1888 53),(R u126 Z3301 126),Z5305⟩,⟨⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z6478,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,(R u43 Z2248 43),Z3649,Z5438⟩⟩,⟨⟨⟨Z270,Z5711,Z270,Z270⟩,⟨Z1392,(R Z6923 u77 77),Z1392,Z1392⟩,Z2605,Z4667⟩,⟨⟨(R u76 (R Z593 u68 68) 76),(R (R Z5992 u28 28) u68 68),(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,(R u65 Z1694 65),(R u121 Z2949 121),Z5045⟩,⟨⟨Z884,(R Z6292 u77 77),Z884,Z884⟩,Z1957,Z3328,Z5338⟩,⟨⟨(R u87 (R u71 Z1163 71) 87),Z6524,(R u87 (R u71 Z1163 71) 87),(R u87 (R u71 Z1163 71) 87)⟩,Z2310,Z4063,Z5482⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5540,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z1219 84),Z6592,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u126 Z2391 126),Z4315⟩,⟨⟨(R u1 Z404 1),Z5768,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1447,(R Z7334 u77 77),Z1447,Z1447⟩,(R Z2662 u116 116),Z4942⟩,⟨⟨Z689,Z6086,Z689,Z689⟩,Z1743,(R u121 Z3048 121),Z5237⟩,⟨⟨(R (R Z942 u20 20) u23 23),Z6378,(R (R Z942 u20 20) u23 23),(R (R Z942 u20 20) u23 23)⟩,(R u121 Z2115 121),Z3443,Z5380⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5578,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1277 121),Z6650,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R (R (R Z2453 u79 79) u103 103) u107 107) u127 127),Z4439⟩,⟨⟨Z472,Z5826,Z472,Z472⟩,⟨(R u63 Z1560 63),Z7614,(R u63 Z1560 63),(R u63 Z1560 63)⟩,(R (R (R (R u53 Z2743 53) u54 54) u61 61) u181 181),Z4966⟩,⟨⟨Z761,Z6168,Z761,Z761⟩,(R u43 Z1782 43),(R u126 Z3200 126),Z5275⟩,⟨⟨Z1023,Z6434,Z1023,Z1023⟩,Z2188,Z3519,Z5421⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5630,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1341,(R Z6718 u68 68),Z1341,Z1341⟩,(R u121 Z2535 121),Z4579⟩,⟨⟨(R Z514 u12 12),(R Z5962 u68 68),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1640,(R Z7767 u28 28),Z1640,Z1640⟩,(R (R (R Z2872 u103 103) u117 117) u127 127),Z5018⟩,⟨⟨(R u1 Z823 1),(R Z6248 u77 77),(R u1 Z823 1),(R u1 Z823 1)⟩,(R (R (R Z1920 u69 69) u103 103) u117 117),(R u126 Z3305 126),Z5319⟩,⟨⟨Z1103,Z6492,Z1103,Z1103⟩,Z2280,Z3729,Z5457⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5725,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u76 Z1423 76),(R Z7000 u28 28),(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2611,Z4687⟩,⟨⟨(R u76 (R Z598 u68 68) 76),(R Z6002 u68 68),(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,(R u65 Z1701 65),(R u121 Z2953 121),Z5195⟩,⟨⟨(R u84 Z894 84),Z6308,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u7 Z1992 7),Z3355,Z5346⟩,⟨⟨(R u87 (R u71 Z1171 71) 87),Z6532,(R u87 (R u71 Z1171 71) 87),(R u87 (R u71 Z1171 71) 87)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4095,Z5488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5548,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1235,Z6600,Z1235,Z1235⟩,(R u43 Z2402 43),Z4343⟩,⟨⟨(R u65 Z422 65),Z5774,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z7356 u28 28) u77 77),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,Z2667,Z4949⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R Z6108 u77 77),(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,(R u100 Z1750 100),(R (R (R (R Z3092 u58 58) u59 59) u64 64) u188 188),Z5244⟩,⟨⟨(R u87 (R u84 Z950 84) 87),Z6398,(R u87 (R u84 Z950 84) 87),(R u87 (R u84 Z950 84) 87)⟩,(R u121 Z2128 121),Z3471,Z5394⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5602,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1296,(R Z6666 u116 116),Z1296,Z1296⟩,(R (R (R Z2477 u46 46) u64 64) u176 176),Z4459⟩,⟨⟨(R u76 Z478 76),Z5838,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1580,(R Z7643 u28 28),Z1580,Z1580⟩,(R u126 Z2813 126),Z4981⟩,⟨⟨Z778,Z6186,Z778,Z778⟩,(R u104 (R u100 Z1845 100) 104),(R u126 Z3205 126),Z5290⟩,⟨⟨(R u87 Z1051 87),Z6446,(R u87 Z1051 87),(R u87 Z1051 87)⟩,(R u43 Z2198 43),Z3546,Z5426⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5636,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1364 u28 28) u59 59) u155 155),(R Z6794 u68 68),(R (R (R Z1364 u28 28) u59 59) u155 155),(R (R (R Z1364 u28 28) u59 59) u155 155)⟩,(R u121 Z2548 121),Z4631⟩,⟨⟨(R u76 Z575 76),(R Z5972 u68 68),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R Z1656 u94 94),Z7779,(R Z1656 u94 94),(R Z1656 u94 94)⟩,(R (R (R Z2900 u54 54) u64 64) u184 184),Z5033⟩,⟨⟨(R u65 Z845 65),(R Z6264 u77 77),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1924,Z3318,Z5324⟩,⟨⟨Z1118,Z6500,Z1118,Z1118⟩,(R u76 Z2284 76),Z3799,Z5462⟩⟩,⟨⟨⟨(R Z298 u69 69),Z5735,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z7136 u28 28),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,Z2619,Z4723⟩,⟨⟨Z621,(R Z6020 u68 68),Z621,Z621⟩,Z1717,(R u121 Z2957 121),Z5203⟩,⟨⟨(R u84 Z902 84),Z6318,(R u84 Z902 84),(R u84 Z902 84)⟩,(R u7 Z1997 7),Z3373,Z5363⟩,⟨⟨Z1182,(R Z6546 u28 28),Z1182,Z1182⟩,Z2342,Z4115,Z5494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5563,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u57 Z1245 57),Z6620,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u63 (R u43 Z2413 43) 63),Z4351⟩,⟨⟨Z450,Z5781,Z450,Z450⟩,⟨(R Z1495 u94 94),(R Z7396 u77 77),(R Z1495 u94 94),(R Z1495 u94 94)⟩,(R (R Z2689 u20 20) u36 36),Z4955⟩,⟨⟨(R u7 Z713 7),(R Z6130 u28 28),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u100 Z1754 100),(R Z3119 u116 116),Z5262⟩,⟨⟨(R u84 Z998 84),Z6406,(R u84 Z998 84),(R u84 Z998 84)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3491,Z5400⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5611,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z6694 u116 116),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2490,Z4531⟩,⟨⟨(R u76 Z482 76),Z5845,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1602 u79 79) u127 127),Z7659,(R (R Z1602 u79 79) u127 127),(R (R Z1602 u79 79) u127 127)⟩,(R Z2821 u117 117),Z4986⟩,⟨⟨(R u76 Z797 76),Z6198,(R u76 Z797 76),(R u76 Z797 76)⟩,(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z5298⟩,⟨⟨Z1077,Z6458,Z1077,Z1077⟩,(R (R (R u43 Z2215 43) u59 59) u171 171),Z3613,Z5433⟩⟩,⟨⟨⟨Z265,Z5644,Z265,Z265⟩,⟨Z1388,(R Z6853 u68 68),Z1388,Z1388⟩,Z2576,Z4649⟩,⟨⟨(R u76 Z584 76),(R Z5984 u68 68),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u1 Z1666 1),(R Z7830 u116 116),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u57 Z2945 57),Z5039⟩,⟨⟨Z864,(R Z6278 u77 77),Z864,Z864⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3322,Z5333⟩,⟨⟨(R Z1127 u94 94),Z6510,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u100 (R u76 Z2288 76) 100),Z3866,Z5468⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5741,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u76 Z1432 76),Z7261,(R u76 Z1432 76),(R u76 Z1432 76)⟩,Z2629,Z4926⟩,⟨⟨Z653,Z6052,Z653,Z653⟩,Z1731,(R u121 Z2962 121),Z5212⟩,⟨⟨(R u84 Z906 84),Z6334,(R u84 Z906 84),(R u84 Z906 84)⟩,(R u104 (R u100 Z2073 100) 104),Z3385,Z5368⟩,⟨⟨(R (R Z1203 u20 20) u23 23),(R (R Z6562 u28 28) u116 116),(R (R Z1203 u20 20) u23 23),(R (R Z1203 u20 20) u23 23)⟩,(R Z2347 u77 77),Z4227,Z5501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5515,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u87 Z1212 87),Z6580,(R u87 Z1212 87),(R u87 Z1212 87)⟩,(R u126 Z2386 126),Z4295⟩,⟨⟨(R u1 Z389 1),Z5762,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1438 84),Z7289,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2659,Z4935⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z6068,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,(R u100 Z1739 100),(R u126 (R u121 Z2997 121) 126),Z5219⟩,⟨⟨Z917,Z6352,Z917,Z917⟩,(R u57 Z2093 57),Z3422,Z5376⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5572,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u121 Z1271 121),Z6642,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2450 u79 79) u107 107) u127 127),Z4413⟩,⟨⟨(R u76 Z467 76),Z5821,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1554,Z7538,Z1554,Z1554⟩,(R u53 Z2735 53),Z4961⟩,⟨⟨(R u7 Z722 7),Z6148,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1763,(R u126 (R u121 Z3157 121) 126),Z5271⟩,⟨⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),Z6422,(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,Z2185,Z3505,Z5409⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5626,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1338,(R Z6710 u116 116),Z1338,Z1338⟩,(R u57 (R u53 Z2518 53) 57),Z4561⟩,⟨⟨Z491,Z5866,Z491,Z491⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),(R Z7738 u28 28),(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,(R u63 (R u53 Z2836 53) 63),Z5014⟩,⟨⟨(R u1 Z814 1),(R Z6236 u77 77),(R u1 Z814 1),(R u1 Z814 1)⟩,Z1893,(R u126 Z3302 126),Z5310⟩,⟨⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z6484,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,Z2254,Z3651,Z5441⟩⟩,⟨⟨⟨Z290,Z5712,Z290,Z290⟩,⟨Z1393,(R Z6926 u77 77),Z1393,Z1393⟩,(R Z2607 u116 116),Z4675⟩,⟨⟨(R u76 (R Z594 u68 68) 76),(R Z5994 u68 68),(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,(R u65 Z1695 65),(R u121 Z2950 121),Z5049⟩,⟨⟨(R Z885 u20 20),Z6298,(R Z885 u20 20),(R Z885 u20 20)⟩,(R u104 Z1963 104),Z3351,Z5342⟩,⟨⟨(R u87 (R u71 Z1165 71) 87),(R Z6526 u116 116),(R u87 (R u71 Z1165 71) 87),(R u87 (R u71 Z1165 71) 87)⟩,Z2313,Z4071,Z5483⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5544,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1221 84),(R Z6594 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R u126 Z2393 126),Z4319⟩,⟨⟨(R u1 Z405 1),Z5769,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1459,(R Z7337 u77 77),Z1459,Z1459⟩,(R Z2663 u116 116),Z4944⟩,⟨⟨(R (R Z699 u77 77) u94 94),Z6092,(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,Z1744,(R u121 Z3059 121),Z5239⟩,⟨⟨(R u84 Z945 84),Z6380,(R u84 Z945 84),(R u84 Z945 84)⟩,(R u121 Z2117 121),Z3446,Z5390⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5579,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1279 121),Z6652,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2454,Z4443⟩,⟨⟨Z473,Z5829,Z473,Z473⟩,⟨(R u63 Z1563 63),Z7615,(R u63 Z1563 63),(R u63 Z1563 63)⟩,(R (R (R (R u53 Z2744 53) u54 54) u61 61) u181 181),Z4972⟩,⟨⟨Z768,(R Z6172 u77 77),Z768,Z768⟩,(R Z1788 u36 36),(R u126 Z3201 126),Z5285⟩,⟨⟨(R u53 Z1030 53),Z6438,(R u53 Z1030 53),(R u53 Z1030 53)⟩,(R u43 Z2190 43),Z3521,Z5423⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z5632,(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1352,(R Z6719 u68 68),Z1352,Z1352⟩,(R u121 Z2541 121),Z4583⟩,⟨⟨(R u76 Z522 76),(R Z5964 u68 68),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1653 u94 94),(R (R Z7768 u28 28) u116 116),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2878,Z5019⟩,⟨⟨(R u1 Z825 1),(R Z6252 u77 77),(R u1 Z825 1),(R u1 Z825 1)⟩,(R (R (R Z1921 u69 69) u103 103) u117 117),(R u126 Z3306 126),Z5320⟩,⟨⟨Z1105,(R Z6494 u28 28),Z1105,Z1105⟩,(R u76 Z2281 76),Z3756,Z5458⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),Z5729,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u84 Z1425 84),Z7001,(R u84 Z1425 84),(R u84 Z1425 84)⟩,(R Z2612 u116 116),Z4699⟩,⟨⟨Z609,(R Z6008 u68 68),Z609,Z609⟩,(R u65 Z1703 65),(R u121 Z2954 121),Z5198⟩,⟨⟨Z895,(R Z6310 u28 28),Z895,Z895⟩,(R u7 Z1993 7),Z3357,Z5347⟩,⟨⟨(R u87 (R u71 Z1172 71) 87),(R Z6534 u28 28),(R u87 (R u71 Z1172 71) 87),(R u87 (R u71 Z1172 71) 87)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4099,Z5489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5549,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u57 Z1239 57),Z6602,(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u63 Z2404 63),Z4345⟩,⟨⟨(R u65 Z428 65),Z5776,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z7364 u77 77),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,Z2668,Z4950⟩,⟨⟨(R Z704 u94 94),Z6118,(R Z704 u94 94),(R Z704 u94 94)⟩,(R u100 Z1751 100),(R (R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64) u188 188),Z5245⟩,⟨⟨(R u84 Z952 84),Z6400,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2145,Z3472,Z5395⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5606,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R (R Z1309 u28 28) u30 30) u154 154),(R Z6668 u116 116),(R (R (R Z1309 u28 28) u30 30) u154 154),(R (R (R Z1309 u28 28) u30 30) u154 154)⟩,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z4463⟩,⟨⟨(R u76 Z479 76),Z5840,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u87 Z1581 87),(R Z7651 u28 28),(R u87 Z1581 87),(R u87 Z1581 87)⟩,(R u126 Z2815 126),Z4983⟩,⟨⟨(R Z780 u12 12),Z6190,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u100 Z1846 100),(R u126 Z3207 126),Z5292⟩,⟨⟨Z1054,Z6448,Z1054,Z1054⟩,(R u43 Z2202 43),Z3547,Z5428⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5638,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1365 u28 28) u59 59) u155 155),(R Z6795 u68 68),(R (R (R Z1365 u28 28) u59 59) u155 155),(R (R (R Z1365 u28 28) u59 59) u155 155)⟩,(R Z2556 u117 117),Z4639⟩,⟨⟨(R u76 Z578 76),(R Z5974 u68 68),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R Z1658 u94 94),Z7791,(R Z1658 u94 94),(R Z1658 u94 94)⟩,(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),Z5034⟩,⟨⟨(R u65 Z847 65),(R Z6266 u77 77),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1931,Z3319,Z5325⟩,⟨⟨(R Z1123 u94 94),Z6502,(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R u100 Z2285 100),Z3800,Z5465⟩⟩,⟨⟨⟨(R u7 Z304 7),Z5736,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1429 84),Z7142,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2620,Z4921⟩,⟨⟨Z623,(R (R Z6022 u68 68) u116 116),Z623,Z623⟩,Z1718,(R u121 Z2958 121),Z5205⟩,⟨⟨(R u84 Z903 84),Z6322,(R u84 Z903 84),(R u84 Z903 84)⟩,(R u104 (R u100 Z2067 100) 104),Z3375,Z5365⟩,⟨⟨Z1196,(R Z6554 u28 28),Z1196,Z1196⟩,(R Z2344 u77 77),Z4199,Z5496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5564,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u57 Z1248 57),(R Z6622 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u63 Z2415 63),Z4371⟩,⟨⟨Z457,Z5786,Z457,Z457⟩,⟨(R (R Z1496 u77 77) u94 94),(R Z7452 u28 28),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,(R (R Z2690 u20 20) u36 36),Z4956⟩,⟨⟨(R u7 Z714 7),(R Z6132 u28 28),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1755,Z3120,Z5263⟩,⟨⟨(R u84 Z1007 84),Z6408,(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3498,Z5401⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5612,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6698,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,Z2503,Z4535⟩,⟨⟨Z483,Z5850,Z483,Z483⟩,⟨Z1606,(R Z7696 u28 28),Z1606,Z1606⟩,Z2825,Z4989⟩,⟨⟨Z800,Z6202,Z800,Z800⟩,Z1871,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),Z5300⟩,⟨⟨Z1079,Z6460,Z1079,Z1079⟩,Z2242,Z3633,Z5435⟩⟩,⟨⟨⟨Z267,Z5645,Z267,Z267⟩,⟨Z1389,(R Z6855 u68 68),Z1389,Z1389⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4651⟩,⟨⟨(R u76 Z585 76),(R Z5986 u68 68),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1672 1),Z7831,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u57 Z2946 57),Z5040⟩,⟨⟨Z869,(R Z6284 u77 77),Z869,Z869⟩,(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),Z3323,Z5334⟩,⟨⟨(R Z1128 u94 94),Z6512,(R Z1128 u94 94),(R Z1128 u94 94)⟩,Z2295,Z3868,Z5470⟩⟩,⟨⟨⟨(R u7 Z339 7),Z5744,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z7262,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,Z2632,Z4927⟩,⟨⟨Z654,Z6056,Z654,Z654⟩,Z1732,(R u121 Z2963 121),Z5214⟩,⟨⟨Z907,Z6338,Z907,Z907⟩,(R u104 (R (R Z2080 u72 72) u103 103) 104),Z3386,Z5370⟩,⟨⟨(R (R Z1205 u20 20) u23 23),(R Z6566 u28 28),(R (R Z1205 u20 20) u23 23),(R (R Z1205 u20 20) u23 23)⟩,(R u126 Z2377 126),Z4245,Z5506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5516,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u87 (R u84 Z1213 84) 87),Z6586,(R u87 (R u84 Z1213 84) 87),(R u87 (R u84 Z1213 84) 87)⟩,(R u126 Z2388 126),Z4305⟩,⟨⟨(R u1 Z392 1),Z5765,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u76 Z1439 76),(R Z7329 u77 77),(R u76 Z1439 76),(R u76 Z1439 76)⟩,(R Z2660 u116 116),Z4937⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z6076,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,(R u100 Z1740 100),(R u126 (R u121 Z2998 121) 126),Z5220⟩,⟨⟨(R (R Z938 u20 20) u23 23),Z6358,(R (R Z938 u20 20) u23 23),(R (R Z938 u20 20) u23 23)⟩,(R u57 (R u43 Z2095 43) 57),Z3427,Z5377⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5574,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1274 121),Z6644,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2451 u79 79) u103 103) u127 127),Z4415⟩,⟨⟨(R u76 Z469 76),Z5823,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u63 Z1557 63),Z7602,(R u63 Z1557 63),(R u63 Z1557 63)⟩,(R (R (R (R u53 Z2740 53) u54 54) u61 61) u181 181),Z4963⟩,⟨⟨(R u7 Z725 7),(R Z6162 u116 116),(R u7 Z725 7),(R u7 Z725 7)⟩,Z1765,(R u126 Z3195 126),Z5272⟩,⟨⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),Z6424,(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,Z2186,Z3506,Z5410⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z5627,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1339 u94 94),(R Z6712 u116 116),(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R u57 (R u53 Z2524 53) 57),Z4567⟩,⟨⟨Z493,(R Z5956 u68 68),Z493,Z493⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z7747 u28 28),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,(R u63 (R u53 Z2839 53) 63),Z5015⟩,⟨⟨(R u1 Z817 1),(R Z6240 u77 77),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1902,(R u126 Z3303 126),Z5316⟩,⟨⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z6486 u116 116),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R (R Z2268 u12 12) u36 36),Z3661,Z5454⟩⟩,⟨⟨⟨Z291,Z5714,Z291,Z291⟩,⟨Z1421,(R Z6931 u77 77),Z1421,Z1421⟩,(R Z2608 u116 116),Z4683⟩,⟨⟨(R u76 (R Z596 u68 68) 76),(R Z5996 u68 68),(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,(R u65 Z1698 65),(R u121 Z2951 121),Z5054⟩,⟨⟨(R u84 Z891 84),Z6304,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1975,Z3352,Z5344⟩,⟨⟨(R u87 (R u71 Z1167 71) 87),(R Z6528 u116 116),(R u87 (R u71 Z1167 71) 87),(R u87 (R u71 Z1167 71) 87)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4083,Z5485⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5545,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1223,(R Z6596 u116 116),Z1223,Z1223⟩,(R u126 Z2394 126),Z4329⟩,⟨⟨(R u65 Z415 65),Z5771,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1461,(R (R Z7343 u28 28) u77 77),Z1461,Z1461⟩,(R Z2664 u116 116),Z4945⟩,⟨⟨(R (R Z701 u77 77) u94 94),(R Z6094 u116 116),(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,Z1746,(R (R Z3069 u107 107) u127 127),Z5240⟩,⟨⟨(R u84 Z947 84),Z6386,(R u84 Z947 84),(R u84 Z947 84)⟩,(R u121 Z2119 121),Z3447,Z5391⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5584,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1280 121),Z6662,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2461,Z4447⟩,⟨⟨Z476,Z5830,Z476,Z476⟩,⟨(R u63 Z1566 63),(R Z7630 u116 116),(R u63 Z1566 63),(R u63 Z1566 63)⟩,(R u126 Z2809 126),Z4973⟩,⟨⟨Z772,Z6174,Z772,Z772⟩,(R u100 Z1794 100),(R u126 Z3202 126),Z5287⟩,⟨⟨(R u53 Z1032 53),Z6440,(R u53 Z1032 53),(R u53 Z1032 53)⟩,(R u43 Z2194 43),Z3524,Z5424⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z5633,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1358,(R Z6720 u68 68),Z1358,Z1358⟩,(R u121 Z2542 121),Z4623⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u107 107),(R (R Z5968 u68 68) u77 77),(R (R (R Z545 u67 67) u79 79) u107 107),(R (R (R Z545 u67 67) u79 79) u107 107)⟩,⟨(R Z1654 u94 94),Z7776,(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2885,Z5029⟩,⟨⟨(R u65 Z840 65),(R Z6258 u77 77),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1922 u69 69) u117 117),(R Z3315 u127 127),Z5321⟩,⟨⟨Z1108,(R Z6496 u28 28),Z1108,Z1108⟩,(R u100 Z2282 100),Z3794,Z5459⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),Z5730,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u76 Z1426 76),Z7006,(R u76 Z1426 76),(R u76 Z1426 76)⟩,Z2613,Z4703⟩,⟨⟨Z615,(R Z6014 u68 68),Z615,Z615⟩,(R u65 Z1704 65),(R u121 Z2955 121),Z5201⟩,⟨⟨Z897,Z6314,Z897,Z897⟩,(R u7 Z1995 7),Z3359,Z5349⟩,⟨⟨(R u87 (R u71 Z1174 71) 87),(R Z6538 u28 28),(R u87 (R u71 Z1174 71) 87),(R u87 (R u71 Z1174 71) 87)⟩,(R (R Z2321 u61 61) u173 173),Z4103,Z5491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5560,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u57 Z1242 57),Z6608,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u63 (R u43 Z2407 43) 63),Z4347⟩,⟨⟨Z440,Z5777,Z440,Z440⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7367 u77 77),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,Z2671,Z4952⟩,⟨⟨(R u7 Z707 7),Z6122,(R u7 Z707 7),(R u7 Z707 7)⟩,(R u100 Z1752 100),(R (R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64) u188 188),Z5258⟩,⟨⟨Z958,Z6402,Z958,Z958⟩,Z2151,Z3488,Z5397⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5609,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z6672,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z4523⟩,⟨⟨(R u76 Z480 76),Z5841,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u87 Z1584 87),Z7652,(R u87 Z1584 87),(R u87 Z1584 87)⟩,(R u126 Z2816 126),Z4984⟩,⟨⟨(R Z783 u12 12),Z6192,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u104 (R u100 Z1849 100) 104),(R u126 (R Z3210 u94 94) 126),Z5295⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z6452,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u43 Z2207 43),Z3550,Z5429⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5640,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1373,(R Z6818 u68 68),Z1373,Z1373⟩,Z2560,Z4641⟩,⟨⟨(R u76 Z579 76),(R Z5978 u68 68),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1659,(R Z7828 u116 116),Z1659,Z1659⟩,(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),Z5036⟩,⟨⟨(R u65 Z856 65),(R Z6268 u77 77),(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),Z3320,Z5329⟩,⟨⟨(R Z1124 u94 94),Z6506,(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R u100 (R u76 Z2286 76) 100),Z3823,Z5466⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u23 23),Z5738,(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u76 Z1430 76),Z7220,(R u76 Z1430 76),(R u76 Z1430 76)⟩,Z2623,Z4922⟩,⟨⟨Z625,(R Z6026 u68 68),Z625,Z625⟩,Z1729,(R u121 Z2960 121),Z5206⟩,⟨⟨(R u84 Z904 84),Z6326,(R u84 Z904 84),(R u84 Z904 84)⟩,(R u104 (R u100 Z2068 100) 104),Z3382,Z5366⟩,⟨⟨Z1197,(R Z6558 u28 28),Z1197,Z1197⟩,(R Z2345 u77 77),Z4203,Z5497⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5566,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u121 Z1265 121),Z6626,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u63 (R u43 Z2418 43) 63),Z4391⟩,⟨⟨Z459,Z5817,Z459,Z459⟩,⟨(R (R Z1497 u77 77) u94 94),(R (R Z7529 u28 28) u116 116),(R (R Z1497 u77 77) u94 94),(R (R Z1497 u77 77) u94 94)⟩,(R (R Z2691 u20 20) u36 36),Z4958⟩,⟨⟨(R u7 Z716 7),Z6134,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1756,(R Z3121 u116 116),Z5265⟩,⟨⟨(R u84 (R Z1017 u68 68) 84),Z6414,(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3500,Z5403⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5614,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1328,(R Z6702 u116 116),Z1328,Z1328⟩,Z2507,Z4543⟩,⟨⟨Z484,Z5854,Z484,Z484⟩,⟨Z1614,Z7702,Z1614,Z1614⟩,(R u53 Z2826 53),Z5006⟩,⟨⟨(R u76 Z803 76),Z6206,(R u76 Z803 76),(R u76 Z803 76)⟩,(R u53 Z1879 53),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),Z5301⟩,⟨⟨Z1082,Z6468,Z1082,Z1082⟩,(R u43 Z2243 43),Z3642,Z5436⟩⟩,⟨⟨⟨Z268,Z5650,Z268,Z268⟩,⟨Z1390,(R Z6920 u77 77),Z1390,Z1390⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),Z4655⟩,⟨⟨(R u76 Z588 76),(R Z5988 u68 68),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1689 65),Z7850,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u57 Z2947 57),Z5042⟩,⟨⟨Z873,(R (R Z6286 u77 77) u116 116),Z873,Z873⟩,(R u104 Z1951 104),Z3325,Z5335⟩,⟨⟨(R u87 (R u71 Z1158 71) 87),Z6518,(R u87 (R u71 Z1158 71) 87),(R u87 (R u71 Z1158 71) 87)⟩,Z2306,Z4055,Z5471⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5745,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1435 84),(R Z7276 u116 116),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R (R Z2639 u59 59) u179 179),Z4930⟩,⟨⟨Z657,Z6058,Z657,Z657⟩,(R Z1734 u36 36),(R u121 Z2964 121),Z5215⟩,⟨⟨Z908,Z6340,Z908,Z908⟩,Z2083,Z3388,Z5371⟩,⟨⟨(R (R Z1207 u20 20) u23 23),Z6570,(R (R Z1207 u20 20) u23 23),(R (R Z1207 u20 20) u23 23)⟩,(R u126 Z2380 126),Z4247,Z5511⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p22808 ok22808)
