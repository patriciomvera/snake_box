import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s34576 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1008906378532012043) (lf 7305793440084505690132) (lf 155653)) (node (lf 2886000675) (lf 11543593004) (lf 2886000675) (lf 2886000675)) (node (lf 1026937276495052932) (lf 136353133035596) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 7584202856) (lf 138002265882666) (lf 7584202856) (lf 7584202856))) (node (node (lf 221195) (lf 1026937272333533268) (lf 855775199671664676) (lf 221195)) (node (lf 90068884478223274941366282) (lf 126455917625396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449862223) (lf 9150612001129799385178) (lf 7449862223) (lf 7449862223)) (node (lf 2105565) (lf 1103503968992739416) (lf 2105565) (lf 2105565))) (node (node (lf 1812111379) (lf 1080990363735162982) (lf 999903582692818992) (lf 1812111379)) (node (lf 12550840499) (lf 8855446061760190873654) (lf 12550840499) (lf 12550840499)) (node (lf 15101305051) (lf 1130494775330652172) (lf 15101305051) (lf 15101305051)) (node (lf 3178789) (lf 747672311913824264) (lf 3178789) (lf 3178789))) (node (node (lf 972878685320429704) (lf 136349911810076) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 16778772667) (lf 981890278997311552) (lf 16778772667) (lf 16778772667)) (node (lf 1099008066820014244) (lf 16442523674) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 10470088732) (lf 104463000092684) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1204359) (lf 1116994970222804999) (lf 101165136936982) (lf 1204359)) (node (lf 125905692565667) (lf 8855473077860397006892) (lf 125905692565667) (lf 125905692565667)) (node (lf 40136939708425) (lf 14227947604) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 1103503966308384816) (lf 2023669) (lf 2023669))) (node (node (lf 95118293049477) (lf 15436144742) (lf 7969885242734605287460) (lf 95118293049477)) (node (lf 129754184655012) (lf 8855473082258443518004) (lf 129754184655012) (lf 129754184655012)) (node (lf 14295916739) (lf 1080989262411546724) (lf 14295916739) (lf 14295916739)) (node (lf 1157561459784024256) (lf 855760904141242376) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 10537312403) (lf 8043555121041219354652) (lf 972885284000301124) (lf 10537312403)) (node (lf 1098979476296319140) (lf 12482838586) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025195679) (lf 1130534357749841932) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260721) (lf 999900281473581064) (lf 3260721) (lf 3260721))) (node (node (lf 17594132414476) (lf 9150666010240467468316) (lf 17594132414476) (lf 17594132414476)) (node (lf 532512) (lf 14227767368) (lf 532512) (lf 532512)) (node (lf 1071983720075411622) (lf 1130525562998865952) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1116978477548142603) (lf 101164465340428) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 4630618117) (lf 112159246352456) (lf 101166210138138) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 837768491569725492) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99740291179273090748661770) (lf 1080980466318524500) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007269) (lf 134706147819630) (lf 2007269) (lf 2007269))) (node (node (lf 385055) (lf 1035947770123173978) (lf 882809991709884454) (lf 385055)) (node (lf 16040583343) (lf 1035927976699035702) (lf 16040583343) (lf 16040583343)) (node (lf 119311307415701) (lf 1130493675550572552) (lf 119311307415701) (lf 119311307415701)) (node (lf 3260681) (lf 5903633718300100444168) (lf 3260681) (lf 3260681))) (node (node (lf 7822230220957683957892) (lf 100066027552796) (lf 107764891058244) (lf 7822230220957683957892)) (node (lf 135802505322663) (lf 126456320278586) (lf 135802505322663) (lf 135802505322663)) (node (lf 141302345490593) (lf 1130491477466808342) (lf 141302345490593) (lf 141302345490593)) (node (lf 3342675) (lf 7453376393276635529224) (lf 3342675) (lf 3342675))) (node (node (lf 6375596059) (lf 8855256905078282829868) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 1026940568519524424) (lf 5033730115) (lf 5033730115)) (node (lf 61030076604459) (lf 1130514568150859812) (lf 61030076604459) (lf 61030076604459)) (node (lf 1116987273641295879) (lf 1071961174314958860) (lf 1116987273641295879) (lf 1116987273641295879)))) (node (node (node (lf 319495) (lf 136348770959432) (lf 972886377069330458) (lf 319495)) (node (lf 12416491657) (lf 1080962874132201524) (lf 12416491657) (lf 12416491657)) (node (lf 13758980237) (lf 131956697071716) (lf 13758980237) (lf 13758980237)) (node (lf 8121139304) (lf 1130525565414785092) (lf 8121139304) (lf 8121139304))) (node (node (lf 2214731789) (lf 1080987063388209163) (lf 12752191530) (lf 2214731789)) (node (lf 11879686289) (lf 9150539923744552026166) (lf 11879686289) (lf 11879686289)) (node (lf 16711885013) (lf 1130522262853320712) (lf 16711885013) (lf 16711885013)) (node (lf 3277077) (lf 8191075019440519381000) (lf 3277077) (lf 3277077))) (node (node (lf 14563860617) (lf 1116978477548503068) (lf 8781541999571487998020) (lf 14563860617)) (node (lf 12953526453) (lf 9150666026733141884986) (lf 12953526453) (lf 12953526453)) (node (lf 15504007363) (lf 134700241584150) (lf 15504007363) (lf 15504007363)) (node (lf 116557292929035) (lf 666609713483513868) (lf 116557292929035) (lf 116557292929035))) (node (node (lf 10625756950164884652048) (lf 112161729380396) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 46734412128323) (lf 136347495776328) (lf 46734412128323) (lf 46734412128323)) (node (lf 7584211023) (lf 1130514568285077542) (lf 7584211023) (lf 7584211023)) (node (lf 1035926879670681652) (lf 720657307058569236) (lf 1035926879670681652) (lf 1035926879670681652))))) (node (node (node (node (lf 548871) (lf 1080963975456096310) (lf 8191246162823429537812) (lf 548871)) (node (lf 15235063971) (lf 8486484153190006341676) (lf 15235063971) (lf 15235063971)) (node (lf 56629748359235) (lf 8486529206778466173004) (lf 56629748359235) (lf 56629748359235)) (node (lf 17248952559) (lf 16845176874) (lf 17248952559) (lf 17248952559))) (node (node (lf 1663115) (lf 116557561544788) (lf 999889283538305060) (lf 1663115)) (node (lf 26941055131685) (lf 8265123228703135580212) (lf 26941055131685) (lf 26941055131685)) (node (lf 16175079569) (lf 1080983764853407834) (lf 16175079569) (lf 16175079569)) (node (lf 1153058959936815324) (lf 138003608305758) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 12013707411) (lf 131948912394251) (lf 8781541988576371720240) (lf 12013707411)) (node (lf 12282388643) (lf 9150611981338590085174) (lf 12282388643) (lf 12282388643)) (node (lf 15101305045) (lf 1130500272888872972) (lf 15101305045) (lf 15101305045)) (node (lf 3211559) (lf 104462731788296) (lf 3211559) (lf 3211559))) (node (node (lf 50029725442067) (lf 9150566931048665137180) (lf 50029725442067) (lf 50029725442067)) (node (lf 106115691405471) (lf 1035933474525855808) (lf 106115691405471) (lf 106115691405471)) (node (lf 57731273252903) (lf 1130494776672829472) (lf 57731273252903) (lf 57731273252903)) (node (lf 981870490002604060) (lf 720652909012058124) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 1597579) (lf 918839886428602432) (lf 8191246163922941165590) (lf 1597579)) (node (lf 15369347237) (lf 9150666019036560490540) (lf 15369347237) (lf 15369347237)) (node (lf 57730333745221) (lf 8486484175180238897236) (lf 57730333745221) (lf 57730333745221)) (node (lf 2007219) (lf 1130534360165761072) (lf 2007219) (lf 2007219))) (node (node (lf 6346382602072256233604) (lf 1138794) (lf 891803990382428198) (lf 6346382602072256233604)) (node (lf 1433647) (lf 837769591081353270) (lf 1433647) (lf 1433647)) (node (lf 1744981) (lf 1117019159479009382) (lf 1744981) (lf 1744981)) (node (lf 3219847) (lf 7969624018563054534664) (lf 3219847) (lf 3219847))) (node (node (lf 117108525670547) (lf 9150359765465805717532) (lf 999907981276201030) (lf 117108525670547)) (node (lf 1098979476296204436) (lf 1035930175722291258) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 15034212510) (lf 134702523645972) (lf 15034212510) (lf 15034212510)) (node (lf 3260741) (lf 891817188951375880) (lf 3260741) (lf 3260741))) (node (node (lf 121506840682645) (lf 8264952087519248678956) (lf 121506840682645) (lf 121506840682645)) (node (lf 141300197744825) (lf 1035944469373550664) (lf 141300197744825) (lf 141300197744825)) (node (lf 62129454243941) (lf 1130494776941264932) (lf 62129454243941) (lf 62129454243941)) (node (lf 864785695783780396) (lf 855780695619272716) (lf 864785695783780396) (lf 864785695783780396)))) (node (node (node (lf 9463472261) (lf 1105992) (lf 111055640805402) (lf 9463472261)) (node (lf 12282355879) (lf 105565196386356) (lf 12282355879) (lf 12282355879)) (node (lf 981896882577490058) (lf 125358956118106) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 991351) (lf 138001998397510) (lf 991351) (lf 991351))) (node (node (lf 1187979) (lf 119856096428122) (lf 7305793449980110340134) (lf 1187979)) (node (lf 35737416605713) (lf 7822338321638029361206) (lf 35737416605713) (lf 35737416605713)) (node (lf 9002984002601856041108) (lf 137997836435464) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3195149) (lf 7305586267904576503816) (lf 3195149) (lf 3195149))) (node (node (lf 10256632915856606773254) (lf 819740901202378780) (lf 1071965575716913222) (lf 10256632915856606773254)) (node (lf 9076626847213796245654) (lf 8486484160886587736122) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272225) (lf 1130500273559961622) (lf 15101272225) (lf 15101272225)) (node (lf 3277151) (lf 8781541966586139164680) (lf 3277151) (lf 3277151))) (node (node (lf 14966595743) (lf 9150422824656682041388) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 1035951066443415624) (lf 13356277955) (lf 13356277955)) (node (lf 58830449360938) (lf 134701181108260) (lf 58830449360938) (lf 58830449360938)) (node (lf 819754097556504628) (lf 891789699013197836) (lf 819754097556504628) (lf 819754097556504628)))) (node (node (node (lf 1368199) (lf 1008918476045942860) (lf 7305658338692754096160) (lf 1368199)) (node (lf 96768164659336) (lf 8486421107193269551156) (lf 96768164659336) (lf 96768164659336)) (node (lf 15906480325) (lf 136354877866086) (lf 15906480325) (lf 15906480325)) (node (lf 1153058410315284696) (lf 1130514570432561222) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 3288604689) (lf 1117015860944044043) (lf 12348882986) (lf 3288604689)) (node (lf 132503030833297) (lf 126456051843126) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909905995) (lf 137997836943368) (lf 52232909905995) (lf 52232909905995)) (node (lf 3227927) (lf 855774098280972296) (lf 3227927) (lf 3227927))) (node (node (lf 14563942549) (lf 116558702215196) (lf 1071964470836527172) (lf 14563942549)) (node (lf 16711622837) (lf 1035933474257174592) (lf 16711622837) (lf 16711622837)) (node (lf 57731139264581) (lf 137999446966298) (lf 57731139264581) (lf 57731139264581)) (node (lf 774704900767711243) (lf 7231790286609372577804) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 12953329823) (lf 116559775957036) (lf 12953329823) (lf 12953329823)) (node (lf 55531042086981) (lf 8265096220299510841420) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927759) (lf 1103512761730449446) (lf 7449927759) (lf 7449927759)) (node (lf 1080962874132037643) (lf 7305631310497920057364) (lf 1080962874132037643) (lf 1080962874132037643))))) (node (node (node (node (lf 548883) (lf 12482723851) (lf 999880488116797460) (lf 548883)) (node (lf 1351717) (lf 8412724198492798189612) (lf 1351717) (lf 1351717)) (node (lf 12027736546106405347334) (lf 8855473095452583051340) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1153054011731837104) (lf 134702926528560) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 42334217805837) (lf 1117009265149542484) (lf 909828290805055524) (lf 42334217805837)) (node (lf 26391299309604) (lf 8412724202890844700724) (lf 26391299309604) (lf 26391299309604)) (node (lf 131956429389968) (lf 1026943867457142880) (lf 131956429389968) (lf 131956429389968)) (node (lf 966750) (lf 5460866824533992112136) (lf 966750) (lf 966750))) (node (node (lf 945853788350218387) (lf 1117024657037197323) (lf 107764891713604) (lf 945853788350218387)) (node (lf 6863008549520194945170) (lf 1080963973644107830) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832803997) (lf 1103489670241091596) (lf 14832803997) (lf 14832803997)) (node (lf 3326247) (lf 855780695350837256) (lf 3326247) (lf 3326247))) (node (node (lf 85231410240267290920763402) (lf 9150593952646429409308) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144299327662) (lf 1116998268758081600) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 131407143526567) (lf 138001058627616) (lf 131407143526567) (lf 131407143526567)) (node (lf 1026906483658555403) (lf 7231844329804901122060) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 7158066364012550996100) (lf 12886040640) (lf 1071939182069088278) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 7822239241346715402292) (lf 125906229502117) (lf 125906229502117)) (node (lf 468422744657674248) (lf 8486511196778003169364) (lf 468422744657674248) (lf 468422744657674248)) (node (lf 2023603) (lf 134703463465030) (lf 2023603) (lf 2023603))) (node (node (lf 7527046286980775231620) (lf 16643981323) (lf 104465954029606) (lf 7527046286980775231620)) (node (lf 3154468903) (lf 105565330604086) (lf 3154468903) (lf 3154468903)) (node (lf 48933972254741) (lf 1130480481410842632) (lf 48933972254741) (lf 48933972254741)) (node (lf 3285391) (lf 5903624711100845686792) (lf 3285391) (lf 3285391))) (node (node (lf 14295474325) (lf 8043591149838238384156) (lf 118759604682840) (lf 14295474325)) (node (lf 64874877435926) (lf 9150503897146556252218) (lf 64874877435926) (lf 64874877435926)) (node (lf 6510329944) (lf 1103490770289606676) (lf 6510329944) (lf 6510329944)) (node (lf 3227975) (lf 104462732296200) (lf 3227975) (lf 3227975))) (node (node (lf 120957017759884) (lf 9150395803058917769260) (lf 120957017759884) (lf 120957017759884)) (node (lf 141300197695649) (lf 14630469704) (lf 141300197695649) (lf 141300197695649)) (node (lf 62129454243913) (lf 1130500274499485732) (lf 62129454243913) (lf 62129454243913)) (node (lf 981879286095626284) (lf 891813890684928012) (lf 981879286095626284) (lf 981879286095626284)))) (node (node (node (lf 11074117765) (lf 123154631229512) (lf 108863999754266) (lf 11074117765)) (node (lf 11879637157) (lf 8486367063997741006900) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 136354072559706) (lf 1679437) (lf 1679437)) (node (lf 974903) (lf 16443228264) (lf 974903) (lf 974903))) (node (node (lf 1302667) (lf 1117012563415990362) (lf 909818391173873702) (lf 1302667)) (node (lf 11215908654132681342992) (lf 9150503894947532996662) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287332425) (lf 138001058430984) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 104462731657224) (lf 3211535) (lf 3211535))) (node (node (lf 100615985488019) (lf 864776895194464284) (lf 118760007336024) (lf 100615985488019)) (node (lf 12416639157) (lf 8412724206189379584058) (lf 12416639157) (lf 12416639157)) (node (lf 6913040483) (lf 1103489670912180246) (lf 6913040483) (lf 6913040483)) (node (lf 3244399) (lf 972852293282758664) (lf 3244399) (lf 3244399))) (node (node (lf 999903581619609750) (lf 954857684640268332) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 13624729795) (lf 1035953265466703944) (lf 13624729795) (lf 13624729795)) (node (lf 15906676941) (lf 1130500274633703462) (lf 15906676941) (lf 15906676941)) (node (lf 98965375221812) (lf 675621314945531924) (lf 98965375221812) (lf 98965375221812)))) (node (node (node (lf 9740205138888510980100) (lf 1080976068271767563) (lf 891813892027105312) (lf 9740205138888510980100)) (node (lf 32438747504683) (lf 8265096207105371308084) (lf 32438747504683) (lf 32438747504683)) (node (lf 121509793800333) (lf 8412724223781565628506) (lf 121509793800333) (lf 121509793800333)) (node (lf 1153058410180837560) (lf 134703462809670) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1187981) (lf 125351439925259) (lf 111063425695786) (lf 1187981)) (node (lf 8855301943827497320592) (lf 8265123229802647207990) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 51683154083866) (lf 1130484879725854732) (lf 51683154083866) (lf 51683154083866)) (node (lf 3162395) (lf 747672307753074696) (lf 3162395) (lf 3162395))) (node (node (lf 12416458889) (lf 8855392004271011168284) (lf 8191327255104513048646) (lf 12416458889)) (node (lf 2039993) (lf 116561118134336) (lf 2039993) (lf 2039993)) (node (lf 57181383442468) (lf 138000520839194) (lf 57181383442468) (lf 57181383442468)) (node (lf 819740897712504843) (lf 8191020978444014092300) (lf 819740897712504843) (lf 819740897712504843))) (node (node (lf 15100813469) (lf 8486457131592242069548) (lf 15100813469) (lf 15100813469)) (node (lf 125908377182403) (lf 8855392030659290234956) (lf 125908377182403) (lf 125908377182403)) (node (lf 16108085478) (lf 16443179050) (lf 16108085478) (lf 16108085478)) (node (lf 1116991672963498036) (lf 747678908983590932) (lf 1116991672963498036) (lf 1116991672963498036))))) (node (node (node (node (lf 1138821) (lf 1008908580441292858) (lf 828753600967917590) (lf 1138821)) (node (lf 10773348923200854310916) (lf 8486529189186280128556) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15436669062) (lf 119860995244116) (lf 15436669062) (lf 15436669062)) (node (lf 811091) (lf 1103490772168654896) (lf 811091) (lf 811091))) (node (node (lf 81000834017453136398098442) (lf 15033491552) (lf 882809991575666724) (lf 81000834017453136398098442)) (node (lf 97318390243469) (lf 9150593965840568942644) (lf 97318390243469) (lf 97318390243469)) (node (lf 5704933443) (lf 1117015860944126048) (lf 5704933443) (lf 5704933443)) (node (lf 17249018049) (lf 6051162634893771505672) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801187861) (lf 774704902646890524) (lf 122058542874718) (lf 46732801187861)) (node (lf 3557179412) (lf 105565599039546) (lf 3557179412) (lf 3557179412)) (node (lf 6510338127) (lf 1103503963892465676) (lf 6510338127) (lf 6510338127)) (node (lf 3309867) (lf 104465953783816) (lf 3309867) (lf 3309867))) (node (node (lf 18143888236565) (lf 1035913683316555804) (lf 18143888236565) (lf 18143888236565)) (node (lf 860289795624386718) (lf 1008918473160097864) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 131407143297191) (lf 1103490771094913056) (lf 131407143297191) (lf 131407143297191)) (node (lf 85769020735499) (lf 855774098549407756) (lf 85769020735499) (lf 85769020735499)))) (node (node (node (lf 2483101701) (lf 105560230330379) (lf 882793492458504218) (lf 2483101701)) (node (lf 1368103) (lf 8486322028001467220020) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 1026937270387376212) (lf 58829979623499) (lf 58829979623499)) (node (lf 1859763) (lf 134704671424600) (lf 1859763) (lf 1859763))) (node (node (lf 385041) (lf 1008926172627337306) (lf 972878685722574886) (lf 385041)) (node (lf 12819243183) (lf 12214403126) (lf 12819243183) (lf 12819243183)) (node (lf 48384216432660) (lf 1130485978969063432) (lf 48384216432660) (lf 48384216432660)) (node (lf 3350935) (lf 7453151213295266594824) (lf 3350935) (lf 3350935))) (node (node (lf 99516339626117) (lf 9150395794262824747036) (lf 130854232637544) (lf 99516339626117)) (node (lf 101717107859607) (lf 8486457139288823463994) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101321437) (lf 134700107366420) (lf 15101321437) (lf 15101321437)) (node (lf 3162443) (lf 7969876220142187741192) (lf 3162443) (lf 3162443))) (node (node (lf 2214846491) (lf 8043600165833586163756) (lf 2214846491) (lf 2214846491)) (node (lf 1153027620231053472) (lf 868424) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66527500738633) (lf 1103489671851704356) (lf 66527500738633) (lf 66527500738633)) (node (lf 1035922481624170540) (lf 882809989965053964) (lf 1035922481624170540) (lf 1035922481624170540)))) (node (node (node (lf 13221798021) (lf 126453166161992) (lf 122058542137370) (lf 13221798021)) (node (lf 11879637129) (lf 1008905279020531764) (lf 11879637129) (lf 11879637129)) (node (lf 42336164282380) (lf 131956428636256) (lf 42336164282380) (lf 42336164282380)) (node (lf 16577781943) (lf 1130512371275055172) (lf 16577781943) (lf 16577781943))) (node (node (lf 1433759) (lf 1026943869671735392) (lf 104465416192042) (lf 1433759)) (node (lf 132503030849709) (lf 8412670160794827784246) (lf 132503030849709) (lf 132503030849709)) (node (lf 1549291054346960968) (lf 1130512367248523272) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 3326223) (lf 6493974564656153624584) (lf 3326223) (lf 3326223))) (node (node (lf 14563860629) (lf 1008892084880998428) (lf 130854635290728) (lf 14563860629)) (node (lf 136902151184567) (lf 1035930175990972474) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181459491) (lf 1130514567211335702) (lf 7181459491) (lf 7181459491)) (node (lf 3252619) (lf 666609712409772044) (lf 3252619) (lf 3252619))) (node (node (lf 35736342732817) (lf 1026915279751938092) (lf 35736342732817) (lf 35736342732817)) (node (lf 15235375299) (lf 126450951569480) (lf 15235375299) (lf 15235375299)) (node (lf 1957999) (lf 1103489671985922086) (lf 1957999) (lf 1957999)) (node (lf 981883684142137396) (lf 882786895388688404) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 1122437) (lf 14228185172) (lf 7969885240535582031904) (lf 1122437)) (node (lf 32438747488291) (lf 9150539922645040398388) (lf 32438747488291) (lf 32438747488291)) (node (lf 6375989323) (lf 9150593986731289870426) (lf 6375989323) (lf 6375989323)) (node (lf 2056429) (lf 1130525565817438282) (lf 2056429) (lf 2056429))) (node (node (lf 1319057) (lf 1117018060974129252) (lf 1071965570347876394) (lf 1319057)) (node (lf 3557187619) (lf 8855419040162426601526) (lf 3557187619) (lf 3557187619)) (node (lf 1126021967399051474) (lf 1103469879031496716) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3178785) (lf 7231871349203642138632) (lf 3178785) (lf 3178785))) (node (node (lf 828750302433935496) (lf 125354795368476) (lf 972888577166475338) (lf 828750302433935496)) (node (lf 3959832602) (lf 126456722931776) (lf 3959832602) (lf 3959832602)) (node (lf 1099008066820260036) (lf 134703462531098) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 85771235688476) (lf 675616916899020812) (lf 85771235688476) (lf 85771235688476))) (node (node (lf 15101075617) (lf 119858310889516) (lf 15101075617) (lf 15101075617)) (node (lf 125908377182341) (lf 125358016593996) (lf 125908377182341) (lf 125908377182341)) (node (lf 131957436235950) (lf 134703328297002) (lf 131957436235950) (lf 131957436235950)) (node (lf 918834388870463542) (lf 792714905257377812) (lf 918834388870463542) (lf 918834388870463542)))))) (node (node (node (node (node (lf 286725) (lf 1008906381418037302) (lf 7969876226739257507860) (lf 286725)) (node (lf 3422871587) (lf 131952938975276) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172895966150788) (lf 9150566957436944203852) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 62129789796400) (lf 138003205521450) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 352267) (lf 1026937269984591883) (lf 101166075953188) (lf 352267)) (node (lf 90068884532267570048622602) (lf 12080463924) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16175079629) (lf 1035947768177016922) (lf 16175079629) (lf 16175079629)) (node (lf 2007277) (lf 134704670769240) (lf 2007277) (lf 2007277))) (node (node (lf 5570207763) (lf 1117019160485757030) (lf 104465416650800) (lf 5570207763)) (node (lf 12148170915) (lf 9150593966940080570422) (lf 12148170915) (lf 12148170915)) (node (lf 14832853205) (lf 134699569987596) (lf 14832853205) (lf 14832853205)) (node (lf 3195173) (lf 8781397851398063046664) (lf 3195173) (lf 3195173))) (node (node (lf 972878685320413320) (lf 8412697168098940895260) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 16778748082) (lf 8855419045659984740416) (lf 16778748082) (lf 16778748082)) (node (lf 1892455) (lf 16845176858) (lf 1892455) (lf 1892455)) (node (lf 10469212171) (lf 882782497342177292) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1597575) (lf 1116994970222805003) (lf 7305793441184017317910) (lf 1597575)) (node (lf 125906229436579) (lf 9150620983040286703660) (lf 125906229436579) (lf 125906229436579)) (node (lf 57730333745223) (lf 131955623329876) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056437) (lf 1130525564072607792) (lf 2056437) (lf 2056437))) (node (node (lf 112710479093893) (lf 15435874315) (lf 891802893152731172) (lf 112710479093893)) (node (lf 129754184654988) (lf 9150620987438333214772) (lf 129754184654988) (lf 129754184654988)) (node (lf 14295916691) (lf 1117018059967381604) (lf 14295916691) (lf 14295916691)) (node (lf 3162371) (lf 7231754255613330292744) (lf 3162371) (lf 3162371))) (node (node (lf 12147925139) (lf 8412490002516081475612) (lf 107764488405060) (lf 12147925139)) (node (lf 1098979476296319124) (lf 981886979388538938) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15034212570) (lf 1130485979774369812) (lf 15034212570) (lf 15034212570)) (node (lf 3309873) (lf 101164197412872) (lf 3309873) (lf 3309873))) (node (node (lf 15944663597068) (lf 6715425585324827770924) (lf 15944663597068) (lf 15944663597068)) (node (lf 4362469408) (lf 981901273039798344) (lf 4362469408) (lf 4362469408)) (node (lf 1108012517094375590) (lf 134700912672800) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1116978478823964700) (lf 104463000223756) (lf 1116978478823964700) (lf 1116978478823964700)))) (node (node (node (lf 2483200005) (lf 112159514787912) (lf 104464745021466) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 9150422829054728552500) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 99740291233317385855918090) (lf 1117009263874359380) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007253) (lf 138004682702958) (lf 2007253) (lf 2007253))) (node (node (lf 647199) (lf 1035947770391609434) (lf 891817190964641830) (lf 647199)) (node (lf 1450033) (lf 100062672257078) (lf 1450033) (lf 1450033)) (node (lf 121510330671253) (lf 1103473177297993736) (lf 121510330671253) (lf 121510330671253)) (node (lf 3293449) (lf 6124994647185017716744) (lf 3293449) (lf 3293449))) (node (node (lf 1237015) (lf 8043600157037493141532) (lf 972886383914582086) (lf 1237015)) (node (lf 7010591510958326464662) (lf 12483117114) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305049) (lf 1130493676490096662) (lf 15101305049) (lf 15101305049)) (node (lf 3178841) (lf 7969885227341442498568) (lf 3178841) (lf 3178841))) (node (node (lf 6375596055) (lf 9150404810258172526636) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 1035947767908483144) (lf 5033746499) (lf 5033746499)) (node (lf 60480320979018) (lf 1103500666968145956) (lf 60480320979018) (lf 60480320979018)) (node (lf 1116987274648551468) (lf 7305793435686459179020) (lf 1116987274648551468) (lf 1116987274648551468)))) (node (node (node (lf 581639) (lf 954875280248963148) (lf 7305649331493499338784) (lf 581639)) (node (lf 12416589961) (lf 1116991671688036404) (lf 12416589961) (lf 12416589961)) (node (lf 112713566560397) (lf 136354743648356) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121139288) (lf 134703328591940) (lf 8121139288) (lf 8121139288))) (node (node (lf 3288473613) (lf 1080987065200279648) (lf 108863999754282) (lf 3288473613)) (node (lf 16174686381) (lf 119858981978166) (lf 16174686381) (lf 16174686381)) (node (lf 16711950553) (lf 1103503963624030216) (lf 16711950553) (lf 16711950553)) (node (lf 3326229) (lf 720650714149552136) (lf 3326229) (lf 3326229))) (node (node (lf 14564139159) (lf 8412634117704157593628) (lf 8191327254005001420868) (lf 14564139159)) (node (lf 12953526453) (lf 12885491776) (lf 12953526453) (lf 12953526453)) (node (lf 15504007331) (lf 137998776467478) (lf 15504007331) (lf 15504007331)) (node (lf 1105931) (lf 6493920523659648335884) (lf 1105931) (lf 1105931))) (node (node (lf 87046201075363972919820304) (lf 8412634126500250615852) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 46734412161093) (lf 1117024657037197384) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960551) (lf 1130525563401519142) (lf 7449960551) (lf 7449960551)) (node (lf 98963160465419) (lf 828750302298767380) (lf 98963160465419) (lf 98963160465419))))) (node (node (node (node (lf 286731) (lf 1116992772475125814) (lf 891794097059708948) (lf 286731)) (node (lf 12013854883) (lf 981879283881033772) (lf 12013854883) (lf 12013854883)) (node (lf 56630151028807) (lf 1026932872340865100) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175194289) (lf 138004682096682) (lf 16175194289) (lf 16175194289))) (node (node (lf 1155085) (lf 1080980466318344203) (lf 1071946878649974820) (lf 1155085)) (node (lf 26941055131661) (lf 981883681927544884) (lf 26941055131661) (lf 26941055131661)) (node (lf 16107962572) (lf 1117012562409242714) (lf 16107962572) (lf 16107962572)) (node (lf 7986864223) (lf 1130534363252768862) (lf 7986864223) (lf 7986864223))) (node (node (lf 14161191059) (lf 131950724382826) (lf 8781560002974881234992) (lf 14161191059)) (node (lf 12282388627) (lf 1035927976967716918) (lf 12282388627) (lf 12282388627)) (node (lf 15101305037) (lf 134702523580428) (lf 15101305037) (lf 15101305037)) (node (lf 3227943) (lf 891787497708011528) (lf 3227943) (lf 3227943))) (node (node (lf 50031738724379) (lf 8412724189696705167388) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115691372719) (lf 8855473088855513284672) (lf 106115691372719) (lf 106115691372719)) (node (lf 65428391780391) (lf 137999447048224) (lf 65428391780391) (lf 65428391780391)) (node (lf 1008892084880637963) (lf 6493974566855176880140) (lf 1008892084880637963) (lf 1008892084880637963)))) (node (node (node (lf 1335443) (lf 954868683447631936) (lf 891795196571336726) (lf 1335443)) (node (lf 12148056197) (lf 6863008549512073887796) (lf 12148056197) (lf 12148056197)) (node (lf 48933166948361) (lf 981901274113589332) (lf 48933166948361) (lf 48933166948361)) (node (lf 2056439) (lf 16443228344) (lf 2056439) (lf 2056439))) (node (node (lf 7526974222789667537028) (lf 16107233392) (lf 1071947978161602598) (lf 7526974222789667537028)) (node (lf 3288719403) (lf 7822257256844736544822) (lf 3288719403) (lf 3288719403)) (node (lf 48933972369477) (lf 9150666050922397696102) (lf 48933972369477) (lf 48933972369477)) (node (lf 3227907) (lf 8190984947447971807240) (lf 3227907) (lf 3227907))) (node (node (lf 117110136283283) (lf 810733699665920028) (lf 108864000032838) (lf 117110136283283)) (node (lf 1499191) (lf 1080966172667084858) (lf 1499191) (lf 1499191)) (node (lf 14967062686) (lf 138001058529300) (lf 14967062686) (lf 14967062686)) (node (lf 3342661) (lf 909831587460890632) (lf 3342661) (lf 3342661))) (node (node (lf 121506840682637) (lf 8412526040109193527340) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691323553) (lf 116555346772040) (lf 106115691323553) (lf 106115691323553)) (node (lf 66527500755045) (lf 134701180600356) (lf 66527500755045) (lf 66527500755045)) (node (lf 94567328710700) (lf 7305703363693911605260) (lf 94567328710700) (lf 94567328710700)))) (node (node (node (lf 11074084997) (lf 1138760) (lf 104465416192026) (lf 11074084997)) (node (lf 15503581351) (lf 8043645206227906461748) (lf 15503581351) (lf 15503581351)) (node (lf 112163810721930) (lf 126458467762266) (lf 112163810721930) (lf 112163810721930)) (node (lf 8121147495) (lf 138002266832970) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 1080983764853276683) (lf 7453376409769309945894) (lf 1187975)) (node (lf 62126769446957) (lf 112162400469046) (lf 62126769446957) (lf 62126769446957)) (node (lf 9003002017000365523092) (lf 1103478674856214536) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3244301) (lf 7969669054559328321544) (lf 3244301) (lf 3244301))) (node (node (lf 10671546515) (lf 9150404801462079504412) (lf 972888582937837642) (lf 10671546515)) (node (lf 9076653869361651826838) (lf 981886980462428218) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821409) (lf 134702523662358) (lf 17248821409) (lf 17248821409)) (node (lf 3318163) (lf 7969903241739952013320) (lf 3318163) (lf 3318163))) (node (node (lf 12819095703) (lf 864785691287486508) (lf 12819095703) (lf 12819095703)) (node (lf 13624713411) (lf 123152416637000) (lf 13624713411) (lf 13624713411)) (node (lf 16175177957) (lf 137999715991588) (lf 16175177957) (lf 16175177957)) (node (lf 837768496066019380) (lf 8781541968785162420236) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 1630343) (lf 1026932874287022156) (lf 747685506053357600) (lf 1630343)) (node (lf 101166211170440) (lf 918833287144243252) (lf 101166211170440) (lf 101166211170440)) (node (lf 13758931085) (lf 16107044970) (lf 13758931085) (lf 13758931085)) (node (lf 1153058410315284664) (lf 1103500669249847366) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 9731940489) (lf 1117015862219309152) (lf 130854232637482) (lf 9731940489)) (node (lf 12953460881) (lf 12214681654) (lf 12953460881) (lf 12953460881)) (node (lf 52232909840411) (lf 1103512759717183496) (lf 52232909840411) (lf 52232909840411)) (node (lf 3277079) (lf 7231862342004387381256) (lf 3277079) (lf 3277079))) (node (node (lf 12416360585) (lf 8412670146501176623132) (lf 7969903275824812474438) (lf 12416360585)) (node (lf 1581241) (lf 112163071557696) (lf 1581241) (lf 1581241)) (node (lf 57731139264549) (lf 137999715434522) (lf 57731139264549) (lf 57731139264549)) (node (lf 774704907143184412) (lf 7305577262904345001996) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 15100813471) (lf 8043735273822407524396) (lf 15100813471) (lf 15100813471)) (node (lf 97926090784102505085681668) (lf 8412670172889455689804) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7449927727) (lf 1130534359494672422) (lf 7449927727) (lf 7449927727)) (node (lf 1080962875944468532) (lf 7453205263087864905748) (lf 1080962875944468532) (lf 1080962875944468532))))) (node (node (node (node (lf 548899) (lf 12483387450) (lf 1071938082557460500) (lf 548899)) (node (lf 29140078338083) (lf 8486511174787770613804) (lf 29140078338083) (lf 29140078338083)) (node (lf 12027736546106338197510) (lf 9150621000632472748108) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 974947) (lf 138001461411888) (lf 974947) (lf 974947))) (node (node (lf 80999653353768227677749252) (lf 14630838362) (lf 972878685588357156) (lf 80999653353768227677749252)) (node (lf 26391299309580) (lf 8486511179185817124916) (lf 26391299309580) (lf 26391299309580)) (node (lf 16107962512) (lf 9150612004428334268512) (lf 16107962512) (lf 16107962512)) (node (lf 901214) (lf 5534653800828964536328) (lf 901214) (lf 901214))) (node (node (lf 1220629) (lf 1117024658312331376) (lf 108864403341382) (lf 1220629)) (node (lf 1482805) (lf 1116992771199942710) (lf 1482805) (lf 1482805)) (node (lf 14832738461) (lf 1103490769752735756) (lf 14832738461) (lf 14832738461)) (node (lf 3162411) (lf 7231916385199915925512) (lf 3162411) (lf 3162411))) (node (node (lf 85232590831888008332066826) (lf 8486529180390187106332) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864796144299327646) (lf 9150666030031676768320) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 127008828350631) (lf 138001461280800) (lf 127008828350631) (lf 127008828350631)) (node (lf 1026906486276390940) (lf 7305631306099873546252) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1089541) (lf 981890277923356683) (lf 87963749056538) (lf 1089541)) (node (lf 125905692565637) (lf 100067638165556) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 1008922871877861460) (lf 1663051) (lf 1663051)) (node (lf 2056419) (lf 138001998348358) (lf 2056419) (lf 2056419))) (node (node (lf 139275) (lf 16644137080) (lf 882806693175001126) (lf 139275)) (node (lf 7449468971) (lf 9150449851752004452406) (lf 7449468971) (lf 7449468971)) (node (lf 48384216547396) (lf 1103463281693196296) (lf 48384216547396) (lf 48384216547396)) (node (lf 3293443) (lf 6124985639985762959368) (lf 3293443) (lf 3293443))) (node (node (lf 12147925125) (lf 8412526031313100505116) (lf 1071975470918910040) (lf 12147925125)) (node (lf 531454995955236886) (lf 116560715481146) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53332622901280) (lf 1130514567077117972) (lf 53332622901280) (lf 53332622901280)) (node (lf 3260743) (lf 1071961174046523400) (lf 3260743) (lf 3260743))) (node (node (lf 120956816359564) (lf 819749695013699628) (lf 120956816359564) (lf 120956816359564)) (node (lf 869299194036617376) (lf 15033172040) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66527500755017) (lf 138001058660388) (lf 66527500755017) (lf 66527500755017)) (node (lf 1008900880973791243) (lf 972878683977744396) (lf 1008900880973791243) (lf 1008900880973791243)))) (node (node (node (lf 13221601413) (lf 125353386082376) (lf 122058139484186) (lf 13221601413)) (node (lf 12416508069) (lf 954862082686779444) (lf 12416508069) (lf 12416508069)) (node (lf 42336231399437) (lf 125359358771296) (lf 42336231399437) (lf 42336231399437)) (node (lf 7986798647) (lf 16845881448) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433739) (lf 1117012562409111563) (lf 8781559997477323096102) (lf 1433739)) (node (lf 11216124826914795126800) (lf 116560447045686) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 66526963769429) (lf 138001461084168) (lf 66526963769429) (lf 66526963769429)) (node (lf 3244303) (lf 891787497707880456) (lf 3244303) (lf 3244303))) (node (node (lf 819742003734659206) (lf 105563585773596) (lf 1071975471321563224) (lf 819742003734659206)) (node (lf 136901614297269) (lf 9150593969139103825978) (lf 136901614297269) (lf 136901614297269)) (node (lf 7181475939) (lf 1130511268676403222) (lf 7181475939) (lf 7181475939)) (node (lf 3285391) (lf 999873891047030792) (lf 3285391) (lf 3285391))) (node (node (lf 1318945) (lf 11543314476) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 125351439925320) (lf 14161600707) (lf 14161600707)) (node (lf 15906676909) (lf 134702523793446) (lf 15906676909) (lf 15906676909)) (node (lf 954862086377865268) (lf 81366679240724) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 9740205138888510980100) (lf 1080976070084001868) (lf 101165808025632) (lf 9740205138888510980100)) (node (lf 58827026571307) (lf 8486457135990288580660) (lf 58827026571307) (lf 58827026571307)) (node (lf 130305886822541) (lf 8486511200076538052698) (lf 130305886822541) (lf 130305886822541)) (node (lf 2056411) (lf 138001997692998) (lf 2056411) (lf 2056411))) (node (node (lf 11879456905) (lf 125353654567012) (lf 118760007204906) (lf 11879456905)) (node (lf 1466419) (lf 8412697182392592056374) (lf 1466419) (lf 1466419)) (node (lf 51683154018330) (lf 1130485979237498892) (lf 51683154018330) (lf 51683154018330)) (node (lf 3195163) (lf 6494001586253917896712) (lf 3195163) (lf 3195163))) (node (node (lf 14563942537) (lf 9150539909450900865052) (lf 972886378143219782) (lf 14563942537)) (node (lf 1531963) (lf 119859653066816) (lf 1531963) (lf 1531963)) (node (lf 55531914428452) (lf 16845832218) (lf 55531914428452) (lf 55531914428452)) (node (lf 819740903416971292) (lf 666609717644263436) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 106113677893777) (lf 954857686116761644) (lf 106113677893777) (lf 106113677893777)) (node (lf 125908377247941) (lf 9150539935839179931724) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957436235950) (lf 16845832234) (lf 131957436235950) (lf 131957436235950)) (node (lf 864791193341919286) (lf 792714901499232276) (lf 864791193341919286) (lf 864791193341919286))))) (node (node (node (node (lf 1204357) (lf 1035930178205564986) (lf 7305658333195195957270) (lf 1204357)) (node (lf 11611185315) (lf 8855464070661142249516) (lf 11611185315) (lf 11611185315)) (node (lf 126457193447558) (lf 123159530176596) (lf 126457193447558) (lf 126457193447558)) (node (lf 811059) (lf 1130512369932877872) (lf 811059) (lf 811059))) (node (node (lf 95118293082253) (lf 15033171979) (lf 891817190830424100) (lf 95118293082253)) (node (lf 130304007577741) (lf 8486529193584326639668) (lf 130304007577741) (lf 130304007577741)) (node (lf 5704933395) (lf 1035953265735155812) (lf 5704933395) (lf 5704933395)) (node (lf 17248952545) (lf 6124949611188743929864) (lf 17248952545) (lf 17248952545))) (node (node (lf 46732801122309) (lf 7527046286976412385308) (lf 12752191592) (lf 46732801122309)) (node (lf 29140413874196) (lf 8043645209526441345082) (lf 29140413874196) (lf 29140413874196)) (node (lf 6510338079) (lf 1130525561656688652) (lf 6510338079) (lf 6510338079)) (node (lf 3178801) (lf 882806691161735176) (lf 3178801) (lf 3178801))) (node (node (lf 18143888236557) (lf 8855473069064303984668) (lf 18143888236557) (lf 18143888236557)) (node (lf 1581121) (lf 1026932871938015304) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 1130512368859136032) (lf 135805189808295) (lf 135805189808295)) (node (lf 85771235967004) (lf 7969732107153134878732) (lf 85771235967004) (lf 85771235967004)))) (node (node (node (lf 4630585349) (lf 105562445267008) (lf 891800691847462938) (lf 4630585349)) (node (lf 30239724199971) (lf 819754095341912116) (lf 30239724199971) (lf 30239724199971)) (node (lf 58829979639883) (lf 9150611997831264501844) (lf 58829979639883) (lf 58829979639883)) (node (lf 1728691) (lf 138003608961118) (lf 1728691) (lf 1728691))) (node (node (lf 647185) (lf 1026940570868416602) (lf 999900283486847014) (lf 647185)) (node (lf 16040468655) (lf 981884780365283382) (lf 16040468655) (lf 16040468655)) (node (lf 119311307530437) (lf 137997836304392) (lf 119311307530437) (lf 119311307530437)) (node (lf 3178761) (lf 7969660047360073564168) (lf 3178761) (lf 3178761))) (node (node (lf 117108525670533) (lf 6863008536317934354460) (lf 891820491110137924) (lf 117108525670533)) (node (lf 105015642841255) (lf 8855392020763685584954) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321433) (lf 137998642249748) (lf 15101321433) (lf 15101321433)) (node (lf 3195211) (lf 8191237149027105013768) (lf 3195211) (lf 3195211))) (node (node (lf 2214846487) (lf 8264961094718503436332) (lf 2214846487) (lf 2214846487)) (node (lf 1153027619828400288) (lf 16107044936) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 66528037642313) (lf 1130511269615927332) (lf 66528037642313) (lf 66528037642313)) (node (lf 94565113888779) (lf 909831587729326092) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 1105927) (lf 9060565064) (lf 12751536154) (lf 1105927)) (node (lf 12416508041) (lf 1026919677798449204) (lf 12416508041) (lf 12416508041)) (node (lf 5167939596) (lf 136354475212896) (lf 5167939596) (lf 5167939596)) (node (lf 2039929) (lf 1103492972534120516) (lf 2039929) (lf 2039929))) (node (node (lf 783713206245867654) (lf 1035951068926492768) (lf 909823886718533674) (lf 783713206245867654)) (node (lf 12953460911) (lf 8486457137089800208438) (lf 12953460911) (lf 12953460911)) (node (lf 1549304248486494280) (lf 1103492968507588616) (lf 1549304248486494280) (lf 1549304248486494280)) (node (lf 3178773) (lf 7231844327605877866504) (lf 3178773) (lf 3178773))) (node (node (lf 10805764233) (lf 1026906483658915868) (lf 7453376426261984362564) (lf 10805764233)) (node (lf 1515703) (lf 8855473085556978401338) (lf 1515703) (lf 1515703)) (node (lf 15504023779) (lf 1103500666028621846) (lf 15504023779) (lf 15504023779)) (node (lf 3187075) (lf 5903624713299868942348) (lf 3187075) (lf 3187075))) (node (node (lf 53330676293661) (lf 1035922479140896812) (lf 53330676293661) (lf 53330676293661)) (node (lf 8338874188302428700867) (lf 1080990361923141704) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129856929895) (lf 1130511269750145062) (lf 62129856929895) (lf 62129856929895)) (node (lf 1008905281906409524) (lf 891794094777647124) (lf 1008905281906409524) (lf 1008905281906409524)))) (node (node (node (lf 1187977) (lf 14227767307) (lf 891800694129475616) (lf 1187977)) (node (lf 58827831894059) (lf 119858847760436) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449731147) (lf 8486529214475047567450) (lf 7449731147) (lf 7449731147)) (node (lf 2056413) (lf 134703731245130) (lf 2056413) (lf 2056413))) (node (node (lf 1450129) (lf 1117018059967332363) (lf 891813893100847152) (lf 1450129)) (node (lf 3557187603) (lf 9150566945342316298294) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967399051466) (lf 1130491476795719692) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3211553) (lf 7305658325498614562824) (lf 3211553) (lf 3211553))) (node (node (lf 972865490509791368) (lf 126454307012636) (lf 1071967769371410506) (lf 972865490509791368)) (node (lf 3959767066) (lf 12885770304) (lf 3959767066) (lf 3959767066)) (node (lf 1099008066820260004) (lf 138001997414426) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 918820090991050763) (lf 747674506507796492) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 8265006124671624773776) (lf 123156845821996) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026937276964839618) (lf 126457528238156) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16040902830) (lf 138001863180330) (lf 16040902830) (lf 16040902830)) (node (lf 954863185889493046) (lf 8781442893991406600212) (lf 954863185889493046) (lf 954863185889493046)))))) (node (node (node (node (node (lf 548869) (lf 1035927979182309430) (lf 882786897804951572) (lf 548869)) (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 1026937276964839556) (lf 8486511192379956658252) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 7584202800) (lf 138003608223786) (lf 7584202800) (lf 7584202800))) (node (node (lf 614411) (lf 1026937272601968724) (lf 104464610836516) (lf 614411)) (node (lf 90068884532267569981440010) (lf 131953475846196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15101173905) (lf 8855473103149164445786) (lf 15101173905) (lf 15101173905)) (node (lf 2007261) (lf 1103512765085892696) (lf 2007261) (lf 2007261))) (node (node (lf 1812127763) (lf 1117019160754192486) (lf 7969885249331675054128) (lf 1812127763)) (node (lf 12148170899) (lf 8486529194683838267446) (lf 12148170899) (lf 12148170899)) (node (lf 14832853197) (lf 137998104870924) (lf 14832853197) (lf 14832853197)) (node (lf 3227941) (lf 792708304429465608) (lf 3227941) (lf 3227941))) (node (node (lf 32437673631771) (lf 8486484144393913319452) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115691405495) (lf 9150566950839874437184) (lf 106115691405495) (lf 106115691405495)) (node (lf 61029942616135) (lf 138004682096666) (lf 61029942616135) (lf 61029942616135)) (node (lf 10470121500) (lf 891789696731136012) (lf 10470121500) (lf 10470121500)))) (node (node (node (lf 1204363) (lf 1116994971498381370) (lf 882787997316579350) (lf 1204363)) (node (lf 12148121765) (lf 1080958476085968940) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964745) (lf 136353669906516) (lf 48933166964745) (lf 48933166964745)) (node (lf 2007267) (lf 134701986414640) (lf 2007267) (lf 2007267))) (node (node (lf 112711552835717) (lf 15436177510) (lf 972867686445547556) (lf 112711552835717)) (node (lf 129753983254668) (lf 1116991671688314932) (lf 129753983254668) (lf 129753983254668)) (node (lf 14698569923) (lf 9150666049822886068324) (lf 14698569923) (lf 14698569923)) (node (lf 3187075) (lf 7305541231908302716936) (lf 3187075) (lf 3187075))) (node (node (lf 14295408787) (lf 8486276978811053899804) (lf 909835988728627270) (lf 14295408787)) (node (lf 9002839869819446395028) (lf 1008908577555415098) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123160269373598) (lf 1103472078591655956) (lf 123160269373598) (lf 123160269373598)) (node (lf 3350935) (lf 1071957875511640072) (lf 3350935) (lf 3350935))) (node (node (lf 17594132365324) (lf 7822230229749414133804) (lf 17594132365324) (lf 17594132365324)) (node (lf 106115691389105) (lf 1008922871206674504) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108016365720617126) (lf 137999447556128) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 810742500255236140) (lf 909804095509184524) (lf 810742500255236140) (lf 810742500255236140)))) (node (node (node (lf 4630683653) (lf 116557292929096) (lf 12348375066) (lf 4630683653)) (node (lf 12282290339) (lf 864790089333997620) (lf 12282290339) (lf 12282290339)) (node (lf 99740291233317385788735498) (lf 9150666041026793046100) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007221) (lf 134703329296452) (lf 2007221) (lf 2007221))) (node (node (lf 647215) (lf 119853881704455) (lf 999903582021730342) (lf 647215)) (node (lf 35737416622125) (lf 1080963973643829302) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002018649834406084) (lf 1130494775062216712) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326217) (lf 855766401699463176) (lf 3326217) (lf 3326217))) (node (node (lf 10256632915856606773254) (lf 8412535038512355262492) (lf 999907981678854214) (lf 10256632915856606773254)) (node (lf 9076653869361651925158) (lf 136351925076026) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304993) (lf 1130494776001740822) (lf 15101304993) (lf 15101304993)) (node (lf 3277145) (lf 8191246156226359771144) (lf 3277145) (lf 3277145))) (node (node (lf 10805829783) (lf 837764093523214380) (lf 10805829783) (lf 10805829783)) (node (lf 5570650179) (lf 1117012562409111624) (lf 5570650179) (lf 5570650179)) (node (lf 60480320978986) (lf 1103503965503078436) (lf 60480320978986) (lf 60480320978986)) (node (lf 1116987273641295883) (lf 7453376395475658784780) (lf 1116987273641295883) (lf 1116987273641295883)))) (node (node (node (lf 1122439) (lf 13691347020) (lf 738678306798600224) (lf 1122439)) (node (lf 828759099600830600) (lf 7822338320538517733428) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130305886871693) (lf 15435907174) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121024600) (lf 1103512763743715396) (lf 8121024600) (lf 8121024600))) (node (node (lf 2214731785) (lf 1117015860944044039) (lf 111063023042602) (lf 2214731785)) (node (lf 106114751766673) (lf 123157516910646) (lf 106114751766673) (lf 106114751766673)) (node (lf 136354476007636) (lf 1130525561388253192) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162391) (lf 738665108498317320) (lf 3162391) (lf 3162391))) (node (node (lf 10805747849) (lf 8486421093999130017820) (lf 972885278631592004) (lf 10805747849)) (node (lf 1515701) (lf 981890277923422272) (lf 1515701) (lf 1515701)) (node (lf 1035953273856082082) (lf 1130534358420930582) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 126452897726475) (lf 828743704692031500) (lf 126452897726475) (lf 126452897726475))) (node (node (lf 10805829789) (lf 8486421102795223040044) (lf 10805829789) (lf 10805829789)) (node (lf 55530505183301) (lf 116561923440716) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960527) (lf 134701315325990) (lf 7449960527) (lf 7449960527)) (node (lf 98965375500340) (lf 855771900062990356) (lf 98965375500340) (lf 98965375500340))))) (node (node (node (node (lf 548875) (lf 864793392365174842) (lf 909808495569223700) (lf 548875)) (node (lf 15235080355) (lf 8855419034664868462636) (lf 15235080355) (lf 15235080355)) (node (lf 12027628456416746422278) (lf 9150611993433217990732) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 16175177905) (lf 134702523875376) (lf 16175177905) (lf 16175177905))) (node (node (lf 42334217707533) (lf 1080980468130512980) (lf 855780697229885476) (lf 42334217707533)) (node (lf 24741897609229) (lf 8855419039062914973748) (lf 24741897609229) (lf 24741897609229)) (node (lf 15034056848) (lf 9150666044325327929434) (lf 15034056848) (lf 15034056848)) (node (lf 7919747166) (lf 134706147213416) (lf 7919747166) (lf 7919747166))) (node (node (lf 12013723795) (lf 136347495776267) (lf 972874283515314224) (lf 12013723795)) (node (lf 12550824099) (lf 8855473083357955145782) (lf 12550824099) (lf 12550824099)) (node (lf 15101304989) (lf 138001058463756) (lf 15101304989) (lf 15101304989)) (node (lf 3260711) (lf 909801896485928968) (lf 3260711) (lf 3260711))) (node (node (lf 50031738740763) (lf 8486511165991677591580) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911309487) (lf 9150620994035402981440) (lf 105015911309487) (lf 105015911309487)) (node (lf 61029808136231) (lf 1130500274231050272) (lf 61029808136231) (lf 61029808136231)) (node (lf 1008892087766876188) (lf 828750301761896460) (lf 1008892087766876188) (lf 1008892087766876188)))) (node (node (node (lf 1597587) (lf 12886007872) (lf 972859989864153110) (lf 1597587)) (node (lf 15369412773) (lf 819754093060210740) (lf 15369412773) (lf 15369412773)) (node (lf 57729259970569) (lf 8855419056655101018196) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023651) (lf 16845881528) (lf 2023651) (lf 2023651))) (node (node (lf 7527046280383705464964) (lf 16643981319) (lf 828759099599880230) (lf 7527046280383705464964)) (node (lf 3288719399) (lf 9150422830154240180278) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369429) (lf 1117024657037197418) (lf 48933972369429) (lf 48933972369429)) (node (lf 3252619) (lf 630578721601978376) (lf 3252619) (lf 3252619))) (node (node (lf 10537312389) (lf 7527082315773431414812) (lf 1071965575314260038) (lf 10537312389)) (node (lf 65424633159703) (lf 1116994970222919738) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843297) (lf 138001461182484) (lf 1843297) (lf 1843297)) (node (lf 3162439) (lf 972881982244192264) (lf 3162439) (lf 3162439))) (node (node (lf 87971467526284) (lf 810742498040643628) (lf 87971467526284) (lf 87971467526284)) (node (lf 106115288670369) (lf 1080980466318344264) (lf 106115288670369) (lf 106115288670369)) (node (lf 57731273498697) (lf 137999715483684) (lf 57731273498697) (lf 57731273498697)) (node (lf 954857688331354156) (lf 7969786150348663422988) (lf 954857688331354156) (lf 954857688331354156)))) (node (node (node (lf 13221568645) (lf 119856096297032) (lf 1071953475719790618) (lf 13221568645)) (node (lf 15503646887) (lf 8265006135112823734324) (lf 15503646887) (lf 15503646887)) (node (lf 119860459298954) (lf 14630600794) (lf 119860459298954) (lf 119860459298954)) (node (lf 8121147447) (lf 138003206357080) (lf 8121147447) (lf 8121147447))) (node (node (lf 1302673) (lf 1080983766665396314) (lf 7969885243834116915238) (lf 1302673)) (node (lf 62125695672337) (lf 8265060179407863906358) (lf 62125695672337) (lf 62125695672337)) (node (lf 9003002018649834291348) (lf 1130500272620437512) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3260685) (lf 675614717875765256) (lf 3260685) (lf 3260685))) (node (node (lf 12282159251) (lf 837755297430192156) (lf 111063425941578) (lf 12282159251)) (node (lf 106115288719541) (lf 8855419042361449857082) (lf 106115288719541) (lf 106115288719541)) (node (lf 9445746397716005191840) (lf 138001058545686) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3342687) (lf 909801898499457032) (lf 3342687) (lf 3342687))) (node (node (lf 14966579351) (lf 105564659515436) (lf 14966579351) (lf 14966579351)) (node (lf 14161584323) (lf 1080987063388209224) (lf 14161584323) (lf 14161584323)) (node (lf 16175177933) (lf 1130534359360454692) (lf 16175177933) (lf 16175177933)) (node (lf 864790093830291508) (lf 909804097522712588) (lf 864790093830291508) (lf 864790093830291508)))) (node (node (node (lf 1122313) (lf 1026932871938015243) (lf 7305703374689027883040) (lf 1122313)) (node (lf 101166882275464) (lf 9150503893848021368884) (lf 101166882275464) (lf 101166882275464)) (node (lf 14832738445) (lf 16643981418) (lf 14832738445) (lf 14832738445)) (node (lf 9445854497302812229816) (lf 1103503967784779846) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 10805715085) (lf 1035953267681312868) (lf 107764890763306) (lf 10805715085)) (node (lf 16174817457) (lf 131953610063926) (lf 16174817457) (lf 16174817457)) (node (lf 50033349713947) (lf 1130534357481406472) (lf 50033349713947) (lf 50033349713947)) (node (lf 3293463) (lf 7305649318299359805448) (lf 3293463) (lf 3293463))) (node (node (lf 14563844233) (lf 8486457122796149047324) (lf 909835983359918150) (lf 14563844233)) (node (lf 16711688377) (lf 8043699256020504772672) (lf 16711688377) (lf 16711688377)) (node (lf 57731139018789) (lf 137999849668634) (lf 57731139018789) (lf 57731139018789)) (node (lf 810733698323546123) (lf 7453151215494289850380) (lf 810733698323546123) (lf 810733698323546123))) (node (node (lf 10805813393) (lf 8265096202707324796972) (lf 10805813393) (lf 10805813393)) (node (lf 117111747289283) (lf 8486457149184428113996) (lf 117111747289283) (lf 117111747289283)) (node (lf 110620845065368920025317422) (lf 134701985955882) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1116991672695062580) (lf 8781370836397368541204) (lf 1116991672695062580) (lf 1116991672695062580))))) (node (node (node (node (lf 77978150488493595035746308) (lf 981886979388424203) (lf 7305631311597431685142) (lf 77978150488493595035746308)) (node (lf 55528894341157) (lf 1008900881645305900) (lf 55528894341157) (lf 55528894341157)) (node (lf 13356253318) (lf 1117004865827848268) (lf 13356253318) (lf 13356253318)) (node (lf 974931) (lf 1103489672657010736) (lf 974931) (lf 974931))) (node (node (lf 81000833945388945089052676) (lf 14630469643) (lf 101166076461092) (lf 81000833945388945089052676)) (node (lf 24741830492172) (lf 1008905279691817012) (lf 24741830492172) (lf 24741830492172)) (node (lf 1728595) (lf 8855473106447699329120) (lf 1728595) (lf 1728595)) (node (lf 17249018097) (lf 630578716367486984) (lf 17249018097) (lf 17249018097))) (node (node (lf 29139004465171) (lf 6641602571436743295004) (lf 111063426596938) (lf 29139004465171)) (node (lf 29140480991253) (lf 9150666024534118629430) (lf 29140480991253) (lf 29140480991253)) (node (lf 1826911) (lf 1130512367516958732) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 7969786148149640167432) (lf 3195179) (lf 3195179))) (node (node (lf 85232590957989897410068490) (lf 8855464061865049227292) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 864796144299262110) (lf 954875276826345544) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 135805726941383) (lf 1103489671583268896) (lf 135805726941383) (lf 135805726941383)) (node (lf 1035913685262712860) (lf 7453205258689818394636) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 872488965) (lf 981890281211904064) (lf 101165807435802) (lf 872488965)) (node (lf 125906229436549) (lf 8043600170231632674868) (lf 125906229436549) (lf 125906229436549)) (node (lf 50033081294923) (lf 9150593983432754987092) (lf 50033081294923) (lf 50033081294923)) (node (lf 2056371) (lf 134703731900490) (lf 2056371) (lf 2056371))) (node (node (lf 139271) (lf 1008926169741606919) (lf 891813892429758502) (lf 139271)) (node (lf 7449468967) (lf 918834384642572342) (lf 7449468967) (lf 7449468967)) (node (lf 48384216547348) (lf 1130484879457419272) (lf 48384216547348) (lf 48384216547348)) (node (lf 3318163) (lf 7231790284410349322248) (lf 3318163) (lf 3318163))) (node (node (lf 14295408773) (lf 8486313007608072929308) (lf 122058139566174) (lf 14295408773)) (node (lf 105015777091751) (lf 8265096210403906191418) (lf 105015777091751) (lf 105015777091751)) (node (lf 6510329888) (lf 1103500665894404116) (lf 6510329888) (lf 6510329888)) (node (lf 3293511) (lf 7305793433487435923464) (lf 3293511) (lf 3293511))) (node (node (lf 990879889489035404) (lf 7822239236948668891180) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1153027620231119024) (lf 15301640264) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66528037642341) (lf 134702926430244) (lf 66528037642341) (lf 66528037642341)) (node (lf 1008900883859898412) (lf 101164465848332) (lf 1008900883859898412) (lf 1008900883859898412)))) (node (node (node (lf 11074183301) (lf 125353654517832) (lf 12348882970) (lf 11074183301)) (node (lf 11208532105) (lf 12080185396) (lf 11208532105) (lf 11208532105)) (node (lf 5167988804) (lf 126458870415456) (lf 5167988804) (lf 5167988804)) (node (lf 16712130791) (lf 138004682752110) (lf 16712130791) (lf 16712130791))) (node (node (lf 1302663) (lf 1117012563684425818) (lf 972868785957175334) (lf 1302663)) (node (lf 11216124835161333678096) (lf 8043735279319965663286) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426865737) (lf 1103489669972656136) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260687) (lf 972852292208508936) (lf 3260687) (lf 3260687))) (node (node (lf 10805764245) (lf 954848888547246108) (lf 122058542219358) (lf 10805764245)) (node (lf 12953526455) (lf 8855464078357723643962) (lf 12953526455) (lf 12953526455)) (node (lf 7181492323) (lf 1103490770423824406) (lf 7181492323) (lf 7181492323)) (node (lf 3309935) (lf 1071931485487693832) (lf 3309935) (lf 3309935))) (node (node (lf 35736342749213) (lf 981879282807144492) (lf 35736342749213) (lf 35736342749213)) (node (lf 15235342531) (lf 1080989262411497544) (lf 15235342531) (lf 15235342531)) (node (lf 15906480301) (lf 138001058676774) (lf 15906480301) (lf 15906480301)) (node (lf 12080021515) (lf 101165002080276) (lf 12080021515) (lf 12080021515)))) (node (node (node (lf 1188989884648439812) (lf 1117004865827602443) (lf 7305793446681575456800) (lf 1188989884648439812)) (node (lf 58826892337187) (lf 954862084163272756) (lf 58826892337187) (lf 58826892337187)) (node (lf 8707854107422429315212) (lf 1008926170412744794) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056379) (lf 1103512763877933126) (lf 2056379) (lf 2056379))) (node (node (lf 1187977) (lf 1080989262411497483) (lf 12751536170) (lf 1187977)) (node (lf 3691421747) (lf 8486484158687564480566) (lf 3691421747) (lf 3691421747)) (node (lf 50033282596890) (lf 134699569856524) (lf 50033282596890) (lf 50033282596890)) (node (lf 3244315) (lf 828753600028393480) (lf 3244315) (lf 3244315))) (node (node (lf 14564139169) (lf 119857237147676) (lf 999907975907491910) (lf 14564139169)) (node (lf 32439015923739) (lf 123158187999296) (lf 32439015923739) (lf 32439015923739)) (node (lf 57181383196708) (lf 16845881370) (lf 57181383196708) (lf 57181383196708)) (node (lf 864776894657298443) (lf 8781316788803793485836) (lf 864776894657298443) (lf 864776894657298443))) (node (node (lf 123708011454621) (lf 8855392013067104190508) (lf 123708011454621) (lf 123708011454621)) (node (lf 117111747289221) (lf 119860458373196) (lf 117111747289221) (lf 117111747289221)) (node (lf 131957436235950) (lf 16443228202) (lf 131957436235950) (lf 131957436235950)) (node (lf 100064618414134) (lf 81370840121364) (lf 100064618414134) (lf 100064618414134))))) (node (node (node (node (lf 1335429) (lf 102263910383674) (lf 747680008495218710) (lf 1335429)) (node (lf 12148056227) (lf 9150611975841031946284) (lf 12148056227) (lf 12148056227)) (node (lf 48933166964805) (lf 125358553464916) (lf 48933166964805) (lf 48933166964805)) (node (lf 679987) (lf 1130514568956166192) (lf 679987) (lf 679987))) (node (node (lf 112710479126669) (lf 15033524320) (lf 909831589339938852) (lf 112710479126669)) (node (lf 130303739076749) (lf 1026919678201331764) (lf 130303739076749) (lf 130303739076749)) (node (lf 12470404363979179180050) (lf 8855473108646722584676) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 17248952513) (lf 630578717441228808) (lf 17248952513) (lf 17248952513))) (node (node (lf 10182981046450943836164) (lf 7822194192156302082076) (lf 130854635896942) (lf 10182981046450943836164)) (node (lf 3557064724) (lf 9150449853951027707962) (lf 3557064724) (lf 3557064724)) (node (lf 6376087583) (lf 134699570495500) (lf 6376087583) (lf 6376087583)) (node (lf 3211569) (lf 891813890416492552) (lf 3211569) (lf 3211569))) (node (node (lf 15944730714125) (lf 9150620974244193681436) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362469408) (lf 1035940071326974024) (lf 4362469408) (lf 4362469408)) (node (lf 1108016365720846534) (lf 1130514567882424352) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1080949679992307723) (lf 828753600296828940) (lf 1080949679992307723) (lf 1080949679992307723)))) (node (node (node (lf 1409392645) (lf 1080969471201902603) (lf 909815090625380378) (lf 1409392645)) (node (lf 10846928735012479320070) (lf 8855256909476329340980) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 58829979607107) (lf 1035944469642133588) (lf 58829979607107) (lf 58829979607107)) (node (lf 9224480056518695862450) (lf 16443179112) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 385031) (lf 1026940568519524363) (lf 101166210678822) (lf 385031)) (node (lf 12819226791) (lf 1008906378532159542) (lf 12819226791) (lf 12819226791)) (node (lf 117112149942421) (lf 1103469878763061256) (lf 117112149942421) (lf 117112149942421)) (node (lf 3211529) (lf 8191020976244990836744) (lf 3211529) (lf 3211529))) (node (node (lf 117110136348821) (lf 819740898920677404) (lf 972885284402954308) (lf 117110136348821)) (node (lf 105015642841239) (lf 9150539925943575281722) (lf 105015642841239) (lf 105015642841239)) (node (lf 17248821471) (lf 1130534358286712852) (lf 17248821471) (lf 17248821471)) (node (lf 3260747) (lf 882780300735184904) (lf 3260747) (lf 3260747))) (node (node (lf 6375612447) (lf 8486322023603420708908) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 16643981384) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860028488) (lf 1103490771363348516) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 94567328989228) (lf 999903580276899852) (lf 94567328989228) (lf 94567328989228)))) (node (node (node (lf 73735) (lf 9329000520) (lf 130854635290650) (lf 73735)) (node (lf 12416589989) (lf 1035926877187407924) (lf 12416589989) (lf 12416589989)) (node (lf 13758980293) (lf 126459138850916) (lf 13758980293) (lf 13758980293)) (node (lf 66528440295513) (lf 1103500669115629636) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 1187857) (lf 123152416636939) (lf 972874282441244714) (lf 1187857)) (node (lf 16174686383) (lf 954863183674900534) (lf 16174686383) (lf 16174686383)) (node (lf 136904298930389) (lf 1130514566271811592) (lf 136904298930389) (lf 136904298930389)) (node (lf 3195157) (lf 7305631303900850290696) (lf 3195157) (lf 3195157))) (node (node (lf 14563942551) (lf 1035913683047874588) (lf 7969885260326791331908) (lf 14563942551)) (node (lf 16711622839) (lf 9150620990736868098106) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 1130522263792844822) (lf 15369789635) (lf 15369789635)) (node (lf 3219847) (lf 6051198665889813790732) (lf 3219847) (lf 3219847))) (node (node (lf 53330676293649) (lf 1080958476085690412) (lf 53330676293649) (lf 53330676293649)) (node (lf 1613893) (lf 1117019159478976584) (lf 1613893) (lf 1613893)) (node (lf 7584211051) (lf 1103490771497566246) (lf 7584211051) (lf 7584211051)) (node (lf 1026919677798285323) (lf 909808493555564564) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 1138699) (lf 14228217940) (lf 972865487422292000) (lf 1138699)) (node (lf 58827831861283) (lf 123157382692916) (lf 58827831861283) (lf 58827831861283)) (node (lf 6375989319) (lf 1026940568922259546) (lf 6375989319) (lf 6375989319)) (node (lf 2105589) (lf 138002266128458) (lf 2105589) (lf 2105589))) (node (node (lf 1204243) (lf 1117018061242564708) (lf 972878686393663536) (lf 1204243)) (node (lf 3959873587) (lf 8412724203990356328502) (lf 3959873587) (lf 3959873587)) (node (lf 1126020867820241098) (lf 1103472078054785036) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3244321) (lf 7453232278088559411208) (lf 3244321) (lf 3244321))) (node (node (lf 972878685320429716) (lf 10469851164) (lf 999917871512141912) (lf 972878685320429716)) (node (lf 32438948806682) (lf 131954281152576) (lf 32438948806682) (lf 32438948806682)) (node (lf 1099004218327990436) (lf 138002265882650) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 918820095219302428) (lf 76968632729612) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 2617548835) (lf 125355869110316) (lf 2617548835) (lf 2617548835)) (node (lf 954875284410613892) (lf 13691076684) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1974385) (lf 134703462531114) (lf 1974385) (lf 1974385)) (node (lf 12214951990) (lf 972878684514615316) (lf 12214951990) (lf 12214951990)))))) (node (node (node (node (node (lf 286727) (lf 100064887128118) (lf 7969885233938512265236) (lf 286727)) (node (lf 12013838499) (lf 8265123224305089069100) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 9150593979034708475980) (lf 1630279) (lf 1630279)) (node (lf 7584153648) (lf 16442523690) (lf 7584153648) (lf 7584153648))) (node (node (lf 1155211) (lf 1035944471856726100) (lf 972867685371428900) (lf 1155211)) (node (lf 1417261) (lf 136351522422836) (lf 1417261) (lf 1417261)) (node (lf 16174915729) (lf 9150621008329054142554) (lf 16174915729) (lf 16174915729)) (node (lf 1941725) (lf 134705073422430) (lf 1941725) (lf 1941725))) (node (node (lf 10134659219) (lf 131948912394247) (lf 891809490222497840) (lf 10134659219)) (node (lf 12550856883) (lf 8855464076158700388406) (lf 12550856883) (lf 12550856883)) (node (lf 14832853149) (lf 1103478675124649996) (lf 14832853149) (lf 14832853149)) (node (lf 3162407) (lf 101164196904968) (lf 3162407) (lf 3162407))) (node (node (lf 32437539397651) (lf 981870487788011548) (lf 32437539397651) (lf 32437539397651)) (node (lf 106115691405487) (lf 8412724209487914467392) (lf 106115691405487) (lf 106115691405487)) (node (lf 61029942616103) (lf 1130493677161185312) (lf 61029942616103) (lf 61029942616103)) (node (lf 981870486713761803) (lf 909804095509053452) (lf 981870486713761803) (lf 981870486713761803)))) (node (node (node (lf 1335435) (lf 105562444988480) (lf 7969885235038023893014) (lf 1335435)) (node (lf 11611185285) (lf 1116987273641803820) (lf 11611185285) (lf 11611185285)) (node (lf 57729259986953) (lf 8265123246295321624660) (lf 57729259986953) (lf 57729259986953)) (node (lf 2007251) (lf 138000521297968) (lf 2007251) (lf 2007251))) (node (node (lf 112711552966797) (lf 868363) (lf 101166210170918) (lf 112711552966797)) (node (lf 1062946280693858444) (lf 9150666023434607001652) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569875) (lf 1080990361923174502) (lf 14698569875) (lf 14698569875)) (node (lf 3195139) (lf 7453115184498247565320) (lf 3195139) (lf 3195139))) (node (node (lf 99516339626131) (lf 8855211860285916020764) (lf 972886383511928902) (lf 99516339626131)) (node (lf 1098977826827436180) (lf 1026922976333332538) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 123160269373598) (lf 1103478675661520916) (lf 123160269373598) (lf 123160269373598)) (node (lf 3195205) (lf 882809989696618504) (lf 3195205) (lf 3195205))) (node (node (lf 88521223348365) (lf 8043591158634331406380) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115691389089) (lf 1026937269984591944) (lf 106115691389089) (lf 106115691389089)) (node (lf 9076870067985174806694) (lf 1130534359092019232) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 837764098019508268) (lf 972854491231895564) (lf 837764098019508268) (lf 837764098019508268)))) (node (node (node (lf 4630814725) (lf 116557561364552) (lf 12751028250) (lf 4630814725)) (node (lf 15503515811) (lf 7822284277342989189172) (lf 15503515811) (lf 15503515811)) (node (lf 120410282221763) (lf 123159932829786) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023543) (lf 138001864179780) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 119855827992666) (lf 104464745562150) (lf 81605370723245044590002182)) (node (lf 62126769446959) (lf 1116992771199664182) (lf 62126769446959) (lf 62126769446959)) (node (lf 9003002018649834406036) (lf 134699301552136) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3178765) (lf 7231799291609604079624) (lf 3178765) (lf 3178765))) (node (node (lf 1252017190627065862) (lf 8486322014807327686684) (lf 108864402686022) (lf 1252017190627065862)) (node (lf 9076653869361651925142) (lf 8412697184591615311930) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248821465) (lf 137998775959574) (lf 17248821465) (lf 17248821465)) (node (lf 3211615) (lf 891787499989942280) (lf 3211615) (lf 3211615))) (node (node (lf 12819112095) (lf 8486340038001930223660) (lf 12819112095) (lf 12819112095)) (node (lf 6644392003) (lf 1026943867054456904) (lf 6644392003) (lf 6644392003)) (node (lf 60480320782378) (lf 1130525563267301412) (lf 60480320782378) (lf 60480320782378)) (node (lf 1116987274916986924) (lf 7969885229540465754124) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1237127) (lf 981896878281670732) (lf 828753601639006240) (lf 1237127)) (node (lf 101166882275492) (lf 8412634130898297126964) (lf 101166882275492) (lf 101166882275492)) (node (lf 14832738501) (lf 131956831289446) (lf 14832738501) (lf 14832738501)) (node (lf 141303956054201) (lf 1130534361507938372) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 3288473609) (lf 1117015861950873696) (lf 118759604551722) (lf 3288473609)) (node (lf 132504104607917) (lf 125356540198966) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 134699302060040) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 6493992579054663139336) (lf 3211543) (lf 3211543))) (node (node (lf 12416458901) (lf 9150503880653881835548) (lf 999906876395864132) (lf 12416458901)) (node (lf 16711622837) (lf 1026926274868215872) (lf 16711622837) (lf 16711622837)) (node (lf 1876069) (lf 134700912082970) (lf 1876069) (lf 1876069)) (node (lf 136348770959367) (lf 855765302456254476) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 106113677910173) (lf 9150503889449974857772) (lf 106113677910173) (lf 106113677910173)) (node (lf 55531042054213) (lf 8043735291414593568844) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960495) (lf 137999850209318) (lf 7449960495) (lf 7449960495)) (node (lf 1080962875676033076) (lf 7231844334202947633172) (lf 1080962875676033076) (lf 1080962875676033076))))) (node (node (node (node (lf 286739) (lf 102263910105146) (lf 972858890352525332) (lf 286739)) (node (lf 1017911383462019235) (lf 9150566939844758159404) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 98531217785703672605851654) (lf 1035940071595622476) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17248952497) (lf 138001058758704) (lf 17248952497) (lf 17248952497))) (node (node (lf 42333143932933) (lf 1117009263874179083) (lf 7969786163542802956324) (lf 42333143932933)) (node (lf 26941055082509) (lf 9150566944242804670516) (lf 26941055082509) (lf 26941055082509)) (node (lf 16107798672) (lf 8486529217773582450784) (lf 16107798672) (lf 16107798672)) (node (lf 966766) (lf 138004682096744) (lf 966766) (lf 966766))) (node (node (lf 14161207443) (lf 136348770959466) (lf 8781650074967428808752) (lf 14161207443)) (node (lf 12550824083) (lf 9150620988537844842550) (lf 12550824083) (lf 12550824083)) (node (lf 14832804045) (lf 138001461116940) (lf 14832804045) (lf 14832804045)) (node (lf 3309863) (lf 1071931485487185928) (lf 3309863) (lf 3309863))) (node (node (lf 50031738707987) (lf 1008892085552283676) (lf 50031738707987) (lf 50031738707987)) (node (lf 7084410014100092207262) (lf 1080969471202246720) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 131407143526599) (lf 134702523744288) (lf 131407143526599) (lf 131407143526599)) (node (lf 1026906486007955484) (lf 855771899526119436) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 1597603) (lf 12885426187) (lf 999881587628425238) (lf 1597603)) (node (lf 15369281669) (lf 7527091336166825705524) (lf 15369281669) (lf 15369281669)) (node (lf 57730333745161) (lf 9150566961834990714964) (lf 57730333745161) (lf 57730333745161)) (node (lf 2023635) (lf 134703329247300) (lf 2023635) (lf 2023635))) (node (node (lf 7527046286980976582794) (lf 16644104312) (lf 8781442903887011250214) (lf 7527046286980976582794)) (node (lf 7449485359) (lf 864791188845625398) (lf 7449485359) (lf 7449485359)) (node (lf 46734814781461) (lf 1103458883646619656) (lf 46734814781461) (lf 46734814781461)) (node (lf 3260675) (lf 666607513386516488) (lf 3260675) (lf 3260675))) (node (node (lf 12147990677) (lf 7822230220953321111580) (lf 111063023288394) (lf 12147990677)) (node (lf 64874877435942) (lf 918836585679126586) (lf 64874877435942) (lf 64874877435942)) (node (lf 53332690018337) (lf 1103489670777962516) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211591) (lf 999903580008464392) (lf 3211591) (lf 3211591))) (node (node (lf 120957017759892) (lf 8855247897879028072492) (lf 120957017759892) (lf 120957017759892)) (node (lf 141300197695665) (lf 1117009263874179144) (lf 141300197695665) (lf 141300197695665)) (node (lf 66528037642343) (lf 1103478676735262756) (lf 66528037642343) (lf 66528037642343)) (node (lf 11543863340) (lf 8781442889593360089100) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 10000375941) (lf 123154362794056) (lf 12752191514) (lf 10000375941)) (node (lf 8486322024707295297670) (lf 8412580087702768582708) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119860392116362) (lf 131956025983066) (lf 119860392116362) (lf 119860392116362)) (node (lf 974951) (lf 138003609010270) (lf 974951) (lf 974951))) (node (node (lf 1433745) (lf 1117012562409111559) (lf 891803992664358950) (lf 1433745)) (node (lf 62126769446929) (lf 8486421108292781178934) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777753) (lf 134702523547656) (lf 1777753) (lf 1777753)) (node (lf 3162383) (lf 720650709317664776) (lf 3162383) (lf 3162383))) (node (node (lf 12282224791) (lf 9150422815860589019164) (lf 999917877283504216) (lf 12282224791)) (node (lf 12416639157) (lf 9150566947541339553850) (lf 12416639157) (lf 12416639157)) (node (lf 1859683) (lf 138001461198870) (lf 1859683) (lf 1859683)) (node (lf 3342697) (lf 8191327221019652587528) (lf 3342697) (lf 3342697))) (node (node (lf 14966841503) (lf 8043645201829859950636) (lf 14966841503) (lf 14966841503)) (node (lf 15235326147) (lf 1117015860944044104) (lf 15235326147) (lf 15235326147)) (node (lf 16175177901) (lf 137999849701414) (lf 16175177901) (lf 16175177901)) (node (lf 98965106786356) (lf 972854492306014220) (lf 98965106786356) (lf 98965106786356)))) (node (node (node (lf 1188959098322862084) (lf 112157300195339) (lf 792721502327144480) (lf 1188959098322862084)) (node (lf 101166882259080) (lf 116560312827956) (lf 101166882259080) (lf 101166882259080)) (node (lf 15906480269) (lf 136355548954736) (lf 15906480269) (lf 15906480269)) (node (lf 1121531563521802424) (lf 1130525565549002822) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 11879456909) (lf 1035953267949748324) (lf 108864402407466) (lf 11879456909)) (node (lf 16174686353) (lf 136351656640566) (lf 16174686353) (lf 16174686353)) (node (lf 51683154083914) (lf 1103463281961631756) (lf 51683154083914) (lf 51683154083914)) (node (lf 3326231) (lf 738665112659066888) (lf 3326231) (lf 3326231))) (node (node (lf 14564139157) (lf 954848890023739420) (lf 8781560015069509140550) (lf 14564139157)) (node (lf 16711688377) (lf 9150503900445091135552) (lf 16711688377) (lf 16711688377)) (node (lf 57181383442500) (lf 16844668954) (lf 57181383442500) (lf 57181383442500)) (node (lf 810733704162213916) (lf 7969660049559096819724) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 12953329821) (lf 8412670155297269645356) (lf 12953329821) (lf 12953329821)) (node (lf 125907840311491) (lf 954875278302806092) (lf 125907840311491) (lf 125907840311491)) (node (lf 132507192058031) (lf 138000520839210) (lf 132507192058031) (lf 132507192058031)) (node (lf 1116991671687872523) (lf 828753600833699860) (lf 1116991671687872523) (lf 1116991671687872523))))) (node (node (node (node (lf 1106053) (lf 981886982677020730) (lf 720658410730946582) (lf 1106053)) (node (lf 10773132750418740527108) (lf 9150593961442522431532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 126457193447558) (lf 9150666036628746534988) (lf 126457193447558) (lf 126457193447558)) (node (lf 974899) (lf 1130511270421233712) (lf 974899) (lf 974899))) (node (node (lf 81000834017446539126980612) (lf 14630871130) (lf 1071957877390688292) (lf 81000834017446539126980612)) (node (lf 26391299260428) (lf 8855446060660679245876) (lf 26391299260428) (lf 26391299260428)) (node (lf 6107603027) (lf 9150621011627589025888) (lf 6107603027) (lf 6107603027)) (node (lf 17249018081) (lf 5903588682303826657288) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801122323) (lf 6715389547731715719196) (lf 118760007991384) (lf 46732801122323)) (node (lf 3557179428) (lf 864793387868880954) (lf 3557179428) (lf 3557179428)) (node (lf 6510338139) (lf 1130514566540247052) (lf 6510338139) (lf 6510338139)) (node (lf 3244331) (lf 792708308187611144) (lf 3244331) (lf 3244331))) (node (node (lf 1286173) (lf 9150611967044938924060) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 13690830920) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 135805726941351) (lf 1130511269347491872) (lf 135805726941351) (lf 135805726941351)) (node (lf 1035913685531148316) (lf 720652913172807692) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1409359877) (lf 1035933476740448320) (lf 104464342319130) (lf 1409359877)) (node (lf 8412526040113556504708) (lf 8264961099116549947444) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829040083011) (lf 8486529211176512684116) (lf 58829040083011) (lf 58829040083011)) (node (lf 1859795) (lf 138002266783818) (lf 1859795) (lf 1859795))) (node (node (lf 253969) (lf 1008926172358901850) (lf 909828290939273254) (lf 253969)) (node (lf 11879702695) (lf 954863182198407222) (lf 11879702695) (lf 11879702695)) (node (lf 46734747664404) (lf 1103464381204840456) (lf 46734747664404) (lf 46734747664404)) (node (lf 3326211) (lf 7305577260705321746440) (lf 3326211) (lf 3326211))) (node (node (lf 14295670933) (lf 810733701947621404) (lf 1071978769453793374) (lf 14295670933)) (node (lf 105015777091735) (lf 8412670162993851039802) (lf 105015777091735) (lf 105015777091735)) (node (lf 6510280736) (lf 1130525562193559572) (lf 6510280736) (lf 6510280736)) (node (lf 3342663) (lf 7453367386077380771848) (lf 3342663) (lf 3342663))) (node (node (lf 1302559) (lf 100067101294636) (lf 1302559) (lf 1302559)) (node (lf 1153027620231119008) (lf 15435874376) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 62129454227529) (lf 138001461313572) (lf 62129454227529) (lf 62129454227529)) (node (lf 1026915282369413164) (lf 1071957875780075532) (lf 1026915282369413164) (lf 1026915282369413164)))) (node (node (node (lf 13221666949) (lf 126452897726536) (lf 108864402407450) (lf 13221666949)) (node (lf 12416589991) (lf 981883680853655604) (lf 12416589991) (lf 12416589991)) (node (lf 5167988748) (lf 15033253984) (lf 5167988748) (lf 5167988748)) (node (lf 16712130743) (lf 1103490773510832196) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433735) (lf 1026943867054456843) (lf 101166881308714) (lf 1433735)) (node (lf 11879702701) (lf 8265096208204882935862) (lf 11879702701) (lf 11879702701)) (node (lf 66526963769417) (lf 1103490769484300296) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293455) (lf 6125039683181291503624) (lf 3293455) (lf 3293455))) (node (node (lf 10134659209) (lf 10469572636) (lf 1071978769856446558) (lf 10134659209)) (node (lf 12953526455) (lf 9150611983537613340730) (lf 12953526455) (lf 12953526455)) (node (lf 7181459523) (lf 1130512368188047382) (lf 7181459523) (lf 7181459523)) (node (lf 3342703) (lf 5534689831825006821388) (lf 3342703) (lf 3342703))) (node (node (lf 53328528793629) (lf 1008900880974020652) (lf 53328528793629) (lf 53328528793629)) (node (lf 14161633475) (lf 1117018059967332424) (lf 14161633475) (lf 14161633475)) (node (lf 1080994217999302828) (lf 138001461329958) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 12080734260) (lf 104463536963604) (lf 12080734260) (lf 12080734260)))) (node (node (node (lf 1188989885118226438) (lf 1117004867103031372) (lf 882793494874718240) (lf 1188989885118226438)) (node (lf 58827831877675) (lf 8855392017465150701620) (lf 58827831877675) (lf 58827831877675)) (node (lf 5302214727) (lf 8855446081551400173658) (lf 5302214727) (lf 5302214727)) (node (lf 2105595) (lf 1130534361642156102) (lf 2105595) (lf 2105595))) (node (node (lf 11879587985) (lf 1080989264223535204) (lf 130854635290666) (lf 11879587985)) (node (lf 3959857203) (lf 981884781439172662) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029675210) (lf 137998104739852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3277083) (lf 855775197792616456) (lf 3277083) (lf 3277083))) (node (node (lf 14564139145) (lf 123155772080156) (lf 1071965570348154950) (lf 14564139145)) (node (lf 3959832618) (lf 125357211287616) (lf 3959832618) (lf 3959832618)) (node (lf 125909316706469) (lf 134703328296986) (lf 125909316706469) (lf 125909316706469)) (node (lf 864776899690758172) (lf 7305586270103599759372) (lf 864776899690758172) (lf 864776899690758172))) (node (node (lf 12953329809) (lf 9150539918246993887276) (lf 12953329809) (lf 12953329809)) (node (lf 125907840311429) (lf 123158993305676) (lf 125907840311429) (lf 125907840311429)) (node (lf 16108085422) (lf 16845881386) (lf 16108085422) (lf 16108085422)) (node (lf 100064886849590) (lf 7453277320681902964756) (lf 100064886849590) (lf 100064886849590))))) (node (node (node (node (lf 1597573) (lf 1080966174479351866) (lf 8781442895090918227990) (lf 1597573)) (node (lf 15369281699) (lf 1035922479409578028) (lf 15369281699) (lf 15369281699)) (node (lf 57729259987013) (lf 126458065109076) (lf 57729259987013) (lf 57729259987013)) (node (lf 64877763379250) (lf 1103500667773452336) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 112711552868493) (lf 15301959780) (lf 1071961175925571620) (lf 112711552868493)) (node (lf 96768634421388) (lf 9150611980239078457396) (lf 96768634421388) (lf 96768634421388)) (node (lf 14698586323) (lf 9150621013826612281444) (lf 14698586323) (lf 14698586323)) (node (lf 17248821441) (lf 6493884492663606050824) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182981059645083369476) (lf 94568469331996) (lf 891820490707484740) (lf 10182981059645083369476)) (node (lf 99517816152213) (lf 954865381221662778) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913153249393756454942) (lf 137998105378828) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3244337) (lf 972878683709308936) (lf 3244337) (lf 3244337))) (node (node (lf 18143888187405) (lf 1116978477548781596) (lf 18143888187405) (lf 18143888187405)) (node (lf 532528) (lf 1117004865827602504) (lf 532528) (lf 532528)) (node (lf 1108016365720846502) (lf 1103500666699710496) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1080949681804935196) (lf 7305658327697637818380) (lf 1080949681804935196) (lf 1080949681804935196)))) (node (node (node (lf 2483134469) (lf 1116998270033264704) (lf 87967909806106) (lf 2483134469)) (node (lf 10847144907794593103878) (lf 9150404814656219037748) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99739700883462732043010058) (lf 8855473099850629562452) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2040053) (lf 16845832296) (lf 2040053) (lf 2040053))) (node (node (lf 647175) (lf 1026940571136852058) (lf 1071957877524906022) (lf 647175)) (node (lf 16040452263) (lf 1026920777310076982) (lf 16040452263) (lf 16040452263)) (node (lf 121510599237829) (lf 1103472077786349576) (lf 121510599237829) (lf 121510599237829)) (node (lf 3227913) (lf 666607518621007880) (lf 3227913) (lf 3227913))) (node (node (lf 117110136283269) (lf 7822239228152575868956) (lf 999906882167226436) (lf 117110136283269)) (node (lf 105015642742935) (lf 123157785346106) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101321377) (lf 137998775828502) (lf 15101321377) (lf 15101321377)) (node (lf 3342667) (lf 8781532959386884407304) (lf 3342667) (lf 3342667))) (node (node (lf 2080595991) (lf 819749697295401004) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 1008926169741606984) (lf 4765294659) (lf 4765294659)) (node (lf 61030076801099) (lf 1130512369127571492) (lf 61030076801099) (lf 61030076801099)) (node (lf 1080958477897957420) (lf 104463000731660) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 188423) (lf 131950724382792) (lf 891820483057057818) (lf 188423)) (node (lf 11879620745) (lf 98963160629300) (lf 11879620745) (lf 11879620745)) (node (lf 14832738507) (lf 15301689444) (lf 14832738507) (lf 14832738507)) (node (lf 66528373178456) (lf 1103503967650562116) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 1140957193) (lf 123154631311456) (lf 1071953475719790634) (lf 1140957193)) (node (lf 12953460909) (lf 8855392018564662329398) (lf 12953460909) (lf 12953460909)) (node (lf 15101272277) (lf 1103500665089097736) (lf 15101272277) (lf 15101272277)) (node (lf 3227925) (lf 7453205256490795139080) (lf 3227925) (lf 3227925))) (node (node (lf 12416376969) (lf 1080949679992668188) (lf 891820485338775620) (lf 12416376969)) (node (lf 16711622839) (lf 1116994970223198266) (lf 16711622839) (lf 16711622839)) (node (lf 15369789603) (lf 1130525562327777302) (lf 15369789603) (lf 15369789603)) (node (lf 112159246352395) (lf 6124985642184786214924) (lf 112159246352395) (lf 112159246352395))) (node (node (lf 10625612834976808796176) (lf 1116987273641525292) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 42336097181763) (lf 131948912394312) (lf 42336097181763) (lf 42336097181763)) (node (lf 7584211047) (lf 1130512369261789222) (lf 7584211047) (lf 7584211047)) (node (lf 1026919680415924276) (lf 1071938082556821524) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 106507) (lf 981901276328181844) (lf 828753601907441700) (lf 106507)) (node (lf 90067113590792198824411146) (lf 125356405981236) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7449731143) (lf 8855464095949909688410) (lf 7449731143) (lf 7449731143)) (node (lf 2105581) (lf 1130534361910591562) (lf 2105581) (lf 2105581))) (node (node (lf 1543675923) (lf 126453166194790) (lf 101166881767472) (lf 1543675923)) (node (lf 12282405043) (lf 1008906379203444790) (lf 12282405043) (lf 12282405043)) (node (lf 1126021967331868874) (lf 1130493675819008012) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3277089) (lf 7969741112153366380552) (lf 3277089) (lf 3277089))) (node (node (lf 972878684649324680) (lf 131951865233436) (lf 8781650096957661364312) (lf 972878684649324680)) (node (lf 137451705688242) (lf 136352327729216) (lf 137451705688242) (lf 137451705688242)) (node (lf 9003074083391570215076) (lf 138003608223770) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 954848892238331932) (lf 101164465209356) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 2885984291) (lf 126455380754476) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878448541828) (lf 131955086458956) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 62129856913457) (lf 138001997414442) (lf 62129856913457) (lf 62129856913457)) (node (lf 981884783653765174) (lf 999903580813770772) (lf 981884783653765174) (lf 981884783653765174)))))))
set_option maxRecDepth 524288 in
private def p34576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xaac04182870cea078c1c8839b05a21c6c352846b08c21a8c3898e671cfe09fc01d83c1030e00528f8c673241247ec8f8440ba476361490b832b248233b402e8185053238a470582ab08161a943728707072637ac19f8d65242234f60df81448817485c91d8185053238a49208ced01ce01742058da71c160aac14386750c6a18ac35d871b00de48941688037073634f41ca8167057a0d2290bc40b1b4e19d490b8390a44b01740aa806f006e34f2205c40b248233b2205d23b030a382c91e82bd1bd6080414c8e290556020c33a81e307220e6c20541e3a476061414c8e291c160804155832b244a078a920c2611c8548fe3ad8706a47b074c91d8185053219dc33a8399072a0d541dd523b9a42061491b92331b4e038403f86791c160a9491d81cf03963a2c6b28d8500be47ec4909227018e0ac41288deaa477061491b82b90cea484c1ca52398eba1bca91bc679054548d60c286790cea0334067839505ca03c4151473d8eb61cb2358c75d0da100260c986f30dee1aa435886d10e7a031c004843ea467071c33a82b907560e520c2c1851c8548c6082805f010619d43399227018e09c4139819116961bc428b86a524571be40f05227820a017c91551ffa3fe066c0438d20a43f0e6415c83baa3ef18d4315806700d20d248fb41859c1619d490f92231b4e061471483a507220cac19b83351aca37ac02f820105620974131823d1b9a33b4383803901ca1a9435d806ea44719d40e383a7072906167058185051237341458d2100a2021c155921f1b4e24841308ced244e065c05491f506560cdc19a8d851aca37ac08282012445489e02e80e912420aac0419227039e072c7458d651b0a47ec917c105245b031c915c6d324531ab43748146a44f0aac041867507320e5419a839b1bd60804205521f830a382c0418675019e034c15482bd057237ac714820105120a2c6e68d2100a202a40cb921f07220e6c1d38da708160984676440b81d2248403081df0df21bf435286ad0d9e1c1c35f80c7047e01dc0378583081600ec73b84171ccd487e06780d31c16061415c8e29051237341458d2100a202a415e8deb04020aa419583371aca098467692251b4e069c90f522580c208f438386a50d76039c4909223000201ba911c061028a08f4910c6eb0ea61c3290fcd85020a06fc0308d3d04c233b401b80e7243b0514037921b8dca1d6c35d52198eba1b720c2c673030a27e290bc3a71c8548561ad8348a4270e94721491f88c211320c2c91f0ce606142958e8aa41f483c908c1051b0906160c284eb1b09483e02f867507220e5419582a9057a05246f586ed040208f4906c6b50e1d06160c289fd1402482e2a985c2923f19ec33980cd01a2073c0e38e8b1b0a369c27591ff1cfe113448f84610361480638780c70d6a1b5a8f8d1951d153a3e33a8337074e0e42490c1b91b090e4e100823c83c70e4c6b241858cea19cc7478391073647d490080d301b20aa415e82b91bd638a470580610402020c0f180b705a21c6c352871304fe47c474585271b0a06340dc81851b4e07d449051f1838236120f1c39b0cf219cc319862303c6369c8ca8e8b23f6482407180e71a4233b48f880ad08d615e2904c2d1240f031c902c71b24071d6c36741e38ce603a4168871b0e421a9435886cf0dfe031c8fd8e8b0a4e14b40f191ff1b09480674791f50cea19e433986330c460e6406881b7039e072c0e38e8b1aca361408292011cfe113c1e58578a40336146d391ff23f6020433d867309d624840c981b1035e1bdc02780ad0d62114439e843f078211ac73351ff832e06640cd8d3d1a4247f602780a8a3f719cc23e847923f339dc8dd8e7ea3ef19d406a80d7073147d633a80cd019e0e62747ce8f0cee18ac311835d0cd547ce1dd8394a3e319e43198623009601342bf4e8fa3d218cc31186790af615e44ef91f114463a3c33c86770b6228a4308841704be39dc2138ceca3e318cc315824d0b3d47be327868ea3db08b48dc51eb8c9219828f4c6490d1d479e19a8e4287270cdc7214391872603641c851e58ca21a3a1c5c2c10bf5083633c867707160bb42fd86108417082c106863ca38f144c8e351e3822605ea8f0c6490d21476e32291daa3bf0b0c1cf51dd81f207ea8edc2ff0645476631f86950cd519a631f86950cd1475e31f835f0cdd47561048030a3a704bc31f830106d20c8a8e8c1ed026206ba8e7c1db074147363288690a397190c18081370645472631f8668870319d41c051c783e602740d851c58c6618948c851c38c5a189426e86970cd14706328832ea37f006c01683fc840f081c1c151bd87a211228ddc08907a2113a8dcc64506c20c82338c6970ce146de16991b58e0e1d6c38d43838cea0e0a8d9c73323631d4c37551af86020c82104c207041218f28d6c06b082946ae0e48524a3531a6433851a78caa19ba8d2c5170a69468e27391952331468606580d503f5467e31f867088930224224519d8a961514344519b8a7a14e4344519999ba13ac67251978c8a08b42c0519381120f2c8c9441780d60f2420b5195839214fc293519388ba1122111c235044600c28c8c5130d11463e21c84eea31b142c344518b887213d28c4c64d0cc5461e25084a3006146163318617062d451617e8376a18b455c8a2858d2189460e5b184d716e9460655c84d715c9) (ReplayFast.packedGroup 6 0x1cd270bc06100c6377a311c201047d02ce00481851ba247c492980b301ba188c6f78e8f009208040e58d71056a485438486a91c2e496290ac2b500c2495a747cccd01ca3634747826c9c2f021c92a87150e76247c70e85c109d60a0422182871b631144056491f810e19cc48f4623a4a602dc0c280091ba20ad40308d491bde08043118ccd01ca363490a8d71047a0414920870c8c4700240c291f124a6037470780491ba237bc04386790c6618ac31182610b3e389c6d8857b0542161c70b80aca4bf09dc5ad4e1788d6118470b8e1d0ada170464d525d8cee19d431a862b06920eec1c8525b8786104a929c18524aa00246e882b500c2494c0db8d710102031c36986ad0e16389c2c3823f040237ba929c0091ba206149298def04020ad403092571ae2495415a80610e161ab436980c70382496605f8e22a4a702046b852158cea0cac9298390a3e3061492a80091ba20ad40308d0900fe37bc8f89259242a031c3398d71038214ac711525984020ad403086d30d5a1c2c92bc23f0b0e389a8f8d1f10cea0e4468480e11b1a494e1d38e0ea3e300248f88184a42b01fc0db81c7018e03846c651f19ba237bc10082b500c20cac11e870b0d5a1b4c684807f24aa18d431591f1018e03846c6925324294956339847b08fe38748dd8e1aa4a7342403f8673232a388c24080c701be056c666523b8b820f0c2758444a3e319cc6b881c10372388c8ca8d8c817f19cc29540098cea0af400481b7072a0e641aa833f0cee0eec339923a801306148f88009246e0af40348675017e071c9118399049a383c686828b19fe494607c80da99ff1ef42f187b8817f0af433b8675017e0eec1c88395067e073c70782b30106343414580e31c763534240805f018e1b3c352871b05a617fc71f40bf8566020c15e867504a60cd412d839107320e6c0e781cb017e49440f18cfb19e633fc8f98cb0a4a336346d88ccd23e635220f1c0830516038c00340bf8ce602fc23d848108fe078c927d1bb1cdd47c615e81850cea37cc19a91f1073149360828d6e9af735ec8dd8d7ca49701bc0008144a4231b2438ec75d0e39330604480da801300241298009030a19dc33a8cc1036e073c0e581c707760e4419582551a9a383c9179210a487490c06352498eb21ba25c5cb8f0bc62e2a923c6790cee1842922c7590da54846668805f055e039c6b99211020a490e36a9241a3620512660c2bd1982021c03480daa47b1ad4391523ba32a35fe91a8d7f038634fa91ac1bf0382357a918c005081d001e157867305a2482438d800700be018c3528d471aae1c4c8dd82810b823562917c081010635ba004c2bd010e01a433a800907320cd466080daa44b021c0d391fca4071cec2204d878eb61b92004c185036e073c0e581c723e2020c15980091b62350c6b58d871b8e03a42409216801306148f882b30106071c0e581cf036e00246c68d491c4612048f992031999485e02f922ea407096c70751f380be00e40728dbb80de031c05ad2030d7500260c282bd001247c40ff82b30106071c0e581cf036e19e415080690cea19cc319862b051202d48f983350722093c1cd82d10b3a1c6c8dd86a50e260a042e08d5900be078a05ac0870ce602d40748dbb123e3672908cd4d1c76017c24080c6a3e7021c3398d4d00be36ec48f8e36a3e3071c0e581cf036e37bc6b78d471c0a362c157808100be120407480c70d9e1a9438d8df3055e19d419a839107360b546e5c5ff1c111bde3a986f69b770acc041867308f6170450582810e2a1aa436880c701d235a42758da0801300bc00e8679057a021c15081850cee19d43398245048e0e448fa8399073602b405481b7039e072c0e38451032e113c1dd825b0c2200246dd8d491a8634fc6ac8d5f051217042758a0a9b77017c0f185c11b7628942ef8a1e9b77170423d86731b760a246b58dc71b9613ac2ff8c889b7736346b88ccd1c46039491840098012351a660c6770cea033407691f2924336ec66084211b7d078e15980831c3a37046ce8e79051203a424092088013362c6f78d6f1c0a380407482af0102041424084eb0011061633c818503c60a844908deb1c85399e0ff808308d611847338e7f008e0f0400a4e298b06104a6f5c675074a33b619a83909243078c0c2867919da24846d39233054133b66f5923b010e48d433a91f11c520ae46769211072a0e94909d1f701b5484670582b10106018433a81cf1d1647ec06386d30d5a1c2c1c9832b242533b60c291f11c5248cc6d3867501ca33b490781cb2422484e9098390a42318d431582630691483e15c867505be0e528f8c1e3030a19e416182a088170ab40308675018e4824369839b0d5a0e44385832b0479078e91d8185050e19d414c8e0b1c52020c15581e3036e073c0e581c71d1635946d391fb00be03a406386d30d5a1c2c2058deb2412479e1c98d8587360cac1c8440b83c606dc91d81851c16020c14c8e290556073c74591fb0396359402f81c71b4e03a406386cf0d4a1c6c14382d10cea0e6c8f3839083c748ec0c282991c52382c1558083050e19dc33a8d8503c60af41cc8395066a0cfc1cd83bb1aca095402f81bf19da039c8f841e39b0a382c72181e31b4e0e9c7478d65037e483a0f1d23b030a0a64714924119da039c7058deb0402018420581971b0a014491a80870156)) (q (ReplayFast.packedGroup 6 0x38246d6858703fa08fa8fac0610376031c36986ad0e161b3c35286bb00de000c7048587047d468e6be8675074e266270bc0e901ce362c0b88cc89c0706ec0df8d689b97303c0c281d7016600246a385c11b611c7638a871d05a536c633c86770c6618ac308859f1ac6360e2ff8587194d35f600481d724ba06143398df30b8235cc8ca8e3b1ad713ac6264c0f8012303c6ea4cff806e01ba67dc1bf1ad9303e0c280090166303c6c483a70cf219dc319862b0c22167c6f385ff07422e2a607c185001202cc0eb8d4500be11ec04282af0cea03a40dd80c70d9e1a9438d8de70bfe0b541cd899986b60e422c5c6750c6a18ac0e3922306920e620ebc1d70012162c4cc8c0f1bc133de3ae86c89963481c1694c0f8012061433991bb1bbe16146f34b5981c6287e48f8d00933306140eb858b0ce6161c4cc91bb1cf926660c2858d0b0e39ca2c5c1d7001206142c58d6d0e5b161c6c1458b830a1cb40e581d70012162c2e08999017e378a2c5c18503ae162c34881d7030a1cb42e089998cf219dc33984eb0bbe1844644472d839648bc0eb818501660abc00486750ce6373c6b780610b1a37fc8dd80bf0e5a3804702847b038213ac06386cf0da21b4c35286a90d5a1c6c39d870b133208f44e3c32b07220e6c2ef82d4933319cc2c68dff2376380423d80130bc61112205c0510151075e0e5818501660abc004867303ae46ec05f840b1b9e38146b78e0109021106042872d00c2072c05f8e050cea070422080c724121b4c1cd86ad07221c2c19582428e5b03a40738d8b02b63322220c1cb017e381427581c1010a01841438441018e037407380e319923414932926a88830a1c04280610cea1b4436986a90d5a1bcc39d870b048608fc195800f002647d41cc8193087e034c0cb8451012202bc682440b8396075c05f818501660abc0048441081617044c28d6d0e5a378a4c2c08300c2080431182810e1223163ae87148e5b061400480b303ae072c220840b0b8219cc319862b09d614762cf8c828817020c0e580bf0ce646ec6be8de11cf207041008481081603a40738d9d02b63372220c083017e19cc8dd82af050e0a2414584410bfe0b2c166851d1afa378473c81c100c2188c24092008bc34914385451d8ce611ec2e0872d0a3a01842f088c48a3b11ec2e0872d0106261428e86ad0e16188c6f3475183ea0eea28ec0870ce61b4c06381c10a3606f428e8d6b18ea35a45c0805101e207d4054472d8106346c6e38de3010e014403080f1015a188c228846b0e12398435483c12405110605f82af088211ec2e085ed0ea21ab4385872d1bc6241e03086228e5b19e433b86110ce6241c64486230bc313ac6b6444185160a241438083017e19cc8dd82af1a2e37846e08e7900c2188c02884810e121c2c35486ad0de61b4c3a885ed04ee021c33991bb1afa0abc07880a9017e065c73c84810382031c0c880e9020236749128d3283af061405980090cf219dc319862b0b4e1cb40eb8999088218444e3444185120a1c0418e17055e19cc2ff9269059a09dc64185e101e2247c22080c7031a360a220c0870106385c36886d30d521ab439d870b0c46377c6f08da9078611040288db0938f19d492f8ca69333075c39680830012385c0c280b3055e26646b682010c461c2435487150502170448f8d7c933319e439689c70542084411481d70012385c31586330b4e061405982af123e491c4cc8b5924ce499450f4b598bfe39f24ccc6750ce617045ec8b591906329c64d818b0bfe15d44cc83e5014e303a50fcde119ba188c07391b6938f075c3968083001218ac31985a70166061433a86731412271c50f827d0b82179448f8de11afa06340c5840b124a03a40739265234636720ebc72d0106002470b862b0c66169c0e5818501660abc33d86750ce648dc65881b11b9633dc14580e31412271c50f892504fa062c67f8d6d1ad2284c0eb840a99ef020c6808cf719f6188c07481b9240133fe33a867319fe28244e38a1f24c224942e08483031611346be4dcb8ce6120423f92591a2a39bc044844d0516149c2419260996302cc0c286731962372c240847f232a39ba658c0e701c6056c6584dcba46e1cb4004862b0c66169c05981851c2e0abc3399195130a0a2c4ff49858106340467b8d1b24a6188a396c0091c2e18ac31985a7030a02cc15786731b96373c6ff8cc908fe039c92a8d05006a1cb421284211c0637ec8c98e0102ba34146b7922f0cf619cc0d88d8b033649bc4cc8439130949be0dc819b018e0254936c6cf0eb61b1a92ad26d1b9633246ff808724aa10846fd80f108d6014c056526d9b9633246ff867b0cf248dc1508229010e495402884250842380c6fd80f108d6101405584c1091a15240d74dcb801218ac31985a7030a02cc33c86771ade49946e5861124cd49ae0438049015149a633a85dd16b1499e33a8673190a2d6c0c5899aa4cb19ec0ad926382ae06ba396c03524ae01cc11f86bb00261a94396840ea4c3287c2ee8a20a4b311ec23f8e688d731cdc06386b90db1495e383870f0d4a1ad435d8735242949560048e17030a02cc1578dcf1bfe332423f80e7123e38041e1840f0e5a1cd435286b50d761c3c0398003047d494e38581c10d5a490636980c6a463031c36786d30d4a1ab435d8731242b48c403951f18eb21cc2747c70f0e96) (q (ReplayFast.packedGroup 6 0x39343898d75020a02040e9814303a20394068805d0ce64a2403886bb0eb61a8c00a83bd089e148c725852d0d7d4a2606680d1006600d401d8d0f2512391a35fcd75010203940db805d00e21aec35f875b0eb21a8c37e801503c20f049458e469c9b08046fb471383a6050c0e886730e26391c2158e4d0a76148a389cd75020a020407281b7019a01740a386e50eb61b1c37c928b03c214b4246845108d61c4c687528b819a03440cc819b1a5a343c027928988d602aa6d4c67506560e446ba810501ca06dc02e81971b520784914d2290df936a60e9867506560e440a181d10ce636a2943c05d00ed4a0e33986f30eba1bec940c1e11b5314b42914d6f873619d46b6832b0722375a6b6c0e5036e01746b782411ada020493286e50dd61d6c3a986bb0daa4a0406392831b524a1601c806ea507039402e806f006a34049298c0f1ba14a060eb92809adf4a0c120c05d036e35bc93286e50eb61aec37587530e1a03940db80d900ba08f403782b1056a000c12085830bf6382a6b7c0e5036e08f41588d6ea50719ec0e981b1032e06dc02e8d6d0102041493286e90eb21bd40c99283123e3782941c4eb2503378c0e78dd6a4ff247c700527d80ba36ea93dc2ab1c2549e606c847708f639bc745924b8b3217ea90ec05d1bcd075e33981d69b7f19dc33c86110b323922490c0d100ba01b43398dc12376113c6df83bd079624842064e2981b2035406886731c9646ec2278e49005e0ef4714824ea42b10842074d6381b201742fd85990b06355c6b1842724291bb61c98d8a847b0174376874b0e1e08f4007800324391bb602e86c30dda492a93bc48123f517862f08242a4eb36748dd8d9aa4e719cc23c847d1ab246ec6ab46b1802a031c35886a68e331d2c38c527183960d1239bc7250e6d49b693680c6a4df1b440634ced8cea33b2686c1970336494c68652698d5a077a8fac6330c5647d2933c2cd0d9549960828144a4c30ae41ca525f810609fa92ac05d01ca06ec0ef814524921bf2929c08701de0a6420546b38e961aca05ac0c7016a01c2926c60b0bed491e33a83a50721491636b80c6a4870bdc18c5225a44a395291bc44f1c9548962ff8e52a40f094c7165203849247f61ad8344a3eb17dc2cf4e179c2e35d28f3ce2d04a6095c6db82891c25468e3528e4aa333392c23d8e549c2f36b46b94e0386d60ed26f3c42d007601ca6efc2c11b970ae40034db18d520eea6bec2fd06f1357623580ac8dbb1b743ae86bc99ff0bdc1bc4cfb892e187a65dd199197508366d682c30cee19d400382c1041a0e441cc81c7077508366d6820d0586001c16086350c5619dc33a834903960e541dd815b04d933262d185fa981f0aac1568dce841b0b0c00382c10cee19d460783bb038e0e64126820d0be5052602f8e05249a070c0a44c0f8cea0e44126838a83af11f423c81d6971f19d40e5833707312e2e075926a9713033406891fc8d5319d43544b5985ee0c5a50fce031a7e06e46a049c78ce638048dd8dfe8e5b19cc22686a508a21c4e01a80948d6b1d6438546ad8dfa0b363ac86be8593018467f41d79bc246ec6ef40b380be490a003c009030a19d433980b3055e075c16486ad1bc235145ac91bb00be377c23f8dcf0106001c1c8832b1ada06fc0829242800f1ab400482c91bc2061405981d70d6a373c04186732376377c23f862b0c66169c5ac8d45059a19e433b867507360e9c6c481bb000e18446f382770bfe16145ad46b58ce646ec6ef847f1a8a19d431a862b06920e441cd8cfb1b9e078c50f46ad83ae061405982af001219d433986350c5601846d6834924ba0e442c580d30d5a46ec22783bd07961c4c6ab8d531a8e11fc2c686230e1e1ad439a840f0842107465c81731ab91c4e33991bb073637cc7198d7308fe06fc0f1891f1a191ab66d682c91c6d1aa61ca835507310b360eb8185016600241668db11a890b3600480b3059218ac0c286730c66271c8dd85a70d5219e433b861105991aa6004862b0c6619cc0c280b3059219d4356839106561cb402f89c72376169c04182af04020e4c38486a90e2a0a0433c86770c221c4c6c182cb1ce6163465349c78cf219dc319862b1bc218442cf8d831cf91ab635682c900121cb60c286730c6618ac70091bb0b4e373c33991bb1bfe163463246ad85921ab471b800903ae1ab492e839b030a02cc33991bb123e46546bf872d0d4a39bc24081e28e5b11fc0f18d0c8d5b020c16481d7016600240c286790cee19cc319862b074e18442cf82cd1b62360c4e381bb1cfa03a435691bb08fe39ca352c673011246ec22684611a290b363398de11bce46ec2ff8ddf0b0a329a164c0b3001206146078d7d1992170435280e905920e9c4e342c98d4a303c6648201030a1704030808501660abc33c86770cea0e4419583930e121aa438a828105920b343088b8e8d4b061466485c11b9635f4607847b010a02cc15780090d5a06ec0df86a5138e0e9c33c86770c6618ac308859f0e260b2c3968ca68e272e242ef8b8a8d4b0804030867505021c4c38a86a50d521c6c38491e705a136b633a836b1331271e33c86770c6618ac308859f1b063692356c061055e19d406386cf0da61a94356871b0e16188c4e383929993372c6be8c0f00c2061423d808501660abc70b91a31b1606ec06386d30d5a1c2c8fa8cc904c2) (ReplayFast.packedGroup 6 0x114422646ed9a8e33cc6a18b8903fe1bb26cbc05d028d11162e084449ae31b3c3ad86bb00ba00ec21080709abb090423f8d49830a3952120c24100ed35169138e4f038e3682680cdeb1a9901de0f181b701b2017403b8d711c26072c0e780091a92388c2fd924b020a160c7138e1b084e11f40a391b308211ae621383c580ba48c203bc3c503c603642fd85990b0601dc91781b700ba489c6808d8b1b4a366c6d082ab0d71340603b9227078a078c06c85fb0b32160c91781b700ba071c6bd8e531c92393c35cc42708fa1ae420843c580ee078c91781b700ba00246bd83c4873b11ec339839d090211fc0e48d00878f46ec73c43c5a44e364c6ba8e551bee393c0e28d6f1a9e031c08286d10eba1bcc39d8cb10b8213ac22283c5032a0f1c34583750c3d32c60db8d6f018e1b4c3ac87311c520cac05949279bee48bc068805d0ce600e40ff801505020ef42e0923680ef01dc0f180d90bee002449380d90bee4892493c1e301b201dc2fb8009124e479c6fb492783c6036403b85f7001235ec0e9867b0cf232c46ba808b033606c4151892699633954658847b08fe468a658d22f036e017465840778cee19e403b861099db496473b84771cfd1b9672781cd1a9d01de67681e3245e06dc06c805d0bf616646a282871b2e0aac14586e5039e3a2468d8077123e1aec73c875b24f2347e36780c68dcb35146cb828b050e078c06c85fb0b3217f491781b700ba357403b8e730dca347c23b891f1cf935766a28d9705160aac0f180d90bf648bc0db805d0d761d6c36780c71b7e11dc6878d15923e392a03bc0cd01a2017403b921d00de109c72c80331aba34526cbcced1c0a36260e78df69a8b17f41068d7b03c603642fd859900ba394c724842705a61c8c03b874b0d8533b60e981e301b219ec339867919da120423c847d1a8a47ec4e385fb0b3239a4739891f23261a940d882a31cb2066c145842d123133b62fe86770cf218440f1922f036e01746768d7b240e358a6bdd27b1bed358e6588df7051236da676cdad19d91cb639680c699db072c0e986770cea0eec1c8832b19da0aac6f94ced83c648bc0db805d018e1b3c369875b0eb21aec39886e91ac649946b946e59c120aac06386cf0eb61c6c16a8e53073633b471f41e383c6072c3728dd69a8b19cc23c847d1af51cb690282d48dcb351406c872d0bf6160c0f181c503961b940db805d1aea364c7268e4f0102039458d8d6f8ce611e423e8e4b1ad346ec7244d4583c6072c6b781e30396375a396c1e303961cb469fce55056a375a396c1e3039639540f181cb0dca1cb47274d01a49e39e2396ce170e5a078c0e58df68e5b120469f81b700ba020406386d30eb21c2c39886d10eba1cec367875b0d8e078c0e281cb01a219cc6a291bb089a113c22883bd0796247c6b48d011b1234540cd872c9a0302046ed8d010076066c04a4d8980ba35b62c686229ad301746c48d9b1b2e35962c692149a8b020424086730cea392c2758d418b822d2c22283751a1b1a2c6864d3f83c607140e586bf81ca364a0f1c1e30d7e351a58dd201047d1afe0f186e51abe49cc6a286bf1a7e02040db80d900ba0ac458d8d650bf617dc2c1823f0e1e1d2c36b80c701ce182c6a44b1b83c6351415886e51abe49cc69f8081036e036402e86730cea2c6c6ac84eb0b822d2c34583751a9e162c6a080e5018e1b443ae873b088a34361e283c70c3d2c6e35f8d3f010206dc068805d0ce646ec2278d57077a0f2c2c68d5300761084207872f0e621d743ac86a70da60054063810101ca348c6a081671a991b960f181cd039e353a35fc2011a8d0e76339847b08fe49d2121cd690485090606c924c83c71b946ba82411b261afc726814301b2489c686839d00ba38b40f18db31caa2c6c70980e71ad92c6e06c85f70bf619cc319862b0cea168c8dd8e4b09d62c6c5c082e3139e09dc6fb4db39aea393402e8673056a36cc11f870f0e961cd49418e4b09d62e04205c5c11bed078e6ba80811c9a06dc06680d100ba079c1d68e1301ce0ab46b68e55090248241438df703c60a24687840b1b6d35b615680d90bf617dc2c185fd047e35a68da82d48dcb03640a18241073a1afc2c58d690dca35b406c805d1b220e946c680e7250a369c2fd85f70b0617f416a871f0eb21c2c3118d8aa50b1764003439d8482050c06c9227073a35d42c58d68a44f07240e78d92873b03640a182411a1a0e6c35f86e51ade393402e9227047e1c3c3a587352506392c23c839ca507034433991bb089e39241de847d0825489e06c85830bf639546d9c5871ca50e7604081b700ba1b5c06380e7073935be1588df68dcb1afc120814301b219d42c5839106561b946b6c2b11b151b9602e81b70dc93436727858b1b411b9637292648ddb0a1c13f46e58dd61d4c38686ec8d7f09040a180d91b12162c6eb42419ade1afc12086e51ada0cac9238dd48dcb1afc0e981431b5a4972120c6770cea0904195839103a61b946d683ba8dcb090419581cf01ca06dc02e92471ae638ec0828d0d1b6648a435d875b0dca051a686cd73010203940db80d100ba34346f981df244e0ac437f80c70ea611e423e86cd0e5a38da914c05d25091afe6b786bf1bad36a608280812506064235fc0e5036e01746ba81050d7e065c91481de9adf19d41cd8d6d06560e446b78da90d7f)))) (q (q (ReplayFast.packedGroup 6 0x37dc6b78e1301be00d4145926d0125090e00286730bee090c044844d089e121c13cc02301b5090e2fd85830bee182c2758241031e062c0c68081000a19d421a8e4b1c3a39f41cc839501ce0cac1cd92551b3a162c9258e011cd20aac23e86b88483090472782c1171e38ea120c00500ba19cc33a84eb04821bac1608399072a0cac19f839b050617dc2fd91bb0bfa182c2c18de11c3a039c1568242848313ac0c7818b031a0204002805d0ce6101c23e82410506071472580df006a0224226844f08a20ef404a86cb0d921d643ae86ab0da2005413c80c6850718cc315867505820e642fd833f0b45090603380050ce638046fb8089089a0b042fb81e3890e036a0c3c583163500160028e1680ef17dc925860b1c35001603b81c7000a037c0c381e31bee19cc72a8d0f123e249c62641e380ee07240e3800501be07167278d0f09d634520c4ce051a0a13ac93f418780ee071c00280e701b217dc3058e1280ef001407380e503c6363403b8deb1b2101de35f80059c2e061c03b81e3245e06dc06c805d031200140e281c703920a0c1e380c70da21d74379873b1c92492c3398e49237637dc72a8d4f020a06541ba8e4f1c96343422240058312061c0f1922f036e036402e8673082a073c0e68283048200141ce91bb0d4a1bcc3ae86d12332031a352c193020a353a002c241082a073c0c38673000a1a948dd91988d4b366c676819b0d4900160cb86e5048203640f18187082a073c14181cd031248bc0db805d0ce6031c36786d10eb61d7435d873b1caa39248dd8d4f1b26392c3898445000a01c2372cd89082b078c20a824101b2061c1418185056601dc6f58df2882b09040f18077030e0f1c0c4922f036e017406386e51bd606143768df30ce646ec91781b700ba031c368875d0e76062420a84451c6d105606a84148ddb061c71946e58da21d7439d86f3245e06dc33986e5032600446fb8e491caa46ec2228e4a8dcb03340688673032e37dc72a8e491b2646ec0cc819b1c9634b468785c1009e110c22880aa8db31b640634189830e06240e381c90dd510d66af84eb1ab106260c381e301b219cc37281cf050606241ce91bb249646621cec1cf030e3922141cdf7056639249258e54831348bc0db805d018e1b940c486cf0eb61be40e781b70ce64a046c941898dda09040c4839d1b4d06260c38921018a06240c5819700ee48bc06680d500ba06640cd828308f61a946998d171cd2494c5c48dc1050e00e40ff827f0e2e1d643558015082b0ef420a4283833603140c4818b0cea2d2c8ff8d21087610d41438299165e0a0c6e68e670e2e1d643554921938e11ec70546ed8dca073c4908db30dca48bc0db805d018e1b44369875d0eb21c5437492270312062c0cb81cd00ee48bc0db81990336365c6918cf324a61bb2490c18703c603649258e488dcb061c03b81e3245e06dc02e86750dca0f1c68081d11a6e061415980c70d9e1b4c3ad87590df21ba44908cb11abe35c46d04cb183c6061c3728d0103a234dc0c282b300ee0f1c91781b70ce613ac65891bb242e3562658c187245e06dc90b8d569243078c9178077030e0f1c0db805d0dca34040e88d37030a0acc06386d10eba1c543398197031624846588e6e9243062c0cb81e3245e01dc0c383c7036e01743728d0103a234dc0c282b3018e1b4c3ac86e90e621b443ae87150ce613ac6a291bb1b3a06640cd8d331a2e494c5c48287124135160c481b71b2e355a69bc07703c607446f5818701b2492c7194d01830e072c37543c781b219cc92692771cde49e41e34cb19b4246ec0cc819b1cf234dc68d85c117120a1c1414b4b8ce647e2375c6731c92393c8dd84eb1c951b964e384eb1c09061e70b82410ce619d468081870dd62d2c37281cf1bee395465889278b82392a372c6731a02061c33a86eb16961b9412084070c6618ac0e881850bc616745a446eb9a02061c37281b7124e1bac0e792271b52353a375cd010dca3574120922f036e01740e881851a8a031c15986eb020a351a6a2c9271a02354a493cd010dca35741208189124e073c3758d4c9a03090433981d3038e35146fb8e551962392c2e08d6a830f061c3728d5d048248bc0db805d1b0a34040638dbf0ce607446d281849a031b9403b81e3245e06dc368875d0de6064c0828d011a9d36160c386e51aba090491781b700ba063c6c280c70dd636fe0e78db39bee0acc72a46eb836e034402e867303a206141598d471c0a13ac6cb8e010dd6113c3a983bd07961ccc20684211bf536160db86730d9e1d6c37c8d532502489a6a9c6d30eb21ba4367875b0df21b9403b81e3036e017433a81d11bd636446a98d7183be36149324d538dca03443398d5f09d635642278d710796354a372cd5d048248bc0db805d0286072c3728df71caa0acc06386d10eba1cec658923b1c9532c69178d5d036e01741208e551bee0acc06380d10ce6113c6b883cb1c8d061e12081e3245e0174339818b030e36cc0e981c5038e35146a78df71caa0acc62685c1196136ce1208927030a19cc6a68da58bce31326a6c927039601dc0f18deb1aba48bc0db805d018e1b4c3ac86e91b2e3532493c1971aba090403b922f036e01746fb8e551b260acc0cc819b018e34b468786d124a62e243ae8db7050e1a9c38a8926924348bc13f828303fe37342e089209a87) (ReplayFast.packedGroup 6 0x63e03b8149055600140c3867505820e641958395073601741c987070eb61c6c16a85fd0bed052600281870cea0b041cc832b00ba078c704818f24960cfc05f8dff084e05220c7c077000a02d40c382c10bf6160c0f18e010cea0e6419585d9010201746e7843b181e17842208d7e830f01dc05a80090102017433983a51af6031c368875d0de61c5439d81871bee063c6a48e492376392c20585c1088a110c008801308a2064c1408197050e0a2c68780f1015d063e6fb8187074a020402e8077016a35ec06386d10eba1cec367875b0d8e00243398d490d4a392c044891f04f2343a0c3c3a5010202d40c38d7b057e17ec0c785831c921ae4729443580020e7602e806e830f0e9405a808100ba0e746fb927b018e1b3c3ad86bb1c92375c1008187082e391c6f38e52874b06e421a83a4873b37dc05a927b010201740638dd70da61d64385805d0c4616247294077816a0e74003839d016a0204002805d0cea176416083990bf637bc19585830dd601dc6e8843b0562388c0e085e08dd7001416085fb0cea0e64319862b080e168c19a8e0e873b02d4709427f8d764a1a0a4ce011a8e0f0c0a486ef0e6e10320c4c6731912178c64240b58012001433982c3016a01a415b827f031201dc6a480fb01b617944644189856e101c0c4858b19d909fe05a82b7000a1bac1ce923304fe0e92375c0b5056e01a41618009000a19ec33986750dd61bb4919839507320e6c195833f00ee061437c80fb0312036c04388c9036217043c48d9d0336345a37cc0051b16351c07d810501b64954043819b1a091bb637580b5056e01a41618009000a01dc374cd4901f6062437480da8dd702d415b8009000a19d437583990656162c0c286ed0dd602d400282b70cea0e6419f8009010201746a381890566356406386a5089e1b42376c0810ce6041462685e701651bae05a82b700120204002805d0b1636cc06386d10eba1cec6fb8d4903121a9472546e98816392a352c3c308890e960e08e4e816b1a9433a82b9000a0e541d291f7001219cc05a80fb0312162c06d8de1030a23242e08dce816b1a94004858b030a19d415c8005072a0e948fb8673016a38cc8dd80fb1c6e036c46485c11be502d63528675057200141ca83a523ee002433986330c56101c05a81850b4e163446186e581f6036a36bc2ed0bed1afe00282b90cea0e541d292331b2117862f080c68d4b0024002867301f61afc2c591990d4a35a235fc0050ce61afc364c52b1c9d1afe07d80090102001402e86730cea07042c58d3f1a92031c368875d0e761a9472491bb1c9635046fb440b8ce6102c46446a59a92375c33986330c5619d4203858d0b4e23044618c831692036c2ee8c851bee0b6413b8a088b170aec926444f8eba1cea226c089089910ee6a482c1000a19d41ca86730cee46546d844358ce646546c9439d8cea06e450f8d93067e0e621bac0ef00e509fe3399194848719cc0e2c089089d01ce0348072816b18cc31580b4831f0afc925418780ba061a05ac2bb199100260048673000a14aa039c2b701b500260048e4f00e6002400380050cea0ae41ce8394801301cc002818f048602d406f81c5057a062400440b5816a01cc0c782431a920acc04492770382020402e8673018e1b3c3ad86c704fe00247098279038909fe0c78243000a0adc0c442798516350c1204243831e09e413f80df038a0ae4121427f80e6063c13c80890ce6113c1e583bd055249dc0e0808100ba031c36987590e62372c0398d4900ba1bac6eb8d651c8d09e60c7800504f206241214279816a01cc339818f237609e413f9277010207046a482b300ba031c36987590e1635b40038dd684ff001c724427984f2063a0c4c0890ce6062213cc673011200140c4c0fb04f2113a05ac07324ee070404080050cea352405a8df7057a0e641ca800903120cac19f839b2466351c6c5810524aa02cc0c585e7168502d60398e0b1b9e0ad40c780890ce6113c1e580b48487247c141418981be0622120c035012d063e275824100e613ac73f8e01056649dc0e0808100ba063c06380e501ce367470e92331c95063e03984eb1cfe380415981c1000a017433a86d30eb21ba43858e4b07320cac0c782431bc109066ef8e4a831f01741c940738102001402e8673031e09041ba80892376113c7378e050796398401d8421123e346c06f81e305520aec15f8e231bc60a2c100827f00e60b3438b41e3811219cc227802303c617da1bac24106ea090473c818f0102001403686750bee182c7118e891c0a10d491a8e4f171e0e6419f826c886b0aac07385fb0b06017420a8e6f2496378c100862316361c2c21d87590e2e0a1220ac0e708ee1ae21e3c2d5236a0e4a1cec3a51c75090e19f92650869090604081c104820aa415d82bf05821bac7098dd70486394a141c0e701be342205ac4eb0382020402e8189138e37ec06f803508fa02d2121c0e708fa162435c40b5884202d2120c4eb03820204002805d0cea17dc2fd85fd0c16160c1208e4b1c0238741ca80e705560e6c16a871f0e461d643a5870b0dae188c0638de108fa492c73442418ce60224227802303c719cc04481e30899063e0c5818f0482090c14183758582393a141cd5f000a19d47278399072a0cac1cd92551b42488c71d424383160634040805d04860aa415d82c1038a)) (q (ReplayFast.packedGroup 6 0x163e2c785950c79334e288868887ab0f541e9863c8e3b11cc1fe429b85361c72668c2ff0641333693380949993361c9154c8399060e52662c451012932ee307860d0d11248606f89209973139c0ca4cb58a7e07ea658c32b072d320e1cb8c0f860e0e0a5c7c5cf05490e261c480da97130ae40e786e49697073c20d4b49877e10325a1c10702a52cbe0e5806708352c6e0f08095143f33dc37d49c788e610024c2c2ad0b0e17fc2f649278dbe1b2a356c6ad03c1248601a839c923f051c8d886ae918f0bdc1bb48c18d760a0a3aec3c923591d6e1e483fc8eb300bc1ff4757855a161c2ff91b704f11d560a38d870db51d4e385922a8e9f12c408e471d88de02b2140c2ab0e3a0a020efc10503721b2c36386cd24920f1c37481450322077c195837307360e3a3a6c0930d961d2e166839c8e9303c423580ac8e8b0f242004741a4360e7239fc50b03f511ce1e783cd0c790a76028829d08e602b239dc2c1072d1ce617a83168e631a548cf4705842e1c1438b472d81f212321a5c49707c612ca1a1c3430c620d2a395ce8f081d1c9e0308b1a8bc301842f04415810a1052392c06324ad1c8e0dd91f28e3711e492d471580d61b92389c1bb1b2d090603f82408e1f001465d407580ba01d2038c05d00e106460408190812f01fc04b428181060a020c9c081032506560408194881f018c207409380fe024a206c0630819104e03184128823018c208414780be051a0a2c05f028910fe042843e88870214221409580fe025204cc07f01310a1604182848d571d6435547058eb21c1236fc7590dbd1c2e3ad8d1e8d471d6c35147078eb61ce224ec72509391c0e39287568dff1c943a746f98e4a1d32379c7250e551bc63a587548ddb1d4c3a446eb8ea61d12374c7530dfd1a9e3ae86a68dc31d7439346b78eba1c0a24ec7410939005635b80148d5f1abc00a46ab8d560052353c6a700291a8e351801480df039402e806e8dab041402f8d3c8da714448e842c983720b22338c63f0ce11b4631f91a68d9f18fc8d446c981ea124a058c087016102b604380ac8af719042bd43258c8a0c92193c645064d112e044844a849f01a412744c78c86131a27cc67309f113ee33984fa89fb19cc27e44f78ce613da0a9c06702a502ae04380aa8153021c05440af810e02ba2bcc6410af1160632085808afb19042be457f8c8215fa266c6430999132632184c8898b190c26244cb8c86132a191c64506450ca6322832886431914190466b8c7e19aa337c63f0cdd19b631f866c86ff19d41bf44ff8ce613fa20cc06b083101de21980768cd3195433446bf8c8a46ba35cc3d123591ace0028ce48d4b00146704679800a3372311c00519b117ce0028ccc8a3b001466244ed800a32e2220c005196910ee0028ce888370b0406d440b8ba21a22037d26900dd0b26040810103320642141c0e70591075e2ea82a0831306240cd81991ed906267ca819d1fd50616035841a816b1a041da4077818e0ae433a8077072219cc319862b031202d417685f71912167c28e8184816b385c06382b90cea01dc05a4189818e01dc9238d73018e01dc15c8675072218cc3158441018e0ae433a80b58732073c92380b480ef10ec063862b0c6a102c1a481cb03ae0a0c05f8e170cea0ae40e58395057219cc319862b05da097c03b859f030a13b427581890a3b177c64144ed9bc6381468d8dc71d120ac414685871309075e063862b0c6a0d2491981d7018e072c9074283818e18ac31a840b0692072c05f82831c2d1116392873e8507031c33a82b90c5618d4205834903960e54319828308830bb403b859f030a17740c4428389d6162c141443b847e102e6d680c6878f1d6c37843a5802a1acc38742838506381211fc00519a1080e17b861e818f031c0028cd304b638b20c3c14d0221031e6ba80c71c5a00140b88cd2818f061c7258d93018e46646a48e1301d206e46eb82ad00c20204319862b0cee19e4308859f1ca608fc2c38d8309da2c6c2f085bf04060e4e328861e847f352470986330c5619dc33c86110b3e394c2ff8188818f38b47098d9301d2375c1568061000a334c06382611b6e07f41c985fd017e03642fd8583047e1c1c3ad871b05a60a246fb43938ce617dc06c852a818f364c0dc80811c9e11e40028cd31c2603a403082ad018e1b4c3ac870b1bee0e4c1308d6287270ab403085fd0be2160c31142d589da187a141c5c11d1509e6030823e83c71b5406341d781d619ec931926a831f0b8c2474187800a334c1318e2c82930b7406d40b589d638ea03bd1f50be500263a986e0800b001470b40078e7a1aea002c00500ee037407280e7001202d41418d8d010e001c1609223242502d6004807701ca1afa004c07701ce384c0028009016a052403482b70dd105266fb8005001201dc06f80b501ba19cc319862b1a1e3524043891f1c96170446380db05ba32242ef851c816b162c03b80e71c2501de05a8149000e052403b80b5000a19d42ec82c1072a0e642fd85f707360cac2fe818703c60934062843b031e09e40eb8de284f301741e3418f9c3a11e471141878582176400281e31c0211e421d8e04829301dc00286731ade1b2203bc0b5030e001c0c380050cea0b041cc85fb049a061c16080b5000a19d403b81490556063c2fb85fd072a0e6c2ec808100ba10ec6f181c10e59) (q (ReplayFast.packedGroup 6 0x6bc02780aca46f156c2bc52358b5a48c62a8856e9b0b15ec2bc80591b0948b6182812b064d48ae28b84eea44f175405382a2a44b014c05852239dea42cc21090b4a42f429c85b85c1217d48561088570a42719548725211a4120de2907c0870ba608c41525209810e0b7c112829ea40f089419450ff8d3213843365045810e07bc0d64fa189ae198a73fd0e91f6a0a2c87f437986f2204a6aec4e31b990de61b58e7f0d3e0de46ae84e30cda1ef406980d10caa1ee42fd83990bc644726aec36b1cce034c0688d5d0f3609dc7d04d5d86d635740c5904504ee22a26aec36b0d3e481c13b80891aba2322903c0d301a23e861cc90e086f339fc733837906d6034c06887c70f463e842418913073217dc6f3890e9f4321dc0488fa104ee243a7d0c0871f4139fe1bc8e7f0f8e1ff4902d1f5121d47ce32985550c3d414e1478fa09cff39fc3c2920506d647cc06888970a4a414a902c36b240a3e548725205912e145c44e5201811247fe28384fa9cff0dac34c80d301a20e6473f51fb8caa19aa829c18b20a547e61b590e4a3e71a641b58f950cd5439634c866a9f2b0344044862f1cfb14a427f4d5d8a0213f431787d389c619b21bcc3790ff91df60fc817c86f31ebc1bc87d323e61df417e8f9523e6465444b477da32a469c3c68e7d0f1247e4326836b011235743be90e50f35357624185d10f3e35743c951f98a12190c34451f783f20eea8f9c7af23e647d617e8e4aa3e72224326866323cf135442e519983f20eda3e9ce67100647cc3e950e584ee10e48724e6987d212ca3b9c5cb0d110de604383790ee6479c1bc87848ee71dcc734852d0fa539a673487729cfb034c068869d073217dc3cf8de70f3539a6734877e8fa70bf404381ef036206b42838113025e0c643e947738a5a021c3b991f31cfa1fec0f781b1035a141c0899198a3e7021c8f3c51123a307bc0d843798ffa474443e82fd232a0de40c58896a3a3134c8c487fc9fc708b42bd4fd59fc63f540cd8f64a38f08a414f51b7810e0b9c7fd51b585ea0c62733c0871ccd46be08981b2a35308545ac508d851a0a247d44fe19f320a2c8464fd38aa615c27c4cfd31f12066c0ce8fe09f133f4c0438f6103323e228d3c0d301a202241cc80c69ccf14340fa81b08fb7134c6a347d38fb61f4c73387d8a34710e42e15199896a125c3ff5195811240ce2819032a06f09dc21c90f0a067127c27e4ffb8b9e0a8a7e9c0871efa40cc0cf8fd29fef00d4680c4771a013fce17e8f949fcb08941524e59810e395672a8e589f1f125c28b918e9cab39547f2819d1f1d396672c90369fd7097c1dd4fd78c8a1a227cac18b06f13e0601280190c8a190c0a04e8f8bba4172278c51709e13a2e26984b49d1321fc26988b89cff07bc1db4e7d8ff6134c4014e79810e39de28681f1036139ce28a91e09cdf009406881529cd3134c8c44e6789a6398624b84b49cb33f5c0cf8f809cab06640cd8f669ca7145c40b4e4f80a602b2726c5e323dd392e13b83769c93020c15592449c8f14a406684909c7f01840fe86a29c7711ec1e1858d082538de04284790e1538ce07180e91d2d38b6099832881ef03dc714c1c701b5388e2dc85b517b521ae2d785b30b562f52429c5530ae52106429884107ce21aa429c3e907c6214a70ec2cb073d386e7fb8ffb0b823fca70bc28924bd384e275843e998b16641274cb581be00d465a853f091a065c662474f808a1d3a707c50703651b7621584b10dba01c2705c0ff020a3d6236ec6dd0239382602f922c9c0b01640184e0183fe0a3492f4dff8ac237ee32c863c9bef11fc2c2840e9be748441694def8122116a6f5c0ef0159379e13b85dd21ed378e1c28de1860e0dfa6efc513014e06d26edcb890775375e27186709b2707e42848d929ba315442b84dcf85be0eea6e6c36d0d9d372e1b48dc7825e0c8a6e0c225064136fe09b8363064536de34c86889b6714243444db18a1213126d6c5dd0d1d36a63188da786d20c8a6d2c6370af13686040808509e536761b6866b0c8e1a3a6cdc49f0989365e1e881849b2715341dd8b89076d364634a86889b1b01fc0418d8b842a0a52202c61b0ae50fee1fd801f0809362607880ac9b0b0f2c1fe4d83a39218b42bd4d7f8c7215fa6bdc503093e131a6bac301070535ce24f84ca9ae301fc0418d329adf029c0d94d6d8d3a0bb43084d6b89a6198a6b4c69b0d11359617a8330879b18dc2bd857900b20f341fe4d6385fe0c926afc3f30afd35762da86608b8f17742e34d598d3e07d41db4d578a0e13e26a9c55f006113ce28b84f29a9f19243314d4d8d3a0bb41dd4d498d3a1a226a3c4b50c2a198a09dc13b099535162af855d0061350e0e985369a83127c27b4d3f899e198a69ec4cf1a6f04c42634d3385960a4a696c1190345348e116832086fb0bdc1be4d21810a01fc22b4d1f810a020c68a4d1b86c20ca268bc2df07690686040807f03b6068268ac5530b9113d624b84f48017018439a91f1241a490400582789a1f021423d870a9a1b144c8e380db010e06c2684c50509f9341602980aa996b03e465a4d018786109c6744cf38076039c216807099db14340da4ce9881e001c0384ce5809202aa670c5d508e9337606785f6943f024c50f81e099b31b3c33881fa841318f410480310aba08da2cac35b02a50a0614481ff0501) (ReplayFast.packedGroup 6 0x8f444c8781105a0ebe0ed8536847b4a8443c409780ce0ebc11e8427084a40b405f8097075e08f421384250a961d8c886454b80d2435211ec3af00d601a411e90cd085e433a11ec3af00d6019c11e84c3a04e10bc815423d812e0ebc035823d065b44142179106847b0ab41d780e7017e070c04b84c30a9608f4195832d115610bc1b88661115d22ae002806b1cd6450c45586891dff11a475848ab81ae035434f83968ec711f402d81c30ec610d607382ad0e16382435d84348a97152c065848d00d2019c02d8eff084e14f488690d5205a117423580e7055a070c8bc88ab1f9d3bfe2a580cb091a01ac034806700b6441481390cd1d62039c0e182ad08ba11ac8b58fc7115738dc01a88a18d760e722a5c06b085e109444c852f2016059c83d44c3a5720ebe0358065075e402404b80bf114222ac0b384c300d601942a548ab81961234035806900ce019402d8f151e863b2c77f847d03863d4420f85891e7211742358f4b1d521c6c071928e914301ac03288ab1e8601a477f8cdf0d4a3d4420f85891e72228423485a10d12182434b90a2915701949618f5308d222ac211843b0d121a5c85048aba5863d4c03580650c463d1c34486970d3622aa807c42308523cd2804c06b00ca403a04bc06b00ca025c804900f9d6e3aec2118ebea013025c8048427084a403a804c06b200e10bc805454b9dba14bc44c44c380ca108c44c852f1dc50ebe78e8f1f08463c8a04bc077019601ac0338065012e4ae478e8f1f199e107465d8f1b092611a48ce8180812f02fc26183af0cfa01dc06b80cb1976124c247825d05e21a5c2a58451050e4024851853d084e1094235907d214a025c7e750a380ca42844558f50a143108c8f588aea013032c247806b00ca40247a388ab915616ec457500988a201ac758846b201210bc8509079012e3f1a804c06b20f6428c7e4809781ca00e49149267012d3ac6758915d085e457a758c42b2269130e03584c31ea64b14431c53d1cd610ac72b453d8842109c2129164898701dc28a868902ce153494d40bf9d62402443180bf22ce1084212853d098614e48b1517d84021c9a29ed00910c602fc29e9166a2e7085418e453d884210948be853d22e545f67a98e5ca2e710942138421000a1a242349164a2cf402443180bf22ce14f4002806b0a724aac7359173085a45f48ae49078562241a955c0bf085e10ac804886322ce14e429e800500d6457c738917d8d1211a606584692556123a8b3c06b22f914f603591670a7a45f68b8842f22e9459e21384250a7a45f2261c023002e130c790c50b07f902fe80488631e4202fc065806b00ca459c24792cf25a6108c2148cd725aa3cd2969d2cf25a602fc7a980cb091e4b56955919aa5a701ac03292d19e8e107479e52cf8196123c05f85390a7a019466f806b1e861a247a892ab083e3ce2966c0171b124b1e2e78688a2cf218c035806522ce4b1c965cf4325933ce420f8f50a58f459c961c06b00ca4b0c79a84291e8d4b0e03292c2a58b01ac0328cdf19ae107466a52c3883a108c79e5167a012218c79080bf08d23d4c8cd40bf81aa02fa7a9c023002e190c32084009e4301ac0328f4f1e8a108c7a948818046005c23384c307f9218e8048eb100ca459c29d816f1e4101de03480650046090c03b86789083210443183e51101459e8049167084210b4035853b22e9459e8048eb10a76459a958c023002e10042e883fca2cf01ac8b3816f2251459e21385430a8e4ac42609166a563459c0028023002e10041fe864108154a76791841f1e3544d62169172a023185c18c5009a26a226275ec0cb09193ac6758806500d63adc80480d5201610bc803853b0a513ac67588427084a403c808853b25393ac60328ebd226a4ac4758853f11314ac60328ebd00ce074c0bd853b00ca4a7475e49038b1223b448151358a5a44d495885309e7f3d5420f8f3ea583156c2bd48ed8b6616e447641dd83ba1c9a95fc64523214af668786baa5770d940a045a58d3a49aa2d0c5a50c5a168295cc06b256f4adc217842522554ade893842722614ad695a842d084244aa95ad11f084e448a81dccbb04d9249e0cf89269f0b3e1481d819d1f253e160cf81991f094ace324868ca563135c45752af83fa4a32956d13509c94aae01180170b9a172c1ff48f9892e12ca3f6c14102f11f0e3e187ed042a23e2767ce951d623a440cd8eae9d2b3a5474b819d1d9d3a560cf81991d294aa610a8574924f0254493811c99d3004c0018ce8a54f172c2bc52a585ce0eea1acc65706b24392951c5d30d114a8644c84d110914a662fb85a4a26b0dc494c929d22694a7e32785df0d1944d60358069225242ec33786551142162489a529d81aa14a294dc0cb092617342465299899e14c444c52978a0e1a2294ac5d3046235fe6bf8320a52701ac03492918ab6168a947c2ad00154a3615687268e4b1c9413c528b877e1074206528983fa4a1615a8278a507007c0118029005e461c2645281819e17ea93fc4630796112293dc4eb032949e61ec863ca4ef043c0a9527587b2112a939c06700ca07e40bd526d81220692935c6750d1149a6325865ea4cb16d48f552638d3e1a2292dc65706ba19b292cc3e724af154c2b7525586a2476a927c49f0a7e13e2926d22b0c32170a925c6490cbd12be30c84af0ae5491e343923b8362))))) (q (q (q (ReplayFast.packedGroup 6 0x1b0e06a80cb0a261cfa353c46b1d610f7e0358f531ce20b462168e5683bf0a7404b806b03be41c4168906d07be1a9c83d806b1b32019431180cb085e41e4473848c8d4f01ac460907a87bf01ac033901501fe01a4834803700b6008c00b8f9300fe037c361874b0d960254228825d20c648a40fe86bd0d4e48641ef811d20ea12a41fe474b80d63e4c06f874a8d8701ac7c242d1812e01ac0ef829d11263e1404b829d03be01ac449819700d241a414186c3247a0ab407380cb002e02a414383a105a12306216846b20e9224e0358067202a03fc034906905061af490c8cf701ce00dc08e84a9112641d4216907a912701ac011801707fa114423580951f250ec604b811300ce01940bc41df83be06ec033806b037a40a414e809700ca044c1d8878f8a7605ea1d8c06700d6039401b80cb091a1144815842d20460e7423586bd1eee33dc29241df853a025c0728037019601ac1d8848d2536124c2288d7911261e3c46084671f0a077c21689270d9614947e4492781ca1d2e01b874a83bf035c06a806b00ce3f0c811905f0a4a077c89d48c188a2039401b806b00ca188c02d868919761824460842d073a1aec35e8cf70a4a3eac7e58fc3055a11746878fc4918300dc7e491070a4a499c141478f822601ac03386410d0a3d4c6aa8e571a2606d407f819f124e0f9c3c748938196124c94d848d00d611ac230846d1126190c31f8e5708561394735489381ca00dc03580650c46016c3448cbb0c12224c15a88c1085a456c95e839c91830ad4072806b00b645b48838d0f118135e6065848d053a01ac04b80691af23e7c23590c9085a433a6bcc06700d601a480d80ff0196123422880370a4a1b2c924871291274584216917687630a7404b80e5006e224c1d848e78a863afa449c74b0df90ec6296829d01ca07840358097053a3e140cc81970196005c055850b08d601ac03286231af2417c75f842b20c10a7603580650c46025c0338cd71e3a3b2407f829d1e860ec476e81bb028e492437e88930a863a9407088e69d4b150c296806500d6019c76481bb19ae188c0f0819f11cf3afc752489380ca01ac0338ec9012e3c741d88edd037603fc0a386e700ca01ac76e80cb091a224c01e80451d4a11ac79a489388a233dc032806b00ce3b2407f80691df6016c2928ea508d63cd423088931e8114960cf852491270f047858879810608043534755807a14960708094876301ac032829d02ea3d0a14ec06500d603540658023002e0a7425484d10962135479a83fd0eaa14941d8850b03f60dbc47343b1a56201940358cd70c461a241d891a10d2e22ba3aac29d0952008c00b806b00ca12c479a83fd0a261d5443c8113036921e60f892a08eab008c00b846b07f90a76032806b1da6019403580671d92044c79087551d4a133c07f8cd70c46032c00b81bf028e1b9c91c829d015602a42ea85250f0211b443c8893099a062c93f8f4124f61a247a28541235514960328067099e478a14ec06500d6019c76480ff037e051c373921924721d5475284cf0226065c08e8193008a010c79a8eed24fe3d042758f4502f6032c14e806500d6335c31180d503561a242a085248eab019403580671d9203fc76981bf0eaa3c7a790c4cf1af621e278fc03d033a047278dc6df0de93c5601180170a123c8258dc19f16353b1e032806702f53ade07089268d5b143c1f984419b4a132a05fc589055a03a40058413001a004c9464097888202fc0358065012e4a7478e40978882025c03580650d5a05bc75b4ebf8a8e1a2433f80cb08de4b342474eb383a6019402d8eb30db238cc0708e9e9d670ab47594ebb88fa035c03287370826160c2c685f91ea93ae6065848f0b962102356c0bf08821ab404b4eb58a2a0194011867304861c3c4494eb385623c1271dc06700ca22ee763841f1d991ab63568065083e05bc75a46ad80ca05bc75f454b8d5a0e72220ce3b085a11042a588bb00d6402a2a5c0bf0a953abe2a4929a9c7701ac05f8441223e025c0b790009103172c91b454b80d64ad2220c0bf00d64ad404b80bf0842109c0b79004817f025c05f823d8046005c1fe80cb09be123205fc23d012e05bc7a9809700ca110405f850b110102fe05f854b1d5e109c757847d019601a4033805b1fe23f4422e846b0926070c8068f73010a3acc71d90130c1610d47fc4eb381be02140348ff100b647c492082b11fe93abe032845108fa01a402d8eb308ba3ae41e18ebf0b121c6c397844f087e13ac75748d182ea06d245dc16f012d22ae2ef91ee8a97025c2a5854300d601943118f53110311a425f454b9132025c05f8515047a032c246845d0a96119c25d84f709c20fcc2678517117623442dc86648a970dc4272423d9ea6025c065806900ca08fc11e84690a961d8e81d84928a97019411f84bf8a8e1a2211ec0970046005c25f846707f9025e0658023002e025c11e854b0ec6119c1fe850909191d8e03580650ec63c74215911e8ec7109420e8f1a8a9708f404b806b00ca3ff478f912711021084890423d812e008c0108017047a142c286850907fa152c95d87628a97008400b854b02820da443c84d5115d152e03580650a963adc21590008a97109420e8eb4847b025c065848d08ce143c2a5823d0ec701ac0328ebb200e1084801454b812e032c24685130a1e008400b814106c6) (ReplayFast.packedGroup 6 0x16e00281df012e01dc02d40bf80ce3d4c6a84077884e14ec2a4806700ee02fc0de902e817f019c80b4077884e15240339017084e10840338077204a019c03284ed075a3de203bc0e5006e14b40cf854a80b7019c032800509da077c65b84bf08d238ea011c03d1635005e3848278800b077c04b823b074e001402d80bf098605d403b8023002e100426f84e10182005c01183ff08a2100425480ff00d2019401e81451d6e3b5a0a2c08b002e008c1ff845101aa032c03282830926051476c8e3307be070c2948ee0828b01ac03480650c163b8c2d0890280ef05142618f5302ea08f4228846707e601dc045806505063b6471983df03863b8429d92ac87bf00f404580ff00ca0f7c67b8e9501290a0e01e80ff037610242924145898605d4060c0ff00d201941d68ea71d2e3a6c042847701823a7c15683b0818308f42338f5300ef32ec03b40bf874e016c22e823c80b700141d3823b02ea025c07f81df0196019414180bf018206ec02d848d08a211840a28ea3033e1d54204ccf707bd0516065848d08c211440dd80ff00ca011420f83df19ee1494756405b82ea102406080ff0a5a14ec35283bf008a151c0dd806508a2118402d80bb08fa2c6c755405b80d2019402d86791de6051474f4679837603fc034806501d22c6c74d86791d551a960dd806900ca3be47898f3b055a03a423e8e088a8f008c22544bf8a8612fa05fc1df000a019405f8f27083e019479840bf83be0e9c002823b02ea025c07f806900ca016c05f8edf1dfa3cdc0dd83bf008a0f7c43c8f0c876306ec0748e08817f077c11d84c3074e0014204828302ea025c0658065076202fc246929b08ea144c74a8780817f130c204817500ca150c29d854709be02fc0dd81c31dc102fe3528689078611dc03280bf08a2120c353841f1dc601a40328f01078611dc032805b028a3acc75d8eaa8d4f01a4032805b1df23b6c0a28ea2817f01a40328eb91df23b6c78980bf1e791a9603286830c82335423a8840876311dc07f806900ca0ec429d88e719c632f46618ccb0cf3070c07482ad1c110ec623b80cb00ca123494d846d07621a940dd86a70cf203a478b46a780d2019478b82ad1e011a960328ee28cf311dc70443b181ae03540348065083e0ec477c8edb1e261a242c481bb01d20ab41d48cb10bc11996321860d8c7e1392261c0d701aa1aa4063440980ca008c0428409048619e2204c409010a019426184611e6e107c7a644c381960194246875f09be239c3b083e319a9102603f80651d46107c75643df8dce051a1d2d25f0e323922141c005074e08ec0ef809700ca0ec403b860b1e7e01a403585a10c1a0dc403280ff00d2016c171825d06ca16041418f011e7a3bbc2c683bf008a07f43b283a525110a0e032841f11da1f0c77540778196123c24982830a86151c2ea80768763339c20f8cd48507035c065836b05e101de03b86888183019476d841f1dc500161d3823b02ea077c0028421084e0ec406083ad20ed03061d881df084e0e9c11d817500d241ac1d881df012e00dc1d3823b01fe0a0c21381751f2e030412e906485070ec41d3823b02ea077c04b83df0506037c0738f8a850708f422881750506109c8374283884e3e5c14186bd19ee109c01b8095033a40fa1efc3b103be109c21083a7047605d483b43b1812e039401b874101fe1c4a1d6cf53075903060fe807f01be48a435d8d87247e38fc0a38409018209e21d3c23b07be077c1d38425084e19921d3c097074e08ec08983b103a6130c93983a11059130e44c84d707bf0dc445743b182263b1a1d3c0970226019c032817b00ca08ec1d883a71e590ec603281df01aa032c04b83b103f612341ef8ea9032e11440e984c30a523d3a261c097007a03fc14e882d0dce33dc04a80e307450f7e0328cdf0d4a0eb496443b181fe032c03280170a5a14fc7a781c308fa0a7437781f10df21e0428f8ed5033a13ac7548f4b065b1184055423b80ca0cb40ef929d00ca0cb40348ccf047e032c261846707621d8a0a2c03d00fe03fc0dd852501c21b2c36392490d561c2c11d814487630ec404b811300ce01941ef44c3812e044c065806700ca12341d883df8a9205fa1d6c469019611ac246848f0d363c54344432d83be032c0358427065a037c07292b5256e3ed4839846b0a921232196c097006e0e740ef8427012e00dc065806b00d2019c02d86bd256a4adc85e90210762152407f848d08ba44bc1e1887921d10a760e1814683bf01ac14e832d256a0eb414e809700d60cb40ef803701961524246845108d63ec406f839d0d7a33dc04a819d20a10eb614e806b256e0cb60ef829d012e01ac1d68893065a224c3a58f5303be025c14e83df00d6019431180cb0d4e1cfc8ce848c87bf130c073811301aa032c035806900b6249c6bc83df085e433c8b682ad05061aec35e8cf7228e0e9c65a88c122e90f7e07380d5019601ac034805b219a0f7c8b582ad05060e9c35d86bd19ee32d446091709af3008c00b8d5588ba464c687cd7b07f9249e7e4842f1f8d23060e18e36898701ac03384c2912705d40ef474b83be0a7403581751d610f7e0359142875b1d2c1ef83ac8e973abc39fc06b1dfd0eb603581130196008c00b83ad02ea3ac424683fd07fe151426386370d8709742bd43ad875a1b0c03580650c46032c8ce8cbb0925)) (q (ReplayFast.packedGroup 6 0x258c10a91731a9e12c44294923935a246c7c98922922b24548008433125a24da7e3c63123f124b6496893318170fa468a8459051a1a9a4d6c5070fb91c16800882d0e0a26b44f2c43313c930261eb927893cb046450089e5012211641f48c5e93cb45cc60549ad886640044d64705a0021c124f1c9ab1445276610892c08e0b1c1441689d913c604642199005086626ac8b98c0d1f8e30224f1c1190866278c7c98a1d13563f1c50c49e39eee10cc4f189e7241626ac2ec89e524ea3aea4ecc9d90866192480281190cc60c7426a82151735276632481191f9e198c18c84d50c3a12dc1f489d89f9f278c534d1eb063a0c642b68fce8e0b400438249ab8aaa178c2e147058e0a20b47bb84331356482c2ec8f9314da29a434a86550b4219ac12b86108e0b3ddc1b98433070618c431c9009200e1c1468a50098c92393454d8e010d1d401e534920b1c0317642ce470587d2482c15984590d4e024404781ff0e0a3802533c4d3075d26ae2198a67135640160488456953b08543534a6b81220a524d6c9ad153a29ac1f4900381221162800cec908953ff602880aa9ff30bd47e24ff585c60a827f8c64b0cc53fb68da8b029f9716ac934482d9ea220b47e54fe1849a168a7efc2e31ea529462f18a509fa304645a14fcf8c3a12da7e5c2e31f930a84151822701e202aa534ca6714d2178c9054fc78cd2133c5ee456587b215927e2c211062d3f0e1378409054d3eae7ef8fed03363dd27cfc3cb08953e5e25384f89f270fa422a4b43968612da7c5c1191a8d3de633a83071bfd3dde1e8844a9eab18ec1bf482d8a0e20b27a9c22905413d462308f4e946b462451a484f800a213a7a7c2e305453d36040807f1a593d2e287845d098a128424f81c49e8f0dac1334f4386b6099a79fc4a103893cf609480309e7716d42dc8a609e73145c8f04f378cae475a79ac5b50b6e2f82789c3cb1e2504ee28783f502753cb624f850f08ba3c4a790c4e1098d3c7e26f84c49e2f137c2a64f1589ae315a42dc00510b53c4e27084c49e1b044c9214f018bc631ea77fcc751df319246b54ef389a6314a777c1d307413bb631f86970d113bae17182a69dc7079406d4ee1849a168276fc1ed03613b7609081b29db704649214ed9838a3b261ec8ec89daf13545dc4ed589a6315a766c5af24d13b2e07c84929d930f2c2bc4ec792062a3a761c55b1d7506960ed81a49d83046475fc497096d338e16f8ce29d7b125c03b4eb99d72310275dc6550b393ae62ef8c3c97b717742f18bda9d6f17742f18c3e9d6b135c5d04eb38a2e4312758c51723993abe0ed85329d5b125c9154eab82320692754c45f1b2318fc6c844f1892e13c2753c4d309711c6638c81809b6f18fc6db45478a8e2f7a752c1190fb53a8e62f926518d533a62688bb8915f04648da4845800a2114002884f19d2353c4574e9b846615fa74bc4b9023225f274ac61b06313a4e30c84b29c93084418e4e3f82320c622e4c54f0b9138ee2ef92b29c67046418e4e23800a1f3a6c6c2290b0135e626884d317ad354626884d317c133a626988ae99cb0f9c4294ce384520a9a665c4cf02f933162db9258996b13442698bbc9963046425c4bdd896a2d0e30e8318963713442698a62943f038450f40978b56025a011c0e10045296e8468fe0924f18e41bf491d82023c7a43cc06110f114f629e8eb09207177492648f1838249ea476c509249d239e2d58e2281ef0ae407b471b80c61c6a1d6c5030759149601e852491831a7495248bb86de43fa449c5a91ba121c615f8cc48e77073c39d429b81e20a6a120c0df04811ace06a80650ce63ad429586b290df04bc92a486d8cea469a435c44d0896127c1e584ca90831134416c44b07ae13e23f4c58d0df11f8e00f844a8fbb13e43e1c63b07051eee040808306f91e562aa85c88eab04c4265474d8eaa1d323c0c1f90a991d56690808501061d542e585d10ecb21bc2e388708eab1d5443685cd11ea23c43b0c0850106171a3aacd8d0ec217543aa476386e2467a3b0cd1f0f751d7e0e982c307751d5668f886e8e9b1d343f485cb0fc6347c3ee474d810a020c2e387e28e9719543a0c3710cd51cfe32a91f88e4b18e42d147199686060a389c0f1015d1be667487248d5301540a046a787d2214a352c509098d19e62db85b10b76327a2a5c0ef05320bc22a3c5df0bba2f62276ca5b174e04644ad44c38b5216dc2da8bdc88d32f5c4358bd0850700d4141440981d633921efc91b12460fa448e43ad893e13e21d3c56300610da61c183988507037c3a6423d8d2a08ee1b4866a83bf143434d92c6828b072c1cb40c1840a093a05fc081020a06fc35840978c96198203bc2f50c3d016e2c69284800b019c0ef800500b601dc2128427205901de03380651d96108c766405b80ce0194002823b03be016c03b81751d8101de213806702ea405a02dc05b000a077c04b811303a601dc2108427017e3af40a280c1047a019c03284ed019601ac034929b09261a243048f79203a40c42d0819f0b1a1e5211ec06708ce40920a2c421084e019c03284ed075a409203bc05b0196123404b800500ce019403b8e93033e074c02d81df0226032c060929b0926051423388ba828b019403380691d8632dc276806b0d12182476685a10b121e52060c513036901de00281df00ca019c27683ad1175) (q (ReplayFast.packedGroup 6 0x323e6d28c8ea0f7073c1c05079a3ca2b5283bc6410ba2324a83ac5d107e648da815c4e1205541be2ee85c30c261a3a836c31b052a022c8d7506b8226074c0d75069842215f2832c2cb0c09418e2ad857ca0c30fcc245505f851e0c7281fc3f30ba2408a81dc517253d40c681885b50b762f4a818cca10b722f7a817c4cf205540b610f9186a023013c0544f5187e63cfe2e885788fbb3d443ee844c9e27145c3484aff926e2bfa3eec7dd15061f741ec8f511e2631b479f850f202140ae09884cca05313846e650278b9e49aa810c66309ae2ee27a7ca27171b24dc58947dd8fba0f645c68f1308993cb628b8c489e27143c0e283d71e252e361ec849f0a061f745c68f1308952e361ec8f2d0fbb3d444f28f510fba11324c7c21513151f764c78a870fba0f647a8902093c72bec49b8a0e8fbb0f64287898f1ea210cc3ee89e30f863d3c2658113181e2e347f68dff8a2e48ac30a869093c73cfc4f1845d0a1e13142658113171a3fb426785170a612e368da8afa93c710cc90585d923762e341ee8853042a3b844f14b8d860e40542878675098a133c3218433038a37fc5c68987075e2602812c51718b51f764c78f510fba318a3aac5110ea9408e2af8578a043143c8c981c507ae1d5280dd1891459405632185cd0a1e16924c7cf51131e1132220c13108813bce8c38ef28cbf133c32f498f87b2263c6a7501188ba323e26284cb099e044c6474f4f8b9a118c7a74f51875a0f624c5c31b131615ca77fc3dd24ad3bce69f84c49db3140c24f84c51af60f2c02b83fe9d5b16e43304b8d93562e32754c55f043e15ea647d0110cc531c62e5900094a3157c110857a94131ae42d0498f899e3d2a4c5c3dd0226132a1c6c307071a0dfa4c3c9ab192d260e8da91890226133c263492f80aa132a1ecc92f07b219d42e68ea8924b1a543a043df8c62168a1ecc3df0fba0f644928c2523d624d62dc8ba0924b0f6460e4915892e31423eec5cb1db10f661ef83d90b9a1132378c6f10e6913be2a9807713750f661ef89e507be13bc3ee86950c7e0f642198925192611323eecc7109de0f7c48a8ed908661f7449a8a511d5a326450a86491412085433184b1080b101418b49359dfe322a492c98f1d5a261a3a5c4d1191d13be27783d907be245476c89e50d2a18fc32d8433089a324c4c18935124a1d2a4c1c98b1d5a260a649c6752321323e1f384b289df13bc638c3df13c92fae02c840089df0f7c76c84ee952726ac5494aa38bc6193c346497d87c61a2e26888f889df24541ef8433154631c424b8c8f12fa154c90584ef0d162faa647c4970c92324c2a98a69191e353a649cef31a9d31c68dd843318e2283c4be8215241617642f18c870e7216841268afa98e31924638855314d2353c2568c8f8c3e12c418a885298e33be46384aa39546323c7568a98991f125c3248ead152231ee2a98beba03a187a551ca891df22a3a1ecc3df1db20f62528cead15292796241844c87b30f641ef89151506046421989e509061f74504d17314163ab450a491587be3d4422647dd98fa3ab464843d987be3b643ee892f1ea224541ef8483023210cc528920b0bb2178c8b991bb08662fac0e283d91d76284c7568a0894a346ec219897d038a0f644d58a510bb23a542e14a519d7631ec7568c8e92fb324c7568c8092cb08547e947dd87be245408c892f14d23b6460787dc925f0f7c226491587be46ec48a844d125e2594219920b0bb2117c2d2897d12d71884312859c92cb0f7c48a844d202a24be8dd84331db229fc90585d912ca120c0e283d912d63aec4978a4892d72a8c52849658d361a5454c8ead151d24561ef91bb086625941cd844d2036482c4b585d9122a405c1c1501d85e60e0a80dc3df12ca113480aca7f0c82117c2d2496587be40542268965148a299c2418a58a02f18c431c859ca02b0f7c76c8a7e87bf0f7c2e686871081354e2c0857b07ee354a7d0c6491f41404e2678536a01b0bb41da500b89a62562804c6390705401e361866aa00b19641a44fe189aa2eca7e7c6390af13f2e2ad86591fc1249610a873910a60f9c4b0892312791d2e49486952416178c3a58924926b24e434a920b0bc61d2c49a4edf813a3b7a7c9c2151c652fbe34a892297d7277c1f384b909a2120c50b47dd89062faa1efc7dd07bd2fae08c8d4709a646d457e497d8cea36444be47dd8a0a1f7248acbeb09a624525f5cfcb1473462451c4aa38bb2477c308497d8bc62a8a4b7c4d523110526177814892d7378c52289658b724962497ca631532076c26885369247195c41649158906178c549482d86ba19aa382c215062d0f7e4d683df0e0a24bc416900112d520b6219896f135625b47bb920b0bb2168411c824d122a24fa382c82d07be1c144f98bef012210cc22b4705a0020f7c416870492370144058470588663ddc38289ab123640145f58bed042a482c18b85d905ea16841268ac8923726ac4f789f1241617642d08239049a26d448ac2f523811c164d2900514c90f7e4d6870512fa400441689ad0e0a2454219892312360f7a4b1c2f50725246e7bb84331236302c4cb89ab0c7e264c225865507ae0f647bc859d128a24b62ec91e492373ddc219896712c6482c4d5844b0bb225941ec8eba87bf10cc48d83df08a9248e4d6892d124524de10a8738925b24b46058978925b) (ReplayFast.packedGroup 6 0x6ca0eecd0d11720ea411188cf14ca17942c1855b0caa303c57d81dc8a6719fc3a041dd8a66179c0ee85dd1372273c5b28b6d22b6134422d84b30c0a186414585c49373479483289b883bb2be450688cb17060bd40ee87388bcf30b42ee90788a6737fc28b84390a662fc48178ac88bcb299446788b90bca303c2f38e4d190a2bd445bc5dd23c9179e6ff851708722a8c8e68ace8bcb29944ec451ba21a174445b90e883bb47948e691c10742084c2f385e50a360772467c8b90752088c5328acd181e19542ad8b990a6632245c08a0b119e2bda299c4970a2e28f433f86872392133c25a906b0a652bee1d486550ab617448868579191e4482566ca65181e2b3457d8c891702282c80488cf8596233a57dc51715f52e666158eb115b92bee8e68b11253e2c2a566caf7162240ec5854459851a116245cc3a9117228d67e38382919f0bd439c83a3063208440e981130af61a1c0d748b9946a0ea462b8a65117226b428a8aa311d214542838223192a233c8e686550cfe20b458048b9959a17746078f1520fa22e2566ca6518b1233e80488ce94cb40242e58a3d870615ec1798fc4946b0ea433a85130ba236444ecc38311a60c1c06a80d72055234e2e88fcf07ee323c76343a9875202344698e47135923a62ee869291cb0b2c2ee860491a7141c1c1863b18e213f2467cd85079a13f22dfd189147915668108a648aaf091c2d144f18b964b0224cc5d90a2a4aca1a5c5cb0b0106461b58182811b0ea404682231d9a06445368a6314f20d2c5474191811a0ea41118c0f1d9a064451a84990696406a24cd189145d06460468223181e3b348c48a30811b303c1d4808c82370f8c8a1408d84462e8c0c88ef909e22f1457d8c8b119e234c5078c0309a20f8c17a84b30972116c29884550c32126424d811b011a11e428d831704260a3435585c50bce4902278c4f10aae25f47c78be08aaf30545688dff0ca2145c17a82d50b7e1a320c8c2231746065c1b989d91606301c5e788e911ca428c63c8c9922ca0bd41f18651231e187c21c84591fc207042ac8557007a045c0c886f70d5d276656684d51daa3ad45cc8bbf087241f417a89ab179a0c5c5e485cb13b12b368c48acd157a0d2c5784ba3974a2fa45d18fa1185d2fa689a9162974b2fa461a8ad7174a309c61984390c9a198c8f5842908a9459660390a318f2462c64c40ed835e06cc07680aca2c7310c8108bf2a2c31774300515f803a00bc1fe515d809a09a28adcb6507c62db28a1c6630c2a12ca6fdc6411bf544d66a784d7172a2e8c8108baa9bf7156c6fd512f996a353a893c22f0b0143a62bc855d21d144861f791209d8f40242e88ec70af1448694990e8a21b144c2e8801f01460fdc86451079606134456350a398f2125c61a4fe1896e30d2766cecd14c62a642688a789d9b3b3458d84d714a53b3652c84d514e13ad656b84d51579343683d89ac991f032424943a98446323c272907721460e041d481ef1d6a07bc76680d101a6343275ac06500ce060265acfe1196a3ad46125105a19e0dfa7f0cc1b1fc2316a87fd1ad0b41428e6078c8f10920fdc1f790e9205b0344069902b872e0e02766c3f71d8f0fbc87448b78196124a111c22307e619d428888b7130e122a45bc22307f20fc428888b7027a433463bd0e91093001442448b7844622dc288849f205613f245bc8b718ee29f2369c51102621b4c72781b298ef213c11a8530909f295426b8a868447428c11147e78b46167412585f68447367411142358a2e29ea111c1310a2231dc64784cb0c6e128c25084cd099e433445b857d046a088c3f38aa7154a2a3c53684391d8d1f9e25086370c5e492c3f392932142081411791868fcf213c11787e6909f3b342dd8a5c8fcf1f9c8164235909e29f2111c2352396088c0ba80cb015a06d2427c84f044543a68678382a1ab19fc2bd50cf861a0c3c01850cd810e06ca864c1c508e942960788492916f22dc851c3ad20f741ec294502f8bba1944346502b87e63e7a810c4391bfd240e21c89029b3b14448154bfd84a619aa45bcd9d07e622dc8108bfd0916144433a898718a2145c6ff8439181e47345684bfd9b3a22dc62683dd0a22145c5fe845b0a6a022c0e981b097fb0fcc5fe50219b3a0fcc45b9021205e353c26b8bb0a05f37fc21c8d4f09ae2e5a810c64920413676851902f214a313c62685dd18a227e430282cb16e61a646ce50a58a2219d44408987190e393464550a3916e145c288853503a606bc08983190c2e1a42817c511205e353a830c659049a156c2cf4ef3887226aa63bc5cb1f9d261e2e58d90916f261c8519061116d31ce31784bb239122de28888b7205631e245cd1e515e122de4c38c770a22192445b88b923d616bc639855b0afa08bc10f8ef2a14742941f98c57130e428a852cc57130e323c851cc5917ee41f621c906e9e2b47945664c8f8ba23f3a5e5c43908a9261e28886750b9636444c38c79177e323c63992c1181e084439c8af0930f41f42888bcb0cea172c6c889870872301c5cc8c8f180a4b0460782110e722b32647c5b323d5261e33a85cb1b22303c6478b030e7227644c34c8f8b96323c1ee8f15258208446a7831705ea460278ac9ab1e2942868d685a29e2b11546024c8f8b96323a5e5c6750a22172c6c88c991a9e3c545e5507d8b960fcc7e7cfcf0705)))) (q (q (ReplayFast.packedGroup 6 0x3d3c2a984e9092e0e4c4b189c289d3283c54e8c02872723e41f48a0a81470e0c4dd8307060218a4179808d0a1a19d405185d70d12148427488cf13c6125c47c83e9182a2b442a98392919f29b455289b114962a3a290c08d0d3e0c1c31d850d1aae13f42908541089606c4815801f019e02b2274cc4315c2311461785530726177490584e9205d1c164fb8a0714f1028e18383010c520bcc31d808d0a1a19d405181f50d3e1a245438705119e31b42a9884f1316121430f48cf919e13f2382c2f30e0a27da051c30706020bcc50a80a3145e154c6364a2f93c61214427861e81470c1c31d808d0a1a355c27e8521011240ac06b80a2942b2a9455388b7147d281e49b8ae093db18c48e449bf860e18ec0468d570a4240ac06781f1248d26ee04686310d2e138c8e449a7926e2ada301c5b70bba180a4c5cc8d198a2f12427c65115dd13be1f38b9e890b125c61243d9890a036a046c3d9011a314c27783d9011a353c26b8bb4905b044c26344ef947a0f661ec8383060213bc54a8a15060e2bfa277c3830c7613bc2888d3d1a9e28ba277c84f15ee269c1ec8383060e343441689ed1376281c326849709dd20b6474882c909f269c2a983d907060c1c18082f3146e29c43268d0d19f62a221ecc3830c7629d42888d3d0706213c4c583d9060e0bcc18b8215137d0f664c5884f07b2289c53a8511070618ec532498b909e0e0c18083d913162a9253ac84f07060c1c18089a715ee134c4f9ca7515ba24dc4f9498b860e262a522c5b91489263e0f78a32909f213c5458511145e154c1c1830705e618ec4c78acd1591213e1c18301145e0f644278d4e95172a345178383060e0bcc3828a8b15912a36517838306020f645468d4e945f0f645028a2f134e14442a9838305e618ec4c74a2f87060c045174afb8c6e128485043a78ac20e9a57cc2150ae1155e2b1855695ef353c4d34aeb87da132a566c4d713a526fe8c489be959346244db4a478bba291a54bc35515271a748064a8d963629ba545c4d313d129de1ad826a94cb085451ac31d062e044c30d8a350995296610e822b006129361cb82c1057a16824d3c9a7147b0f640468c62934f0f644d38a1707522a6410a8c99149a214c1f38bce94670dac6a64a2f87b22a1a4d3c3d9140a34341ec8a4d07520e0c1798307147628cc24b8553145e187c2898dff147a19442e089a7147d28be5198a4b145d29361ec8c24948f16d43014a3b971a2a92519c9e3151d28be5368a0b926e2b424f0c7070d8d180e7e9860305121f3a4ecc22b064d0e9615583a4935317642e2498ba31228ea474c21510a612c418e48d38b9a324a45dc353148d0f661ec808d18a60f6445d8c568ddb078c376851e917734342a983d91176378c4698d75188e27ec5728a7d17ee085432882f50872187c6058495183614444c548d387b2343445d8de323a6144c33a8841188e154c5728a7d18b2194417a85dd205e187c274920a91770f648e988bb13f629f45fb821510a60f945d948bb87b2144c33a884116ea316470e89fa905b24dc56b40a38a0e111c05190ce87b302341ec8de3105a234c4ec482d87b226a446988bb105a378c4748517146523a657b8937141520b66f1867511d220b4517902113c224dc5654a2f93f2306454e8bf491d3154c6f18a2f11d2308c576849712c528be4fc8c4f042a1cfc449c893189522ee28888ba93530f648e98d0d046a378c4d486909373145434848d387b2234c31791f8861f0c3c1c148bb917618bc4d2482d8a2621021ecc3d9011a26e44168c4917f2408462f482d937228bc526882d0a2e40848e68aeb17de31aa416c517239a2b2c32b8bff0d2a20b2526d1d3145e26e41ec89f917ea313c34a8c4d149a30642888d9d18e62692526c6a7042a29ea525c4391815291e09e8322945f28bc28b88e9239a4a7c29884cf15d631941af86d0945f0f645238a2f13f1291e5b98b7b11d3145c4744a3d8a2e1a4a51ac3dd0ae528be4728c4c939f145c62749b9811a0f644dc8f2d181e273a4eccf2d139f1a443288ae69373303c1ec852313720234517821513b2273c519d1cd15d528be1ec8a2f0d2219444db4a2f8a2e27e24ecc9b90a26028c8e9821507060c3411b89cf211247345718dff0b821a4a4e7c5170e722b8a4dccc0f23a626a411a86909353194451949a7842a41b24d2c1311e41261e2ee82cb221d21062e68d9087b30f6483d884087b341ec469849f0a0e474c76f84fb07b2124a420c507108213ea051c12d014606ca469d07b1aad233e23281b08ab313442ac47cf8aa61712345c06b01b5179e2d68dd08ab30f9c47c451b87ba4a9a046cd0d01190ea618083651b8d088e116857c83bb4864397408d83ba35d404641dd83ba19d451a83a90a26261c6ba8223152a29344d488e5152d088e51a83a90a2619d44c38d7503ba088c28d89a514ea29dc4728a468a3728d41d485130cea261c647851b1aea0f740ee85591516269c54688e51495156633a8513130e1a2c0ee87cf11a50ea61d48bf707522fd41d481dd23a6145c8e68383060e28ba1d4c1dd0446474c1d48a59152a29c454483e3087223e454984cf20fa19a454b43a994f611441d4855914e90ea64be902114bd077618983a903ba1a6483b85e691730db46a645e7a0120e0c1798319062e044c108857b0afa1a1c07685e580a6) (ReplayFast.packedGroup 6 0x8262c0857b0aba0ff206ac7f116b22092002c5cb000a4b0410880d511020fc42ad885b1d5208246018a0b00d201ac58d87f481db14440764209800a220406a84c10a22216c0764005800a035442d8af7179900162e58ea90c82172c06a8511047e300c0028b6d0cee216c8c386d30b0215e426586390c5a04a41044005800a215a369c6d301a9216e2e583f9224d08fe2e5885b2582097c12e823f01aa14445f8485b85de172c60582ed05ba234442d8e4f146e03525cfd233018d216e2c0857904a209745fa485790b6393442b48d185de0354468822f015a28de5e68c2693db20dc2d9882691a30b7417780d50b9616042bd8e4f0c6e157c12788d081af05d406b48d18a2204c426388d1036a035e0b9826a81ab302c2e58641079a27b48119127110216042bc86390c5a157451b80d701aa1a6c30885fb0716480a06accb50b9627b44408a3718162db432083cd2046449c2c085790aba035c3198c8d06b603544d381210062021c5cf49a78d0203b206bc6330c5a18e410889a70d36184457b85fb01a6035c10481f1024206b2646c69d13e62db2616d2390d7928de2e589ed0b02097412882dd05da15e43168639181628dc2e589ed224e16042bc855d0c660844605902311020f3432089f3134f30b43fa89a713c6355c0188c4d81a214a24d3cc4d0c92269a503c649140d31ce2cb863c93db27b43a48e7698e305bc0b6826c93db27b43a4872d0361317e12485fa973f13945cf8d4f14091d6e2e592c10ab6093458d822f0eb5313633189a693db172c1e686810cf627b4613848d16da032406592c10ab637ec1268b1b045e0f241844b1b8cb2168a4f6c5cb1816141c3408c2716da4b041088c2d1a9e2c6c4f64c2d9d9a1ce44dd4c2785de1232605c5cb0c822a76547808c952b433c54e47f59c46001439c87f493772a544dd4a2587f22892601c5110262433254ec511230e2a740184bf58c7218b451b4bf18c8232ea5f4c0cf09192f3e22680c6979b04c40f881ac978b392c6364a9996e213545b145f3841a17ca547c67513e5269e54789a715312e962e5857a9747435c8299082973f439c87e828b1f65296e52d90d91f460a3c8424aff81122bfa5ccc1cf06fd2e365c690dd1f5a0a348474b8d971a0a241478fa6971b3e6c1459086970714a427d4b81819a12325b6c48d16a74a043084b4f80b215e2180c30106450a4613b8290966b09dc1be4aff879600c2544ca89164a135459a4a8989a62a22507c0ff028d269e5078517134e1a4430b864f1c9632a2507c9e7141e2bfc4fb4a7194e226c254cca9916b22d4a121c243018d2c6e18b8b5905ea2ab2588d02518a12a3e5478b59169d2a5675a84d715292bfe4be89de95f703342954af789063622566c6511ac92b2613b829493c7141c25389e2954b12146284a9d941604a4088815d035d2a5655b8abd09a62b1a546c2b70b3d2a2e17b8e4a9513135c58f4a758692043c31e4a71948609dc5524a5f8af618e41904127824e00c24ebc9d709a62742523c303060a00c2512c3f114490c261848a4681ab01a406b80d48e93014c3a44a4b839a0602523c30b006128f634d89f30c220e2c0634a3b8a0e13f221ac0610869289609e8a24946f0d141a481cb072928969168327060600c2506cb5f0bc62d720f2c12103ca06b2505c511230e00c409484c693e714346b449ed94da2a6453c8a8f12fa298a4e0c12f065126ee8838ae0935f4454275904e934f2cf45a78b3116a625f4596498b8a1a3bb2084c109021618f2427c649109d234628888d1098d07b60f68ee292c706c40b481b2919f144c67046038a0e13da06ac06701aa0e541a144ab813606c21d4c22905490e261c383888147023424186031d46028c26783a90c0612ac046850d10de282c6568f35154a04c426683dd2552289a301c0a3075212ac0468603099e47ac4738659049a04c457d86a48957028c46784ab11d3262c63648cf81460ea44378603146e23a45238c228c07028c1d48603140a133c5054603875212ac43789ed137512ae05184cf14160ea604684830146023430183a912c6280446784cf0a1a12aa4b1c0a30c060ea46ba8ea3011a258c8f589370b7216d45624963899e143479d84ab82623bfc26643a98c06028c1d489a713e612ac9328a248957154c51d8649135e27042da84d50aa6495c25589629383283475e89c0935f49944d74a3ba4ca27d24f9c08d03e228ea4d3c3a90c06028c4d389f309aa297c49b92651621269e4d388e9948e13544748a60934f19244d38f3b23d5269e75689a6947702342868675036211bc23084fd23fe189c8cd4a3793d213544e9498b9dae3082469cc1909aa2ec2301c3a911a6262c3018a29116e270a301c98b137624dc58a8603158d27b64b28c6f0b6e2ef24b1c9631365234e051808d0d2e133c4f68382919f16e42da89dc8147028c046850d119e234c1c14a2f8c5e131250ac21110a5282e046869724b5281e3278c6893c7112c27e49bf819e03341cb49bb954e26c43018a62931728ec51348d38c7634da467c08d09be028a382c5ad1955175e24b8c4e8a430d846a644e985720e5a051cd4f01450e4e52c8320814702342868675070618a44dd80a30d36234c34484e9072513be1f484ee89d307d42449246872719d4046850d0c521a6c34488d3060e0c044df8705119e)) (q (ReplayFast.packedGroup 6 0x367632a8c4d0d2e14ec8e4471b837e04146ce871a9f8b034c064808704de0a941784f058caa0d747a24ee99e320d6c78c85831da6202c1b287f105ea3f141b28f09010e3ba471d829f1cde095c7824d17810e0e041bc82df1a2e19fc1514f45849a168c31c83449e0b02240438ea11e563b447628ef71dd20f0c08282b1040200fc00b4ee58f7e242c13b881e9d3b3a74772828f1e093b4e8b58ed311653d06068852a9da73b4c78580891e82034c068865506e23d128b5d16b11660dc48b6516f8052006443b84030872465446a516d9da63c2c0448f4101a603448b68f458cd61a0434b86950bee14a427d8f491e8a1704464516d81a6009c32b85fb049e3bee7a485871df545ae48283711e39459e78580891e823d242e0890f1d8623fa6a9c5d11aa53d0e12682e31e85459611289c0a2c7173c6c8515b894a342274dc5d307f23a6a8a7c2a5227703bc0554ce18abe08846705135844a0a8208ac2fb022a0c62120d2670481449e8db8378a243186c18b47438e7a1d0a003c075000e388a887c46101e2123a886c1f50a9943f62158e62a1d314b424850e781e211ac6824a9f8c8218fc3228a9f0232265a86ec1f9146543563ee84f6926b24d486a91eb126a190431f8643184a318c2589256a1af19f43418610a1ab18fc32188e8a1a7264408c8c34a1a318fc3218cb4a19719043218744a147190431f8643187631142db8bae832307bc0c8503584222d6249ac1130c7e190c3228935150e309408c90351301423e16e824904d940d631f8643196a07c481a493582261a14320863f0c86191449a84b109aa32d45da8a550b6a04645dd895703e206d4045848308b62e5a49ac6410c8624d460e50898bb21f3a669c64319a51d6600e8758a10f174c840c231258141ee11490798ba615ea836c50f07e61312835c2b305620aac857505f8d0e06c2829c6430ce6140c344502f8a2e4aca075c04901d5403602b84c496db174c5b64f7fa05e40347bf504f8ba21602085c10b09f140ee28884caa0730d3c66850358d0a06ba817c19f1efd3dee0cf81991ef5408e889858921611fa623f87e8a043037c0384fe986aa3f9e12682669fb7143c2664f918d2e13748e44d6799f243448b6858d22f533e667c90cb0b0a434a67cc5890b0e45ba67accf91ace067c67a4cf9833a066467c4f839f0606740cc8f909f073e0c0cf90389f1b3e347b54fd99fb2066c7f34f8d9fd2066c7ed4f7f9f1a06647bf500d833a40d271dc8fd0f8e08543f8486190be216471d8860a0130b042fb47218dd21c821ffc02907fd3f8e01a80929fc304140a34fcf820a064a7e3c45d1f3d3d167a284eb1e813ece1cd806e9f5b03ec2474fa7878611dc2074f9b8c9a2ae27cbc0cd091d3e3e15880169e9f174c2bc4f479e8e162484d856d22753d1e840856d218100364ae85b71335002e005840f001a3cee00987268de31bc42f648798b9635b2199c05f00c20cca00bc879002d3c8633f82a09e2b173c1504eff826e0ca277cc059046d3bae1b3822d06423b8e318863921aa19aa1e7c365079d3b7e523803102460c8a76bc24b07310f3e2e5822d1d52465c2bd8325079e015c09180308e8f19cc2838d908a3f147c0c992390e8d22ee17f88ba9dab08b475e4ec785da1a7427886110bf60afc7a34e0385da1a74701434d869a476a75ec34d19a13ad62e785a49d5b16342c3912a888b06ac3444099878611dc0318085037e1b649378445118a33dc21f925f03160262357c3c1008e1aba751c671233e1a542494e77806e04040cc80e5032630b403841c38386283a723c47d2515047e3739219023d388e23b83c3081937fe08081b903251b7601b86dc9bf703d429d848c9ba308dc1344d9d8e6646c40a34d9b86b60d0a395c47f03fa1caa69bc5111a6d364e28189829ad30dac0c04d658c7218b41a44d5f85fa0cba69ec5cf0d3a0b9c3084d0d81560a9a467c0a7119d269628889a499f7174c6c64ce18ba2357a646c5071f2d29462e98a509867140c6cd47d38cae1a5c1af87d2984f1a7c6c9472b8b1a1cac02d4bf58376283a025c04b23a92fc682f83a2979b291c6e54b6d84524b02468c05707f921160a9830506451ff626f86a48f03137c3c044418ab63f8a04dced51756135c61940058b960014116836514bd00162e580050136029c1148eea81370014241809a83cb021c04484748223022427e40d58a7a4b2a04dc0050a26172c04d83f30881026e422800507ee172c75480d50af218dc31c855d0136044401880d10a52480204dc5cb01aa15e42ae86390c6e0234754800501360fdc28990c9010e00c40908cb516d9035600283f70b963aa406a86370c7207940888aff1a11044628981211f2e04440a5852883cb0014046809b03ca0344069839509ca32d43fe835b222d1ff63fe87af102647d445441e5996a172c00280d50aee0fbc6a9862d0c72023404d846b090e079406d88d106b609240a6c14d06912db6088814d11a3148c27283911a9e28da06ac08d0b9615ec468821101aa08446a78ecd16b22a2251bcb11229d234600283f70b963aa41f780310242144c23581b290af18bc318811087ef172c1fb91268137144c2e5869d238a15e423591d0800b172c320800504520b8c2bd82a70c66026c4f9848c8feb156c369c659049a4282075c0eb015908fe2ae83f10af1) (q (ReplayFast.packedGroup 6 0xf7e06980d12056422c6f043a981a603441ac91f91a2e18c41b4408f8caa4764782407d80fa3ba4047433b902e09dc464427b8d62161c2c290a8811f0cec1d48f4704f601f448789050f8e023c3f9882504ee0d6c1ef47f3981e01f2047c33b07523d1c3e3890f00fa303c41282770fe6023c1298f068fe7021c12d8ed28ecf034c068839522ed1c6e2e58ec686870ecc0ad83428d631ac487c43a984f601f406983a906b2378c17682df121e241441285f512261f1c13b85db1e1e43e412c86b18b1242aa1d4c27b00fa0cec1d4890f120a1c6c2e582e30f8e1ac42bd86390706209413b876704b2098c1ef476781a63c2c2c285fb1e1d1ac619d807d075209ec38d82e30f8e2414487808904a2097c3588277104a37841c58cf90bc645b42c48f488e37034c0648087100e0bc21d4c0d30192021c4918bef0cfe0ea417843dfa14e1624871427b80fa3f2c19d407d8676034c03e83df04f6097c12c84f10fe509ee2ad907b0ece261c06980c905e21c6c278825104f5261e2ad80d301a20e041b4863105da1f9a3b3c55b0ece41ec1bc47f38bee16823b3c55b01a603441c7907b0e37034c06482f109e2097478c46b19e16162477843df930e1ac48b8833b00fa0f7c06985fb0fe61c6c8b346b186760324069898700fa1ac417885cb07be1d9c729837f0d2a18c431c90068ecf034c3b386b1867601f44c383df06f21ac41c149878676174c03e83df01a603440438ce320f60b8c31c8383071e1fcc4c343df810e0f7c403c5d307510f7e12f826301a603241ef82f10b9615ec31c862d100e476406980d1071e009c12790231209201e06980d1072e0dfa1efc2ed06f20e0c77189051156244a03ec0d301a201f41ef880706d218c48fc89af921e3934482480781a61d9e06883968e4b3e147c646b18fe618c48fc890487bf01f419d864101a603442ad8f4722e20e5c1b488070c621f1c3f385cb11021a749358a9d07ba1e8c2338def10ed09ee06980d10e4a0da204cc6310fcd023e0438e9d011e3a641448e9e811f0a2c1468ee680fb0cec044808700fa0f7c4d78767121e0e0473788251e523b447848ea11e563c44762827b04ee09f40718477078606fc082809903c61ac421c86f7011e064a729c0d3004e24141278e529d673fe42bd4e539dee3ca24d7c33b07be034c40385fb0fe6261c34a85cb0c211fce06985fb004e093c3f98efa930f034c2fd890111fe1774799480781a63b0c2fb85cb0d2a1e9a38dc71b11fe1fce2c48efc8f4f156c32a85a317fa4b021efc3df07021fcc3d38987011226bc40382fd0ca23bac52d8261206a19ac88a87e50caa3e5413b87d90fc2411c2aa82d494b7021c52d4807810e201c13b8fa321b20a3c842826121c126be3f987a70702261c7a389af1f2a47240bb866a935f02247a087b106e226bc88c498781a603440448087004e19fc34086970d2a0a8c29485f709f63b0c1278987124e1ed43dc8eb30f61261e772890122ee242a493c2cb1bce440446f851711911e9e3f9838101a603440448087103a249c33f86810d2e1a541518529103217dc40f87a709f6394c4c349278702034c01383710cd61954127902310351fce1c08927101a249c41d87f305fa3d1c72587a8924f021c1c091c706f10f7e48780d3004e345c41f8f470f8e0f7c127825509e2244c1c082cb104a09dc86c43df9e8e1f1c487880b124e24141ef91f510493d1e04391c69a2f0dac68b4e3ba15e1624884433b867638ec7a34927810e408c1308926a2e3034c06891709e8f3d1c459517186f20e3a493c29f14b61f1a392c6310e490f7e1bf892707bd3d1e8b8869501a6034404380290032009c1b8866b233e05cc318865509c605b427081ad06d2093c2fd84012316468412f91a71e8e39543cb51a7810e06b472c8792a343032400c802704ce184411b85d50919462e34a8371233e05b46d4866aa2f73d742b68f689f2b022431791751f2945e629491758a0213f28b8d17106e219c4647517189c6323a71dce3b1dd32fbc4918697191d38ee47e8e3b122616a44828659049a3c1271dc33b01a6243c77491711bc2209471d834f05fe37043e3827722ea093448285fb22ef178c87b5175810e0d0c43791749c77378441280870032009c71d823704be3fea8bac7a302b6055c72a4e3b810e2e3c3e38e3b04ee42128b8c39b2117034c0688c0f07293ba648780d30032009c41f8de305da46dc41287c704ee3ba471d82371fd224142fd85e321153ba641f833b0a4205941a64ed384aa2e8a2fcc45310ed0cee8b8833b01a6034404491751da624141ac83951e562fbc2fc8ee911fd3b4e769858523dd45d6607917186763b4c06980d122e23bf42c4890511fe45d41c091f9072d45d606980d107321c6a781c0d30bf53bf606985fb01a6009c12780891dfa45b4781858511fd45c631880d3004e093c06883690e3623fc77bc5891ded1c6e06985fb1dd21c6a8b6cef10b823c0a774cf090b823cca38dc0891e550cee06980d10e360cec318865906d10cee38d80d301a20cec782916d0b3a18e4774516d867645ae06985f69e0b034c94c433b8e36034c068833b0c720da45f788b286771c6c06885a31e0a0cec526873f11653c162d1871b01a60344774c24d06d136760cd81e08e373b4c7748f051cde160c0448f2b1da23674762871b1e5d) (ReplayFast.packedGroup 6 0x16e4423479394d2227a047d195010e06b403e80d3011e1fc43d785b50fbe1e4c3d288f28f5f021c0d680d30fd6242c3d2879e811f465404381ad01a6023c3f5890b0f3e22343d2cf89031204642e087cc811f465404381ad00fa034c2d7808f0bea1e5c47f88870fc23e240c485c102323eaa047c07d0b76217403e85bb010e06b43d2878503123e242e087af0f96023a3e6c5f71f551f2e8ca8087108e203c08c838120123eaa047c0d101121f2c3e683831bc618ec0478e7c8f5f021c0d6855b0f0a3e240c485c120f641943d747a580fa16ec04381ad0ef2156c7c487a505ee3e248ca907b100a09dc71f8888900b465471f87ac8f4b1f9483d82770f491ac63df8ee50d6221ca248c5d109211fc603e888d0b6a22123bbc7b90eee1d9c7c447b9869a09f23b3cd75101a1bfc3b3827710751d9e29087a88dff021c2e78fe48daf021c7f246b18112021c0488fa51efa10e40c5881c8ca701f442885b30b72236c46c85bd845a13c20c4c089010e06242de903d033e3e1a2fcc5bd1f12034c04385c11f560c7410884f10bf516f6044808703123f72248c50f07e607921d4c07d0fd616ec3e8439b80fa23342da88be872f021c5c742d58032009c16a437990fe2324353886686d33b5413e434780fa16e42d5885885ab0b8c11b429781a202245c1407d80fa00a48d6427b810e19fc152427382323db2088c2e30c2102fe2ea9190811f034c0688501022218ec1b48d1680fb02fc03e808f075209ca047c08f135d09ce17f834f0cae3cdc845834702b2476a03ec08f017e35d406980d1004e093c13e838f00fa209440d8367204501f605f827d011e01f40368273107e09ec41b427d9aea4842139c08f01a6009c12780bf1aea01f403680d107360e3c139827b10160bf440383651016194c06980d1017e35d41cd838f011e009c127807d00da0224135826d222a08441168225058623f43e3855105aa235430f8495052e15cc68485f884f7034c0688d75071e009c12780c901120d9c135826d044a201c17886950cd63e5429585fb1ace09ec86284eb06761ec2139c0d301a202fc6ba839b071e023c013824f00fa01b4482836704d609f411287b904ee23fa047c0bf1aea01f403680d301a202242c1827307520d9c32a808f0cd609341cb867f0d021a5c34a85291f8a17dc27d822504a20de440e883b0f7a249c48543799026034c068839704fa09dc3d7427d810e1242139c583017e35d403e806d010e2094139827d0b42405c1bc87c722e2243c13b84919f4600d406f808921e234048774379810e08946e08257053d09f603e806d017e09cc6ba88250b060c4c06980d10112021c2ec8379050e4824112920f071e0a7c15288fd05c61754489890f0b6e16f4248827d0f9d16f647e8089010e3eec7cc916f0ada3ee2248c0df006a408435e86b7042e426c680909c86f3202c52d882484e735d4412834f05fe09346e0826d04d61f1c16182110522243a05fc07d00da034c3588379017e20fc13985bd049a124436b85a08b7b01f435882730f8e0de405f883f1bc620941aa806d0032009c48285bd05da09bc11b8879121e17642edc555067d16f603e86b1120a09cc3e38379017e20fc6f188251226243c1d5c5550bb60cfe13b85c484e70de403e86b1017e20fc1aa806d010e0b7c8db91c704da244c47e824d0b52241205fc37900fa1ac43f88087017e09cc60782e312c62092139c37900fa01b400c802704e619641269291046e29da139c07d0d6209cc3e34275806a16f481086ff0d8909ce03e86b1120a243c2aa839b06f2303c412827713521d9a05fc39b06f201f4358805d00da034c0648089010e244c1d587c705e20b2c2488905121e17d42ed910b2212437c8268faf1c7611dc1e1827704e609d406f8035017e209480f833f1bc1124600c80270cb209349488dd0875701f43588379181e20943f88087073e2d641618211053d0de61d5807d0d620de441f88051226202c06980d1104a0e3c24891df0fe2338c4c3904a99c7021c16589630f8d124603e86b106f220fc40580d301a20e3c40289130fe203243d18ce319f20b2c3e392271cf2124267cc08721b21ce47d4908d0505338e8ef883e900b01f435888050756209440582e314b748143e349878fe2062c46a9195115e22424b1d035053d201603e86b106f2202c3f880d301a21fcc3e383ab071e3fe452d47f3810e3fea1d5d02d06f301f4358880b00da00640138d1706d61fcc1d5826f06f246dc11b892d10f10de61b5807d00da345c35887f3075609bc069802704da093c0fc8019100a0de411b83830ab60262402c0c9010e0a8c2ea84908fe735344898d171016034c06883690ca218c431c88ab0d1e380448247ed86d6021c73381ef03621a041dd82df011a0de2358c371100a0ea4737806d0fda195435847ed8752034c0688805072e1fcc0368027049e09ac10887ed100f415c2c490428fdb1fb43f048058fe60ea406980d10112195c491835d17de422c7a286810d2e17dc29484fb100e201474788fe900f2334471851720b120162ef905c8fe71f5c03680c90fe62fbc3e984928fe7034c06883a906e20f7c1ca8089004e39bc35886551f2a093c2fd852b04d608443f68cf90e72431427587fe8fdb1ce440246b181a203240438025003219bc33584e309c21a044b181fb0fd9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100e02c84028753015c0a042d585aa0a921d1c3a30b0e162473a43a39bd216146ee439b80a6432a1cbc5450e590e3e0f5854c86d30f946f743478a4e0a5c06d433b8d2a1d8a17dca59064909ce271852283130074047c02f080101f62aa91a2802f005c0c4807d0cb6001417d85cb011e0064139822d06ca465c278857b07ba0d1c31c8325022604dc10484830ca6469475381db0efd09ce139807d002e062432d8491090644ba139c01703120bec2e580d301920da41c7808f00fa0bec00b818907be0064014888107fa13c4108886d0b96032401280271cde0c448d683970c5e0cec87f85d907360c748c282730226133c352439ba3ca1f2219dc2510b2e0cea1cbc55b0c824a4431e825304aa12f425d817e871f005c01487f505f6005c0c485cb01a603241b4c5fb06760b0c1cf834793da01f219dc6110d36123217dc189002e172c32080d30d3a21e417d886d21ba28cc34485fb1102119c39642fb8312005c43c80d300521fd42fd41a985da09ba00bc019004e06a419d823700fa023c44f85b90b5602241a387ab0fa224dc10a885d0fee0c5c18e885306b6093417c82fb008a41fc8419091056210f400b433b9aea01f40d4889f0b7200a41a387ab101e217413b87cf228a17643fb824d21fd06a60d4818884e72d64817881883530b8c3f94189872e023c03e80d301920224043836906760624228838f111a242c3df8497087206a43588ee50f3e3e941cd87eb04e60a3c86d82f1208a399c0898e8b11c50e6e43787a484e70cec1c783690312023c485843903522d6440f41a98f7e22340448087004a00646ba81a90fd605043cf809104e50e3e047818920fa22a2148c24d04d906a673c808c831301f40c481a910e6217c1b4888d011e01f42d984d5120223e42ad83dd1e7d06a619d8369011e01f42dd85af03520e6c2698291101e35d46f183a90fda0e3c42c429180fa16ec2d783a3042209dc14885ff0b8a186c72544d380fa16ec421439b80fa16ec19d81a90b5e034c06482f1104e0b2c1cd87af04ee0a448a2821107461e6c3fc43a38ba24b0442c41a9835201f21cdc86500fa023c1d483a303a616bc2dd8369010e0e6c220c51303610e6e0698089004a00640a0838f0bea221c3cb81191c350e3e2ad87791e7e211c1ee8ec086f3062c59a436989220324247433b80fa0cec42f85af16da216219dc07d0b6616ec5b68900835316ec3d54189921616ec42e408f81a60344064808f1aea06a48ca8137102e1ee441a818907362334907879b11921ec4178838f0f9506260d4919500fa1dbc0d4808f045a06220d4c08f06d21bfc0d44295825e43320d4c37900fa023c14a81a905860e7c4184295825e21bc73c87df0ffe3a248c441a980fa02242698295035211043c44295811211043d841a989a601f404484410352219c048808f1aea205c043833b228a0a543ff82110eed134e3c287670422023c6ba8379010e1dac26988df103209dc8a288030eef0d445d144d3811e0da41bc807d0ece08443b580d1019207ec04387cd03b620ac3bb84d3171a05bc0b6826e8ed701f43d6878d0f511d9e1bc807d0ece1eb43d4876b0f1b299c3da4767811e06a41b4837901a203240fd8d7500fa1e343c287670f9b1f3429b478d90d2237c40c878d01222b223b3c1db10521d9c53543798352023c1b4807d04fa1a7475e82110fae022432491e10d1e14542ec86110d0e172c27d8379117d1f5e1768369811e35d403e80d301a203241cb920f06d20bc43cd838f0f4a16ec42e87af104e1eac3e5c277059643623d7cd75101d1e9640f8809121647d43df479b86a20bfc691436986d20e5a3c9c5150a6111062808e7309f50e5e3d787a4835301f40d4879b0ede17343cd808f00fa21342d98441118506a604781a90d0e14143eb822d073506a603e87cb011213ec28a87d8811f021c0128019011e06a43c98141072e141c0d847d9811213f431b862f00fa196c0698029235a17dc2ce88610b6616ec480434780fa0d1c42a85b311dd0e5e04781130fb239243ec808f02260c7400c8025011e1e4c0a081a9010e417c1cb87d780fa0e6c46692c10b5e230a1cbc7930fb206a40438019004a023c0a0905f02260e5c3d88215117e190454e87e08f2701f48ca876f232a023c08987d90f2639240c4d19500fa13c40c488c28f2746543e5807c8353023c03e8025003206a43c98141232a1f2e46685bb10991e4e04781f102621f5c03e41a9811e044c03e879303e206a409882971d12351c43f4793811e044c06880c9004a00640a08f81232a1e4c3ec87cb236e173c0fd869b0a1249ac3f0d243102d1f2e3c4886703a649b43d8408f811e225c03e91950f961f5e3e681d30fad1f7e0438e0e8faf14dc44e47cd90fa134c44e47cb8112140429f84fa8f5f01f42dc85bb11ed1e9603e885f0b6a21523cdc50509060a5a3c9c07d09221dbe45f85b9109917e60488eaa811f023c44b41898b662132047c087035a01f404787930bf21dbc3f28f890f5e06222fcc087035a1e6c3c2807d232a17e444385b3108d17e608c85f911511e6e04381ad09e208443d2807d232a1e6c44491e71f151e9604381ad232a1e142fc81191efe0d6c39c87fa8f27021c0d68785232a01f47c481890f261f2c08c87a48f9701f43f287af8b8247a23c9c7d7232a01f43c987a5910a) (ReplayFast.packedGroup 6 0x3db41668fc719e63da2010c0691ee6057c010405b85561e22007cf631ee60184007801702be161c2c48f751ed60aec345400f81763a4402d806700d201ac0078f5f1ed6109c7b2825d1eba07f401c80710d761cf491f8279018a104202dc147002e02ec748815f028601cc7af85a101b63d8402d8907247e1aec36a4073802e057c039414380c2051c7ba801701763a440af82b501b63d8402d8907247e1aec0a18f6b08fe06520a1c0bb1d221f2c0a14195884e1be20a3c0170671050e05d86b081fb0abc92040bb8f2e1d8c05d8f751eba106c7b987eb03fa1f643ab40bb9ee6005c03280f502be017e0f180da8023123c2858492801f3d5c00b87eb1ec6057c02d87151ed6109c05d80b701721b940348f5f0b120044007840e80b71fac0e24021802e036a009c1bd1c6d002e0af852902861e3a001cf59078a3dac0058f5700be086404081bf028e3d7c0018f6300b61fac2c180131ee211f436c87370825004e7b380250042016c0a3800b10ae0f147b5801308ee3db429385a280273d9c01280031ec6004c010815f0fd6036c0058f57037e020402f821901fa49bc91c858f06560e641b9819509ce2bea2c7c081028e3d7c0058f57037e000c7b187eb00b6160c10c85e08007000c7ba8021004a0ce60af82b185761b9202dc15f00063dd4009802500424a0406d40138672000e0a38f5f00163d5c0df83c51ed608642c6847f0006163c7b340038f1a0f147b5847f028e3d7c0058f57037e020402f8219248a48341588f630026016c0018e908563002c7ab81471ebe3d941e28f6b08fe06fc10c808100be4914906858d04ba4a247ae41479ece0af43c6800b1eae06fc1e28f6b01fa0084012815f1ee6036c0a382b08b1f0ae47b18f610fd61dfa20dc7cd1ebd051e35d8d87028d0f1601691ac80c31f5c7af400b8016018419ccf7503c70b047b34061801601840e2c7c91ec5018600580611ebe0af47b340138fd61634957801280c300b41e287eb038a01847ac80810432490401691ad1ed6186c3bb41c58016033c7ac82190042009405b80c3038206e47b88f5b1ece2d2c3cf82bd1eea3a447af81c51ed61ed43f441c582be106c7b9400b804200940af80db0d6a163c7ba859b1eb206e40058f6b0e1a3db43b383391ebe01847ac808104320094010815f01b603740f186f70e1a3db47b380fd005a178419581c50731002e2c78f75004a00840af80db01ba0ce47af8f590432163423f800a8e1b1c347b5858f1eea11ec21980250042057c06d80dd1ece0ce47af8f59021e086407e802d030a160c3d787b11ee11c362c78f7506723d7c2c6870c8b1f0094010815f01b63d9c087810d005a33c4677838b0bee160c2c78f6b0e1a3db4243844a8e1b0094010815f01b6037419c8f5f1eb2086423b800b8e1a186c00547af80c202040e085e103c60cac37b839906e623c23d4c4e70a551e36010802502be037406d44139e76104a2cdc02d078b11fc8d68f6a86730ce4087810d005633c4677824f078a3dac2c9c5930b3618f21e2c021004a057c06d87bf004a00840af80db01ba33bc678810f021a00ac12785911eea11fc2c18f59010208643c687b507891e36012802102be036c386c1b90d6b03e47ad42b181ea3a44213928684330ac410c8f75055e1f7a10cc2b105520084012815f01b63d841558f630d6a08643d746b585de17d22c8c59118e50ac63d48f5e82bf057c7b182b10f1a3a420afc7e11ebe0ac47488f730ec63d740fe82c304ce1e7c7ad80e9055a01840db815f1eae1ad47b381cf1eb23dc404092410e1a1fc423c82791ed63db43b3c5831b2d1ad63f08f5f055a1ad413c85830b1210647b542b19ee60ac40728f5b038e3d9a39ac60b09250ac61588f6b084e3d9c39a921b250d0ac635c8f6d0fda3dc415886d5a43a1d9a158c7e11ebe01840db86bb1b0e0f1c71b82b11ece072c36a8f571eb2382c275914503291fc623e8f710fdb073c7b341c5838a0dcc65c47eb81d2039c7ad879f1d211f867b387e11b0e1cd60db81cb0e6a3d5a3f0c6bb0fc23dcc3ef80e719e64a1c7b484270eba3daa36ac1cb0daa3d5a3f2c6b91ed91f863e68e908fbf1f5c7b146d58daa3d623ecc2891ec11f5e12b8f648ecf1d747b447278e4e000e38580031141106e035801701b60aa415e82b91ec23d7c7b18201083609e407387110e0626142e087671ed91f460e581528f9b096c7b247cb885a06141e48f688837005c2c3841b1ee91f2615c8f66843308643dfc0f51d2108660ff82110b323dac7b9858301ba00e421380711a021af47b680fb0d6e3d8c14482191f8e45ea3dac4271ee51ec68bc852a8f5f3d941298f5c8e1b1c348d887359c16051a009c7631eb900460088013028e488413c400f8e661cd48d8920d028e003c13c47ab82c63d923d4c2b11ec11e961ea91ac88e711cc702479f82e23d923cbcf630f1b098c7b2478985120b4a19cc3391ec91e1635c8f6a8eff020c8be47778b1a11fc8f886b5081e004c02d476f9696005c7b9476b81023d623b3c5871ec208044838757247e0a2435d8f5d1eee11747b48cf31d221d8e1308f6484ff48fc13f46ff8a7e14a2358d2871d21194e1298f648c373d940af81631d2210947b7452788fe3dd45a59275090e3372269c5cf05c644d225ecf7f1fa912ee060826e887b3a34738858d1bc9)) (q (ReplayFast.packedGroup 6 0x2ebc2778bd6903b2ae452a8957115e2e821c9c84907250f161f683c4824f212409c812690370efc1f548198462174c52f480f86c6202e34f91988823174428584108ea31a7c3a847b98c761a9232fc5e30f9d17962818d728957029c2ea82a686d3174c4c54301816e01c20f9c12f060104f609e903b0c760c8a076c1f30955019e02b85e480970dac3218dbf1a3620643dc863b0c6a18c418284cf09be03b452c804b00ce22646a1817881db206427084df1b7e18ec1b591db101e1d8c076880b0cbe0da440d85b50b762ed240dcc610b722eea1b4c0ed06d6203c8ed881909c2137c6df863b0ec6202c32f8369103616dc637481b903213845de465f90320dac8ed91cb05da353454981e902e63b5c13643699032138463140ed9032138432f8c631b7e18ec3b18d1b04560dac90380ed103213844c08a05177a0da4600465f9a3608ac1b592071b7e18ec3b180ed23b6197c3268ae715722b2c4db83691281197e32f881883ef0dac0fb480b8006202c1768a3302e609b23dcc1370f71206609b8dbf0c76131c28787fd0916205e3968a329027074c51940ed826e03b2407c3031b7d1ab62e886ac901b1444266480b97d2093a404cb610b6e2cb2403d03119463cd46564235846a29f2402c643196a3a0a401c4e5196a44c23ffc67d07751fee2e892c081a303446ba83948ff3020c03f80851f491fde28484cc8feb461c26547f38ee613223f6c6730c7a129e25387ec8fe307c428681ae8fdb129401847eb86c60eca238c4711a091fa63598c2d0fad1f9606684928fc31f7410647df89aa27a23ecd1391d5a42f23ebc03701ca0e723e6c0fb09251f2e31886390b3d1f2626f8f0d0d491efe3278f1287ff00641ff47b584520b8c1a587b1a1ce0a9a3d7ce590f451eae016801f02811e7e515893b02322aaa3cbc21b044e00c23c7d1bf07511e361f184d1097214dc0cf845a8f13325c5518c988f0b2a4449981db149d1e060cc83a08eff35f41bb87032442241a3bbc10d0fa11dce092813500611c160dc87048b1f140c2c7476f837239da3b5c44722b51d9e07392868147159c051473581f61cd223dc69f08f5178634f85e0840b1a74102400f81f6003a3b1c50f15d51d6e1b2916486eb021c1ba4757806a4082359c1991bfd08362818d4080cb18ac31985f10b4619cc8dd9009018d016e07c86b300b6005c919820d1c4d012e032804a8e4f0c2c53a471f89be309a388c5d31fbd1c361e483d3099512ee25d826c8e1301548ea470581c23672381c1bf1fc1038e1458fe28127038c6f980928df316ac5ec46f78586181a372c5cf19a51b6636a808c827717441f9823f254e18dc2af903b02763cf236ac5d51925105620a8d3c8d6b19043b946b18caa4b0412992908d171a5c33546798d3e376c6ac465389be34da30dc113035d17b632a855b25822ff485045e18a1a44322cdc5df0c01165e32a91c88b23138c1b886708b1f30cc7e38d408a4f175493544c38c824a8a251c75b110111ee2848780832b190c0ca446987e62202221c5d305be3d4a065c69d019510d61a8837e811f016404782368837106c65585e31959106e2ee85df195110565498d4d082703e402d44118d3e3f5a1e2c50f09890d4e2a4872c86a30af4127433986a63342100c2011f1d0cde19086310cd90bee128861083ef07dc17d432b8a5e0e82193d1210ae10c461f384b8841709342cb859104160c4217dc2eb07750b9e0dd81e082231a5408842b580ae271a142c1010db90a0623c8e12836306c402781ae84ff032406881fa84f30d942848137098e18ec25084a305f508661c5837e840b173c82941fd809e02aa0f1c35323b5000e001867903c616e42d98c9c83c719e465285670cf21c120e2c3651381065634d8db2831b3c0463e415f89421b4a0a3c57d0c720c9a0a1c2ff06a204cc19240fd844a40e206ec67f0769032e17383b4818b173c2ea848e81770f7421988ce81670a9c1ee8a1480e7355c035cb990a5101a60e7852880c31a0433f847500bf03c4054405b858238a2019c0e901f9008634081b4801f0aec30582f0801711843f18d88800711a447384c317c5000602d8f6300020aac7b04001801e03e400080031eda002c3c2400380423d5c05d84790005002e0108f57001e02ec23e80f90007002c7b8400180d2017c7af876b00b63d8c0108f57001e037405d8e9100ba36ec0198001007600e40598f691eba0cac001405f80423d5c007876b00c2017a034c00f00423d5c030c1bb0d69017e02d8f6300423d5c05d84351d21000e102800f019e032c06480bb1d22000c127858300622bfc1e48f6d1ed610547b9405b81f6003a010c7ab0006057c0a9800f017603e40c183371ecd003e007805b1ed601ac0af8f73002e017a007c05b1ed603140348f6d1eea01cc7b085c100423d7c1008061001e0ab448387090e2223142278703050a17b42fe848f08a2110c0c68f5880e701a47b6808500e6016c7b580c58b061062039c061001e00847af82ad01763a443f5805d0e4d01a602d878480c3016c7b580611eea11ec3f2406180c23dc47b3805b1ed601ac3b740619ece016c7b5806b02be120423c8f751eda0b04660405b801e00847af80bb1d221fac7b98589084e3d8413f8906804300847b082bf1eea003c3f580bb1d223dcc2ff86531eba0a0402d85c10e3e) (q (ReplayFast.packedGroup 6 0x8b40a891890f3d17be2538d0887731a741fe83c90b4217bc305839717020e641dc479f8f3e2a0c65889488f3f1e7c4ef89a31962245a4efc277096618642e2479f8f3e12e24eec1510cb6277c17085b90b762c1c4ee918893bf05446a789d513bb16e426a8c1c93ab196c65a90dd11532a6426788a9157127161c891168cc3005c33049b78722148486e81e9073217bc0c549afa3ea2d524d4c3a70b3d261e5ad85b3165526162d985af13b9258e4e885b313e1256615d826c92670fbc79f491980a201540da49018ab64a441e490a0866b09bc19a826891c7174448c46a58d4a29842d98aa0828f08b40a343098a221744356904f02520c22352c5af150105460a888e30b5e16ec5db415191c6054435285b317751a960a88c6689ef129c27b421f845e087c0184595a5823aa411780308afb21342514147802e15f40a3855d0abe04aa265ccdd0925128e3b987fc830f006c1fc830912650546480818702a2172c11f885b002e3aa44268649094634fc35244a3802e1dca184c23f0c82005c2bc86370c6618b426541518cb6240400285cb0f6a24040c3865b000a128c2418959045e1a6c2e580b102a2184418485fb071603641248963237e1e3c6cd859504da056c6a78e5512ae16cc26a896c92c715e431c862d23f90546480822f0b960c2400b825104be09740a48151254e1e3c19241518c7218b444281510691256648081870946120c34d85cb0b02082402689590c22317c13449599202172c16e82ef0b02061c32d80050906082402683090f1e005c06d835b064b053c192495188260eea251c6591102156c12684a307de4282192c1eb02f10c267548017069e0bfc11691970af60c942ae812b11a1061e48085cb1d52005c4a8823f10b621343b98309030e00c24a8c65b225d25365e4895d17523a9452e49419702477249dcffd05451fce11f80170af218dc2af87f29267005c2c0857b07f22212493c017124d11ce3208017110a11cc953492b87e636948364927806222141f792a69233005c2c083ef10ad032e69e84130195244e00b823f07e61ab42bc855f0ee5121e24380da92170b8c0ef85cf0ce6279451e471388321c4c7d849058aaa0bdc416c64b1fe2187c18c84cf092a20b2480c9050b6624045da49059202238c62e490191c616ac2dc8bb691ff140434448fd870a2a5a0f3c1e70a0e48ea47bc69d01ba1842479c053036923c627b86850c7904fe0ba815d069104ae09f812a91df403426347098d0e1a0430844cb8e12132a476c05922b9239e5228a4e91c7353c32e824d0cb21a3c2ec859f0b4215848d648dfa39e255a46dc4d70b72314a46cc1cf01b50c2e07d82f0825704ac018414d86160532462d1cf16cd227e122821d04d5050e1158142913b0dac44c471f86d61c7a423c5131add16d62da91ea8eff22bc531441597c247d44ef4331812e2ef20c5cd6d0b9a1cb204bc84703162ae404b877f0662227c462889d1fe6449c0258a57126e0dac20a89d4918b2f1c79c889d1781227e5938b250096290449b89c5040a2c8c3268f128663062c55c8331012d1dfe423889f03162ae404b912712b6012c495836b082a24dc48c43318c9a26e423d40979572211c0c5889f118a255c46c8bb505fa1934198832f012e1dfa46ccb1f107607e44578521148123168c48ab88317227c42388c511b2236c6a788df2306193447189b90742076c6be818b075a2efa471c64d12b20e84297869091bf2c5c4a691cf1649236e46c864d2312133c46d88df12a226e4284869b0a9a23b47f98b6491bf142434d84cf0c9a228246dc5090d36228458b48d9927a2abc46c91cf157923666a784cf0c921a6c28488a18742074c45048c5908e353c55c88c5196923268058954918b2a6426788a98742074c34d839f23c20b0c28a91e50a9a17643438610913f2ae4454889f0c9a462426781311af6230e34888bf9762145c5d948a99572227c65a9188913f211c44f8ab8914326e42a6489f8a1a1a6c8c484cf03e239cc2a64441814e110244ed1cd0a2a0eb244cc69f23ed211e1708be3158e19446d68be085c30b8432485b517aa36b440346798a16211a2f0c1f51cce19e42f04897a11235b2446ca5d126e276a330c36b082909e626f8278809704dc02542e19f36198216bc2d705c2036a444c853100d16d62da8bba841b3b641064247909a091c850415f8c6e057a3edc511026207c40d744ed978e13b43ed484981de02ba3fac8490fe91fb642487ec894f212425347f390921fca384c8490e111e5e42487968ee721243b944139092104a33cc8490cf104ee424813a882b212420a41499092052213cc84904f10e9e42483a6910f21246604473909211ca158c849056122164248d44868f21241a3487f9092441243ec84924a10f3e42483ce90e721245e6486d90923b7a0f6c84903d921a64248a9490cf212457f438990920e22432c849141521864248a4690bf212451243d990920f62184c849061121764248a5890b3212486748579092354a07bc84901ed1c7e424871e90ab21245a5485190922e2206dc84901b500c64248030909b21248c348478baa3f5a421cbef157120fe2ea8db68f4b191417f87a490772a2459648379af22f1a41ac215064d20ae2ea80a7054920a617e864d1abe1dfc19841118b9e0442413c4392415207e31d8a3a89df) (ReplayFast.packedGroup 6 0x8346a7815113a9086e560888d17a10836123809b0b7216ec2d9820d09aa10a426b8c3712c630fc61886410b96120c54e8bed1bde25b2106c5b30136054451c809b041a16ec0a885b323122c32106c5b30b72091c33a809b02a2083434d821b0a1a1ad4111420d8b66091c04d8151041a462456d420da31202341064247848e17bc52a809b062a1d643fd84ad0b5e26143318bde895b2f6433189da872f25742d7895e862b19740a8865b012e001418a89d1163e2adc8fa8baa862b0e5c108834b174a0f742a78b43095a0c5430f45ef848e17ba3fdc9870b5e2ca23acc151158216bc5624247813605442d9824709aa29cc4b18b3915b6198c61e421b813646242d981510435198e17a8e4a8bdf46242f7464d975216bc5d645ef813605447f88ac0848f16cc04d8151048e28e42d985bb013605448c48adb161a46148a1821107ba0d2a123c5b30b720544111d1891609086e56d820d9f16251a04dc09b048e0544111865b210e134c170409b8446026c123820d0bde193428880170cc6084410d8227109a05443ac898314a91d6655f8a351459198e111809b048e08342f7864d02a2196c17082e31e29193628880170ba629440c3823f10d117be111865b02a2026c1068511048e005c04b855b0ba629440c39079047e084443284cf231217ba106c24716da08322f7ca2d16b22aa2106c1510136088c123858f0c9a196c17085cf012e19d40ca85ef0cc6133c41491cd0a2a08322f7c1510136088c123858f0cb6025c8c484cf0f86143c00b84c511de0fb463b45bf8bb21a3a2c7c65b05c2173c04b8675032a24f455e858f155e076c29a85150a2e1f8455d458f840a34f455d85d9205d091e111809b02a2196c2c782e10bde091c116881c848f091c04d85bf0bdd091e111865b02a2026c2f785110b1e0b842ad8f9b14aa198c2679181130604c4250880d07f2091a2f7c09b0ff61d643fd82230b1e196c04d815105c241d42f7864d0cc6133c09b8d7b105322fc8f0481d802e217c83147fb8ff6207411187df84221f7a40ec2230136054432d858f05c2156c83192c107f20fc43438a55048e260a3fdc09b0446054432d858f05c241d42f7cac3136624f455a809108ae10cc21c90331575163e2c784f1045a088c04d858f20ea13c4108888107ba196c00287df02a217ba3efc73914a917be4d9893d1bde2ad22c7c58f013617bc3acc01704f117be3ac82230b1e353c267865d0d36026c28485ef11422d9a2f7c1510136088c2c7869b0eb2353c267865d1572142445085ee8eb343742c7432b865647322f7c9cb126e239a2d2c95b118a2f1a2c7c09b0446353c26791e10a2a163c45f42238b7216ec11185a516da31822d2c5a5013616fc111809b0b7216ec6a78c6120ea10a45ff8a031bde25fa123c0170c5e091a2dfc4df026216fc40645a5844616ec2d28d4e838b08b40e245a589ae3162266c22d1dfd128e0f781ae8447088c5b6809b0c86088c2d285090d36409c00b85ef0c92133410d8227109a05441c8801709be128c6d883c90eb20984331842f0f3f108c79447598722444c21189c4899b026c2e782e30912120c28484df0fb6133400f8d0c899b005c8d684cd0aae1d6451744cd854e1dcc87384cc8bdf026c28485cf0c86005c1028d3d24c612244f280c710aa11ea2d2c22316da0de2111c09b0b4a088c44083f90b9616f611f80171d5215f22d2c2230136156c7a88d4f09ae196c44083dd000a27ec4bb8def17ed0de646d81510b7246247d08afc8447026c10582230fb6236a111c5b9041610a446d89fd090616e45fc8def12f1082e8c485b902a22b9a04dc9dd16da277404d822d038a026c1bc820b13ba156c111822d258217445ca83dd0b4a274204dc3790416054455b8a531ff20de410589d114a6054455b82f513ba418c96083dd0ba2026c2de8319022616fa04dcb9513a22adc32686631bde026c46445bd972a16966f789548417082c1bc85bb18450de61bc89dd045a0de41b289dd20c64b042e891bf22be1a1c1ee8321065218ec0898057097212dc433849709fa234a1dcc22d0ff50de61dc837914a9026e32d89bb0136275c04691f510750de61bc89dd077216940a885830b7a2ae417a87390632084408990630b7f07c43a48cec8b7b196c4dd808d105220ea1bcc3b902a20de480d45a582a220721dcc3b902a2082c2dd84d50b7d0ee626a837993ba46141088378872f38cc39c893c86f30de4831420b93ba2db44ee84f1045a353c32d89dd041613c4108888107ba00140a88cb509060e5c3ef89691bde2f92105c9dd0b7a082c4ee84f10422196c00281510772135445484d50cb623247198ecc87732774440837987ba450a105c9dd09e208440a8820b06f208b41cbcab70e72294a1bcc9dd0cb60014278822d041605444ab8a55115e2ae2105c9dd16da277444085cb0c820e5c2d289dd1102196c00281511f8e0de41058ad312d22ccc7f988d286f32774440815109e216947e3822d0cb60014105918906f1082e43c84f1045a172c754888100b2005c32081510ce6129c2f791bf22ea082c1dc437995aa2aac51889b5127e0de456e45a593ba2db44ee88810b9619043cf83978b4a119c1cb8a328f3f277443c85d90f3d0ee6278888100b217bc1dc84fc8bdf172c75480170bdd1e7e4ee865b000a22041ee84d509e2)))) (q (q (ReplayFast.packedGroup 6 0x1b3c872816d1b5116ee0e585bb0d4b0c2463645bb86c2072c34c90e524260d647758631064208741a882c3177216ec6354663900e44c20bfc84502fd19864cf8b5f1fe6322a1ccc4b9188503ce1b0913080230d8c32f832919a21afc0b280f302da005432d82db226232d434f880f00220e6232fc363002a196c12f889910050e3e2e883ef1afd072e18481ca8023073c008838e8c9b17dc3e545bd8cb247f2079c0cf019a03cc1cc87ea867b0c8c19e817886a309b41a883b4882314f496842e5939e3162118cb3704ee27ba0e5c64d03962ef40fc880f06c6226415c85f703961a7c172865f130217742de8e430266104489d8c011f6e08c40488a048cbf30946628c628cbb000c89c447184ee27da172c1cb18dd08c61b192950ba608c417284c308e20a920e5c36311321a7c3e984e3066e097c0e5464d86c6193463784e5196a132c2ee91328c9b0d8c367869906c61934318832302d21f341dd464d8d320d8c335464b83364142324cc2119d2315a2f7c3e31bdd16f61949253097916ee30385b70b62326a2d9c1651fd516be1f385ab9d2615ba11dc6550475169667f878124850ba617480ab171d163e26f821a8a9f139485c451f810e0a9216ac5cf010e0b5415144ed82020802069c0c901a60bc226bc8e103421e72174c5cf05d20a82255c6f70955135613b865e899b2b5c56d87bf15a9132665088ab1935128e15b824e893b172c8cb445987e6413a21bc34f113d038e06f80e2879f215c1cbc55d12650cf619e8776872712843b143798382147a199c0850d5d012e1b084cd00950cae8a38f310842450218cc365136e2a4a18ac645056a27644e3427984f22b7a132c15704c9034606980d0825704ac42e832885c30d9443082e0861300548f541ad8946144c0d641e7819a079a0d6c1ef035a02b44d381f685c321b4015839284f331044fa91f51675091e09787f0847f0a646f541cb86ca07e44078719039635a2111c3dd1fa1086e2e8892a8433044c2f2421385be2272083c183020e0602106cf2d18a5082e25384fc830f13f427d863b1731051e3ee84fa82772cdc56c8c3923ea27ba093cc4b0a2e3152092cf1315c5046e176826f04da030415f82bd11ed02d672781b48137172c3208d48812f026c115821d012d026e19083290272218204bc12710c20c8a021c70912a202d200ac0970b5e00540218bba812f005404d8bb6802b026c021865b0006005404b83651031025e04d8043002a196c00181c50b76010c2d9809b1442196c0018015002e266c0928c95012e09e461f40978b76010c2d9809b002a196c00180971822135408d41258b7616cc04b8c110f1a37bc61f83dd028d025e2dd81510b662c34116904f07e625bc61f4043802a025c00b8042812f025c04d8187014339345db4097802a005c1058043845a2e9431c83ce802b049404d8247002a049452a4015824a0284321809b02a2196c00a8511008608640028097030e3ad410682f502761554416420d82a22afc2d58ac0808704940a880150142083428886430b962a7404d804315862b044828aa8841b028400a8511024a026c0a88187043616ac55f82f523e612544c14015802a12b400a81250142026c0a883150b1e08342d586610b490836330813a830f026c37c8bd282772f245b4832b1a9d010e4c186370e7208445d24015824a2ee4092820d04460bd405081870b9608fc09d864b0952462418c91f3099e044c081849506661ce46bd84c9008611241ee92250ff22e5c4e98213002a11643ca4015887210dc24e8014844705440928ab8841b08340c3c13b0b56049405081510cb6025c5e98abf05ea061c5cd91f31de612546c98bc0830f120c80a85a482770494050809b02a22b045ec89db12ba0bd410d85cb02762e740c384cf0632044c6bd8bc30fe610e41ee9002830f049404d815123122b0209dc15101360494106821a824b16cc2dd809b024a319a094c3f30611049605081250fb6028409285110136005c1bc85cb047e061c09d8129099e3aa443241298a22061c11f85b302a2005c75480310252278c3fa83dd23122c2c5678bcb15e9049609284ad04150496050820b024a172c28481870b79049610585b301360834092842909ae26345098def18090496050820b01364624092420d8b96244c05041258b9608fc2d98151002e251c58589bd10b63aa4018812512262b3c0488def08ae0f7421c85e515e9082e04d85b90b663172050c09b02a2196c106820b04460b8435287590c9a08a4276839701420b0c16f854f0b5e2f7c5ed91e48a9f026c1cf8b688143174c05044ed813622bc3ac42238416083404d865b044608642768ba90b5600145d342198b9e026c0a8865b0d36001404b8a8f05c618a410c861089db196c002809b02a2196c32484ed0b562afc41b918889db35ac5e44223841a082c04d8223175216ac2568ba68447083418a8222895b173c3da43158d36173c04d82e309061844940893b0541088e10685cf0416026c4a685ab05c6088c276420b813616ec2d98c67041a026c32d84ad04160c52256c5cf0b6616e42a784ad0f6a30da2a7c5cf0b6616e43da8a9a895b173c3da84d50b6616e47c58992862b173c2d985b9186e0b8c11480a189560a9c05082088417001426a820a8447363411487b0841b083404d8223048f2edc2d78bba8447) (ReplayFast.packedGroup 6 0x2c411285f30162089477f801107220fec198830901e6085c001841b0be245a210bc22508220c4c2c18279042e426213cc279053d085e143913b1f7243b401f81ff042e1c0435b923f0d7a241c49090c104b23c9a13cc40904dd07de8a782a0825702c46e0812b002210441818393044a3bfc1c883090277139465a8523146d04ae058822508220ba424540f38cc619b461d40b1825607dc6eb80f303ee04ac241812b02760adc1fd833100220c2420880b1025604ec1c8866322823ee400b82e1077a43b413c821110a6289c60a8091133d09fe4298c6c84f30c2403f839106260c8484c82f30ad600fc14681ff04fe1f044e182170ca21c0430f849b0d4507de20881f7061209e4775822d071e0c8417082f3121e209472587c684f304ac6eb8309025608c409d830906620bf41088c6d1fa633942db827885fb0ca4190811305e609fc1f384b70c3215bc40388091c960c520fbc12b027600441c88411016207dc775822d06520c84318863906120bf42f8841b1f8243dc84f828d23de288a17ed06311a20f243f341f78256375c0fb82b7861208c20fbc12b03ee0adc3388309083647bc17e42b783ee1044058812b02760044368830907220cc41fd86631f720adc1088305911215d215bc3290642426408982f304fe43b425b828d0c320c542b741f7825604ec27183310612198c63692570b6e202419e83148277137c09d4149922a12da09dc1370a7904ae09581f71dd6052415b873123b21734267862b0c62191c32a8d911b4e0c84282811304220c1409d8e6118910c161a888c2856f07dc77582b70da20c141b0812b03ee3bac1828319002210440a482b70da217c41c885b3043a0e4c18f813b09a2454c298851703190c1620881f702923bac15b86d10b66084410e8304882308ac716436197a239345e942b7825607dc7758411063200440a482b70be2133c1c88361043a08ac1c9831f041a14c2208c12b03ee052415b8eeb06c2084410e822b060b0e4c182436183ee04ac0a482b706520c84195c16d0606128a15bceeb0caa08ec64782b7043a08ac43683930ac20c2c030874509963aea185c56123761f9a15bc011065205b4137826b056e0c2a0a4c1f702920cec245414983ee3bac1b08bb5002207dc775848b23b218c46d3816d0caa18b431786130456087409583fb07222e0420c832b002e21b40a4841086c307dc24591d90caa133c309821102560d845dc8b970d4e39345d443619dd6476432a86311b4e044c316862f0456087410883fb06a23e544368b81083205261ed836108be0524940870886a3179c326835107ce15ca251c26f094609aa309c1f7064218c48ec848a8b670c84318866e860b15c4309865e85fb0c2420d91e5161d08c65ab8b0919460bf418241f78b6608ac116821d042204ac1988309046207dc1c9c3b50ed6009443641f783ee08f46728c3515c23ac461742318b660c24008812b045a0cc41c883fb072632d489e90f30dee198c118866d87c60f9c606466387ca0f9c5f94415958e105459645b386420bcc1848b45178a28121c9c12b09c90c165ab8e4b143909fe2d989f6825700441c881371dfe0c8c10e863b0c620c14184866d04fe04ac1c9866312362c4429190591ffe3ef40ce89808cdb138426386810cd9198e1c986618a0621ac27e427f84fe1eba079c22d01e5072e27c81cb09fd197e34885710aa2049a326c6190aa212d41a845718ae20d3434891cd0c9e2ba2324d0f522060a2c7df45f385c6173c7e145bb8b82201a2d9cc431c962cf22d4c67311fd151e34b83368a7b1ee4191441188321042290c0d9019a0bc2266c9150969104622683da876b1dac282829700610d361a682e487672c441ccc84f0d210d8e20d917e86c314a427c4351899a30c47588c28869b0d3409385a91e590d3609385a918a50d065148cad16c20cf68fa8b1486330c6450d431f96a232446f38a1086332c1c4d78ca0862b28742db8a2884fb09dc4a740438d3a010a11ec99719022d5c7f98b0883ef198458941e981f632ec2474191897e122a06ac0d50a7a403c208411f81fe047c507404b805a1002008c1910d5e0d840c8801100961d4412f89c080970044025812f06c20644008834d06520c8c12f830503de0ecc3e8817c832300440c8869903d106460c8801100961a7c0f4404b809613920c8c1910021027624586b908ea02742494191825e06420f4c1ef025e0cf2008c04b0021032e06588c083532f6c2a3418b8a1e11d20bfc17f0b0e1624896417fa16a161485f40f38b96297a008c01106c603cc1cc83630d3a097c2d9889907760ed48ed827d0826062a079c363002206a4008817f06c61a7418f91ed21ba380c29082ed03ee08740f4816904da17cc66c8cb5047a0d441a080f30f4a0c5400a80d5177908f61b182ed063e0a441c1831882ff0d8c34e83230c6208f419e81e903f213940bf433d86c60cf41db40cba36e032a22fc45f09190e6619481651a9905fe8ed817e8397117c22540118b76072c1b186af0c9223a444c825f06420ca4182811302da44c4008880711c62f8437b83988c9316ec357836303961924272865f23720ca40b2866314be19fc1db83bb05720964008864d226232b45f085b11951198e1b181cb0b76192435784e50cc5197e0e585bb0d5e197c63646f798860f8c60a46af86c6)) (q (ReplayFast.packedGroup 6 0x195c335867f246e4b0433b855b0c7e093494887270792087a179c2371df224ba174c51308150a464cf81191885089e4fb8119125102ee92b80bb0b85060633f83ba819717c41b1407985da002c32c80cb049a08ac148814d00f20ba209fc6590c720e9c09f8918813f060411383a70b4607ac04f849283d71ae43ae84748303099c13580790e6a26a20a7c14f03d60602174c237074e00bc369405f80be062a172c4e10da10b862708f3680ab015411b42b7803200a420081e4856b03642fd42a59fa62a0a14fcf2302463ed214ac2570b3d09fe90f83b682870b7c1b5814284e7186c9214245a28e16348634203892a080a120c3fb224508fe04884391f9908ee2a88af8845b0dac065422b85da3fa2097c36b03f2137c23d812f044b03d4247421d86e2052210bc4a10789083e33988f083ef18fc40241f390ce13da096c12d11e5078e3b985e4831b1e3c0bd414383de0eea09ec5e30bb504ee8198f9f186504e623d90330a5504de320857b0c661a22099c3570685048e120892081fb1a6c2d440d180a208fa04eca050122300204bc0fb0919002e6ba800a802316dc2d7400b801600441b281f305fe196412690050b7a050c0a6814f01a20e541d382c10b3d002e09983671dd6002c04e851303e622ec5f7865724aa0ce40898139042208740588295012e19bc2f884cf027a03f409d84b5092e175c449818c81fb148c89c834d226d027609983671dd6002c32281f301fa0bfc32b81e3026e050c09189230cde19dc340816d056a10dc04e41e38266078c0f9413d8a26129c22384fc82670adc09e81f3069e08ec005829f022604cc10e822b090632d41c9821682670a7c08982b7027a07cc17f834f0476002c0fb8cb5024604cc10b83b5048a0894316820e842f133461241f78906002a09ec23b0836281c347409d8cfe01840f2813c801702741b2886f001502c632b868a813b35d41b2800b0162195c775809d05fe1914170821d04561f4c0fb8681124507de14b84a7042e1fb2058c23b06ca002c07e81f70f360b84108827b04fe02c20fbc09d026e09ca04ec365001602745f787d3091502761b2800b01fa08ec170822d054a07dc04e8bbd0b5a26746098def14450b861b2903900150ade09b829e854b07dc5de83e518010a7e1b291db001509ee07984ee816330344cb8a1d14d602c46514273893e1982132cf831fb20002123d0c9009e017a112c2ff069249c4112423d89061392112c2ff068a00446b186bf24c2089211dc1f3046305448f5422584ca0d2210bc56509f907de6518c0d193e3bcc64041f386ca002a0d9cea9094505262708730827b3024018412f94961c62058cb5704ee287203dc15302f1002e00582470161002e05881f30162002c04b82950d0e0c2436b85130a0e300c03d8149091501ee46a887711d622444be8414801701ec2698011016201ec0a480050662002c1848391027a0f741e4812f046207dc5069235036507de8ac85ad03662d720d4d1592292109c799413d80220c241c8813d093a05241988231196a139489e81a921e506ce5118ca923ea2c3a0d4c3e7038902769189257195101ee00580110162122c03d809d072e08941ee8217036606a40fb85b70b5a329c5108b5b23ea2c32112c00b091602c404e839700f60044112823b036706cc18c423b8022122c1c8807b072e1dac291823b22aa44fc2b685690ae108ee17288ab024d08961cb839122b21dac1a6852322ad085e1c8911c83ef15d410889c0838b310c2388b3c83671774264413b9d6e3ae204ec225105501ee005848b077202c4008830907220274198812f00f60f24467813d196a13941a082310b6e4542097d0171b8d02762b085131d7608ec1e4867f013904ae2c38585218500863399296801700441c880b1001601ec06381b30162002c03d80110722008404b82950d0e1a0428386d7061204ac11d890f11aa21dc3e3903710490086058800b00f600bc4388021025e1cc48ec86310caa0c8c2fd816d12b104be18483d314760eca010c00b005e21c4058813b0be217dc11d86d1057609b433f9135025e03ac0b98020827702c400583c9027a0f4c03d801107220c2451d813a80f702241e88096801700441c880b100f6002c06381b38996173430492be813312e425784b2801702c403d809909a6144c097800b036502660588089012e111c2fb85f1057e02640e286550615071600886a100ca4afa04cc51308ca04bc0d9407b8162026403d8149a3b218c46e5412b9e06025a03dc0991dd601ec05884111b8e18ec31c89a507f60f6c8b58872813300440588dc70c721d6c03d8309038a18ec1c889c10422104415b809907ba09fa04cc01107b6003c6c48097140a005c324407b8162371c318807b23b249d404c85f080f702c4097812b091a1cb403d8182825702c40448097079604f427240b19aea02c46e0863920f602c46e08631025619bc0588dc10292104405881f70baa481c6e08303044a04ac10b839300220e44368816902da056413981d7054a09ac0e8837483ef02c4112812b082208f40fb8336847b02c411292071b8204ac208832b044a08ec0fbc67f03ed085e271854682930c0c903822502da128a095c0b1044a3bfc0958dc10c6a085c33c841104f60b843b58309047a481c0898149066109e62ee8c44829330941f38148842f) (q (ReplayFast.packedGroup 6 0x48e4038819302ae488a0fec1d3216a041477a80e500823fbc82081b903320d040f0852d091904168208041068237ec24690bb0a8604147ce8049035e02aa0b2c0411fde066408090b902ca1d3c77a81df833642ca0eec0411fde114423081a78a4a3e72019c341110e00cc85682b9216100ce0208fef020206e437a819309ce0d0444381a7217e00cc8dd90b4806706e4040806308fe00ca0d3c2c12161066e1e5804d1aa905960208fef01ca0a14859875d232642d427384250edd055e2739192829b074c0208cca82431ae485a410580823fbc01e807f08fa018c29681c1033a015c85c854920ce03843828a1f0ea61bec91c82c904e2429a02bc0411fde040423e837909ce464c859804f9c8e07743a74041829a42d48d6814d216a0414027804102420f4c6d8805682ab10a485e414d809e42e408283b921650416032875d216a013c071c3b52171015e00587aa80a7439c7ce404f8242013c02980e32166015c26083c90e8a234428585d103d5038e090816d1dea014c7ce803501be152429d90672176038c85b904103360532071c6b9009d014e0908341008207f480885d51ba6375425f404fa16a05b41d48ef48083014c85980411f3a069c8339041037204840cb852d009e3bd407283ee809f01047ce9041009e065c09083411ba637540ab901901c602b40ef848e81c704142968dd31baa118423790b7233642ec275847906f1014e02080531f3901060209040812b429c07190ac8083010483380951dea048429687050dfa0b34924875702aa0d9485c4155824214ec85d81592032041414e4041808242cc0cb81212082085c0df853f21761c0c37392391f9e139c2759193216d02560908095032e14b40ab81652032419c17383b30df901060908041012b038404a40418242010485c840d203205b40cb852d1dea1524833815505cd1036020845e87df07840aac3ef0df901060209019081a4104090852d08561d5c36086e90e0a0554833440d82ae3bd204ac1f120cd010609084cf0bc201040cb84150e661b342068095216a11442298f77216d10361df841d008214b4723840d2176030c23f853f217e419c50f8287001e42b414590a6876749241d944658eae037c666445f82b242e221bc733082b46c41d9421782aa4062090c21702da3bd409090b308230d9c03243ef859a487485e4217842e0fbc65a90b887df0d041f743f7885601921edc4510919048609090b507b60ede1db90b887df0cec24943db82da3bd409090b5075342f41d3c42700c9048602b82171ba637543a28121074e105c2ad81090caa32d42a743a780160ea2090c3a70242085c02b874507920ff42e8859503090f5627e8522879f1d0c26d4217842e0d0424643c5851e048a1d9c7032081085e228821702d20ecc83343b9883a019210bc217235a42e485a83b780ca0ed621190bc876712a40b684c11dea42cc1b380e5007601c435e86e110360fac85a83bd23590e9e00b90bc872b067c6648bf4872706ec1c7c16120310e2e77a90b506eb109c85e4367885a42f21b2c42f21790d0607a80fb04d90ce669d8d390d1102ee2a980ba81bb0d5406e42e98c820ba210fc397043e0f3a065c5d30c820d043448505067241ec316832b095a0c243a0822908b22db45888cb509ca148c0654363968a309476d8a8686570d8c05385130ba608a428f8edd06550d8e1f7855d1e9d0d865ac8211073e0b0c78a43579e1a3bbc6ef42738742074c1394351979e1a22099c35502650d3e2f890ea85cb3a542e2422792960464570413182fa014e029808708d6439c3a4812102620fec442907a829b0f04229828113c2025209fc407027e096412f817f212a42f43959138827f3c942c28f228237139c29140a183363ed204fc227136101e608d86cf02e622e2032cbb901420b94032814d176a01e409f85d910960d3c55c835d1e6e02c426782e11742027c5cb868f0c2a39a21a7c92d027d0b96032814d17762ed49328bbc829b053409f85d923ca210a03cc065176a274c0058a55042a0b944e9807916c608c45de8bef1c3a2eea03cc065176a212c1aa873f00f216d45de4065801629541a786590ab6190409f830b049a1b4c0328b1b12020f54831830704222d64590434f95720d3c2ad857b06122ef432a8532869f002c3ef42e58e722ae209fc13f029b0c245de413f97720b945dd85dd027e08440a688b71571053632a8f3706ba0934135859f02c2359209fc73f16c619540058a5510961ce455c89231e6e0d7412686810d2e425c2cf814d176604fc46f42e58caa2492119c37105c90886119822100610d36031808508ee49021a4c30916210d162ee906f0d2613ac67f434386d6373a1a0c63320f50ce63208338867b13844d2862f0cdd012e00d804a867317448c6405580aa09ba19bc02b003608da198c4c507e21dca195ca51006208cc1e743298c6e3a6c42643238ce6141441f409f8cae1754491824d0d02053404f43218a12137c2be884d07e2131218fc0a9003601441e743199716212448d826e82670c2c09942498b963aa41fb8397006104ce17688790bf60e2c1248133211d0c0e81f830286171964440824d12010c0e1cb87730d590b6e2ad83970da5037683080dd05b617da06ec24d0ab61964320906100ca1c9c58d8fe7043e0f242bc900901b90bfe2d8859a85fb) (ReplayFast.packedGroup 6 0x30415f82fa80130c9c15240078092419c004800700a5002602790b300120d9c77a400780823fbc0048ef5006e01d401990b7000e013c85983c10d761c1c1409040800f001c8d6801f009e42cc01990b70682374c6ea845108a602f47ce404f8eba001a004c04920ce05cc003875d009e01047f790b9216612c401990b7078201141a090bd1d4610a402b8f9d08a60fac3948009123a410202bc4091fb600545d7404f80823fbc85c90b3096200cc85b83c1008a01248338341032e056c0f89019091a03fc228811d0dc61bcc85e842907d5001e0249067009e056c85a8ef506ea01047f78037006642dc00390b4809f013c80c8033216e42d421b8e230092419c0b980e2809f406485a8033216e01047f78ef5006e0e2c0278e2280a742ec0e486fe809f1ccc39b91b10d8a0c04507404980e2014c02490b3009e00cc85b80411fde015c7ce80e108a6149436586c72492004c5fa80f680af01c40298049009e06f401990b700823fbc03190b500ae0d3406192490129018e03184a9017201c2061c053009e06f401990b700ae0d348f88e2281730d046e98dd5235a007c05c80bd08da02da05ec0b9091a123c4f980aa817311bc0628d88816f12fc34484930d2a1392031c0411fde01248598045009e00cc85b904102020664275806302390256911816103f9015e0388049216600cc85b804f08f201047f780e51dea058480c90bd01fe107c02b4071809201c2031cf1b0d65014e02490b300a6104477a405380823fbc04a80532032018c856825f20fe02f405c80492166013c0de8033216e01047f78341214e0acc0ff90b1217e0ccc59787350dd2021c2968f7b03c1014e05e8033216e012485983c100823fbc022804f037a021407f8bf5123e014c77a80b700c642b205bc25f20fe07fc85340638556429a029d1b10d82055a024c063203201047f78bf524921bf4029804901720b9c2968341042e3e74235848c8093013c031901900823fbc07f8033216e11e40de81d3010a374c6ea8e090762038407290ad1f3a3bd4024846b0e9204c414d82e30321018e03280631dea0b3485e4063859205841db405380823fbc0cb819f00a5013e85d804f006642dc0318477216a02dc85c80411fde1d7485984b10186073420c91ad0da200b494190bd175e05440a940c38082074c0be40b7a1721d740aa90b280c7018c858409582024102031c063009e01c685c90b3217a10a40324063a1760d04853804f217200cc85b875d216a0f0c85e80170846215442890bf242e41ac0bf90ad1bee17fc378404f80c642ec02790b500e202548594071a17614ec1a0848d00c6013c85a846b1f3a01c40b0828480e30dd477a4063a17601047f7834100c602dc77a803701ca01c435e8cf70a761234228846b034d02de1a0806302c214ec246846b0209018e01990b7009e42d41e184770186103c29d806301ca03a48568735027d018e01990b7009e42d423b83c3216614ec05b86bd00823fbc0228063010a0d040388ef5072649bc154811b010e2364858411b80823fbc8598045006642dc02790b508ee0f0c29d80b70d7a01c477a8161020b0a147ce40c3806642dc02790b5078611dc397853b016f113c01990b706821234228811b087d013e02083410a76123424991ad0832148c282870d04e21392019c6b901863e7405b906700823fbc0cf804f21660114019810508a2077477a922308c9030e23080c281ef017480c81611de9030e05b906700661ae408240b7806602dc7ce846106a502de019804f02e6022407b4095883e42f202bc29d0dde1cdc5a4404f80661ae415c4033808202547ce80570092013c01990b308c60b02019c0b7032e013c1e89041006642ec0e080411fde040404a8f9d21721d3c36d83c70326139c2308448816f02547ce805700920d04196404f812a3e7402b804906820cb401990bb217242d402b80411fde41040808197009e077a02bc0332176410404a8f9d217210cc1a08dd31baa3bd41b280e701ca42b483384610d7242d421280b7032e06ac02b8cbb21d102de0208fef21ce0c2485984b1079e391a019c0951f3a11843f18f9f216601047f79041020202547ce90b9068202ac0cb874f0db60f1c0199067089a139c0c980b7037e1b74061403380823fbc85c904102021d3c36f8033039a0532061d01902b63bd204ad041012a419c09090bb00823fbc0cf90b9029a073401986df02c9025685c808901863bd435c90b5084a1d5c04a904081871ae402081df216a42e40ad9019083a42d41df80411fde12c403181d3007a01fc07f819b03864a2c061811f123e0be485381ff062d070e25887330dd614d426c419b838646cc723412188660de40208fef217203840de819f0a5e07840cd86fd216647c4723812086f33bd406f8365a16e42e477a836508ba0fdc8594365a17201047f78ef5006e0e7435d873d1f8e42cc7238f7721690b3621382c98eba42d2049c28f055e17fc04942c18796343c8de42b988ba04141a9906681ef410477a86b924461d5c04ac6bd19ee01047f7819d216203dc04a4285842e4062138c69523f5085e0dd80411fde03841a08bf5072a1b9c2968cf707b614920eec1dd0d9649248208703071d07f65fa901882af01043eb8fee820b42d40e980411fde410408081990372041477a803701ca07f437e86fb059a))))) (q (q (q (ReplayFast.packedGroup 6 0x204042807f010605948b185cf0a02140c3c58c1b1a5a34543ca8a7d11ae42044514165a45e021404188e10a02345426188f482b71a5434b88e082af03940d0878282ab0084417413b916248bc010808501061414420813b1072171c41e413b91621414072922f0baa3bb4420813b0ec21e640a8c1a111b904ee26b80e581ca2434072815101ca055c072813b0f8a03940428083121a345447d832b1a4221d209dc0e50102020c09d815481cb1644072808d10220204041837a81cb0394040807f01063df2072c15b02ca029c040808501060394824416582b6173c3a3817b0102020c0b2417b8102020c6d0837b1029056e0538d2102b505961bd8b3e82b702140418764804300846ae890d0042054668f88fb00361d84488414780fe020c1494021804222c444a8dcd09c2020404284f510f500860a3800b0d3218fc0a8814d00421e0a0a8c6990e9a414c3ea8f4d10f50536005874c828f002c3f78151121a002c0a687a10a0e023402480ed0ec2244475a81470c522e641a3414d829a055e00587ee829b020403f81570f8a34b444781a3029a08620abcf4d111e021404182051222171c486415586fa208a0a8c7bb104505361ee808500fe020c6c588fb20060fcc43a413f8b962a7209dc287011904e63af8606826b06843b641319fda29f2090c96716de076c603411f8d3a1b9208ecd291a561a2208dc49f0a55033e0678492820f002c54041058b5a019207ec47b0a5604e47a5813a81ef0f7408987f681d72d6459f40e58cea458c283844c81c70aac0ff8e1681ab0e7c5ac82c304220a82066c39f07420b3c05c40c78cea36da062c4910605030e1848aa68183159c18240bd823238cc5a1821107ba413a05dcb4307ba41a418e40b985ea47948e68739238212040de92ae816f0d7417e40af8bba2a0a055c2d9054502860c284170aba4a9a04ecba50c5a249203ac6550d2a19ac2e588810d620f242f6400d80ea00344c940758b5a16c44ca4071813a2602034cce700bf39c42108e6280b72fc40d240578a16149a019c9b113ee027c5a1401b8c82172c07e801a8063248c019401b803600c4315805a8063006c2e580310af215ec02b82531202120c26f805107fa0f246c284e300be01a402d843b0c461c3c28e80150b12321a02dc5cb0c8212fa02bc01b0906172c26f80310af246fc005857b09c6001435482290632016c18484bd130100c600d84df0c66172c32084890a8602da00dc5cb0d3600c4028862d239200c4034869b003e016c2a6801b0a12143402f848300ae0c241a590e711a205ec0c1835b0fa239544c04057845e00c2028cb4f0af500c62e580310af2120c34d806900b6153428483fd079200a4104821109121434055900100be002c19d878f02f6060c361861106122cbc1c080571caa01444cf898912ce10e48a5403180d2122434d805b0a9a143424180ab0a12172c104867b00be18e4316855d0abe156c2bb91c9030a0354018800b06b60c245638baf0efe2582018c10708e600c403a877880bf01a4241805b0b96190434d805f0af60d2c31986390c5a013438e85091e2d017e2e5869b04be1224114848301d609846eb8611089a016c0028071014205f425e830900be267c4c48967165e10e488a40a18d36002c1308dd700d2016c038854d0a120014114848301d609543d5878f110206141848c691302001c03a85890e26192c8384075a0aa028483940718d36172c12f826104aa120c02d86410a86058425f925d06a101a629d85cb0d3614ac03880050e62360c334825d00d101c6241844d0a5601c42e5869b090619040e782b5018e184429c81e880e32bec24184ad015e172c754853b0016113402d84f1110219a4184805f0a56073c0e680c700e206543c7817c80e308bc005826106420632034c2b50c21018e1138a3e80b7172c241900100b5017e00b87c70f46243c43b823f11a9016e2e586410d36467402f805b173e1842030c55d0afd017e32085cb01fa1a6c241854506a1015e5968b5914c50146028842f084a451a028c79f1e61007602f80630d2a002c02b869d0d36023400e8505052e1734184806100d2061c23a860f090e2e2c0288269057a092c038837e80d31414031869b052e01d400587dd0d2a0c2428a806918d2193c3484075819e033424340698c12282412588d907010186005801d00ae018c34d808d00d2018202fc00b003a179409a80630d36007402b808d0b9a01a402f401d80c6141434d8297003a0fb41fa8859001601ac3f0401d80c61a5400580570d3a1a6c0468505052e19f43398fc7030e02e400e8cbb090e23b41c6824b061210d4038c63b00e2145403a40b98a0a018c7e3869b052e0c3c1248401005e12941ea81f2812b05fc3ec406980c61a6c3ee8505052e111c034887e80eb141486a406380c6120c282807500d213ea03acf5509f901c66348789154601d2031c6730a0a17347eb8089088e1f7404a8071003a018c43f40958fba18c41bf8063839e018a038c6730a0a17347eb87dd0e82117424183090a2a111c04481e300e101d64cf8c43172235447574071996a14c462d4063890614a202bc0570f86342202bc5cd0a0a19cc03180570d11018e314838280af0b8c187844701121e5c7904053903e0e0a027c5dd017501261c38380808300bc00f8236806f0db439f80788067) (ReplayFast.packedGroup 6 0x168c056c003002a31a430583a28143331c1468cbe810f022c03286850d0602e404381eb004e107c01440878c8218fc321827b002a00a66e4828d1c0d009e6de828d1bf9006632086430c8a009c00c8029010e10040508237015a032405c8d108193190c32086830d0a0adc31f830904f502e66dc828d1bf102b605086430c82005c03287b70f7a49643d640a18c8619043418685056e03240c7409d96c217745af40978a42034c312862101f60ac454682f0812b330c66b858d19d5021633a898b011901de327855100ee47948da8acd07420e7c08185eb0bd2055a03ac5910119014645580208063076c29a40258bd6055a007c00f003614a400781cf00ea1a5400d8641004a0e5c12180850a45009634a801b0b96123404b8b52801f1a54018809d04ba19ac31785cb01721a5403a8419001e00c41b887410c5a2e9412f912917de172c03a8ea906e2128c018801b00ea049c20c8094801f172c754803105ba2fbc03a824f0d2a014401280d70062172c34a825d0cd618bc05c803105da2fbc2e5869500a2009412e80cb0cd618ac12f8ea905ba01d412782ef0e22196c00d85670bfa0284056800e8197071c27440ad8c82021c222831e814300c412f85cb1d520b745f78075049e0bb4388865b0036159c2fe80cd01420e4400740a180621c442e5869500a20094176801b0c8204fc4a040519b0609748cf402589c200c41768bef004a0e4416e814500161a541b887410c5a191c5d292a70422097c0bc8051003a002c00d8bef01421ce40928ae4814308d434840518e22302c3c7402586e20092007c407001d00962e58ea90d2a19ac3168051029200940508927223502862e5801b00163aa401882ed17de101c34a866b0c5a01449538ba504be052401288670c5e0b7403a824f05de1c4432d85670bfa02b406881790282180c007c0cb001e06a407781270141032e45f80ca81a32e040a940a19e5e109c8aa40258d2a19ac31692a7237e009401882dd090e052c0e840318d2a006c01880f5091a1d04315862d254e119c35a403180621d7444080a08063172c34a87a706e21a54136803104dd032e7de8f2f04ea455205cc1cb1d9213fa039c45909c90186095804381723174039822901962fec03980b918ba174c4528061183e2944068897b0086160483c83dd0c6618b41b4866b0cde315434084cf0a6e23e422a81d3189610cc096820a81a3018460f800b150201cc05c8c5d0ba6088c2c0404380862de40058a8106be026c574406180e602e462e88a5020e0fe4068813512f614442e9806114a204dc3338864826b02e462e804316f201cc4528a5120f2470c62a81db075e14d426781270a0604ea083c0b918ba33ec03940d18172317403984e1026a41e2065c10701723174039832b12f6034460f811917ba034460f80cb18aa04e626880648197032c34b812a819702e462e80cb00e5034605c8c5d08b202e462e822900e502e605c80d1046231a2068c0b901a2307c5f78c670fa63154008c06509a20042068c2e10173010c5bc8ae900162a0404dc39f074203a405c4073820e026c63389ff00e6317441a80c78b6e019204dc07318ba04ac0058a8113fe08545f7873915d101ce095804316f227fc0398e1d18cd01ce0058a8106e22fbc8ec80d115d1010e0958dcd0d32133c0058a8106b22ba40218c5d06de40a4271806521ca307c62a862f0c5618c422185370a62074c093807312f6031c658407385d2079c039827e8087026c4bd804302561a641b781ef00ca0eec2db82ed18cd026e04d8c1f00162a0408c812b1b9a133c1888064813740a4095404382f63154095836d1b9a133c34c88a502fe31748fc862b0272319c1768043013505fe0058a8102fe20d44ff4139827214da0bfc17b02560db434c8dcf03a6315409590131b9905ee6ae812a818f0f9c1f18c5d17f6174463280c702570c2463440c78a0a0c8c06389ff23ea2d02077c12b048903462e5862d1d6501861f88060819b03440778e4f0b010256128860b0129008601080cc8173008405c4165804249f20adc0210dd9055e01083b082ab0084385415180421aaa0a6c0210e45051e2b190a082770ca419884c6826b18b433740e5a3f619fc96040e189a216ba037c06f051a0a3c6f6406f9b560a2c6d7403d804206f40cf80e10fae1b0437481e1050600f403780e5058a146493e40e5807a067c0de839f00dd0216282840a810726842ee899e8103044c423407f94da24e404889b080430c240aa8021010201fc04281a10f6501fe03f80831a66021400580e5027604d453e413b91620dc4042802102ae238409d821d0676476449b8c1b099e18b4658851b11ad04ee4708bef100102162c888b080430394042877100421dd4040876911622fbc09d408581ca002c3b680210eea02043b481470e720b2c3ce80850106084410a8791174a17243cc414781ca02040a38768827735c43ce4081829a226c4588697027602040428083114e171c3ca81511146006c2cb88cb09ba13d44454151810202140418d1f0f2a22f445184f50caa3e44441414d827603940408085029a13cc3c3414d834204ec0108081010a13cc419413b91620394917813b02aa05440ad876111ba14040a68eec82b734840d0877a82a3055445880e5245e056c3cc890922c614040a8415b82ae22c40ad80e5245e)) (q (ReplayFast.packedGroup 6 0x218c1fd8483196a39ac21381f6810f190432183fb010e0192054c01f00ca01bc3ae808781a2033200fc6430c82007c31f8013047a0fea00fc087015201bc009801f0cca190c320863f00ca120c18480f2803f05d46ca801f1aee1ae472d84eb0fd205bc69740a980de3a1c00c8e2100ca19043218427085a39b472f839b07920fec68c8beb08a202a2056c309184902a61e28dc4810f01bc009863f0c86021c65a801300de021c31f86430143139471c40878c82190c24183fb00ca38bc2168e3c80df1a1433e863f0c86021c66f8935196632d4037854c812b0c2462d40878c7e190c27280870c86004c31f84e5090619041fd8cd504f601942678407002a10c2043c0130c82190c241806507f602e4673406f82ce333a017c6430c820fec3428683005d0166320863f0c862a7c61d402f873607aa009c06f005e004c0328087012e02542358058812f10a42168cde812b33542178e5c810f00bc0098065091e03c402cc68300320a9c320863f00b101be017801300320194137826900de02e4320863f00ca0064341816f06d601b424780f1054e01661848059062901b6320863f0006093402e8065099e189431086290c86189c04380f1221e124c29d8015041e2a9485180951bbe12d403684b2812b005400c86410c5218fc1c18315072236d470882891be9021e342868303d501be320864307f611ac228802f00ba004c00c863f04de09a4001824b00ca005c0b7875d015a139429683d9036e01bc0118cbd084e3662037cd31084e32ca02cc01900de341c67e82891a0500be009802f19ce3724741802900b100be017808719ce017400980191c4a37246d1826f1d1a058c1578481029a3582017ce5119ce004c00c833500ca006432086431c4a3724134802f012e0fec2358451078a3472017c59910e200bc0c240878c7e190c74380698a76139202ec63f0c861524272405980ca006432086430856109472b8e1907f611ac22883c51a2500ee13c8c42805301943ae80d08027004c02c90cb0052094c31f86210c4a168c1848c690be200e61d1843c80270194034802900ca004c01c8ce701a20334312862104a600ec2cf8418807700ec0b18d61003238946f282ad01ce01741ad817506d60e746d18e510d7606ec39d81551d0e11e435c8e7a8073004c01480650032190431f842d000610a4129858319be330c0b18cb718e232cc07f803880db0f9c54f4039808a46b41de8086802700a466a8e6300720dac00940398c821894310863f0006094c2cf401384a6006470a8dd9055a01940688e5d00ba039c1ad8c7102ea34bc6ca8e450fae1cec35d8e5f0d72004c72d40298052333c7178059007238f48658e3100da160c2c28e4101170afc2fa406d9c5e01648658e31084e006470686410c8601b420183cb1c6a3e9c39b86c50ecd01b600c8e0d01ce38bc22e80d31fee38d201cc01904d900a66678e3d004f10b4032401f812e019200cc6850c821a0c3228019004e0aec014806d235a028438a860b1f2e07ac00f826b0532010200fc01f0142019401c806d0eba33542148cdf0052330c8d683bd0832160c12e816f02c632fc6598cb7008e03fc043c201198d01b60148039004e190431286210c7e168c30580028053007c0144039803e021a013c01f004e00a612c8257199d009e01c84190072009c03286410c7e00a400183a305c631a42dc8a18805300a4036801f002a339a036c039003e18fc6348419012900e631286210b3e25ac341801f0d0a190431f864304b209446758ce7197e005401c81eb07f609ec66a4039802a007c35c8cdb0c8218fc1cd8cd5198e15b42e08ca2803f189431080c9083200e414a80c90d0a1a0c07781eb07361ae404588cf0c8a0b7c00c82d70c520e0c8d6802d0c86007c0a082e30f9a01b419283911c5500e603280a9085a032434186b90d0a03bc0f5839b235a00b404588cf053200e4321801f0c8a05041de84190b0619f42cc8de5067236042768e068153032434186b90d0a03bc0f5839b235a00b404588cf053200e4321801f0c8a05041de84190b06040c6fc8d2f1aee166408082011bb1022e06486830d0a03bc0f591ad0116190432280410151040e06486850d0603bc0f5839b0d72396c04586410c7e399408182511cc602a46fc82e30b75040e06484190c4a18842cf40ef9f5a009c31f82e301af0c2450240d39c5e11ac68540c9804e01943208643012e0fec22880c908d6048c68e40c98c82190c1fd8451004e0194213846b0246344a04bc06d00bf02e402f402780ca190431286210c86191414380270082097c5f58251214206140344027850e009c05080c9235a1d7420c801f015232bc66a80650c7e190c673842919be139457b809706d6333a054c0c9235a007c20c875d01f6019431f86430072034406684e50a761524069842d1a3a3a1c0548da281a7190c31f806501a2033427285490a7603ec6888d951cbe02a60548af7037a065c7d9809681a310bc87e40cd9cba032e2168e82807300ec01c8db88193028403280ad0e9201a603480b981720b4466b40b9883e109c66a40ad9a3a344c2138cae8143096413180a10c4218942d186410c7e02b471e40a184b2189431084190b16167a043cce70053098c71e40278116019434286410c4a188431f86430d06021c1fd81eb004e00a421380a104b2) (q (ReplayFast.packedGroup 6 0x2cc208ec3091391042e1848b6082130c24556410786122cf2081c3091041040618489c281ff0c244a740fd861226c2079c30912710306184898081770c244a540b5861225ca051c309014641dc631403b8612002c17680af05be02ec05a8c63042a00ec03283e7018102ee1848a290bba289a05ac30905da00ec05a841b0ab6002c05d80ae816b0c24176841b001602bc16f82eb0226046404181ef016a08bc0d640b5a582418c34385d1016902be05780c281e3416c8aa84eb229903be646800281cf127c00140e18cea0c1c02e40d3829e03f2064c355019103461f29122819b044c2f28002810b021408f40cb8a1e07943fa40c9870a202a05fc3ad000502f61f18064816f027c0e28a71023209f414840858cee050a02fc5cd0d3a017a03ac69f03ea0d0a006c00d00c90066055807516fa2fbc55886510016292400c8b77126e27342df811080eb019403a8b7500322ddc2db80ab01c22dc4119859b00c101d62c880aa803302ac0428b6b001629245bd88310032254c05e8b6d016e273455882f51c9601d458c40bd8156003c5be8b7b0bba018477980030aaa193c3468515135626b42198b190406180a00cc0ab001e2df40058a49003202e64558060803302ac41880b7156222bc00c40858016292405588310ba2087c1cb808512a602f45b8850f07e6086c35684dd19f6133c123810b0f262dd2042c0ab16f617441958085139a2a2c58c40818102490a055c30916fd0006000890a8153000436c40a78002149a050c0010da9025e0008592811f000405f408780022a7203cc001151d01de000810880df00047bc406d800232ea034c0012339017e000868880bb000431e4059a14a07aa02bc5050005010e00d881680530e7c1448376802711ec0e684df06d61df2001c01300521a64001805700ca07bc1b783bb05861cfc03c8043189e16c4303405780520d64009401984662dc2009cb73001629ec00c8039002500660148ae317de313c00980c715c6004c00c860705960c9c10880290fa6019402b92570ade1864615874b188d015e00183e507ce2f9c25589ea803300a41af833d0005004e00c80510025006657180290fa60064009c0130051006600c8c4913f2000c19585fd0915006670e805718fe233402c8287005202dc642805d003204f4644405d811a000a02cc7d30051015e5f78028809b0854202404587ca0192017c5cd014e02ac0f684408007000c014c30918a1000e2c8800280470f9c0324003801600a40018931239e29f2001c0230006003c0228bef005e2bca022c02300062fbc01480450072250a022c029239e2bc401cc0770135000e001803906122e1201cc039061231e201cc30913122c44018402f841a4732011c975004600a60018b728047313c8e78c75116a17741d0906f073e07640ea82c70d2611e40ad401f8002015a00ccb47001e2d3200ac5ef00c9000e1848c51001629ec00c8003002a312200cc06506de484c17f8060802b40a460c806507ce3f444ba40139892000e0078c4e8003000400986410c7e190c00c801f000601343a2896b04b60c2401c8c688007006400080130c821894310863f002a008c00140158032004c0328015000218943108e63083a39c420c802384b6167a00cc065002a006471884231c7900660328015005e38bc2148e3c802b000400c867d0d06184400a801302c2000400986410c4a188431f8022802b000400986410c4a188431f8015003e008e74180030b3e096c71c401f8002007a00ac0150002004c00c867d0d06184407a853b0925005601180010032004c0bb8171002a3a1470f8d5b1d02367c07f82af0902055a011c0290026008c00c87ff02fa000400c86830cfa184400980f50c821894310863f1c7a000c2ce859f04aa01b42474029802605b471c402382e638e200ac01302ee00a2000c01500461a0c00c82a10001008e130801280030114009801502d61a1400081af17150006009801502d605dc011805d0002016449a8dc280b3004c00a816b008a1a140da802300b2017431f8645042a33d449c400180323494693828f0001017631f8a04808b011400a4023802a004c0b88022808b05c400940238932008a014c16b1a69008e01190d11a9d008e00a80130d0a19f40bb854c802b38f400a863f00ca190c0118e3108460282011c0150c7e0194321802f1c5e10a405040158c8619043418685002603d400a848f056e1144032852d0c4a188433e863f1c7a000c0148e2f01a601348658e310b46108c15f8e3901b605b402e81b7023a008c6c740298c7e00543208e3d0006160c00980650d0a19f4341841f085238c471c859902da001c08e8161008a46b46a583bd01fe08046f840158c8218fc321848300ca38f41fd8e2f002a03ca00fc01921ad004e00f806f00be004c2418068803f007c014805e80df434400f405f803e133c032805f19aa025c673405f803e004c320863f0c860fec2418cb4803f007c0478cde803f017c00f808f0eba397200fc0650026007c24186650195007e00f805f010e1a1431386b90a760f5202fc05f00d30194320864307f601a4431405f80de017c032408f8c8601a600f863f00d101be22880190c82190c322806f1c3211ac6898123050e0a3c0478dbc80df004c241864300ca109c3068e82803f004c320863f0c8601bc032801f0152) (ReplayFast.packedGroup 6 0x162003c9230d2a1a0433f8f37099e1f4c170835f06b21f94294800700b23c74894848b004e447c22e912508f211ac7d880df006a114476587cd20e243ec0de8165007a048c16284b916e1016602c848a800f1f4c491869506be0e9c0b880610b0a1624792808b000d05c620384cb1dc105be225812080cf019c00b822d02fd019e35280171b5a378c4274017802e01260bf8049034e1a9400585dd050e0dcc0bb920b0f9e36b430b831700320614349839f074207fc23c82cf00cd01263888c0f00921a9205dc31302de007c39c4069862605c4034405f8cea017c02b91b51d6206a2031c31300c602ec09d81c102de017c02b8497032612d20e0c101102617e20dfd173034d05c60b8811902a904a628a8128836344440329112831b495c352408d86aa1a94046818d025a2cfc06e827703320d3a0d7c8530d4906568d481a6830322dc352416381fe046408340d181a206540c0800b0d0e05f4289816b023e058c5ac82f70d0e0ddc1cf80d5051205b20c0c6910c2a06020cece1d01ad0656286819101a106068c786a482fb1a9404380490146378c055c0ab02af38740bf411b8f521532077c1a7014603b410a901d062d028e01780d6814319fc01780a281130fa42024087805e021a03ec02f0119019e0de83a4809305fc45b817c805f00bc3e18653181e01240ca884f00ce069c63d86a480d704ac0cc91ee80930e0401780750112046c017c02f002e01f40778de3109e01244dc80a0809301f407780490d4a10cc7bb85f7135604ac035862f0c6e1672077c38100fa022635280d1070618ec3188639060e048400184331eee022439d89ab057a169c095407d80fa005e00b838080fb05fc2fe80ef00fa02a2077c067034e1a942ee80ef104e055a077c6a51206059a035c0d1009204840018f770bee405c03540ed801605da017c0a9005e01f622081ef0d41019e5b680670e221a94195812b033201f40b340898702073c64140678e2202241ef867501a2019c26186a10a8206c41878383110a18ec186812110ce3d3a044c08900ce01d406880ed189a0e241c0408999f61a9419583dd1796059a033c0d1014203bc00180890c6e0f5c2e98c770442019c2bf40a181a204a2017c0a10d3a0f7c017411b83e2110207ec10b001605cc1ab80c2819304ac0d381050426002c0d380130192166c09540c9826a45cc06140b782fa035c8fa817a80f3008c0d3401383f2357400980fd0016084c04f836b0192046c3528079016e006c17681a70302225a08dc11b019203f408c80ff05ee004c0058213013e392c35240c98016004c07e80c91139046e00980fd0016227408d80c98192018c01d91e48237004c07e800b042604fc05a889d0586041c0d7819d023506be07e800b0026084c04f8b350d49046e04f80b7052503f6286811303ea06ba009c47b02261ff4009811a81e703f46f780f28337014c18b418f937e124a0c5c12b020a069a057c16b003601140d34079815e01e2032c42100c904c62118064800713e4001412989f6000a090c4fd0005038627f800281a3141c00140cb8a06000a059c5010005024e00780ac807f00fc049406d801e0012027c06d009d02962ad865901c101e60a186a50d1e185c725406d80ca04a42db81a680d346d40b5405385ee0bd4084401f82d608540b64017802e007c005822d0149005e2e78ff5002e00760958e4d0d49005e116801f002e08443528711003a01a402989ad07063ddc0e78307149901a60368382803b069c03486a7003901b600f830706920e6200ec0791835005e00f8065002e1104005801d000608b4388806d034e02cc53e8c1b03520f9c5a140b3834e156403ccb71239e02d2034c1210742058a00fc2e30b9e01e434d801f1f91005e1718069002e08b44cc4069819601a405940cb80d2071c11691dc802f071c116801701f207ec059d2270e5901a633a8068802f006c0d3869b0b9e120c03286110826005c0c783ff01a101a62e78068814f14543f08348814b02140374031812a00c4060406f812a02ac8e780c080db06d435281a7010a007428780a705aa19d42e783490a461f7405980a521ce01b403782071e4101be28780cb109a044c26284cf0a621dcc098806f033502ce28786750b9e062c03680b2837702040bb41b78b9e05dc06a817a810b02140db81b5034e05dc01c817c810b021400c41b78b9e02140bb80ab01aa303c0bd41b5800a12b20d6c835034d03de10a831d01ee10120d5c2db034d016e0ed805a816f0c2405b41a98612434a0d3c30918c50276184809c80ff0c2403f40638612018a041c30901050486184812082630c240984071861201c2019c3090065027e184809e83470c241b141a1861209e20cfc3091011066e184878883330c2420d4195861212120c9c309220d06461849024831f0c2443b418d861223aa0c3c3091165061618488ac83070c24448417f861231ba0bec30915dd05ee1848b4482ef0c24543417586122c720b9c309172505c61848bf282df0c24568416d8612279a0b5c30914d9059e1848c0082c70c245b7415b8612305a0abc309180d05561848966829b0c244c8414b861226820a4c3091251050e1848a4282830c2451f413f861229e209ec309156504ee1848ae0826f0c244fb4135861228a2096c309142d049e18487c6824b0c24581411f8612)))) (q (q (ReplayFast.packedGroup 6 0x5c00a80d68087002c00081770fb6030401e8013034e169408f819f008301140c6401380120104037848302fe069c0638012808303b4004831301de00040d386a50082021402780fc8083069c077817b2352035a01ec009003100ee3e48000805f035c00480190182069c00091cf012a002c26f80f702ed005600480aa80274584352400980020024009850901ce137c2628fc70241004e00482130002002400981270e3d004e00490dd005e03b400080090026005483a81be805f000400485090d3e0dac26f81f9025e046c112814e803b10cc09040098d4a002400e817f0002213c2ee868d0a2a064405f402980e2116a004cde3003a122c00a801d191e037400e802900160b7c0bb81a7001208440eb4029834e035c00e800b02ee0854004c00916b2067a00ec01500160004116802908d2143c00e8659045609340af8041028e0bca00ec029002a000480a8469034e00740058177042a066a014c98f001608b402181a7003a059c02281af042a03ca00ec22d01ad005600e822d01ae00bc014801d002a21e4940848c805f002c00a801d02561a940d380010c9e178c34684d5014e05ea014c001003a08b4352800b018a069c0c5817712ca035a00ec36b0be2066400e865d004f0314000401d89160056000836b09be437400a812f044a034a00ac0010b1e0322002c13502b602440a5400181da001403380d7004e084410a81a7000202b4060801d2582174400a4027815a000471980c0800b00140bd4015802a059a002c00105ee02b471f80c08003009c017817b004e020401380050bfa000403a848a804f0004013889d058600ec3028004804f009c00285fd000200a4352803d008e060c09b80dd23ea04ea023c001005200142fe86a5004e011c096808d23ea0492023c027000a17f403e803d0d4a000409c8bdd0226411406e80b6807b001401ac8ab025500a603e817a804f009c00281a7018e0c9a013c1a7042a035a002c00506d60002002c029000a009c0768211007900a60bf8001000a08b401481a7004e03b4108867511fa4374031805f00d202240564029800205fc116802701da006c43c80290cea23f44968062805300040bf88790bb20014005822d004e03b410886a5005204ac2aa813300a60c6c04f833f02c500a60bf830b02fe000411680050d4a002c01380ed0422014c18d809f1516058a013c001131e05fa002c00102fe4374000817f0e36069c0058005027e08b409b8215196a13948494005804e32d4002402782fe4374000400582fe000438d81a7004608b44c7800b05da12e404f8099096616ac10a86150c3a062c133822b04720cbc0a04001800200140bf4025804600d2002c0190002001401280ad004e03b435280290bba1a3c30b8e3e80531a9407f808302aa0d14837869300ae016a012c0010d4a00945b881a10052012483281368053041c0058b71000a02d42d2813e804b1a9400285dd004a00a408180ff0016050c71f81631c663f4408a82f905ca011c1f081510c0a1c5c07140298032009e00080490339009600283730182002c0d1400580161a9400281a7004a17740638600800b009401480a3000a034403c816b023e05b41a285d3004e05bc764812080f31774068906f20fa1a4c02dc433025100a601480188067239435240298d4a23940124005801600a40dd86a50052009406b8033000a016c2a981aa80b700a401285dd067d00ce35283ab025500a6005802902ea00040128033023a0b2c04e8604806700a40a18123042220aa014c0a102f90096000817e800b00040bf80050d4a028c2ee906500310016000800502e6060409e4005804a00140688272804b0014000810b02ea014408440058002002c0618181028100060058177003200140008b5905ee00a406b4005800a0344043817a800b016c0568fd10181000600c800100b6005c0198079167e00940028fd101fd009608491cd23ca46d4566809b073e0e8428c81170049001600b8b3f024608447a180050272062c2d581a680f3037c00c4033802e01e400c40018032002c000813f006604dc00b807986c2041a019c001001604fc00d81a700b60132000c00b02ee006400083730a5a016c2fe8079011604640c28032811712dc75f84950c2a02cc4dc800280f3006c0d3852d0bfa065c5ac821500670bdc1d0839f19fe0ddc07481b905560b4c39081e08003006400d81a700b600cc077800100f20472000c01b01de069c35285530ae600e410881091e86000203cc01b00f100ce02d800b1fa2101407f8215002e00ca03cc04d034d016e00c800b00b603440438079020e04fc1b08137020e024c0ca407981da016c06880870116173c03c80d507d206d40d34079865601e206ac0d5023d022e02d816501a2021c0b8808b01d505c602d816507ba08441a581a707d208540b684830259059606b852d00fa0f740918211042a0d2c0d3412396b205ea02dc123015a05c41ee80d70016059402d8176830b03fc01e82f70051016e02d80c082e3022c0564165801629f40a6812d1f2638cc0d382110695048e00b817b01bf002c1b081768117006c03c40878cea021c077867f0d69016e08c805a807b2d640b1831c806b031c2d540278ba60f32003c35f0fa6248c34a80071e46009c89580652246122c228846b0f9a39fc14f402792461a54340867f0fa6) (q (ReplayFast.packedGroup 5 0x76c010894480270104267800b004a004a004c041099e011c032800918360144005803514f90146580802515f900d660d8c59004a014401a404d805e0102024c1b11e31011e01e8041809a010402380488083010420c9113222e04c488d40118072155a003c011031d00060038000801f003c000406781ca0002032c2710001018e058800080bf47ec000405ba3b20002029c0110f09013e0888000809b3cdc00040499d460002023c011137d01160088144808700442a540418da2000201ec4e3000100ee32b80008073195400040378d2a000200cc011003100d60088b868067004417840318cd60002017c4e10001005e00b8970804f0dc4000401f827202f4658401b802200e45b84017802e306c2c88000802f00448e78b70802700445b88c2315a60144537401180020db400d801107ba004c05e8023004e318400f8bfe8027009c00980168023009c0098011002f006c61140118036005c008897f004f009c05c4011800200446e684cf1961006e00d80008053099439280651d9d00763278060802f07bc4c78017003a122a00bc001131e35743f280010d323574054801704fd009e39f80008023000439f8010803f00048fc862d1e7d00766ae80008023004400e800b01722a1200ec0010016003c53f40118002004400dcbef006d0046000800b0026357453e801b002229ba00dc00b1509005e1ac8000802b00ac19b84a2802740a4000400984660002002c7e51d9601ea000c00b000a002400b817b000a00040bb80130036174c81a92c100d500060c38005002606d4245800500260004670832920da08a403940058016002400c80150026007400d800502da38740ad400580620054009801d0036000400f80e7004e00a40028091005e01fa018c013003a006c01381490066052a017c03b00a2047408080a5006900a600e8001003e039c065845b07ba3c7a00ec01f002a009c00080e70196059c06b8029029a024400e845680530004014807101820f7406681a4804f007c00a80010196039c0908f9f0ea9007e009801f00360644009806d003600c200fc15701ad005601380138026059c020802f034e031c01e8013001200540ad800b003e005c0db4015802a03bc0d3802f0ada010c005845b02f6035c0bb828d118d010e00580ef034e00bc063803d02ee05fc1b0817a802b0054004806e8083069c02281ae805f004c0d3804102cd005600087db0086002c0bb817b002a00f41b0802e8087002c004801701de004c00a804302d602bc0794043834e010c00480170026011c05d80450099011e0d38043000214240d6818b02be2992021c009002e035a00ac0090086) (ReplayFast.packedGroup 4 0x10c42388870052038400680f080370014020803d0036132c2d0401b808200f400e801a800b002400282bd00890016020800902b200f400e80050012010400f8039006219dc017801d021a043c04b805d0ab6012c024401f8082002401e801f02a600ac067824e803f010401e87e4803b00240b08040803700240208159235a00b400240178452019c0d940098012005c033805f0cfe156c2bc86770072003c02389010496095424587e5191e087c03b887d02f1005e0308009001e22ac57691e50bc631aa004c0470012005c00d8061003a31842ef80cf000e17d488e401d80c2008c08292308037006400b80090016006c011801d00c2041492b8a82803b005c00d8023009a002403081050482006c0208017004600242678061020a495c11d805b0c5600dc500808f1d2d006e573800b14fe016c3178017008e013400491cd18a6000e28a801d0a2e000c1fd8bf9003e02f422d8739073e1a3c01f91228007015c0014017809a00465698c1d0016006c5374009808e01942458009002201042208169108d00460328047019e004c3f2803900621a0433f8c8f00b2004406d800b01ea03e402a8178802703ec019400980ca0104267800b009a0024630801700462a14658897e8013002c0238065001201342c18041099e004c00c853700a6))) (q (ReplayFast.packedGroup 2 0x4140028009008200bc0b08065001e002c003800d097609bc06c82bf02a6013c19b400d801e0b74127804503124502003d21504d500160028041007a0074067848b000e174413680170025001e0048041007a1f940a9802f009649dc24580070a52033c00d8419000a05740ac801d001609b4135801501f6) (q (ReplayFast.packedGroup 1 0x3c020803d0012001c6298009000e0104002806500b6191c317802f001e002c348800314fd00260208005005e003c00840078046001403280610aa2) (ReplayFast.packedGroup 0 0x9c0018063000600ec02d86c90002000e002800f0012001c00c8ae7000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34576 : (runProg 6 (evenMask 217) (s34576,get4 s34576 0) p34576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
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
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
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
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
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
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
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
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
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
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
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
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [20, 30] [57] 1 0 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h43 h46 h54 h58 h61 h63 h64 h76 h77 h84 h85 h94 h100 h103 h104 h107 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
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
  have u164 := (R Z3653 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s34576 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4343,Z7145,(R u1 Z5 1)⟩,⟨(R u1 Z823 1),(R (R (R Z5281 u43 43) u107 107) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1762 u100 100),(R (R Z5723 u43 43) u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R Z6472 u85 85),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2899 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4566,(R Z7492 u31 31),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R (R Z5385 u43 43) u107 107),Z1046,Z1046⟩,⟨(R u7 Z1997 7),Z5826,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3202 126),Z6690,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4700,(R Z7702 u31 31),(R u1 Z392 1)⟩,⟨(R u121 Z1268 121),Z5491,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u126 Z2377 126),Z6052,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3488,(R Z6816 u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5027 u43 43) u107 107),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u94 94),(R Z5628 u117 117),(R (R (R Z1497 u77 77) u85 85) u94 94),(R (R (R Z1497 u77 77) u85 85) u94 94)⟩,⟨(R Z2612 u116 116),(R (R Z6286 u77 77) u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R (R Z4086 u43 43) u107 107),(R (R Z6923 u31 31) u77 77),(R (R Z4086 u43 43) u107 107),(R (R Z4086 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4413,(R (R Z7255 u28 28) u116 116),(R u65 Z25 65)⟩,⟨Z897,Z5304,Z897,Z897⟩,⟨Z1822,(R (R (R Z5757 u43 43) u107 107) u117 117),Z1822,Z1822⟩,⟨(R u121 Z2949 121),Z6522,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z290,(R (R Z4602 u43 43) u107 107),Z7548,Z290⟩,⟨(R (R Z1124 u85 85) u94 94),Z5409,(R (R Z1124 u85 85) u94 94),(R (R Z1124 u85 85) u94 94)⟩,⟨(R u121 Z2117 121),(R Z5857 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3315 u127 127),(R Z6722 u31 31),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u76 Z467 76),Z4929,(R Z7744 u28 28),(R u76 Z467 76)⟩,⟨(R Z1336 u94 94),(R (R (R Z5523 u43 43) u100 100) u107 107),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2431,Z6100,Z2431,Z2431⟩,⟨Z3548,(R Z6845 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5054,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R Z5663 u43 43) u100 100) u107 107),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R Z2662 u116 116),Z6340,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4115,(R (R Z6972 u28 28) u85 85),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4470 u100 100),(R (R Z7322 u28 28) u77 77),(R u1 Z42 1)⟩,⟨(R Z941 u20 20),(R Z5328 u100 100),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1894,(R Z5783 u117 117),Z1894,Z1894⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6566 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z314 7),Z4630,(R Z7597 u31 31),(R u7 Z314 7)⟩,⟨(R u71 Z1175 71),(R Z5449 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2177,Z5976,Z2177,Z2177⟩,⟨Z3355,Z6749,Z3355,Z3355⟩⟩,⟨⟨Z491,(R (R Z4957 u43 43) u107 107),(R (R Z7774 u31 31) u116 116),Z491⟩,⟨Z1385,(R (R Z5554 u43 43) u107 107),Z1385,Z1385⟩,⟨Z2490,Z6176,Z2490,Z2490⟩,⟨Z3706,Z6863,Z3706,Z3706⟩⟩,⟨⟨(R u7 Z720 7),Z5219,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),(R Z5681 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2735,Z6380,Z2735,Z2735⟩,⟨Z4245,(R Z7008 u31 31),Z4245,Z4245⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4508 u100 100),(R Z7379 u77 77),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5360 u100 100),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u104 Z1954 104),(R (R Z5804 u43 43) u107 107),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6620,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z336 7),Z4663,(R (R (R Z7643 u28 28) u31 31) u85 85),(R u7 Z336 7)⟩,⟨(R u84 Z1220 84),Z5471,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u76 Z2284 76),Z6016,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3417,Z6790,Z3417,Z3417⟩⟩,⟨⟨(R u76 Z581 76),(R Z5000 u100 100),Z7802,(R u76 Z581 76)⟩,⟨(R u84 Z1431 84),Z5584,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2547 121),(R Z6226 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3935,(R Z6889 u85 85),Z3935,Z3935⟩⟩,⟨⟨(R Z780 u12 12),(R (R Z5259 u43 43) u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1717,(R (R Z5703 u100 100) u117 117),Z1717,Z1717⟩,⟨(R u63 Z2833 63),Z6428,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z4296,(R Z7070 u85 85),Z4296,Z4296⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4360,Z7155,(R u1 Z11 1)⟩,⟨(R u65 Z847 65),Z5287,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1768,Z5738,Z1768,Z1768⟩,⟨(R u104 Z2912 104),(R (R Z6488 u85 85) u116 116),(R u104 Z2912 104),(R u104 Z2912 104)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4576 u117 117),(R Z7509 u85 85),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1077,Z5390,Z1077,Z1077⟩,⟨(R u104 Z2076 104),(R Z5832 u117 117),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 (R Z3210 u94 94) 126),(R Z6704 u116 116),(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4711 u117 117),Z7717,(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z5497,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u126 Z2386 126),Z6060,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3500,(R (R Z6820 u31 31) u85 85),Z3500,Z3500⟩⟩,⟨⟨Z606,Z5034,Z606,Z606⟩,⟨Z1582,(R Z5643 u117 117),Z1582,Z1582⟩,⟨Z2623,Z6300,Z2623,Z2623⟩,⟨Z4092,(R Z6934 u85 85),Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4428,Z7275,(R u65 Z30 65)⟩,⟨(R u84 Z903 84),Z5310,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1832,Z5763,Z1832,Z1832⟩,⟨(R u121 Z2953 121),Z6532,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z294,(R (R (R Z4608 u43 43) u107 107) u117 117),(R Z7571 u85 85),Z294⟩,⟨Z1129,(R Z5419 u100 100),Z1129,Z1129⟩,⟨Z2136,(R Z5864 u117 117),Z2136,Z2136⟩,⟨Z3320,Z6727,Z3320,Z3320⟩⟩,⟨⟨Z473,Z4935,(R Z7751 u28 28),Z473⟩,⟨(R Z1340 u94 94),(R Z5527 u100 100),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u127 127),(R Z6130 u28 28),(R (R (R Z2452 u103 103) u107 107) u127 127),(R (R (R Z2452 u103 103) u107 107) u127 127)⟩,⟨Z3637,(R Z6849 u31 31),Z3637,Z3637⟩⟩,⟨⟨Z691,Z5201,Z691,Z691⟩,⟨Z1639,(R Z5667 u100 100),Z1639,Z1639⟩,⟨Z2667,Z6352,Z2667,Z2667⟩,⟨Z4204,(R Z6983 u31 31),Z4204,Z4204⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4478 u43 43) u100 100) u107 107),(R (R Z7337 u77 77) u85 85),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),(R (R Z5343 u43 43) u107 107),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1919 u103 103),(R (R Z5790 u43 43) u107 107),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6576 u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4636 u117 117),Z7605,(R u71 Z318 71)⟩,⟨Z1196,Z5454,Z1196,Z1196⟩,⟨Z2186,(R Z5984 u85 85),Z2186,Z2186⟩,⟨Z3373,Z6757,Z3373,Z3373⟩⟩,⟨⟨(R Z519 u43 43),(R Z4962 u117 117),(R Z7781 u31 31),(R Z519 u43 43)⟩,⟨Z1391,Z5561,Z1391,Z1391⟩,⟨(R u104 Z2498 104),Z6192,(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3754,Z6868,Z3754,Z3754⟩⟩,⟨⟨(R u71 Z740 71),Z5233,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),(R Z5688 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6394 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4256,(R Z7020 u116 116),Z4256,Z4256⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4528,Z7416,(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5368,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u104 Z1962 104),(R (R Z5809 u43 43) u107 107),(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R Z3118 u116 116),Z6632,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u7 Z342 7),Z4667,(R (R (R Z7650 u28 28) u85 85) u116 116),(R u7 Z342 7)⟩,⟨Z1224,(R (R Z5476 u43 43) u107 107),Z1224,Z1224⟩,⟨Z2306,(R Z6024 u116 116),Z2306,Z2306⟩,⟨Z3425,(R Z6797 u31 31),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z585 76),(R (R Z5012 u43 43) u107 107),(R Z7817 u116 116),(R u76 Z585 76)⟩,⟨(R u76 Z1436 76),(R Z5593 u100 100),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2563,(R Z6236 u77 77),Z2563,Z2563⟩,⟨Z4055,Z6893,Z4055,Z4055⟩⟩,⟨⟨(R u76 Z790 76),(R (R Z5268 u43 43) u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1729,Z5710,Z1729,Z1729⟩,⟨(R u63 Z2842 63),Z6446,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4303,Z7075,Z4303,Z4303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4387 u43 43) u107 107),(R Z7170 u116 116),(R u1 Z16 1)⟩,⟨Z864,Z5292,Z864,Z864⟩,⟨(R Z1790 u43 43),Z5744,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2926 u116 116),(R Z6498 u31 31),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨Z267,Z4584,(R Z7525 u28 28),Z267⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5397,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R Z2080 u103 103) 104),(R Z5839 u117 117),(R u104 (R Z2080 u103 103) 104),(R u104 (R Z2080 u103 103) 104)⟩,⟨(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),Z6713,(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R Z436 u77 77),Z4723,(R (R Z7733 u28 28) u31 31),(R Z436 u77 77)⟩,⟨Z1282,(R Z5503 u117 117),Z1282,Z1282⟩,⟨(R u126 Z2393 126),Z6070,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3506,(R Z6830 u31 31),Z3506,Z3506⟩⟩,⟨⟨Z620,Z5040,Z620,Z620⟩,⟨(R Z1601 u127 127),(R Z5648 u117 117),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2652,(R Z6312 u28 28),Z2652,Z2652⟩,⟨Z4099,Z6938,Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4436 u43 43) u107 107),(R Z7292 u116 116),(R u65 Z34 65)⟩,⟨Z908,Z5317,Z908,Z908⟩,⟨(R (R Z1843 u40 40) u164 164),Z5769,(R (R Z1843 u40 40) u164 164),(R (R Z1843 u40 40) u164 164)⟩,⟨(R u121 Z2957 121),(R Z6542 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z298,(R (R Z4615 u43 43) u107 107),(R (R Z7588 u28 28) u31 31),Z298⟩,⟨(R u7 Z1141 7),(R (R Z5434 u43 43) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2151,Z5956,Z2151,Z2151⟩,⟨Z3324,Z6733,Z3324,Z3324⟩⟩,⟨⟨(R u76 Z479 76),Z4944,(R (R Z7764 u28 28) u116 116),(R u76 Z479 76)⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z5540,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),Z6142,(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2475 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3645,(R (R Z6854 u31 31) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R (R Z702 u77 77) u94 94),Z5206,(R (R Z702 u77 77) u94 94),(R (R Z702 u77 77) u94 94)⟩,⟨Z1651,(R (R (R Z5672 u43 43) u100 100) u107 107),Z1651,Z1651⟩,⟨Z2672,Z6360,Z2672,Z2672⟩,⟨Z4224,(R Z6994 u28 28),Z4224,Z4224⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4488 u100 100),(R (R Z7355 u28 28) u77 77),(R u65 Z67 65)⟩,⟨(R u84 Z997 84),Z5347,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,(R (R Z5794 u43 43) u107 107),Z1924,Z1924⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6594 u31 31) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4642,(R Z7621 u116 116),(R u71 Z324 71)⟩,⟨(R Z1203 u20 20),Z5462,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2253,(R Z5992 u28 28),Z2253,Z2253⟩,⟨Z3384,(R (R Z6770 u31 31) u77 77),Z3384,Z3384⟩⟩,⟨⟨Z531,(R Z4979 u100 100),(R (R Z7792 u31 31) u116 116),Z531⟩,⟨(R u76 Z1423 76),Z5566,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u57 Z2509 57),Z6202,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3821,(R Z6879 u116 116),Z3821,Z3821⟩⟩,⟨⟨(R Z754 u77 77),(R Z5248 u100 100),(R Z754 u77 77),(R Z754 u77 77)⟩,⟨(R u65 Z1698 65),(R Z5693 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u126 Z2815 126),Z6408,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z4268 u100 100),(R Z7051 u116 116),(R Z4268 u100 100),(R Z4268 u100 100)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4543,(R Z7446 u28 28),(R Z163 u12 12)⟩,⟨Z1025,Z5375,Z1025,Z1025⟩,⟨Z1968,Z5817,Z1968,Z1968⟩,⟨(R Z3123 u116 116),(R Z6646 u116 116),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R Z4679 u117 117),(R (R Z7654 u31 31) u85 85),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1232,Z5481,Z1232,Z1232⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),Z6032,(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3441,(R Z6806 u85 85),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z589 76),Z5018,Z7827,(R u76 Z589 76)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5608 u43 43) u107 107),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z6252 u77 77),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4063,Z6898,Z4063,Z4063⟩⟩,⟨⟨(R u76 Z797 76),Z5272,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1746,Z5714,Z1746,Z1746⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R Z6454 u28 28) u85 85),(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z4308,(R Z7105 u116 116),Z4308,Z4308⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4396,(R Z7217 u28 28),(R u65 Z20 65)⟩,⟨(R Z887 u20 20),Z5298,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R Z5753 u43 43) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2945 57),Z6506,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z271,(R (R Z4594 u43 43) u107 107),(R Z7531 u31 31),Z271⟩,⟨Z1114,Z5401,Z1114,Z1114⟩,⟨(R u57 Z2091 57),(R Z5848 u117 117),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3303 126),Z6717,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z459,(R Z4925 u100 100),(R (R Z7738 u28 28) u31 31),Z459⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z5512 u43 43) u107 107),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2409 63),Z6090,(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3524,(R (R Z6839 u28 28) u31 31),Z3524,Z3524⟩⟩,⟨⟨Z653,(R Z5047 u117 117),Z653,Z653⟩,⟨(R Z1605 u127 127),(R Z5656 u100 100),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2658,Z6322,Z2658,Z2658⟩,⟨(R Z4107 u117 117),(R Z6950 u31 31),(R Z4107 u117 117),(R Z4107 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4455 u117 117),(R Z7299 u77 77),(R u1 Z38 1)⟩,⟨Z917,Z5322,Z917,Z917⟩,⟨Z1879,(R Z5775 u117 117),Z1879,Z1879⟩,⟨(R u121 Z2962 121),(R Z6554 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z305 7),Z4624,(R Z7593 u28 28),(R u7 Z305 7)⟩,⟨(R u71 Z1163 71),(R (R (R Z5445 u43 43) u100 100) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z5964,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3328,Z6742,Z3328,Z3328⟩⟩,⟨⟨Z483,Z4950,(R (R Z7768 u28 28) u116 116),Z483⟩,⟨Z1375,Z5546,Z1375,Z1375⟩,⟨(R u104 Z2482 104),(R Z6162 u116 116),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3661,Z6859,Z3661,Z3661⟩⟩,⟨⟨(R u7 Z707 7),Z5214,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1656 u94 94),(R (R (R (R Z5676 u43 43) u100 100) u107 107) u117 117),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2680,Z6370,Z2680,Z2680⟩,⟨Z4236,(R Z7001 u31 31),Z4236,Z4236⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4496 u100 100),(R (R Z7367 u31 31) u77 77),(R u65 Z71 65)⟩,⟨(R u84 Z1002 84),(R Z5356 u100 100),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R Z5799 u43 43) u107 107),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3059 121),Z6604,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4652,(R (R Z7634 u31 31) u85 85),(R u71 Z330 71)⟩,⟨Z1212,Z5467,Z1212,Z1212⟩,⟨(R (R Z2264 u12 12) u43 43),Z6004,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,⟨Z3390,Z6782,Z3390,Z3390⟩⟩,⟨⟨(R u76 Z576 76),(R Z4995 u100 100),(R (R Z7796 u31 31) u116 116),(R u76 Z576 76)⟩,⟨Z1427,(R Z5577 u117 117),Z1427,Z1427⟩,⟨(R u57 Z2525 57),Z6212,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3854,(R Z6885 u77 77),Z3854,Z3854⟩⟩,⟨⟨Z772,(R Z5252 u100 100),Z772,Z772⟩,⟨(R u65 Z1704 65),(R (R Z5698 u100 100) u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2825,Z6418,Z2825,Z2825⟩,⟨Z4284,(R Z7060 u77 77),Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R (R Z4554 u43 43) u107 107),Z7470,(R u84 (R u76 Z181 76) 84)⟩,⟨Z1034,Z5380,Z1034,Z1034⟩,⟨(R u7 Z1992 7),Z5821,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3197 126),Z6664,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4686,(R Z7672 u85 85),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u57 Z1244 57),Z5485,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2344 u77 77),Z6042,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3469,Z6810,Z3469,Z3469⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5023 u43 43) u107 107),(R Z7838 u116 116),(R u76 Z593 76)⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R Z5620 u43 43) u107 107),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R Z2607 u116 116),(R Z6266 u77 77),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨(R Z4076 u100 100),(R Z6915 u116 116),(R Z4076 u100 100),(R Z4076 u100 100)⟩⟩,⟨⟨(R u76 Z803 76),(R (R Z5277 u43 43) u107 107),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1758,(R (R Z5719 u43 43) u107 107),Z1758,Z1758⟩,⟨(R (R Z2876 u103 103) u127 127),(R Z6462 u85 85),(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨Z4328,(R Z7126 u116 116),Z4328,Z4328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4344,Z7148,(R u1 Z6 1)⟩,⟨(R u1 Z825 1),(R (R Z5282 u43 43) u107 107),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1763,Z5730,Z1763,Z1763⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),(R Z6480 u85 85),(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4567,(R (R Z7502 u28 28) u85 85),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R (R (R Z5386 u43 43) u107 107) u117 117),Z1047,Z1047⟩,⟨(R u104 Z2070 104),(R Z5828 u117 117),(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 Z3204 126),(R Z6694 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4702,(R (R Z7703 u31 31) u116 116),(R u1 Z396 1)⟩,⟨(R u121 Z1270 121),Z5492,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2380 126),(R Z6054 u85 85),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3489,Z6817,Z3489,Z3489⟩⟩,⟨⟨(R u76 Z598 76),Z5030,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),Z5629,(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2613,(R (R Z6288 u77 77) u116 116),Z2613,Z2613⟩,⟨(R (R Z4087 u43 43) u107 107),(R Z6924 u77 77),(R (R Z4087 u43 43) u107 107),(R (R Z4087 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4415,Z7265,(R u65 Z27 65)⟩,⟨Z899,Z5305,Z899,Z899⟩,⟨Z1826,(R (R Z5758 u43 43) u107 107),Z1826,Z1826⟩,⟨(R u121 Z2950 121),Z6524,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z291,(R (R Z4603 u43 43) u107 107),(R Z7550 u116 116),Z291⟩,⟨(R (R Z1126 u85 85) u94 94),Z5410,(R (R Z1126 u85 85) u94 94),(R (R Z1126 u85 85) u94 94)⟩,⟨(R u121 Z2119 121),(R Z5858 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3317,Z6723,Z3317,Z3317⟩⟩,⟨⟨(R u76 Z469 76),Z4931,(R (R Z7746 u28 28) u116 116),(R u76 Z469 76)⟩,⟨(R Z1337 u94 94),(R Z5524 u100 100),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u127 127),Z6104,(R (R (R Z2448 u103 103) u107 107) u127 127),(R (R (R Z2448 u103 103) u107 107) u127 127)⟩,⟨Z3550,(R (R Z6846 u28 28) u116 116),Z3550,Z3550⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z5193,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5664 u100 100),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R Z2663 u116 116),(R Z6342 u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4116,(R (R Z6973 u31 31) u85 85),Z4116,Z4116⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4472 u100 100),(R (R Z7323 u31 31) u77 77),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),Z5338,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1895,(R Z5784 u117 117),Z1895,Z1895⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6568 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z315 7),Z4632,(R Z7598 u31 31),(R u7 Z315 7)⟩,⟨Z1182,(R (R Z5450 u100 100) u117 117),Z1182,Z1182⟩,⟨Z2180,Z5978,Z2180,Z2180⟩,⟨Z3357,Z6751,Z3357,Z3357⟩⟩,⟨⟨Z493,Z4958,(R Z7778 u31 31),Z493⟩,⟨Z1388,(R (R (R Z5555 u43 43) u107 107) u117 117),Z1388,Z1388⟩,⟨(R u104 Z2491 104),Z6180,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3725,Z6865,Z3725,Z3725⟩⟩,⟨⟨(R u7 Z723 7),Z5220,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),(R Z5682 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6386,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4246,Z7009,Z4246,Z4246⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4514,Z7404,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5361 u100 100),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1957,(R (R Z5805 u43 43) u107 107),Z1957,Z1957⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6622 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z337 7),Z4664,(R (R Z7645 u28 28) u85 85),(R u7 Z337 7)⟩,⟨(R u84 Z1221 84),(R (R Z5473 u43 43) u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u76 Z2287 76),Z6018,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3420,(R Z6791 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u76 Z582 76),Z5006,Z7812,(R u76 Z582 76)⟩,⟨(R u76 Z1432 76),(R (R (R Z5589 u43 43) u100 100) u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u121 Z2548 121),(R Z6228 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R (R Z3939 u43 43) u107 107),Z6890,(R (R Z3939 u43 43) u107 107),(R (R Z3939 u43 43) u107 107)⟩⟩,⟨⟨Z782,Z5262,Z782,Z782⟩,⟨Z1723,(R Z5705 u100 100),Z1723,Z1723⟩,⟨(R u63 Z2836 63),Z6440,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4299 u117 117),(R Z7072 u28 28),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4364,(R Z7156 u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),(R Z5288 u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1771,(R Z5739 u117 117),Z1771,Z1771⟩,⟨(R u104 Z2914 104),(R Z6492 u85 85),(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z247,Z4579,(R Z7511 u85 85),Z247⟩,⟨Z1079,(R Z5393 u117 117),Z1079,Z1079⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),(R Z5833 u117 117),(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u63 Z3228 63),Z6708,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4712 u117 117),Z7722,(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z5499 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u126 Z2388 126),(R Z6062 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3501,(R Z6822 u85 85),Z3501,Z3501⟩⟩,⟨⟨Z609,Z5036,Z609,Z609⟩,⟨Z1584,Z5644,Z1584,Z1584⟩,⟨Z2631,(R Z6304 u85 85),Z2631,Z2631⟩,⟨Z4095,Z6935,Z4095,Z4095⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4432,(R Z7276 u116 116),(R u65 Z31 65)⟩,⟨(R u84 Z904 84),Z5313,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1833,(R Z5764 u117 117),Z1833,Z1833⟩,⟨(R u121 Z2954 121),(R (R Z6534 u28 28) u31 31),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z295,(R (R Z4610 u43 43) u107 107),(R Z7577 u85 85),Z295⟩,⟨(R u7 Z1132 7),Z5421,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2138,Z5866,Z2138,Z2138⟩,⟨Z3321,Z6728,Z3321,Z3321⟩⟩,⟨⟨Z476,(R Z4940 u100 100),(R (R Z7752 u28 28) u116 116),Z476⟩,⟨Z1341,(R Z5529 u100 100),Z1341,Z1341⟩,⟨(R (R (R Z2453 u103 103) u107 107) u127 127),(R Z6132 u28 28),(R (R (R Z2453 u103 103) u107 107) u127 127),(R (R (R Z2453 u103 103) u107 107) u127 127)⟩,⟨Z3641,(R Z6850 u31 31),Z3641,Z3641⟩⟩,⟨⟨Z693,Z5202,Z693,Z693⟩,⟨Z1640,(R (R Z5668 u100 100) u117 117),Z1640,Z1640⟩,⟨Z2668,(R Z6354 u85 85),Z2668,Z2668⟩,⟨(R Z4208 u100 100),Z6985,(R Z4208 u100 100),(R Z4208 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4480 u43 43) u100 100) u107 107),(R (R Z7344 u31 31) u77 77),(R u65 Z64 65)⟩,⟨(R u84 Z950 84),Z5344,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1920 u103 103) u117 117),(R (R Z5791 u43 43) u107 107),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u57 Z3020 57),(R Z6580 u31 31),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4639,Z7612,(R u71 Z319 71)⟩,⟨Z1197,(R (R Z5455 u43 43) u107 107),Z1197,Z1197⟩,⟨Z2187,Z5986,Z2187,Z2187⟩,⟨Z3375,Z6760,Z3375,Z3375⟩⟩,⟨⟨(R u76 Z520 76),Z4964,(R Z7783 u31 31),(R u76 Z520 76)⟩,⟨Z1392,(R Z5562 u117 117),Z1392,Z1392⟩,⟨(R u104 Z2500 104),(R Z6194 u28 28),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3756,Z6870,Z3756,Z3756⟩⟩,⟨⟨(R u71 Z748 71),(R Z5235 u100 100),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1692 65),(R (R Z5689 u100 100) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2809 126),(R Z6396 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4260,Z7021,Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4530,(R Z7421 u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5369 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u104 Z1963 104),(R (R (R Z5811 u43 43) u107 107) u117 117),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z3119 u116 116),Z6638,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R u71 Z361 71),Z4668,(R (R Z7651 u28 28) u85 85),(R u71 Z361 71)⟩,⟨(R u84 Z1225 84),(R (R (R Z5477 u43 43) u107 107) u117 117),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2310,Z6026,Z2310,Z2310⟩,⟨Z3427,Z6798,Z3427,Z3427⟩⟩,⟨⟨(R u76 Z586 76),Z5015,Z7819,(R u76 Z586 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5599 u43 43) u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2564,(R Z6240 u77 77),Z2564,Z2564⟩,⟨Z4056,Z6894,Z4056,Z4056⟩⟩,⟨⟨(R u76 Z791 76),Z5269,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1734,Z5711,Z1734,Z1734⟩,⟨(R u63 Z2843 63),Z6448,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z4304,Z7076,Z4304,Z4304⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4388 u43 43) u107 107),(R Z7172 u116 116),(R u1 Z17 1)⟩,⟨Z869,Z5293,Z869,Z869⟩,⟨(R Z1791 u43 43),Z5745,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z2939 57),(R Z6500 u31 31),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z268,(R (R Z4590 u43 43) u107 107),(R Z7527 u28 28),Z268⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5398,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z5841,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),Z6714,(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z440,Z4724,(R (R Z7734 u28 28) u31 31),Z440⟩,⟨Z1288,(R Z5504 u117 117),Z1288,Z1288⟩,⟨(R u126 Z2394 126),Z6074,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3517,Z6831,Z3517,Z3517⟩⟩,⟨⟨Z621,Z5042,Z621,Z621⟩,⟨(R Z1602 u127 127),Z5650,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2655,(R Z6316 u31 31),Z2655,Z2655⟩,⟨Z4100,Z6939,Z4100,Z4100⟩⟩⟩,⟨⟨⟨Z35,Z4439,(R (R Z7295 u77 77) u85 85),Z35⟩,⟨Z909,(R (R Z5318 u43 43) u107 107),Z909,Z909⟩,⟨Z1871,(R Z5770 u117 117),Z1871,Z1871⟩,⟨(R u121 Z2958 121),(R Z6544 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4616 u43 43) u107 107),(R Z7589 u28 28),(R u7 Z302 7)⟩,⟨(R u7 Z1145 7),Z5441,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z5958,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3325,Z6735,Z3325,Z3325⟩⟩,⟨⟨(R u76 Z480 76),Z4946,(R Z7765 u28 28),(R u76 Z480 76)⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5542 u43 43) u107 107),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),Z6148,(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3647,(R Z6855 u31 31),Z3647,Z3647⟩⟩,⟨⟨(R (R Z703 u77 77) u94 94),(R Z5210 u100 100),(R (R Z703 u77 77) u94 94),(R (R Z703 u77 77) u94 94)⟩,⟨(R Z1653 u94 94),(R (R (R Z5673 u43 43) u100 100) u107 107),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2674,(R Z6364 u28 28),Z2674,Z2674⟩,⟨Z4227,(R Z6997 u28 28),Z4227,Z4227⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4490 u100 100),(R (R Z7359 u28 28) u77 77),(R u65 Z68 65)⟩,⟨(R u84 Z998 84),(R Z5353 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1931,(R (R Z5796 u43 43) u107 107),Z1931,Z1931⟩,⟨(R u57 Z3033 57),(R (R Z6596 u31 31) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4643,Z7622,(R u71 Z325 71)⟩,⟨(R Z1205 u20 20),(R (R Z5464 u43 43) u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2254,(R Z5996 u31 31),Z2254,Z2254⟩,⟨Z3385,(R Z6772 u77 77),Z3385,Z3385⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4982 u43 43) u107 107),(R Z7793 u31 31),(R Z545 u107 107)⟩,⟨Z1424,Z5570,Z1424,Z1424⟩,⟨(R u57 Z2512 57),Z6204,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3823,(R Z6881 u116 116),Z3823,Z3823⟩⟩,⟨⟨Z758,(R (R (R Z5249 u43 43) u100 100) u107 107),Z758,Z758⟩,⟨(R u65 Z1700 65),(R (R Z5694 u100 100) u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u126 Z2816 126),(R Z6410 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4276,(R (R Z7056 u77 77) u85 85),Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4544,(R (R Z7451 u28 28) u116 116),(R Z164 u20 20)⟩,⟨Z1027,Z5377,Z1027,Z1027⟩,⟨Z1969,Z5818,Z1969,Z1969⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6648 u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4680 u117 117),(R (R Z7656 u31 31) u85 85),(R u71 Z366 71)⟩,⟨Z1235,Z5482,Z1235,Z1235⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),Z6036,(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3443,Z6807,Z3443,Z3443⟩⟩,⟨⟨(R u76 Z590 76),Z5019,(R Z7828 u116 116),(R u76 Z590 76)⟩,⟨Z1447,(R (R Z5617 u43 43) u107 107),Z1447,Z1447⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z6256 u28 28) u77 77),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4064,(R Z6899 u116 116),Z4064,Z4064⟩⟩,⟨⟨Z798,(R Z5273 u117 117),Z798,Z798⟩,⟨Z1755,Z5715,Z1755,Z1755⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6456 u28 28) u85 85),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,⟨Z4320,(R Z7107 u85 85),Z4320,Z4320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4404,Z7220,(R u65 Z21 65)⟩,⟨(R u84 Z891 84),Z5300,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R Z5754 u43 43) u107 107),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u57 Z2946 57),Z6508,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z287,(R (R Z4595 u43 43) u107 107),(R Z7532 u31 31),Z287⟩,⟨Z1118,Z5403,Z1118,Z1118⟩,⟨(R u57 Z2093 57),(R Z5853 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3304 126),Z6718,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z460,Z4926,(R (R (R Z7739 u28 28) u31 31) u116 116),Z460⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5513,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u63 Z2411 63),Z6092,(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3545,(R Z6840 u28 28),Z3545,Z3545⟩⟩,⟨⟨Z654,Z5048,Z654,Z654⟩,⟨Z1606,(R Z5657 u100 100),Z1606,Z1606⟩,⟨Z2659,Z6324,Z2659,Z2659⟩,⟨(R Z4108 u117 117),Z6955,(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4456 u117 117),(R Z7300 u77 77),(R u1 Z39 1)⟩,⟨Z928,(R Z5323 u117 117),Z928,Z928⟩,⟨Z1885,Z5777,Z1885,Z1885⟩,⟨(R u121 Z2963 121),(R Z6560 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4626,(R Z7594 u28 28),(R u7 Z306 7)⟩,⟨(R u71 Z1165 71),(R Z5446 u100 100),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2164,(R Z5968 u77 77),Z2164,Z2164⟩,⟨Z3351,Z6744,Z3351,Z3351⟩⟩,⟨⟨Z484,Z4952,(R Z7769 u31 31),Z484⟩,⟨Z1378,Z5548,Z1378,Z1378⟩,⟨(R u104 Z2485 104),(R Z6164 u116 116),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3663,Z6860,Z3663,Z3663⟩⟩,⟨⟨(R u7 Z710 7),Z5215,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1658 u94 94),(R (R (R Z5677 u43 43) u100 100) u107 107),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2683,Z6372,Z2683,Z2683⟩,⟨(R Z4239 u117 117),(R Z7003 u31 31),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4498 u100 100) u117 117),(R (R (R Z7368 u31 31) u77 77) u116 116),Z88⟩,⟨(R u84 Z1004 84),(R Z5357 u100 100),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R Z5800 u43 43) u107 107),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u40 40) u46 46) u54 54) u166 166)⟩,⟨Z3071,Z6606,Z3071,Z3071⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4656,(R Z7637 u85 85),(R (R u71 Z333 71) u103 103)⟩,⟨(R u84 Z1213 84),Z5468,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2266 u12 12) u43 43),Z6006,(R (R Z2266 u12 12) u43 43),(R (R Z2266 u12 12) u43 43)⟩,⟨Z3412,Z6785,Z3412,Z3412⟩⟩,⟨⟨(R u76 Z577 76),(R Z4996 u100 100),Z7797,(R u76 Z577 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),Z5578,(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R u121 Z2535 121),Z6218,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3866,Z6886,Z3866,Z3866⟩⟩,⟨⟨Z774,(R Z5253 u100 100),Z774,Z774⟩,⟨Z1706,(R Z5699 u100 100),Z1706,Z1706⟩,⟨Z2826,Z6420,Z2826,Z2826⟩,⟨Z4288,(R Z7061 u77 77),Z4288,Z4288⟩⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R (R Z4555 u43 43) u107 107),(R Z7472 u116 116),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1038,(R (R Z5382 u43 43) u107 107),Z1038,Z1038⟩,⟨(R u7 Z1993 7),Z5823,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3198 126),(R Z6666 u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),Z4687,(R Z7690 u28 28),(R u104 (R u71 Z370 71) 104)⟩,⟨(R u57 Z1245 57),Z5486,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2345 u77 77),Z6044,(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3470,Z6811,Z3470,Z3470⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5024 u43 43) u107 107),(R Z7842 u116 116),(R u76 Z594 76)⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R Z5621 u43 43) u107 107) u117 117),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨(R Z2608 u116 116),(R Z6268 u77 77),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4079,(R Z6919 u77 77),Z4079,Z4079⟩⟩,⟨⟨Z808,(R (R Z5278 u43 43) u107 107),Z808,Z808⟩,⟨(R Z1759 u100 100),(R (R Z5720 u43 43) u107 107),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6464 u85 85),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z4332,Z7127,Z4332,Z4332⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4352,(R Z7150 u116 116),(R u1 Z7 1)⟩,⟨(R u65 Z840 65),(R (R Z5283 u43 43) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1764 u100 100),Z5733,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R Z6484 u85 85),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2902 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4568,(R (R Z7503 u31 31) u85 85),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R (R Z5387 u43 43) u107 107),Z1049,Z1049⟩,⟨(R u104 Z2071 104),Z5829,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3205 126),Z6698,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4704,Z7714,(R u1 Z398 1)⟩,⟨(R u121 Z1271 121),Z5494,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2382 126),(R Z6056 u85 85),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3491,(R Z6818 u85 85),Z3491,Z3491⟩⟩,⟨⟨Z602,Z5031,Z602,Z602⟩,⟨Z1580,Z5630,Z1580,Z1580⟩,⟨Z2619,(R Z6292 u77 77),Z2619,Z2619⟩,⟨(R (R Z4088 u43 43) u107 107),(R Z6925 u77 77),(R (R Z4088 u43 43) u107 107),(R (R Z4088 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4416,(R Z7270 u116 116),(R u65 Z28 65)⟩,⟨(R u84 Z901 84),(R Z5307 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1827,(R (R Z5759 u43 43) u107 107),Z1827,Z1827⟩,⟨(R u121 Z2951 121),(R Z6526 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z292,(R (R Z4604 u43 43) u107 107),(R Z7562 u116 116),Z292⟩,⟨(R (R Z1127 u85 85) u94 94),(R Z5413 u117 117),(R (R Z1127 u85 85) u94 94),(R (R Z1127 u85 85) u94 94)⟩,⟨(R u121 Z2126 121),Z5860,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3318,Z6724,Z3318,Z3318⟩⟩,⟨⟨(R u76 Z470 76),Z4932,(R Z7748 u28 28),(R u76 Z470 76)⟩,⟨Z1338,(R Z5525 u100 100),Z1338,Z1338⟩,⟨(R (R Z2449 u103 103) u107 107),Z6114,(R (R Z2449 u103 103) u107 107),(R (R Z2449 u103 103) u107 107)⟩,⟨Z3613,(R Z6847 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5198,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1637,(R Z5665 u100 100),Z1637,Z1637⟩,⟨(R Z2664 u116 116),(R Z6344 u116 116),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4192,(R Z6976 u85 85),Z4192,Z4192⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4474 u100 100),(R (R (R Z7333 u28 28) u77 77) u85 85),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R Z5340 u100 100),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1897,Z5786,Z1897,Z1897⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6570 u31 31),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4633 u117 117),(R Z7602 u31 31),(R u7 Z316 7)⟩,⟨Z1184,(R Z5451 u100 100),Z1184,Z1184⟩,⟨Z2183,Z5980,Z2183,Z2183⟩,⟨Z3359,(R Z6755 u31 31),Z3359,Z3359⟩⟩,⟨⟨(R Z514 u12 12),Z4960,(R Z7779 u31 31),(R Z514 u12 12)⟩,⟨Z1389,(R (R Z5557 u43 43) u107 107),Z1389,Z1389⟩,⟨(R u104 Z2495 104),Z6184,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3729,Z6866,Z3729,Z3729⟩⟩,⟨⟨(R u71 Z736 71),(R Z5223 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1677 1),(R Z5685 u100 100),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6390,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4247,Z7016,Z4247,Z4247⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4520 u43 43) u107 107),(R Z7409 u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1017 84),Z5363,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1960,(R (R (R Z5807 u43 43) u107 107) u117 117),Z1960,Z1960⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z6626,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z339 7),Z4665,(R (R Z7646 u28 28) u85 85),(R u7 Z339 7)⟩,⟨Z1222,(R (R Z5474 u43 43) u107 107),Z1222,Z1222⟩,⟨(R (R Z2289 u100 100) u107 107),Z6020,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,⟨Z3422,(R Z6794 u85 85),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z583 76),Z5007,(R Z7813 u116 116),(R u76 Z583 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5590 u100 100),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2556 u117 117),Z6232,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3955,(R Z6891 u28 28),Z3955,Z3955⟩⟩,⟨⟨(R u76 Z785 76),Z5263,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1724,(R (R Z5708 u43 43) u107 107),Z1724,Z1724⟩,⟨(R u63 Z2839 63),(R Z6442 u116 116),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4300 u117 117),(R Z7073 u31 31),(R Z4300 u117 117),(R Z4300 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4372,(R Z7161 u116 116),(R u1 Z14 1)⟩,⟨(R u65 Z853 65),Z5289,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1787 u43 43),Z5741,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u104 Z2920 104),(R Z6494 u28 28),(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z263,Z4580,(R Z7513 u31 31),Z263⟩,⟨Z1082,Z5394,Z1082,Z1082⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),Z5835,(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z6710 u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4715 u117 117),(R Z7728 u116 116),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z5500,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 Z2390 126),(R Z6064 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3503,(R Z6823 u85 85),Z3503,Z3503⟩⟩,⟨⟨Z615,Z5037,Z615,Z615⟩,⟨Z1590,Z5645,Z1590,Z1590⟩,⟨Z2632,Z6308,Z2632,Z2632⟩,⟨Z4096,(R Z6936 u28 28),Z4096,Z4096⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4434 u43 43) u107 107),(R Z7288 u116 116),(R u65 Z32 65)⟩,⟨(R u84 Z905 84),(R Z5315 u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1834,Z5765,Z1834,Z1834⟩,⟨(R u121 Z2955 121),(R (R Z6536 u28 28) u31 31),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z296,(R (R Z4613 u43 43) u107 107),(R Z7578 u28 28),Z296⟩,⟨(R u7 Z1135 7),Z5429,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2140,(R Z5869 u117 117),Z2140,Z2140⟩,⟨Z3322,(R Z6729 u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z477 76),Z4941,(R Z7753 u28 28),(R u76 Z477 76)⟩,⟨Z1361,(R Z5530 u100 100),Z1361,Z1361⟩,⟨Z2454,(R Z6136 u31 31),Z2454,Z2454⟩,⟨Z3642,(R Z6852 u31 31),Z3642,Z3642⟩⟩,⟨⟨(R (R Z699 u77 77) u94 94),(R Z5204 u117 117),(R (R Z699 u77 77) u94 94),(R (R Z699 u77 77) u94 94)⟩,⟨Z1649,(R Z5669 u100 100),Z1649,Z1649⟩,⟨Z2669,(R Z6356 u85 85),Z2669,Z2669⟩,⟨Z4216,Z6988,Z4216,Z4216⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4484 u100 100),(R Z7352 u77 77),(R u65 Z65 65)⟩,⟨(R u84 Z952 84),Z5345,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1921 u103 103) u117 117),(R (R (R Z5792 u43 43) u107 107) u117 117),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u57 Z3022 57),(R Z6588 u31 31),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4640,Z7614,(R u71 Z320 71)⟩,⟨Z1198,Z5457,Z1198,Z1198⟩,⟨Z2188,Z5988,Z2188,Z2188⟩,⟨Z3376,(R Z6762 u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u76 Z522 76),(R Z4967 u100 100),(R (R Z7785 u31 31) u116 116),(R u76 Z522 76)⟩,⟨Z1421,Z5563,Z1421,Z1421⟩,⟨Z2503,(R Z6196 u28 28),Z2503,Z2503⟩,⟨Z3757,(R Z6872 u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5238 u43 43) u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1694 65),(R Z5690 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2812 126),Z6400,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z4264,(R Z7025 u116 116),Z4264,Z4264⟩⟩⟩,⟨⟨⟨Z141,Z4531,Z7437,Z141⟩,⟨(R (R u84 Z1021 84) u116 116),Z5371,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u104 Z1965 104),(R (R (R Z5812 u43 43) u107 107) u117 117),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z3120,Z6642,Z3120,Z3120⟩⟩,⟨⟨(R u71 Z362 71),Z4674,(R (R Z7652 u31 31) u85 85),(R u71 Z362 71)⟩,⟨(R u84 Z1226 84),(R (R Z5478 u43 43) u107 107),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2313,Z6028,Z2313,Z2313⟩,⟨Z3428,Z6799,Z3428,Z3428⟩⟩,⟨⟨(R u76 Z587 76),Z5016,(R Z7821 u116 116),(R u76 Z587 76)⟩,⟨(R u84 Z1438 84),Z5600,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2576,(R Z6244 u77 77),Z2576,Z2576⟩,⟨Z4059,Z6895,Z4059,Z4059⟩⟩,⟨⟨(R u76 Z795 76),Z5270,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1743,Z5712,Z1743,Z1743⟩,⟨Z2848,(R Z6450 u85 85),Z2848,Z2848⟩,⟨Z4306,Z7081,Z4306,Z4306⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4391,Z7195,(R u1 Z18 1)⟩,⟨Z882,(R Z5294 u117 117),Z882,Z882⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),(R Z5748 u117 117),(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u57 Z2940 57),Z6502,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z269,(R (R Z4591 u43 43) u107 107),(R (R Z7529 u28 28) u116 116),Z269⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),(R Z5399 u117 117),(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2083,Z5844,Z2083,Z2083⟩,⟨(R u126 Z3301 126),(R Z6715 u77 77),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z446,Z4921,(R (R Z7735 u28 28) u31 31),Z446⟩,⟨Z1296,Z5506,Z1296,Z1296⟩,⟨Z2401,Z6076,Z2401,Z2401⟩,⟨Z3519,Z6835,Z3519,Z3519⟩⟩,⟨⟨Z625,Z5044,Z625,Z625⟩,⟨(R Z1603 u127 127),(R Z5653 u100 100),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2656,Z6318,Z2656,Z2656⟩,⟨Z4102,Z6940,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4440,(R (R Z7297 u28 28) u77 77),(R u1 Z36 1)⟩,⟨Z910,Z5319,Z910,Z910⟩,⟨Z1873,Z5772,Z1873,Z1873⟩,⟨(R u121 Z2960 121),(R Z6546 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4621,(R Z7590 u28 28),(R u7 Z303 7)⟩,⟨(R u7 Z1148 7),(R Z5443 u100 100),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z5960,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3326,Z6740,Z3326,Z3326⟩⟩,⟨⟨(R u76 Z481 76),Z4947,(R (R Z7766 u28 28) u116 116),(R u76 Z481 76)⟩,⟨Z1372,Z5544,Z1372,Z1372⟩,⟨(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),Z6154,(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2478 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3649,Z6856,Z3649,Z3649⟩⟩,⟨⟨(R Z704 u94 94),Z5212,(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R Z1654 u94 94),(R (R (R Z5674 u43 43) u100 100) u107 107),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨Z2677,(R Z6366 u31 31),Z2677,Z2677⟩,⟨Z4228,(R (R Z6999 u28 28) u116 116),Z4228,Z4228⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4492 u100 100),(R (R (R Z7360 u28 28) u77 77) u116 116),(R u65 Z69 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5354 u43 43) u100 100) u107 107),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R Z5797 u43 43) u107 107),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3046 121),(R Z6600 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4644,(R Z7628 u116 116),(R u71 Z327 71)⟩,⟨(R Z1207 u20 20),Z5465,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2256,Z5998,Z2256,Z2256⟩,⟨Z3386,(R Z6775 u77 77),Z3386,Z3386⟩⟩,⟨⟨(R u76 Z573 76),(R Z4992 u100 100),(R (R Z7794 u31 31) u116 116),(R u76 Z573 76)⟩,⟨(R u84 Z1425 84),Z5574,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2518 57),Z6206,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3824,(R Z6883 u116 116),Z3824,Z3824⟩⟩,⟨⟨Z761,(R Z5250 u100 100),Z761,Z761⟩,⟨(R u65 Z1701 65),(R Z5695 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2818 126),(R Z6412 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R (R Z4279 u43 43) u107 107),(R (R Z7058 u28 28) u77 77),(R (R Z4279 u43 43) u107 107),(R (R Z4279 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z4547,Z7461,(R (R Z165 u12 12) u20 20)⟩,⟨Z1030,(R Z5378 u117 117),Z1030,Z1030⟩,⟨Z1975,(R Z5819 u117 117),Z1975,Z1975⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6650,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4683,(R (R (R Z7658 u31 31) u85 85) u116 116),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u57 Z1239 57),Z5483,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6038 u77 77),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3445,(R Z6808 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z591 76),(R (R Z5021 u43 43) u107 107),(R Z7830 u116 116),(R u76 Z591 76)⟩,⟨Z1464,(R (R Z5618 u43 43) u107 107),Z1464,Z1464⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z6260 u31 31) u77 77),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨Z4071,Z6900,Z4071,Z4071⟩⟩,⟨⟨Z800,Z5274,Z800,Z800⟩,⟨Z1756,(R (R Z5717 u43 43) u107 107),Z1756,Z1756⟩,⟨(R (R Z2874 u103 103) u117 117),(R (R Z6458 u31 31) u85 85),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨(R Z4322 u100 100),(R (R Z7116 u85 85) u116 116),(R Z4322 u100 100),(R Z4322 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4408 u117 117),(R Z7225 u116 116),(R u65 Z22 65)⟩,⟨(R u84 Z892 84),Z5301,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1820,(R (R Z5755 u43 43) u107 107),Z1820,Z1820⟩,⟨(R u57 Z2947 57),Z6512,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z288,(R (R Z4596 u43 43) u107 107),(R Z7533 u31 31),Z288⟩,⟨Z1121,(R Z5404 u117 117),Z1121,Z1121⟩,⟨(R Z2105 u43 43),Z5854,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 Z3305 126),(R Z6719 u85 85),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z462 u12 12),Z4927,(R (R Z7740 u28 28) u31 31),(R Z462 u12 12)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z5519,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2417 63),(R Z6094 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,⟨Z3546,(R Z6841 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z657,Z5049,Z657,Z657⟩,⟨(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),(R Z5658 u100 100),(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160),(R (R (R (R Z1627 u28 28) u30 30) u31 31) u160 160)⟩,⟨(R Z2660 u116 116),Z6328,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4111,(R Z6961 u28 28),Z4111,Z4111⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4459,(R Z7301 u77 77),(R u1 Z40 1)⟩,⟨(R Z938 u20 20),Z5324,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1888,(R Z5779 u117 117),Z1888,Z1888⟩,⟨(R u121 Z2964 121),(R (R Z6562 u28 28) u116 116),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z312 7),Z4627,(R (R Z7595 u28 28) u116 116),(R u7 Z312 7)⟩,⟨(R u71 Z1172 71),(R Z5447 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2171,Z5970,Z2171,Z2171⟩,⟨Z3352,Z6745,Z3352,Z3352⟩⟩,⟨⟨Z485,(R Z4954 u100 100),(R Z7772 u31 31),Z485⟩,⟨Z1379,Z5549,Z1379,Z1379⟩,⟨(R u104 Z2488 104),Z6168,(R u104 Z2488 104),(R u104 Z2488 104)⟩,⟨Z3666,(R Z6861 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u7 Z714 7),Z5217,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R (R (R Z5678 u43 43) u100 100) u107 107),Z1659,Z1659⟩,⟨(R Z2692 u20 20),Z6374,(R Z2692 u20 20),(R Z2692 u20 20)⟩,⟨(R Z4240 u117 117),(R Z7006 u31 31),(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4500 u100 100) u117 117),(R (R Z7369 u31 31) u77 77),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5358 u100 100),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u104 Z1951 104),(R (R Z5802 u43 43) u107 107),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨Z3079,Z6614,Z3079,Z3079⟩⟩,⟨⟨Z334,(R Z4659 u117 117),(R Z7639 u85 85),Z334⟩,⟨(R u84 Z1215 84),(R Z5469 u117 117),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2280,Z6008,Z2280,Z2280⟩,⟨Z3413,Z6786,Z3413,Z3413⟩⟩,⟨⟨(R u76 Z579 76),(R Z4997 u100 100),Z7799,(R u76 Z579 76)⟩,⟨(R u84 Z1429 84),Z5579,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2541 121),Z6220,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3868,Z6887,Z3868,Z3868⟩⟩,⟨⟨Z778,(R Z5255 u100 100),Z778,Z778⟩,⟨Z1712,(R Z5700 u100 100),Z1712,Z1712⟩,⟨(R u63 Z2827 63),Z6422,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4291,(R Z7062 u77 77),Z4291,Z4291⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4556 u43 43) u107 107),(R Z7484 u116 116),Z194⟩,⟨Z1041,(R (R Z5383 u43 43) u107 107),Z1041,Z1041⟩,⟨(R u7 Z1995 7),(R Z5824 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3200 126),(R Z6668 u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z387,Z4688,(R Z7693 u28 28),Z387⟩,⟨(R u57 Z1248 57),Z5488,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2346 u77 77),Z6046,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3471,Z6812,Z3471,Z3471⟩⟩,⟨⟨(R u76 Z595 76),(R (R (R Z5025 u43 43) u107 107) u117 117),(R Z7849 u116 116),(R u76 Z595 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z5622 u43 43) u107 107),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R Z2610 u116 116),(R Z6272 u77 77),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4080,(R (R Z6920 u77 77) u85 85),Z4080,Z4080⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5279 u43 43) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1760 u100 100),(R (R (R Z5721 u43 43) u107 107) u117 117),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2878,(R Z6466 u85 85),Z2878,Z2878⟩,⟨(R (R Z4336 u43 43) u107 107),(R Z7133 u28 28),(R (R Z4336 u43 43) u107 107),(R (R Z4336 u43 43) u107 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4356 u117 117),Z7154,(R u1 Z10 1)⟩,⟨(R u65 Z845 65),Z5285,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z5736,Z1765,Z1765⟩,⟨(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R Z6486 u85 85) u116 116),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184),(R (R (R (R Z2904 u40 40) u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4572,(R Z7508 u85 85),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1076,(R (R Z5388 u43 43) u107 107),Z1076,Z1076⟩,⟨(R u104 Z2072 104),Z5830,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3207 126),(R Z6702 u116 116),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4709 u117 117),(R Z7716 u116 116),(R u65 Z415 65)⟩,⟨(R u121 Z1274 121),Z5496,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u126 Z2384 126),Z6058,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3498,(R (R Z6819 u28 28) u85 85),Z3498,Z3498⟩⟩,⟨⟨Z605,(R Z5032 u117 117),Z605,Z605⟩,⟨Z1581,Z5632,Z1581,Z1581⟩,⟨Z2620,Z6296,Z2620,Z2620⟩,⟨Z4091,(R Z6926 u77 77),Z4091,Z4091⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4424 u100 100),Z7274,(R u65 Z29 65)⟩,⟨(R u84 Z902 84),(R Z5308 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1828,Z5761,Z1828,Z1828⟩,⟨(R u121 Z2952 121),(R Z6528 u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z293,(R (R (R Z4607 u43 43) u107 107) u117 117),(R (R Z7568 u28 28) u85 85),Z293⟩,⟨(R Z1128 u94 94),Z5415,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u121 Z2128 121),(R Z5863 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3319,Z6725,Z3319,Z3319⟩⟩,⟨⟨Z472,Z4934,(R Z7750 u28 28),Z472⟩,⟨(R Z1339 u94 94),(R Z5526 u100 100),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R Z2451 u103 103) u127 127),Z6126,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3633,(R Z6848 u31 31),Z3633,Z3633⟩⟩,⟨⟨Z689,Z5200,Z689,Z689⟩,⟨Z1638,(R Z5666 u100 100),Z1638,Z1638⟩,⟨Z2665,Z6348,Z2665,Z2665⟩,⟨Z4200,(R Z6978 u85 85),Z4200,Z4200⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4476 u100 100),(R (R (R Z7334 u31 31) u77 77) u85 85),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),Z5342,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1902,(R (R Z5789 u43 43) u107 107),Z1902,Z1902⟩,⟨Z3018,(R Z6572 u31 31),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),(R Z4634 u117 117),(R (R Z7603 u31 31) u116 116),(R u7 Z317 7)⟩,⟨Z1191,(R Z5452 u100 100),Z1191,Z1191⟩,⟨Z2185,(R Z5982 u85 85),Z2185,Z2185⟩,⟨Z3372,Z6756,Z3372,Z3372⟩⟩,⟨⟨(R (R Z515 u12 12) u43 43),Z4961,(R (R Z7780 u31 31) u116 116),(R (R Z515 u12 12) u43 43)⟩,⟨Z1390,Z5560,Z1390,Z1390⟩,⟨(R u104 Z2497 104),(R Z6188 u85 85),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3752,(R Z6867 u116 116),Z3752,Z3752⟩⟩,⟨⟨(R u71 Z739 71),Z5230,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1678 1),(R Z5687 u100 100),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6392,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4248,Z7018,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4524,(R Z7413 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5367,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u104 Z1961 104),(R (R Z5808 u43 43) u107 107),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨Z3116,Z6628,Z3116,Z3116⟩⟩,⟨⟨(R u7 Z340 7),Z4666,(R (R Z7648 u28 28) u85 85),(R u7 Z340 7)⟩,⟨Z1223,(R (R Z5475 u43 43) u107 107),Z1223,Z1223⟩,⟨Z2295,(R Z6022 u116 116),Z2295,Z2295⟩,⟨Z3424,Z6795,Z3424,Z3424⟩⟩,⟨⟨(R u76 Z584 76),Z5010,(R Z7815 u116 116),(R u76 Z584 76)⟩,⟨(R u84 Z1435 84),(R Z5592 u100 100),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2560,(R Z6234 u77 77),Z2560,Z2560⟩,⟨Z3966,(R Z6892 u31 31),Z3966,Z3966⟩⟩,⟨⟨Z787,Z5266,Z787,Z787⟩,⟨Z1726,Z5709,Z1726,Z1726⟩,⟨(R u63 Z2840 63),(R Z6444 u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4302,Z7074,Z4302,Z4302⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4376 u100 100),(R Z7168 u116 116),(R u1 Z15 1)⟩,⟨(R Z859 u85 85),Z5290,(R Z859 u85 85),(R Z859 u85 85)⟩,⟨Z1788,(R Z5743 u117 117),Z1788,Z1788⟩,⟨(R u104 Z2924 104),(R Z6496 u28 28),(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨Z265,Z4583,Z7518,Z265⟩,⟨Z1088,Z5395,Z1088,Z1088⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z5838,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R Z6712 u116 116),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4716 u117 117),Z7731,(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),Z5501,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 Z2391 126),(R Z6068 u31 31),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3505,(R Z6828 u85 85),Z3505,Z3505⟩⟩,⟨⟨Z618,(R Z5038 u117 117),Z618,Z618⟩,⟨Z1600,(R Z5647 u117 117),Z1600,Z1600⟩,⟨Z2651,(R Z6310 u28 28),Z2651,Z2651⟩,⟨Z4098,(R Z6937 u31 31),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4435 u43 43) u107 107),(R Z7290 u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z906 84),Z5316,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1838,Z5766,Z1838,Z1838⟩,⟨(R u121 Z2956 121),(R Z6538 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z297,(R (R Z4614 u43 43) u107 107),Z7587,Z297⟩,⟨(R u7 Z1139 7),(R Z5431 u100 100),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2145,Z5954,Z2145,Z2145⟩,⟨Z3323,(R Z6732 u77 77),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z478 76),Z4942,(R (R Z7757 u28 28) u116 116),(R u76 Z478 76)⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),(R Z5538 u117 117),(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨Z2461,Z6138,Z2461,Z2461⟩,⟨Z3644,(R Z6853 u31 31),Z3644,Z3644⟩⟩,⟨⟨(R (R Z701 u77 77) u94 94),Z5205,(R (R Z701 u77 77) u94 94),(R (R Z701 u77 77) u94 94)⟩,⟨Z1650,(R Z5670 u100 100),Z1650,Z1650⟩,⟨Z2671,Z6358,Z2671,Z2671⟩,⟨(R (R Z4220 u43 43) u107 107),Z6991,(R (R Z4220 u43 43) u107 107),(R (R Z4220 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4486 u100 100),(R (R (R Z7353 u28 28) u31 31) u77 77),(R u65 Z66 65)⟩,⟨Z969,Z5346,Z969,Z969⟩,⟨(R (R Z1923 u103 103) u117 117),(R (R Z5793 u43 43) u107 107),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6592 u31 31),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u71 Z321 71),Z4641,(R Z7616 u116 116),(R u71 Z321 71)⟩,⟨Z1202,Z5459,Z1202,Z1202⟩,⟨Z2242,(R Z5990 u28 28),Z2242,Z2242⟩,⟨Z3382,(R Z6764 u77 77),Z3382,Z3382⟩⟩,⟨⟨(R u76 Z525 76),Z4977,(R Z7791 u31 31),(R u76 Z525 76)⟩,⟨(R u84 Z1422 84),Z5564,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2507,(R Z6200 u31 31),Z2507,Z2507⟩,⟨Z3800,Z6878,Z3800,Z3800⟩⟩,⟨⟨(R u71 Z751 71),Z5239,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1695 65),(R Z5691 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2813 126),(R Z6404 u85 85),(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z4266 u100 100),(R Z7032 u116 116),(R Z4266 u100 100),(R Z4266 u100 100)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z4539 u117 117),(R Z7442 u116 116),(R (R Z162 u12 12) u20 20)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5373 u43 43) u107 107),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u104 Z1966 104),(R (R Z5814 u43 43) u107 107),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R Z3121 u116 116),Z6644,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u71 Z363 71),Z4676,(R (R Z7653 u31 31) u85 85),(R u71 Z363 71)⟩,⟨(R u84 Z1227 84),(R (R Z5479 u43 43) u107 107),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6030,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3430,(R Z6804 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u76 Z588 76),(R Z5017 u117 117),Z7822,(R u76 Z588 76)⟩,⟨(R u76 Z1439 76),Z5606,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R Z6248 u77 77) u85 85),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨Z4060,Z6897,Z4060,Z4060⟩⟩,⟨⟨(R u76 Z796 76),Z5271,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1744,(R Z5713 u117 117),Z1744,Z1744⟩,⟨Z2858,(R Z6452 u85 85),Z2858,Z2858⟩,⟨Z4307,(R Z7097 u28 28),Z4307,Z4307⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4392,(R Z7200 u116 116),(R u65 Z19 65)⟩,⟨(R Z885 u20 20),Z5296,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5750,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u57 Z2941 57),Z6504,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z270,(R (R Z4592 u43 43) u107 107),(R Z7530 u28 28),Z270⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5400,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2089 57),Z5845,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3302 126),Z6716,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z450,Z4922,(R (R Z7737 u28 28) u31 31),Z450⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z5509 u100 100),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2404 63),Z6080,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3521,(R Z6837 u116 116),Z3521,Z3521⟩⟩,⟨⟨Z652,Z5045,Z652,Z652⟩,⟨(R Z1604 u127 127),(R (R (R Z5654 u43 43) u100 100) u107 107),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2657,Z6320,Z2657,Z2657⟩,⟨Z4104,(R Z6944 u116 116),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4452,(R (R Z7298 u31 31) u77 77),(R u1 Z37 1)⟩,⟨Z915,Z5320,Z915,Z915⟩,⟨Z1877,Z5774,Z1877,Z1877⟩,⟨(R u121 Z2961 121),(R Z6548 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4622,(R Z7591 u28 28),(R u7 Z304 7)⟩,⟨(R u71 Z1161 71),(R Z5444 u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z5962,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3327,Z6741,Z3327,Z3327⟩⟩,⟨⟨(R u76 Z482 76),(R Z4948 u117 117),(R Z7767 u28 28),(R u76 Z482 76)⟩,⟨Z1373,Z5545,Z1373,Z1373⟩,⟨(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),Z6160,(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176),(R (R (R (R Z2480 u40 40) u46 46) u64 64) u176 176)⟩,⟨Z3651,Z6857,Z3651,Z3651⟩⟩,⟨⟨Z705,(R (R Z5213 u43 43) u107 107),Z705,Z705⟩,⟨(R Z1655 u94 94),(R (R (R Z5675 u43 43) u100 100) u107 107),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2678,(R Z6368 u31 31),Z2678,Z2678⟩,⟨Z4232,(R Z7000 u28 28),Z4232,Z4232⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4494 u100 100),(R (R Z7363 u31 31) u77 77),(R u65 Z70 65)⟩,⟨(R u84 Z1001 84),(R Z5355 u100 100),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R Z5798 u43 43) u107 107) u117 117),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166),(R (R (R (R Z1948 u40 40) u46 46) u54 54) u166 166)⟩,⟨(R u121 Z3048 121),Z6602,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4651,(R (R Z7633 u28 28) u85 85),(R u71 Z328 71)⟩,⟨(R u84 Z1209 84),Z5466,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2259,Z6002,Z2259,Z2259⟩,⟨Z3388,Z6780,Z3388,Z3388⟩⟩,⟨⟨(R u76 Z574 76),(R (R (R Z4993 u43 43) u100 100) u107 107),(R Z7795 u31 31),(R u76 Z574 76)⟩,⟨(R u76 Z1426 76),Z5575,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u57 Z2524 57),Z6208,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3825,Z6884,Z3825,Z3825⟩⟩,⟨⟨Z762,(R Z5251 u100 100),Z762,Z762⟩,⟨(R u65 Z1703 65),(R Z5696 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2821 u117 117),(R Z6416 u31 31),(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨(R (R Z4280 u43 43) u107 107),(R (R Z7059 u31 31) u77 77),(R (R Z4280 u43 43) u107 107),(R (R Z4280 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4548,(R Z7466 u116 116),(R (R Z166 u12 12) u20 20)⟩,⟨Z1032,Z5379,Z1032,Z1032⟩,⟨(R u7 Z1990 7),Z5820,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3195 126),Z6652,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z368 71),Z4684,(R (R Z7659 u31 31) u85 85),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R Z5484 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2342,(R Z6040 u77 77),Z2342,Z2342⟩,⟨Z3446,(R Z6809 u31 31),Z3446,Z3446⟩⟩,⟨⟨(R u76 Z592 76),(R (R Z5022 u43 43) u107 107),(R Z7832 u116 116),(R u76 Z592 76)⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R Z5619 u43 43) u107 107),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z2596,(R Z6262 u77 77),Z2596,Z2596⟩,⟨Z4072,Z6910,Z4072,Z4072⟩⟩,⟨⟨(R u76 Z801 76),Z5275,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1757,(R (R Z5718 u43 43) u107 107),Z1757,Z1757⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R Z6460 u31 31) u85 85),(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨(R Z4324 u100 100),Z7122,(R Z4324 u100 100),(R Z4324 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4412,Z7247,(R u65 Z23 65)⟩,⟨(R u84 Z894 84),(R Z5303 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1821,(R (R Z5756 u43 43) u107 107),Z1821,Z1821⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6518,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z289,(R (R Z4600 u43 43) u107 107),(R Z7538 u31 31),Z289⟩,⟨(R (R Z1123 u85 85) u94 94),Z5406,(R (R Z1123 u85 85) u94 94),(R (R Z1123 u85 85) u94 94)⟩,⟨(R u121 Z2115 121),Z5855,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3306 126),Z6720,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z464 u12 12),(R (R Z4928 u43 43) u107 107),(R Z7741 u28 28),(R Z464 u12 12)⟩,⟨Z1322,(R Z5522 u100 100),Z1322,Z1322⟩,⟨(R Z2423 u43 43),(R Z6096 u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3547,(R Z6844 u28 28),Z3547,Z3547⟩⟩,⟨⟨Z663,(R Z5052 u117 117),Z663,Z663⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5661 u100 100),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨(R Z2661 u116 116),Z6334,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4112,Z6964,Z4112,Z4112⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4464,(R (R Z7305 u77 77) u116 116),(R u1 Z41 1)⟩,⟨(R Z940 u20 20),Z5325,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1893,Z5780,Z1893,Z1893⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6564 u28 28) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z313 7),Z4628,(R Z7596 u28 28),(R u7 Z313 7)⟩,⟨(R u71 Z1174 71),(R Z5448 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2173,Z5974,Z2173,Z2173⟩,⟨Z3353,(R Z6746 u116 116),Z3353,Z3353⟩⟩,⟨⟨Z486,Z4956,(R Z7773 u31 31),Z486⟩,⟨Z1384,(R (R Z5552 u43 43) u107 107),Z1384,Z1384⟩,⟨(R u104 Z2489 104),(R Z6172 u77 77),(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3670,Z6862,Z3670,Z3670⟩⟩,⟨⟨(R u7 Z716 7),(R Z5218 u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z5680 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2731,Z6376,Z2731,Z2731⟩,⟨Z4244,(R (R Z7007 u31 31) u116 116),Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4504 u100 100),(R Z7370 u77 77),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z5359 u100 100) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u104 Z1952 104),(R (R (R Z5803 u43 43) u107 107) u117 117),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),Z6618,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4660 u117 117),(R Z7642 u85 85),(R u7 Z335 7)⟩,⟨(R u84 Z1219 84),Z5470,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u76 Z2281 76),Z6014,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3415,Z6787,Z3415,Z3415⟩⟩,⟨⟨(R u76 Z580 76),(R Z4999 u100 100),(R Z7801 u116 116),(R u76 Z580 76)⟩,⟨(R u76 Z1430 76),(R Z5582 u117 117),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u121 Z2542 121),Z6224,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3931,Z6888,Z3931,Z3931⟩⟩,⟨⟨(R Z779 u12 12),(R Z5256 u100 100),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1713,(R (R Z5702 u100 100) u117 117),Z1713,Z1713⟩,⟨(R u63 Z2830 63),Z6424,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4292,(R Z7067 u77 77),Z4292,Z4292⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4560,(R Z7491 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R (R Z5384 u43 43) u107 107),Z1044,Z1044⟩,⟨(R u7 Z1996 7),Z5825,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3201 126),Z6672,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4696 u117 117),(R (R Z7695 u28 28) u116 116),(R u1 Z389 1)⟩,⟨(R u121 Z1265 121),(R Z5490 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2347 u77 77),Z6048,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3472,Z6814,Z3472,Z3472⟩⟩,⟨⟨(R u76 Z596 76),(R (R Z5026 u43 43) u107 107),Z7850,(R u76 Z596 76)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R Z5623 u43 43) u107 107),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2611,(R Z6284 u77 77),Z2611,Z2611⟩,⟨Z4084,(R (R Z6922 u28 28) u77 77),Z4084,Z4084⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5280 u43 43) u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1761 u100 100),(R (R Z5722 u43 43) u107 107),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2885,(R Z6468 u85 85),Z2885,Z2885⟩,⟨Z4340,(R Z7142 u31 31),Z4340,Z4340⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34576 ok34576)
