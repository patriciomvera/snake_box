import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s33365 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1116994971498381370) (lf 891806191687614506) (lf 90117)) (node (lf 10846928735012479320070) (lf 900814488306450476) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 8855464092651374805076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8121147479) (lf 909828289731313684) (lf 8121147479) (lf 8121147479))) (node (node (lf 112710479126669) (lf 136348502523990) (lf 111063425859658) (lf 112710479126669)) (node (lf 97318390292621) (lf 7822338320538517733428) (lf 97318390292621) (lf 97318390292621)) (node (lf 5906276434) (lf 7305586267904576503816) (lf 5906276434) (lf 5906276434)) (node (lf 3293467) (lf 7674737329858134196246) (lf 3293467) (lf 3293467))) (node (node (lf 29139004465171) (lf 918834384642424856) (lf 29139004465171) (lf 29139004465171)) (node (lf 101167217918116) (lf 1080963973643943990) (lf 101167217918116) (lf 101167217918116)) (node (lf 6376005665) (lf 909801898499457032) (lf 6376005665) (lf 6376005665)) (node (lf 116557292929048) (lf 7453223284083444187168) (lf 116557292929048) (lf 116557292929048))) (node (node (lf 88521223397517) (lf 774704902110019612) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161633475) (lf 1053967664244621376) (lf 14161633475) (lf 14161633475)) (node (lf 61030076604459) (lf 765688908775505932) (lf 61030076604459) (lf 61030076604459)) (node (lf 1053936880133685292) (lf 972878685588357156) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 1204363) (lf 126453166161984) (lf 7674737344151785357360) (lf 1204363)) (node (lf 11879637129) (lf 9150503889449974857772) (lf 11879637129) (lf 11879637129)) (node (lf 14027432139) (lf 1117018059967332438) (lf 14027432139) (lf 14027432139)) (node (lf 8121024600) (lf 8781559987581718446100) (lf 8121024600) (lf 8121024600))) (node (node (lf 647199) (lf 1053968763756265483) (lf 7969930297422576746566) (lf 647199)) (node (lf 11879702695) (lf 1053941275965440052) (lf 11879702695) (lf 11879702695)) (node (lf 4353854988144777773126) (lf 7305631303900850290696) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3309867) (lf 1071939182069088278) (lf 3309867) (lf 3309867))) (node (node (lf 954862087519248530) (lf 5771886616) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 105015642841239) (lf 1080966172667019322) (lf 105015642841239) (lf 105015642841239)) (node (lf 15772475619) (lf 828743704692031500) (lf 15772475619) (lf 15772475619)) (node (lf 136347495104519) (lf 7969786161343779700768) (lf 136347495104519) (lf 136347495104519))) (node (node (lf 4362346527) (lf 8633895967397272535068) (lf 4362346527) (lf 4362346527)) (node (lf 125358554317000) (lf 9150539933640156676168) (lf 125358554317000) (lf 125358554317000)) (node (lf 7584211047) (lf 7674737324360576057356) (lf 7584211047) (lf 7584211047)) (node (lf 954862086109429812) (lf 7305703377987562766374) (lf 954862086109429812) (lf 954862086109429812)))) (node (node (node (lf 319495) (lf 1053952273028038728) (lf 12752191582) (lf 319495)) (node (lf 58826892337187) (lf 9150620983040286703660) (lf 58826892337187) (lf 58826892337187)) (node (lf 62127843434573) (lf 8855473108646722584676) (lf 62127843434573) (lf 62127843434573)) (node (lf 3252619) (lf 7305631311597431685142) (lf 3252619) (lf 3252619))) (node (node (lf 5435957257) (lf 85766202163224) (lf 972891875030270032) (lf 5435957257)) (node (lf 11216124835161333678096) (lf 837769592020877366) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 8120901657) (lf 747672311242735624) (lf 8120901657) (lf 8120901657)) (node (lf 3293515) (lf 7453250302382673575962) (lf 3293515) (lf 3293515))) (node (node (lf 18143619768329) (lf 112155958018072) (lf 18143619768329) (lf 18143619768329)) (node (lf 136351858475188) (lf 9150611983537613340730) (lf 136351858475188) (lf 136351858475188)) (node (lf 61029942616135) (lf 828747003226963980) (lf 61029942616135) (lf 61029942616135)) (node (lf 918820095219302428) (lf 104464342908960) (lf 918820095219302428) (lf 918820095219302428))) (node (node (lf 2885984291) (lf 9150485866255372320796) (lf 2885984291) (lf 2885984291)) (node (lf 1035937878814244998) (lf 8855491107652069310536) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 131407344877742) (lf 675621314945531924) (lf 131407344877742) (lf 131407344877742)) (node (lf 1116991672963498036) (lf 1071961176059789350) (lf 1116991672963498036) (lf 1116991672963498036)))) (node (node (node (lf 221195) (lf 1053958870097805396) (lf 114361558171728) (lf 221195)) (node (lf 129205167055019) (lf 900818886352961588) (lf 129205167055019) (lf 129205167055019)) (node (lf 131955422757008) (lf 5682263782215928414216) (lf 131955422757008) (lf 131955422757008)) (node (lf 3260687) (lf 7453277321781414592534) (lf 3260687) (lf 3260687))) (node (node (lf 1543675923) (lf 94563771711512) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 7822338321638029361206) (lf 12148170915) (lf 12148170915)) (node (lf 120410684874907) (lf 101164197412872) (lf 120410684874907) (lf 120410684874907)) (node (lf 136348770959367) (lf 104463940173850) (lf 136348770959367) (lf 136348770959367))) (node (node (lf 120409073885339) (lf 1035947767908483096) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819316910) (lf 981901273039798336) (lf 12819316910) (lf 12819316910)) (node (lf 1108016365720617126) (lf 828752500785184780) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 1116978478823964700) (lf 87967910314016) (lf 1116978478823964700) (lf 1116978478823964700))) (node (node (lf 55528894341157) (lf 9150666010240467468316) (lf 55528894341157) (lf 55528894341157)) (node (lf 14564270279) (lf 9150611993433217990732) (lf 14564270279) (lf 14564270279)) (node (lf 974931) (lf 720657311219318804) (lf 974931) (lf 974931)) (node (lf 918836587893719098) (lf 855780697632538666) (lf 918836587893719098) (lf 918836587893719098))))) (node (node (node (node (lf 548871) (lf 112159514787904) (lf 909820589526040618) (lf 548871)) (node (lf 11745419427) (lf 1035922479140831276) (lf 11745419427) (lf 11745419427)) (node (lf 129207314768067) (lf 9150621005030519259220) (lf 129207314768067) (lf 129207314768067)) (node (lf 974903) (lf 101165002719252) (lf 974903) (lf 974903))) (node (node (lf 918820095555379338) (lf 1035947767908483083) (lf 114361960742992) (lf 918820095555379338)) (node (lf 792728653582860428) (lf 8855355988668131672116) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5906276372) (lf 675614717204676616) (lf 5906276372) (lf 5906276372)) (node (lf 3195173) (lf 7674755344256643710998) (lf 3195173) (lf 3195173))) (node (node (lf 29139004465157) (lf 1035927976698888216) (lf 29139004465157) (lf 29139004465157)) (node (lf 1499191) (lf 8855419040162426601526) (lf 1499191) (lf 1499191)) (node (lf 6308888608) (lf 936823496263729160) (lf 6308888608) (lf 6308888608)) (node (lf 119855827861528) (lf 7305658338692754096160) (lf 119855827861528) (lf 119855827861528))) (node (node (lf 87971467575444) (lf 6715425576528734748700) (lf 87971467575444) (lf 87971467575444)) (node (lf 15369576643) (lf 1117021358502264896) (lf 15369576643) (lf 15369576643)) (node (lf 58830449360938) (lf 7453277316283856453644) (lf 58830449360938) (lf 58830449360938)) (node (lf 1116987274916986924) (lf 7674737337554715590692) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 1597587) (lf 131950724382784) (lf 7969903263730184568880) (lf 1597587)) (node (lf 12416491657) (lf 9150539918246993887276) (lf 12416491657) (lf 12416491657)) (node (lf 114362968260748) (lf 1080992560946430038) (lf 114362968260748) (lf 114362968260748)) (node (lf 16711884985) (lf 8781587009179482718228) (lf 16711884985) (lf 16711884985))) (node (node (lf 1187975) (lf 1080990363735162982) (lf 972886377472131142) (lf 1187975)) (node (lf 12819226795) (lf 8855419039062914973748) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882133) (lf 720650713478463496) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309873) (lf 7305631313796454940698) (lf 3309873) (lf 3309873))) (node (node (lf 30238650343447) (lf 131948912050200) (lf 30238650343447) (lf 30238650343447)) (node (lf 135802505322647) (lf 8412616119798322495546) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772442787) (lf 7674512144379207122956) (lf 15772442787) (lf 15772442787)) (node (lf 774704900767711243) (lf 891813892027105312) (lf 774704900767711243) (lf 774704900767711243))) (node (node (lf 4362346525) (lf 8043618171436002656284) (lf 4362346525) (lf 4362346525)) (node (lf 56630151028807) (lf 1053952271081717832) (lf 56630151028807) (lf 56630151028807)) (node (lf 7449960495) (lf 7674755338759085572108) (lf 7449960495) (lf 7449960495)) (node (lf 981883683873701940) (lf 891813892429758502) (lf 981883683873701940) (lf 981883683873701940)))) (node (node (node (lf 1368199) (lf 981896878281670732) (lf 936857586492899398) (lf 1368199)) (node (lf 90067113590792198824411146) (lf 7527091336166825705524) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436448841) (lf 9150666049822886068324) (lf 5436448841) (lf 5436448841)) (node (lf 3211529) (lf 720658410730946582) (lf 3211529) (lf 3211529))) (node (node (lf 9731940489) (lf 1026906483658555416) (lf 1071971067906211920) (lf 9731940489)) (node (lf 11879686289) (lf 918834384642506806) (lf 11879686289) (lf 11879686289)) (node (lf 14564360392) (lf 7305676339897124077576) (lf 14564360392) (lf 14564360392)) (node (lf 3178857) (lf 855780696558796826) (lf 3178857) (lf 3178857))) (node (node (lf 48930482233365) (lf 116554004594712) (lf 48930482233365) (lf 48930482233365)) (node (lf 3959832602) (lf 9150666026733141884986) (lf 3959832602) (lf 3959832602)) (node (lf 61029808136231) (lf 7674539165976971395084) (lf 61029808136231) (lf 61029808136231)) (node (lf 981870486713761803) (lf 891800694129475616) (lf 981870486713761803) (lf 981870486713761803))) (node (node (lf 11476967587) (lf 8486457122796149047324) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8486457149184428113996) (lf 1646665) (lf 1646665)) (node (lf 62129856716849) (lf 855768601528057876) (lf 62129856716849) (lf 62129856716849)) (node (lf 900819990092513334) (lf 891803991993270310) (lf 900819990092513334) (lf 900819990092513334)))) (node (node (node (lf 1269899) (lf 119855827861590) (lf 1071975470918910040) (lf 1269899)) (node (lf 8633913991695816810634) (lf 1026919677798383668) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6107603027) (lf 7305577260705321746440) (lf 6107603027) (lf 6107603027)) (node (lf 3195157) (lf 909828289865531414) (lf 3195157) (lf 3195157))) (node (node (lf 5570256915) (lf 1053936877918584856) (lf 5570256915) (lf 5570256915)) (node (lf 12282388627) (lf 8855355989767643299894) (lf 12282388627) (lf 12282388627)) (node (lf 120410617757850) (lf 104462732214280) (lf 120410617757850) (lf 120410617757850)) (node (lf 94567328481304) (lf 891797395594592282) (lf 94567328481304) (lf 94567328481304))) (node (node (lf 8043618171440365453450) (lf 1035953265466703896) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 532512) (lf 1117009263874179136) (lf 532512) (lf 532512)) (node (lf 57731273498697) (lf 6272640659568023879692) (lf 57731273498697) (lf 57731273498697)) (node (lf 810742500255236140) (lf 855775199671664676) (lf 810742500255236140) (lf 810742500255236140))) (node (node (lf 12148056227) (lf 8043591158634331406380) (lf 12148056227) (lf 12148056227)) (node (lf 119310502125705) (lf 9150639015030982262860) (lf 119310502125705) (lf 119310502125705)) (node (lf 679987) (lf 828753600833699860) (lf 679987) (lf 679987)) (node (lf 102263910219834) (lf 8781442906086034505770) (lf 102263910219834) (lf 102263910219834))))) (node (node (node (node (lf 286739) (lf 5771886603) (lf 936849889374634032) (lf 286739)) (node (lf 15503581351) (lf 900814489246040108) (lf 15503581351) (lf 15503581351)) (node (lf 8634058123378647646346) (lf 1026940568519524438) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16712130743) (lf 104463537602580) (lf 16712130743) (lf 16712130743))) (node (node (lf 139275) (lf 1080983764853276683) (lf 1071975471321563224) (lf 139275)) (node (lf 1433647) (lf 8412670159695316156468) (lf 1433647) (lf 1433647)) (node (lf 14564368533) (lf 855768600722751496) (lf 14564368533) (lf 14564368533)) (node (lf 3227943) (lf 8781559988681230073878) (lf 3227943) (lf 3227943))) (node (node (lf 83418980732527781374738436) (lf 102260353220632) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64874877435926) (lf 8634112154473037873206) (lf 64874877435926) (lf 64874877435926)) (node (lf 6913040483) (lf 74773770780680) (lf 6913040483) (lf 6913040483)) (node (lf 125353654517784) (lf 855777398426517536) (lf 125353654517784) (lf 125353654517784))) (node (node (lf 2214846491) (lf 810733700605444124) (lf 2214846491) (lf 2214846491)) (node (lf 14295867593) (lf 8043699260418551283784) (lf 14295867593) (lf 14295867593)) (node (lf 129207851638955) (lf 936849886958714892) (lf 129207851638955) (lf 129207851638955)) (node (lf 98960341893131) (lf 7969903257133114802212) (lf 98960341893131) (lf 98960341893131)))) (node (node (node (lf 1409359877) (lf 918844284206678088) (lf 936845485825196080) (lf 1409359877)) (node (lf 96768164659336) (lf 1080958476085805100) (lf 96768164659336) (lf 96768164659336)) (node (lf 7449747535) (lf 8634103167064992415834) (lf 7449747535) (lf 7449747535)) (node (lf 966750) (lf 1071938082557378580) (lf 966750) (lf 966750))) (node (node (lf 95667176423558) (lf 1080992560946429963) (lf 7969930299621600002122) (lf 95667176423558)) (node (lf 16040583343) (lf 8855464075059188760628) (lf 16040583343) (lf 16040583343)) (node (lf 5973401625) (lf 7453223270889304653832) (lf 5973401625) (lf 5973401625)) (node (lf 3227975) (lf 720660609083113498) (lf 3227975) (lf 3227975))) (node (node (lf 84023517546408279781031942) (lf 109956934729752) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653869361651925142) (lf 8634031091878768312378) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6980149346) (lf 8781316788803793485836) (lf 6980149346) (lf 6980149346)) (node (lf 819740903416971292) (lf 101165807943712) (lf 819740903416971292) (lf 819740903416971292))) (node (node (lf 87045020344130017658339344) (lf 9150422815860589019164) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 56630687883331) (lf 8855419050058031251528) (lf 56630687883331) (lf 56630687883331)) (node (lf 132507192090855) (lf 1071933684510949388) (lf 132507192090855) (lf 132507192090855)) (node (lf 1026919680415924276) (lf 101166210596902) (lf 1026919680415924276) (lf 1026919680415924276)))) (node (node (node (lf 79791760533807327459983364) (lf 1053954470104891403) (lf 1071965575314260038) (lf 79791760533807327459983364)) (node (lf 90068884532267569981440010) (lf 8412535051706494795828) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 101553901283135817486237712) (lf 9150666053121420951658) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326217) (lf 828753600967917590) (lf 3326217) (lf 3326217))) (node (node (lf 10805715081) (lf 1116978477548142616) (lf 10805715081) (lf 10805715081)) (node (lf 1080961229026328720) (lf 1026920777310011446) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136354006204616) (lf 7453277314084833198088) (lf 136354006204616) (lf 136354006204616)) (node (lf 3342697) (lf 8781442897289941483546) (lf 3342697) (lf 3342697))) (node (node (lf 50031738724379) (lf 1117009263874179096) (lf 50031738724379) (lf 50031738724379)) (node (lf 104466155454634) (lf 981894675969933376) (lf 104466155454634) (lf 104466155454634)) (node (lf 135805726941383) (lf 8781343810401557757964) (lf 135805726941383) (lf 135805726941383)) (node (lf 1035913683047514123) (lf 909815092638990368) (lf 1035913683047514123) (lf 1035913683047514123))) (node (node (lf 12013854883) (lf 1026906483659030556) (lf 12013854883) (lf 12013854883)) (node (lf 57730333745223) (lf 1035940071327055948) (lf 57730333745223) (lf 57730333745223)) (node (lf 62129789599792) (lf 6125039689778361270292) (lf 62129789599792) (lf 62129789599792)) (node (lf 981884783385329718) (lf 7969903258232626429990) (lf 981884783385329718) (lf 981884783385329718)))) (node (node (node (lf 42333143965709) (lf 125353654517846) (lf 909835989131280454) (lf 42333143965709)) (node (lf 26941055131685) (lf 7527172400960118521908) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698586323) (lf 666607517949919240) (lf 14698586323) (lf 14698586323)) (node (lf 3227927) (lf 101165136936982) (lf 3227927) (lf 3227927))) (node (node (lf 14161191059) (lf 1026919677798285336) (lf 14161191059) (lf 14161191059)) (node (lf 1482805) (lf 8486457137089800208438) (lf 1482805) (lf 1482805)) (node (lf 778331) (lf 7674737322161552801800) (lf 778331) (lf 778331)) (node (lf 100064886702104) (lf 936833391197290522) (lf 100064886702104) (lf 100064886702104))) (node (node (lf 18143888236557) (lf 1053968763756265496) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033746499) (lf 128649974693952) (lf 5033746499) (lf 5033746499)) (node (lf 66528037642341) (lf 7453232280287582666764) (lf 66528037642341) (lf 66528037642341)) (node (lf 900814492802809900) (lf 7453250307880231714852) (lf 900814492802809900) (lf 900814492802809900))) (node (node (lf 125906229436579) (lf 819749695953223724) (lf 125906229436579) (lf 125906229436579)) (node (lf 119311039013001) (lf 1035944469373567060) (lf 119311039013001) (lf 119311039013001)) (node (lf 2023603) (lf 747678908983590932) (lf 2023603) (lf 2023603)) (node (lf 1026922978950807610) (lf 891817191233077290) (lf 1026922978950807610) (lf 1026922978950807610))))) (node (node (node (node (lf 1138823) (lf 125353386082368) (lf 972881984928546864) (lf 1138823)) (node (lf 11879637157) (lf 8412634126500250615852) (lf 11879637157) (lf 11879637157)) (node (lf 5369339978) (lf 1117012562409111638) (lf 5369339978) (lf 5369339978)) (node (lf 66528440295513) (lf 891794096388620308) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 253963) (lf 1035953267681312868) (lf 7674755370644922777670) (lf 253963)) (node (lf 3154468903) (lf 9150539922645040398388) (lf 3154468903) (lf 3154468903)) (node (lf 48934106488855) (lf 6051252706886319079432) (lf 48934106488855) (lf 48934106488855)) (node (lf 3162411) (lf 972859989193064470) (lf 3162411) (lf 3162411))) (node (node (lf 117110136348821) (lf 1080966172666970136) (lf 117110136348821) (lf 117110136348821)) (node (lf 105015777091751) (lf 9150639002936354357302) (lf 105015777091751) (lf 105015777091751)) (node (lf 15504023779) (lf 6051198665889813790732) (lf 15504023779) (lf 15504023779)) (node (lf 128651921014808) (lf 855780696961450016) (lf 128651921014808) (lf 128651921014808))) (node (node (lf 6375596059) (lf 819740898383806492) (lf 6375596059) (lf 6375596059)) (node (lf 116561924391106) (lf 954873077937373256) (lf 116561924391106) (lf 116561924391106)) (node (lf 129207784521898) (lf 909831587729326092) (lf 129207784521898) (lf 129207784521898)) (node (lf 900818886352863243) (lf 855777398829170726) (lf 900818886352863243) (lf 900818886352863243)))) (node (node (node (lf 2483200005) (lf 981894678989979720) (lf 108864403341382) (lf 2483200005)) (node (lf 1400875) (lf 8855419034664868462636) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 9150621008329054142554) (lf 6375989319) (lf 6375989319)) (node (lf 3162371) (lf 6051252714582900473878) (lf 3162371) (lf 3162371))) (node (node (lf 3288473613) (lf 1117024658312331376) (lf 972888576495386698) (lf 3288473613)) (node (lf 62126769446957) (lf 8855491096656953032756) (lf 62126769446957) (lf 62126769446957)) (node (lf 5973385241) (lf 855775197792616456) (lf 5973385241) (lf 5973385241)) (node (lf 3162443) (lf 7305658335394219212826) (lf 3162443) (lf 3162443))) (node (node (lf 12215050374) (lf 1053952271081603096) (lf 12215050374) (lf 12215050374)) (node (lf 12416639157) (lf 1116994970223034426) (lf 12416639157) (lf 12416639157)) (node (lf 15369789605) (lf 5903651734897633214476) (lf 15369789605) (lf 15369789605)) (node (lf 85771235622940) (lf 909831589071503392) (lf 85771235622940) (lf 85771235622940))) (node (node (lf 10805805200) (lf 1053928081825726492) (lf 10805805200) (lf 10805805200)) (node (lf 98531217821735768226848774) (lf 9150611991234194735176) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957436268774) (lf 855766402504769556) (lf 131957436268774) (lf 131957436268774)) (node (lf 1080962874132037639) (lf 909831589474156582) (lf 1080962874132037639) (lf 1080962874132037639)))) (node (node (node (lf 13490069641) (lf 1117004866834595916) (lf 111063023288394) (lf 13490069641)) (node (lf 102815948431523) (lf 8412553066105004310580) (lf 102815948431523) (lf 102815948431523)) (node (lf 132505178546321) (lf 7305541231908302716936) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293453) (lf 747680007824130070) (lf 3293453) (lf 3293453))) (node (node (lf 14027071633) (lf 94562295316504) (lf 14027071633) (lf 14027071633)) (node (lf 3557187603) (lf 1116992771199598646) (lf 3557187603) (lf 3557187603)) (node (lf 51683154083914) (lf 909828288926007304) (lf 51683154083914) (lf 51683154083914)) (node (lf 3342703) (lf 891817190159335450) (lf 3342703) (lf 3342703))) (node (node (lf 85232590957989897477251082) (lf 128649974693912) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 855786745484361882) (lf 112155958018112) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1108016365720846534) (lf 7305631306099873546252) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 1080949681536499740) (lf 8781587015776552484896) (lf 1080949681536499740) (lf 1080949681536499740))) (node (node (lf 8338730055520019054755) (lf 8486484144393913319452) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933703852041) (lf 8486484170782192386124) (lf 48933703852041) (lf 48933703852041)) (node (lf 132507191877809) (lf 7305631310497920057364) (lf 132507191877809) (lf 132507191877809)) (node (lf 102258876825611) (lf 8781587019075087368230) (lf 102258876825611) (lf 102258876825611)))) (node (node (node (lf 81000833945388945089052676) (lf 128651921014870) (lf 108864402686022) (lf 81000833945388945089052676)) (node (lf 26391299309604) (lf 8412616116499787612212) (lf 26391299309604) (lf 26391299309604)) (node (lf 14698569875) (lf 6051207670890045292552) (lf 14698569875) (lf 14698569875)) (node (lf 3162395) (lf 972881983183716374) (lf 3162395) (lf 3162395))) (node (node (lf 12013756563) (lf 1116991671687872536) (lf 12013756563) (lf 12013756563)) (node (lf 29140413874196) (lf 981884780365398070) (lf 29140413874196) (lf 29140413874196)) (node (lf 52232909938767) (lf 8781541966586139164680) (lf 52232909938767) (lf 52232909938767)) (node (lf 9328656408) (lf 972862188887408666) (lf 9328656408) (lf 9328656408))) (node (node (lf 17594132414476) (lf 1117021358502264856) (lf 17594132414476) (lf 17594132414476)) (node (lf 1859779) (lf 1053962166686400576) (lf 1859779) (lf 1859779)) (node (lf 13282160193960349040712) (lf 855777397084340236) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 981879286095626284) (lf 7453277329477995986980) (lf 981879286095626284) (lf 981879286095626284))) (node (node (lf 125906229502117) (lf 9150404810258172526636) (lf 125906229502117) (lf 125906229502117)) (node (lf 58829979623499) (lf 8486484175180238897236) (lf 58829979623499) (lf 58829979623499)) (node (lf 135255098540210) (lf 7453277320681902964756) (lf 135255098540210) (lf 135255098540210)) (node (lf 1053944576715079738) (lf 104465013997610) (lf 1053944576715079738) (lf 1053944576715079738)))))) (node (node (node (node (node (lf 155653) (lf 109960223064128) (lf 8781541985277836836906) (lf 155653)) (node (lf 10847144907794593103878) (lf 954857684640202796) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410282221763) (lf 9150611997831264501844) (lf 120410282221763) (lf 120410282221763)) (node (lf 8121147447) (lf 936849887495585812) (lf 8121147447) (lf 8121147447))) (node (node (lf 112711552868493) (lf 136348770959446) (lf 111063425941578) (lf 112711552868493)) (node (lf 95119232770189) (lf 918833285802065972) (lf 95119232770189) (lf 95119232770189)) (node (lf 48384216547348) (lf 7453160220494521352200) (lf 48384216547348) (lf 48384216547348)) (node (lf 3326235) (lf 7969885235038023893014) (lf 3326235) (lf 3326235))) (node (node (lf 29139004497941) (lf 954863182198259736) (lf 29139004497941) (lf 29139004497941)) (node (lf 101167217918100) (lf 1116992771199778870) (lf 101167217918100) (lf 101167217918100)) (node (lf 5973352481) (lf 8781559980984648679432) (lf 5973352481) (lf 5973352481)) (node (lf 116557561364504) (lf 7969732118148251156512) (lf 116557561364504) (lf 116557561364504))) (node (node (lf 86322065875085) (lf 7822194192156302082076) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235375299) (lf 1117018059967332416) (lf 15235375299) (lf 15235375299)) (node (lf 60480320979018) (lf 765688909446594572) (lf 60480320979018) (lf 60480320979018)) (node (lf 1080958476085460999) (lf 909831589339938852) (lf 1080958476085460999) (lf 1080958476085460999)))) (node (node (node (lf 1335435) (lf 128649974513675) (lf 7969885249331675054128) (lf 1335435)) (node (lf 12416508041) (lf 954857684774584364) (lf 12416508041) (lf 12416508041)) (node (lf 114912724082829) (lf 1053968763756265558) (lf 114912724082829) (lf 114912724082829)) (node (lf 16712130777) (lf 7969930269934786052116) (lf 16712130777) (lf 16712130777))) (node (node (lf 647215) (lf 1053968765970890854) (lf 936857580453101638) (lf 647215)) (node (lf 12819243183) (lf 1080962874132316212) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 7453205256490795139080) (lf 1777753) (lf 1777753)) (node (lf 3178801) (lf 6272613645666841002010) (lf 3178801) (lf 3178801))) (node (node (lf 116560313417877) (lf 125351036977176) (lf 116560313417877) (lf 116560313417877)) (node (lf 100617327796375) (lf 1116994970222854202) (lf 100617327796375) (lf 100617327796375)) (node (lf 15504007363) (lf 855765302456254476) (lf 15504007363) (lf 15504007363)) (node (lf 136348502523928) (lf 792721502327144480) (lf 136348502523928) (lf 136348502523928))) (node (node (lf 35736342732825) (lf 8855256896282189807644) (lf 35736342732825) (lf 35736342732825)) (node (lf 1630279) (lf 981894675970048072) (lf 1630279) (lf 1630279)) (node (lf 62129856897103) (lf 7969885229540465754124) (lf 62129856897103) (lf 62129856897103)) (node (lf 954862086377865268) (lf 7453277330577507614758) (lf 954862086377865268) (lf 954862086377865268)))) (node (node (node (lf 581639) (lf 1117002667811340360) (lf 12752191592) (lf 581639)) (node (lf 58827831877675) (lf 9150638997438796218412) (lf 58827831877675) (lf 58827831877675)) (node (lf 5436465225) (lf 9150621013826612281444) (lf 5436465225) (lf 5436465225)) (node (lf 3293443) (lf 7453205264187376533526) (lf 3293443) (lf 3293443))) (node (node (lf 3288604689) (lf 900805692213133336) (lf 972891875701358672) (lf 3288604689)) (node (lf 11879702701) (lf 8855274924974350483510) (lf 11879702701) (lf 11879702701)) (node (lf 66526426767385) (lf 747672311913824264) (lf 66526426767385) (lf 66526426767385)) (node (lf 3342667) (lf 7674611231267590848538) (lf 3342667) (lf 3342667))) (node (node (lf 48930482233367) (lf 1026932871938015256) (lf 48930482233367) (lf 48930482233367)) (node (lf 1531963) (lf 8855473085556978401338) (lf 1531963) (lf 1531963)) (node (lf 61029942616103) (lf 855768600991186956) (lf 61029942616103) (lf 61029942616103)) (node (lf 954848891969896476) (lf 7453376406470775062560) (lf 954848891969896476) (lf 954848891969896476))) (node (node (lf 2886000675) (lf 9150503880653881835548) (lf 2886000675) (lf 2886000675)) (node (lf 1035937878814244998) (lf 9150639012831959007304) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1974385) (lf 5903651739295679725588) (lf 1974385) (lf 1974385)) (node (lf 837769590141796363) (lf 7453376409769309945894) (lf 837769590141796363) (lf 837769590141796363)))) (node (node (node (lf 352267) (lf 1080980467862077524) (lf 1071971072872398928) (lf 352267)) (node (lf 129205167022243) (lf 954862082686713908) (lf 129205167022243) (lf 129205167022243)) (node (lf 131955422724240) (lf 5903624711100845686792) (lf 131955422724240) (lf 131955422724240)) (node (lf 3293455) (lf 8781442895090918227990) (lf 3293455) (lf 3293455))) (node (node (lf 1812111379) (lf 981879282806915096) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 918834385313693750) (lf 12148170899) (lf 12148170899)) (node (lf 14698561738) (lf 891817188951375880) (lf 14698561738) (lf 14698561738)) (node (lf 85770966892568) (lf 1071961175254482970) (lf 85770966892568) (lf 85770966892568))) (node (node (lf 120409073868947) (lf 1053962166686400536) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819284142) (lf 1026937269984591936) (lf 12819284142) (lf 12819284142)) (node (lf 9076870067985174806694) (lf 855774098549407756) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 810742494416699399) (lf 1071944679627145248) (lf 810742494416699399) (lf 810742494416699399))) (node (node (lf 10773132750418740527108) (lf 6715425585324827770924) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 13490512009) (lf 8855473095452583051340) (lf 13490512009) (lf 13490512009)) (node (lf 974899) (lf 8781370836397368541204) (lf 974899) (lf 974899)) (node (lf 954865381221548043) (lf 7305703380186586021930) (lf 954865381221548043) (lf 954865381221548043))))) (node (node (node (node (lf 155659) (lf 116557292929088) (lf 909820590197129258) (lf 155659)) (node (lf 12282290339) (lf 1080958476085624876) (lf 12282290339) (lf 12282290339)) (node (lf 981896882577490058) (lf 8855491114249139077204) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986798647) (lf 909831588266197012) (lf 7986798647) (lf 7986798647))) (node (node (lf 918828891648401546) (lf 1035947770391609434) (lf 1071971073275052112) (lf 918828891648401546)) (node (lf 96768634470540) (lf 9150503893848021368884) (lf 96768634470540) (lf 96768634470540)) (node (lf 14564368595) (lf 675614717875765256) (lf 14564368595) (lf 14564368595)) (node (lf 3227941) (lf 7969903249436533407766) (lf 3227941) (lf 3227941))) (node (node (lf 46731190509573) (lf 1053942375476805656) (lf 46731190509573) (lf 46731190509573)) (node (lf 30239992635415) (lf 8486529194683838267446) (lf 30239992635415) (lf 30239992635415)) (node (lf 51682952740896) (lf 972852292611670024) (lf 51682952740896) (lf 51682952740896)) (node (lf 119856096296984) (lf 7453232291282698944544) (lf 119856096296984) (lf 119856096296984))) (node (node (lf 87971467575436) (lf 810733699129049116) (lf 87971467575436) (lf 87971467575436)) (node (lf 14295867587) (lf 1117024657037197376) (lf 14295867587) (lf 14295867587)) (node (lf 131407411962059) (lf 7969786150348663422988) (lf 131407411962059) (lf 131407411962059)) (node (lf 819754097556504628) (lf 7969885242734605287460) (lf 819754097556504628) (lf 819754097556504628)))) (node (node (node (lf 1597603) (lf 136348502523968) (lf 909823888732012592) (lf 1597603)) (node (lf 12416589961) (lf 981879282807259180) (lf 12416589961) (lf 12416589961)) (node (lf 5436465227) (lf 1117021358502264918) (lf 5436465227) (lf 5436465227)) (node (lf 136905708208312) (lf 972858889681436692) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1433745) (lf 1117019160485757030) (lf 972886378143219782) (lf 1433745)) (node (lf 16040452267) (lf 9150566944242804670516) (lf 16040452267) (lf 16040452267)) (node (lf 48934106603545) (lf 720650714149552136) (lf 48934106603545) (lf 48934106603545)) (node (lf 3350935) (lf 7453205266386399789082) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 136347495432216) (lf 47832447000599) (lf 47832447000599)) (node (lf 135801968320663) (lf 8633977048683239768122) (lf 135801968320663) (lf 135801968320663)) (node (lf 8634112179769926238370) (lf 7969660049559096819724) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 774704907143184412) (lf 909828290536620064) (lf 774704907143184412) (lf 774704907143184412))) (node (node (lf 2214797329) (lf 8412553052910864777244) (lf 2214797329) (lf 2214797329)) (node (lf 56630687899719) (lf 1080973869248593992) (lf 56630687899719) (lf 56630687899719)) (node (lf 7449927759) (lf 7969903243938975268876) (lf 7449927759) (lf 7449927759)) (node (lf 981883684142137396) (lf 909828290939273254) (lf 981883684142137396) (lf 981883684142137396)))) (node (node (node (lf 1630343) (lf 1026932874555457612) (lf 972886383511928902) (lf 1630343)) (node (lf 90068884478223274941366282) (lf 7822239241346715402292) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 62127843418185) (lf 8855491124144743727206) (lf 62127843418185) (lf 62127843418185)) (node (lf 3227913) (lf 8781370837496880168982) (lf 3227913) (lf 3227913))) (node (node (lf 10805715085) (lf 1035913683047514136) (lf 118754235891800) (lf 10805715085)) (node (lf 16174686381) (lf 954863182198341686) (lf 16174686381) (lf 16174686381)) (node (lf 16644776148) (lf 7453250292487068925960) (lf 16644776148) (lf 16644776148)) (node (lf 3211625) (lf 7453277323980437848090) (lf 3211625) (lf 3211625))) (node (node (lf 48929945329673) (lf 981901273039798296) (lf 48929945329673) (lf 48929945329673)) (node (lf 3959767066) (lf 918844280247222336) (lf 3959767066) (lf 3959767066)) (node (lf 131407143526599) (lf 7969687071156861091852) (lf 131407143526599) (lf 131407143526599)) (node (lf 981870490002604060) (lf 7674755349754201849888) (lf 981870490002604060) (lf 981870490002604060))) (node (node (lf 12013838499) (lf 8634031075386093895708) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852103) (lf 9150539935839179931724) (lf 48933703852103) (lf 48933703852103)) (node (lf 62129454063665) (lf 7305604288900155785236) (lf 62129454063665) (lf 62129454063665)) (node (lf 954863185889493046) (lf 891803992664358950) (lf 954863185889493046) (lf 954863185889493046)))) (node (node (node (lf 1400971) (lf 119852807929867) (lf 12348883038) (lf 1400971)) (node (lf 8633913990596238000266) (lf 1035926877187342388) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5704933443) (lf 7453151213295266594824) (lf 5704933443) (lf 5704933443)) (node (lf 3227925) (lf 936849887629803542) (lf 3227925) (lf 3227925))) (node (node (lf 10134659219) (lf 1116987273641295896) (lf 10134659219) (lf 10134659219)) (node (lf 12550824099) (lf 9150503894947532996662) (lf 12550824099) (lf 12550824099)) (node (lf 120410617757850) (lf 104462732296200) (lf 120410617757850) (lf 120410617757850)) (node (lf 98965106622488) (lf 8781541976481743814682) (lf 98965106622488) (lf 98965106622488))) (node (node (lf 981886983751221386) (lf 1053967664244621336) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4362469408) (lf 119852807929920) (lf 4362469408) (lf 4362469408)) (node (lf 66528037642343) (lf 828753600296828940) (lf 66528037642343) (lf 66528037642343)) (node (lf 837764092583575563) (lf 7453232293481722200100) (lf 837764092583575563) (lf 837764092583575563))) (node (node (lf 15369281699) (lf 9150395803058917769260) (lf 15369281699) (lf 15369281699)) (node (lf 14564335817) (lf 9150666036628746534988) (lf 14564335817) (lf 14564335817)) (node (lf 64877763379250) (lf 855775198597922836) (lf 64877763379250) (lf 64877763379250)) (node (lf 981886979388424203) (lf 891813892698193962) (lf 981886979388424203) (lf 981886979388424203))))) (node (node (node (node (lf 548883) (lf 9328836672) (lf 972878686393663536) (lf 548883)) (node (lf 15503646887) (lf 9150485875051465343020) (lf 15503646887) (lf 15503646887)) (node (lf 1053962173196812426) (lf 1035947767908483158) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577781943) (lf 7453376399873705295892) (lf 16577781943) (lf 16577781943))) (node (node (lf 253969) (lf 1080983766665396314) (lf 12751536222) (lf 253969)) (node (lf 3288719403) (lf 8486457135990288580660) (lf 3288719403) (lf 3288719403)) (node (lf 118761551708308) (lf 7305604282303086018568) (lf 118761551708308) (lf 118761551708308)) (node (lf 3260711) (lf 7969930271034297679894) (lf 3260711) (lf 3260711))) (node (node (lf 99516339626131) (lf 1026922976333217816) (lf 99516339626131) (lf 99516339626131)) (node (lf 531454995955236886) (lf 8855473083357955145782) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 7181475939) (lf 5534689831825006821388) (lf 7181475939) (lf 7181475939)) (node (lf 126452897726488) (lf 7305676353091263610912) (lf 126452897726488) (lf 126452897726488))) (node (node (lf 2214846487) (lf 8412526031313100505116) (lf 2214846487) (lf 2214846487)) (node (lf 15369609417) (lf 8633995070778330677320) (lf 15369609417) (lf 15369609417)) (node (lf 130857656139978) (lf 972878683977744396) (lf 130857656139978) (lf 130857656139978)) (node (lf 98965375156276) (lf 909817291662245924) (lf 98965375156276) (lf 98965375156276)))) (node (node (node (lf 2483101701) (lf 954873081225707592) (lf 972874283515314224) (lf 2483101701)) (node (lf 101166211170440) (lf 1116987273641639980) (lf 101166211170440) (lf 101166211170440)) (node (lf 5302214727) (lf 9150612001129799385178) (lf 5302214727) (lf 5302214727)) (node (lf 901214) (lf 1071938082557460500) (lf 901214) (lf 901214))) (node (node (lf 1187857) (lf 1080992562758418538) (lf 936859779476357194) (lf 1187857)) (node (lf 8781505959783715651750) (lf 9150611980239078457396) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426882073) (lf 7969732104954111623176) (lf 66526426882073) (lf 66526426882073)) (node (lf 3260743) (lf 7453223280784909303834) (lf 3260743) (lf 3260743))) (node (node (lf 100065692762246) (lf 981894675969933336) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076626847213796245654) (lf 9150539925943575281722) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 57181383442468) (lf 7305586270103599759372) (lf 57181383442468) (lf 57181383442468)) (node (lf 837755296490422283) (lf 101165808025632) (lf 837755296490422283) (lf 837755296490422283))) (node (node (lf 10805805200) (lf 85767678853148) (lf 10805805200) (lf 10805805200)) (node (lf 56630687948871) (lf 9150566955237920948296) (lf 56630687948871) (lf 56630687948871)) (node (lf 132507192090799) (lf 5682272796012252938260) (lf 132507192090799) (lf 132507192090799)) (node (lf 1035926879670681652) (lf 101166210678822) (lf 1035926879670681652) (lf 1035926879670681652)))) (node (node (node (lf 9740205138888510980100) (lf 1053954472319729740) (lf 936859785516154954) (lf 9740205138888510980100)) (node (lf 96218878664867) (lf 8633895980591412068404) (lf 96218878664867) (lf 96218878664867)) (node (lf 132505178579145) (lf 5460866824533992112136) (lf 132505178579145) (lf 132505178579145)) (node (lf 3178765) (lf 855775198732140566) (lf 3178765) (lf 3178765))) (node (node (lf 11879456905) (lf 810742494416699416) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 1035927976698970166) (lf 1466419) (lf 1466419)) (node (lf 1794139) (lf 7969786148149640167432) (lf 1794139) (lf 1794139)) (node (lf 3244399) (lf 909828290133966874) (lf 3244399) (lf 3244399))) (node (node (lf 50031738740763) (lf 119852807929880) (lf 50031738740763) (lf 50031738740763)) (node (lf 104466155454618) (lf 1035937872303685696) (lf 104466155454618) (lf 104466155454618)) (node (lf 135805726941351) (lf 6272613637970259607564) (lf 135805726941351) (lf 135805726941351)) (node (lf 1035913685531148316) (lf 8781559994178788212768) (lf 1035913685531148316) (lf 1035913685531148316))) (node (node (lf 15235080355) (lf 1035913683047989276) (lf 15235080355) (lf 15235080355)) (node (lf 48933166964745) (lf 1053954470104973388) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129386946608) (lf 6272613642368306118676) (lf 62129386946608) (lf 62129386946608)) (node (lf 1035927978913873974) (lf 909818391173873702) (lf 1035927978913873974) (lf 1035927978913873974)))) (node (node (node (lf 42333143932933) (lf 126452897726550) (lf 936857586895552582) (lf 42333143932933)) (node (lf 26941055131661) (lf 7822320306140008218676) (lf 26941055131661) (lf 26941055131661)) (node (lf 14295916739) (lf 666607518621007880) (lf 14295916739) (lf 14295916739)) (node (lf 3277079) (lf 1071957876451164182) (lf 3277079) (lf 3277079))) (node (node (lf 10403111059) (lf 1035926877187244056) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 8634031089679745056822) (lf 29140480991253) (lf 29140480991253)) (node (lf 778327) (lf 7969885227341442498568) (lf 778327) (lf 778327)) (node (lf 102258473893899) (lf 936833391868379162) (lf 102258473893899) (lf 102258473893899))) (node (node (lf 15944730714125) (lf 1080990361923141656) (lf 15944730714125) (lf 15944730714125)) (node (lf 1630403) (lf 131948912230464) (lf 1630403) (lf 1630403)) (node (lf 62129454227529) (lf 747674510937079820) (lf 62129454227529) (lf 62129454227529)) (node (lf 918828887084204043) (lf 7969759141945038684196) (lf 918828887084204043) (lf 918828887084204043))) (node (node (lf 12148121765) (lf 8043600165833586163756) (lf 12148121765) (lf 12148121765)) (node (lf 972891882211819656) (lf 1053958868151484500) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1859795) (lf 855777397621211156) (lf 1859795) (lf 1859795)) (node (lf 1035930175722176523) (lf 909831589742592042) (lf 1035930175722176523) (lf 1035930175722176523))))) (node (node (node (node (lf 1204359) (lf 125353654517824) (lf 104465416568880) (lf 1204359)) (node (lf 12416508069) (lf 8486421102795223040044) (lf 12416508069) (lf 12416508069)) (node (lf 43985633099788) (lf 1035953265466703958) (lf 43985633099788) (lf 43985633099788)) (node (lf 66528373178456) (lf 891794097059708948) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 385035) (lf 1053967666459263076) (lf 7969903275824812474438) (lf 385035)) (node (lf 7449468971) (lf 981883680853770292) (lf 7449468971) (lf 7449468971)) (node (lf 52232641470487) (lf 6125039683181291503624) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195179) (lf 972859989864153110) (lf 3195179) (lf 3195179))) (node (node (lf 98966516703378) (lf 1116994970222805016) (lf 98966516703378) (lf 98966516703378)) (node (lf 105015777091735) (lf 9150666024534118629430) (lf 105015777091735) (lf 105015777091735)) (node (lf 15772459235) (lf 6124985642184786214924) (lf 15772459235) (lf 15772459235)) (node (lf 128652189450264) (lf 7305703374689027883040) (lf 128652189450264) (lf 128652189450264))) (node (node (lf 6375596055) (lf 7822239228152575868956) (lf 6375596055) (lf 6375596055)) (node (lf 125358017413314) (lf 8043735289215570313288) (lf 125358017413314) (lf 125358017413314)) (node (lf 1957999) (lf 104463000731660) (lf 1957999) (lf 1957999)) (node (lf 900818890849321012) (lf 7305676356389798494246) (lf 900818890849321012) (lf 900818890849321012)))) (node (node (node (lf 1105927) (lf 981894679258415176) (lf 111063426596938) (lf 1105927)) (node (lf 32438747504683) (lf 8855464070661142249516) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449731143) (lf 8855491117547673960538) (lf 7449731143) (lf 7449731143)) (node (lf 3187075) (lf 6125039690877872898070) (lf 3187075) (lf 3187075))) (node (node (lf 5435957261) (lf 774704900767711256) (lf 972888577166475338) (lf 5435957261)) (node (lf 62126769446929) (lf 9150639001836842729524) (lf 62126769446929) (lf 62126769446929)) (node (lf 66526426865689) (lf 7305658325498614562824) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195211) (lf 7453232287984164061210) (lf 3195211) (lf 3195211))) (node (node (lf 18143619768341) (lf 1080973869248479256) (lf 18143619768341) (lf 18143619768341)) (node (lf 136901614297269) (lf 8486529196882861523002) (lf 136901614297269) (lf 136901614297269)) (node (lf 15369781412) (lf 6125012663782550487052) (lf 15369781412) (lf 15369781412)) (node (lf 900805696441352220) (lf 936853186835775520) (lf 900805696441352220) (lf 900805696441352220))) (node (node (lf 1319056) (lf 1080949679992602652) (lf 1319056) (lf 1319056)) (node (lf 98531217821735768159698950) (lf 8634112164368642523208) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1080995317913796782) (lf 7453160227091591118868) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 1080962874132037643) (lf 972881984257458214) (lf 1080962874132037643) (lf 1080962874132037643)))) (node (node (node (lf 109960827576454) (lf 116557561380948) (lf 1071967774337515594) (lf 109960827576454)) (node (lf 129204227498147) (lf 8633913994989921583156) (lf 129204227498147) (lf 129204227498147)) (node (lf 131955422757064) (lf 7453115184498247565320) (lf 131955422757064) (lf 131955422757064)) (node (lf 3162383) (lf 747680008495218710) (lf 3162383) (lf 3162383))) (node (node (lf 14027202705) (lf 900814488306286616) (lf 14027202705) (lf 14027202705)) (node (lf 3959873587) (lf 900819986804178998) (lf 3959873587) (lf 3959873587)) (node (lf 51683154083866) (lf 936849886690279432) (lf 51683154083866) (lf 51683154083866)) (node (lf 3252619) (lf 909831588668850202) (lf 3252619) (lf 3252619))) (node (node (lf 85232590957989897410068490) (lf 131948912230424) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 1080976068271767616) (lf 105015911309487) (lf 105015911309487)) (node (lf 1108016365720846502) (lf 7453205258689818394636) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1080949679992307723) (lf 972865486751203360) (lf 1080949679992307723) (lf 1080949679992307723))) (node (node (lf 1351717) (lf 8855419025868775440412) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 8634058123372137234508) (lf 57729796874249) (lf 57729796874249)) (node (lf 16174948529) (lf 7453205263087864905748) (lf 16174948529) (lf 16174948529)) (node (lf 102263910039610) (lf 972868785957175334) (lf 102263910039610) (lf 102263910039610)))) (node (node (node (lf 81000834017446539126980612) (lf 131950455947350) (lf 1071965575716913222) (lf 81000834017446539126980612)) (node (lf 26391299309580) (lf 8633977045384704884788) (lf 26391299309580) (lf 26391299309580)) (node (lf 981901281160872082) (lf 6124994647185017716744) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3195163) (lf 104463671738390) (lf 3195163) (lf 3195163))) (node (node (lf 14161240211) (lf 837769590141796376) (lf 14161240211) (lf 14161240211)) (node (lf 3557064724) (lf 1026920777310191670) (lf 3557064724) (lf 3557064724)) (node (lf 6376087639) (lf 7674755336560062316552) (lf 6376087639) (lf 6376087639)) (node (lf 109960223064088) (lf 1071941381092261914) (lf 109960223064088) (lf 109960223064088))) (node (node (lf 15944663597068) (lf 1117024657037197336) (lf 15944663597068) (lf 15944663597068)) (node (lf 13624729795) (lf 1080983764853276736) (lf 13624729795) (lf 13624729795)) (node (lf 13282196222757368004680) (lf 7305676342096147333132) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 1026915279751708683) (lf 7969786163542802956324) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 1026919682631049378) (lf 837764092986343468) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 99739700883462732043010058) (lf 8634058127770183745620) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023543) (lf 7674638249566820237332) (lf 2023543) (lf 2023543)) (node (lf 1080966172666970119) (lf 1071961176328224810) (lf 1080966172666970119) (lf 1080966172666970119)))))) (node (node (node (node (node (lf 286725) (lf 109960491499584) (lf 7674755355251759988778) (lf 286725)) (node (lf 10847144912192639614982) (lf 94563771875372) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 129206375243971) (lf 8634112170965712289876) (lf 129206375243971) (lf 129206375243971)) (node (lf 974951) (lf 972878684514615316) (lf 974951) (lf 974951))) (node (node (lf 112711552966797) (lf 1026940570868416602) (lf 1071967774740168778) (lf 112711552966797)) (node (lf 97318390243469) (lf 8043699249423435006004) (lf 97318390243469) (lf 97318390243469)) (node (lf 48384216547348) (lf 7674521149379438624776) (lf 48384216547348) (lf 48384216547348)) (node (lf 3178785) (lf 891795195900248086) (lf 3178785) (lf 3178785))) (node (node (lf 46731190542357) (lf 100061329932312) (lf 46731190542357) (lf 46731190542357)) (node (lf 99517749035156) (lf 8486484158687564480566) (lf 99517749035156) (lf 99517749035156)) (node (lf 6308954192) (lf 7969930263337716285448) (lf 6308954192) (lf 6308954192)) (node (lf 9060401176) (lf 828753601639006240) (lf 9060401176) (lf 9060401176))) (node (node (lf 88521223348365) (lf 8855211860285916020764) (lf 88521223348365) (lf 88521223348365)) (node (lf 13758963907) (lf 1080990361923141696) (lf 13758963907) (lf 13758963907)) (node (lf 60480320978986) (lf 855780695619272716) (lf 60480320978986) (lf 60480320978986)) (node (lf 1080958476085461003) (lf 104464611344420) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 1597579) (lf 128652189450304) (lf 8781541988576371720240) (lf 1597579)) (node (lf 12416589989) (lf 8043735273822407524396) (lf 12416589989) (lf 12416589989)) (node (lf 13758980237) (lf 1080990361923141718) (lf 13758980237) (lf 13758980237)) (node (lf 16712130745) (lf 936830092662407188) (lf 16712130745) (lf 16712130745))) (node (node (lf 81605370723245044590002182) (lf 1080990363466727526) (lf 936857581124190278) (lf 81605370723245044590002182)) (node (lf 16040468655) (lf 1116991671688151092) (lf 16040468655) (lf 16040468655)) (node (lf 5973401685) (lf 7674566185375712411656) (lf 5973401685) (lf 5973401685)) (node (lf 3211569) (lf 828750302701420570) (lf 3211569) (lf 3211569))) (node (node (lf 1237015) (lf 126450682822680) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 7822320309438543102010) (lf 105015642742935) (lf 105015642742935)) (node (lf 15504007331) (lf 7305577262904345001996) (lf 15504007331) (lf 15504007331)) (node (lf 136347495104523) (lf 8781442900588476366880) (lf 136347495104523) (lf 136347495104523))) (node (node (lf 2214830105) (lf 9150404801462079504412) (lf 2214830105) (lf 2214830105)) (node (lf 43435608825923) (lf 1026930672914841672) (lf 43435608825923) (lf 43435608825923)) (node (lf 7449960551) (lf 891789699013197836) (lf 7449960551) (lf 7449960551)) (node (lf 98965106901044) (lf 8781442903887011250214) (lf 98965106901044) (lf 98965106901044)))) (node (node (node (lf 1122439) (lf 981896878013235276) (lf 130854635896942) (lf 1122439)) (node (lf 58827831894059) (lf 9150666019036560490540) (lf 58827831894059) (lf 58827831894059)) (node (lf 62127843434569) (lf 8855491123045232099428) (lf 62127843434569) (lf 62127843434569)) (node (lf 3318163) (lf 7969714098252183502870) (lf 3318163) (lf 3318163))) (node (node (lf 5436088337) (lf 85767678558232) (lf 8781623070961850581072) (lf 5436088337)) (node (lf 132503030849709) (lf 9150422830154240180278) (lf 132503030849709) (lf 132503030849709)) (node (lf 136903762026697) (lf 8781397851398063046664) (lf 136903762026697) (lf 136903762026697)) (node (lf 3178833) (lf 7969759136447480545306) (lf 3178833) (lf 3178833))) (node (node (lf 48929945346057) (lf 1080976068271767576) (lf 48929945346057) (lf 48929945346057)) (node (lf 32439015923739) (lf 9150620990736868098106) (lf 32439015923739) (lf 32439015923739)) (node (lf 65427989127239) (lf 7305604284502109274124) (lf 65427989127239) (lf 65427989127239)) (node (lf 954848892238331932) (lf 7674737335355692335136) (lf 954848892238331932) (lf 954848892238331932))) (node (node (lf 6644129827) (lf 954848888681562140) (lf 6644129827) (lf 6644129827)) (node (lf 126457260597382) (lf 9150666034429723279432) (lf 126457260597382) (lf 126457260597382)) (node (lf 62129856913489) (lf 6272586620770541846548) (lf 62129856913489) (lf 62129856913489)) (node (lf 100064618348598) (lf 7674737338654227218470) (lf 100064618348598) (lf 100064618348598)))) (node (node (node (lf 614411) (lf 1080980466318344203) (lf 118759604600920) (lf 614411)) (node (lf 6862972516324592599178) (lf 98961818386484) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1728595) (lf 6124985639985762959368) (lf 1728595) (lf 1728595)) (node (lf 3326223) (lf 104465953898518) (lf 3326223) (lf 3326223))) (node (node (lf 5570207763) (lf 1026915279751708696) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 8043699250522946633782) (lf 12550856883) (lf 12550856883)) (node (lf 14698561690) (lf 909831587460890632) (lf 14698561690) (lf 14698561690)) (node (lf 85771235328024) (lf 7453376403172240179226) (lf 85771235328024) (lf 85771235328024))) (node (node (lf 837755303000948874) (lf 1080983764853276696) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 105015844192430) (lf 1035944469373550656) (lf 105015844192430) (lf 105015844192430)) (node (lf 62129454243941) (lf 7453223273088327909388) (lf 62129454243941) (lf 62129454243941)) (node (lf 810742499986800684) (lf 1071944679627227168) (lf 810742499986800684) (lf 810742499986800684))) (node (node (lf 10773348923200854310916) (lf 7822230229749414133804) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119311039013063) (lf 9150621000632472748108) (lf 119311039013063) (lf 119311039013063)) (node (lf 811091) (lf 7453223277486374420500) (lf 811091) (lf 811091)) (node (lf 954865384912748602) (lf 7453277332776530870314) (lf 954865384912748602) (lf 954865384912748602))))) (node (node (node (node (lf 286731) (lf 116557561364544) (lf 8781559999676346351658) (lf 286731)) (node (lf 15503515811) (lf 1116987273641459756) (lf 15503515811) (lf 15503515811)) (node (lf 1053954476615417994) (lf 9150639019429028773972) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 7986667575) (lf 936853186030469140) (lf 7986667575) (lf 7986667575))) (node (node (lf 7527046286980976582794) (lf 1053962168632688730) (lf 118760007254104) (lf 7527046286980976582794)) (node (lf 95119165653132) (lf 954862082821095476) (lf 95119165653132) (lf 95119165653132)) (node (lf 119311307530389) (lf 8781325793804024987656) (lf 119311307530389) (lf 119311307530389)) (node (lf 3162407) (lf 909809594409762838) (lf 3162407) (lf 3162407))) (node (node (lf 46732801187861) (lf 1080963973643681816) (lf 46732801187861) (lf 46732801187861)) (node (lf 30239925518358) (lf 8855464076158700388406) (lf 30239925518358) (lf 30239925518358)) (node (lf 5906235424) (lf 972852293282758664) (lf 5906235424) (lf 5906235424)) (node (lf 125353386082328) (lf 7969741125347505913888) (lf 125353386082328) (lf 125353386082328))) (node (node (lf 86321998758028) (lf 7379508363183486566428) (lf 86321998758028) (lf 86321998758028)) (node (lf 15369609411) (lf 7822338331533634011208) (lf 15369609411) (lf 15369609411)) (node (lf 131407411962027) (lf 8781442889593360089100) (lf 131407411962027) (lf 131407411962027)) (node (lf 837768496066019380) (lf 891802893152731172) (lf 837768496066019380) (lf 837768496066019380)))) (node (node (node (lf 873787397950750854) (lf 136347495432203) (lf 8781560002974881234992) (lf 873787397950750854)) (node (lf 828759099600830600) (lf 1035922479141011500) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 5436465223) (lf 1117024657037197398) (lf 5436465223) (lf 5436465223)) (node (lf 7919747166) (lf 972858890352525332) (lf 7919747166) (lf 7919747166))) (node (node (lf 1433739) (lf 1117019159478976523) (lf 108858631241798) (lf 1433739)) (node (lf 12819226791) (lf 8486529193584326639668) (lf 12819226791) (lf 12819226791)) (node (lf 5973401673) (lf 8781370829800298774536) (lf 5973401673) (lf 5973401673)) (node (lf 3162439) (lf 7674566195271317061658) (lf 3162439) (lf 3162439))) (node (node (lf 84022336846697872777953286) (lf 918844280247222296) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7010591510958326464662) (lf 954865381355978810) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1876069) (lf 666609716973174796) (lf 1876069) (lf 1876069)) (node (lf 810733703893778460) (lf 936849888300892192) (lf 810733703893778460) (lf 810733703893778460))) (node (node (lf 4362346521) (lf 8633913981795782049820) (lf 4362346521) (lf 4362346521)) (node (lf 47834057990211) (lf 1117002666804428872) (lf 47834057990211) (lf 47834057990211)) (node (lf 7449927727) (lf 909804097522712588) (lf 7449927727) (lf 7449927727)) (node (lf 1026919680147488820) (lf 936849888703545382) (lf 1026919680147488820) (lf 1026919680147488820)))) (node (node (node (lf 1122313) (lf 1035940071326973963) (lf 108863999950918) (lf 1122313)) (node (lf 90068884532267570048622602) (lf 819754093999734836) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 7583965261) (lf 9150639029324633423974) (lf 7583965261) (lf 7583965261)) (node (lf 3260681) (lf 7453223278585886048278) (lf 3260681) (lf 3260681))) (node (node (lf 11879456909) (lf 1053928081825431576) (lf 1071975465952723032) (lf 11879456909)) (node (lf 132503030833297) (lf 100061330014262) (lf 132503030833297) (lf 132503030833297)) (node (lf 136354006204616) (lf 8781415865796572561416) (lf 136354006204616) (lf 136354006204616)) (node (lf 3228009) (lf 7674638252865355120666) (lf 3228009) (lf 3228009))) (node (node (lf 48930482233353) (lf 1026937269984591896) (lf 48930482233353) (lf 48930482233353)) (node (lf 32438948806682) (lf 954873077803057216) (lf 32438948806682) (lf 32438948806682)) (node (lf 131407143526567) (lf 693631314737446924) (lf 131407143526567) (lf 131407143526567)) (node (lf 1026906486276390940) (lf 7969903254934091546656) (lf 1026906486276390940) (lf 1026906486276390940))) (node (node (lf 15235063971) (lf 8855392004271011168284) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874311) (lf 981896874993303628) (lf 57729796874311) (lf 57729796874311)) (node (lf 62129789796432) (lf 7453178241490100633620) (lf 62129789796432) (lf 62129789796432)) (node (lf 100064618528822) (lf 8781541983078813581350) (lf 100064618528822) (lf 100064618528822)))) (node (node (node (lf 1663115) (lf 119856096297046) (lf 130854232637534) (lf 1663115)) (node (lf 8633913991695749628042) (lf 1080962874132135988) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6107619411) (lf 7674512142180183867400) (lf 6107619411) (lf 6107619411)) (node (lf 3162391) (lf 972878684648833046) (lf 3162391) (lf 3162391))) (node (node (lf 10403094675) (lf 900818886352863256) (lf 10403094675) (lf 10403094675)) (node (lf 12550824083) (lf 954863182332723254) (lf 12550824083) (lf 12550824083)) (node (lf 6376087639) (lf 1071961174046523400) (lf 6376087639) (lf 6376087639)) (node (lf 98965375057944) (lf 7674755346455666966554) (lf 98965375057944) (lf 98965375057944))) (node (node (lf 1286173) (lf 1080989262411497496) (lf 1286173) (lf 1286173)) (node (lf 4362469408) (lf 125351037157440) (lf 4362469408) (lf 4362469408)) (node (lf 62129454243913) (lf 855775198061051916) (lf 62129454243913) (lf 62129454243913)) (node (lf 837764098019508268) (lf 828755800930730020) (lf 837764098019508268) (lf 837764098019508268))) (node (node (lf 99517413499043) (lf 819749694476828716) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399305) (lf 981901273039814740) (lf 14027399305) (lf 14027399305)) (node (lf 2023651) (lf 7453232284685629177876) (lf 2023651) (lf 2023651)) (node (lf 981886982677020730) (lf 909828291207708714) (lf 981886982677020730) (lf 981886982677020730))))) (node (node (node (node (lf 548899) (lf 119852807749643) (lf 891817191635730480) (lf 548899)) (node (lf 127005875298467) (lf 7822338316140471222316) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1053962166686400598) (lf 1679437) (lf 1679437)) (node (lf 136356019617974) (lf 7674737328758622568468) (lf 136356019617974) (lf 136356019617974))) (node (node (lf 385041) (lf 1117012563415990362) (lf 130854635290718) (lf 385041)) (node (lf 3288719399) (lf 8634031088580233429044) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 7453178234893030866952) (lf 52232775721031) (lf 52232775721031)) (node (lf 3309863) (lf 936831192174034966) (lf 3309863) (lf 3309863))) (node (node (lf 117108525670547) (lf 1035930175722176536) (lf 117108525670547) (lf 117108525670547)) (node (lf 64874877337622) (lf 9150620988537844842550) (lf 64874877337622) (lf 64874877337622)) (node (lf 7181492323) (lf 5682263784414951669772) (lf 7181492323) (lf 7181492323)) (node (lf 126450682494987) (lf 7453250305681208459296) (lf 126450682494987) (lf 126450682494987))) (node (node (lf 6375612447) (lf 8855247889082935050268) (lf 6375612447) (lf 6375612447)) (node (lf 15369674953) (lf 8855355999663247949896) (lf 15369674953) (lf 15369674953)) (node (lf 130857656139946) (lf 101164465766412) (lf 130857656139946) (lf 130857656139946)) (node (lf 900818886352863239) (lf 8781559996377811468324) (lf 900818886352863239) (lf 900818886352863239)))) (node (node (node (lf 1409392645) (lf 109960223178824) (lf 96764003336240) (lf 1409392645)) (node (lf 101166882275464) (lf 8486484153190006341676) (lf 101166882275464) (lf 101166882275464)) (node (lf 6375989323) (lf 8634112174264247173210) (lf 6375989323) (lf 6375989323)) (node (lf 2040049) (lf 855768601662275606) (lf 2040049) (lf 2040049))) (node (node (lf 1140957193) (lf 1117021359509012586) (lf 936859780147445834) (lf 1140957193)) (node (lf 1450033) (lf 8855473082258443518004) (lf 1450033) (lf 1450033)) (node (lf 5973385289) (lf 6272640657369000624136) (lf 5973385289) (lf 5973385289)) (node (lf 3293511) (lf 828753601236353050) (lf 3293511) (lf 3293511))) (node (node (lf 10134634630) (lf 1026930672914726936) (lf 10134634630) (lf 10134634630)) (node (lf 9076653869361651826838) (lf 1026922976333447226) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6778798116) (lf 7453160222693544607756) (lf 6778798116) (lf 6778798116)) (node (lf 837755301926486044) (lf 1071957877122252832) (lf 837755301926486044) (lf 837755301926486044))) (node (node (lf 10805805200) (lf 1026906483658850332) (lf 10805805200) (lf 10805805200)) (node (lf 98530627489893313900199942) (lf 8486529204579442917448) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132507192058031) (lf 5903633724897170210836) (lf 132507192058031) (lf 132507192058031)) (node (lf 1053941277911760948) (lf 1071957877524906022) (lf 1053941277911760948) (lf 1053941277911760948)))) (node (node (node (lf 9740205143286557491204) (lf 1080976068271767563) (lf 972888582535184458) (lf 9740205143286557491204)) (node (lf 102816082665643) (lf 8855256909476329340980) (lf 102816082665643) (lf 102816082665643)) (node (lf 114912724066449) (lf 5534653800828964536328) (lf 114912724066449) (lf 114912724066449)) (node (lf 3195149) (lf 7305658333195195957270) (lf 3195149) (lf 3195149))) (node (node (lf 14026940553) (lf 819749693805658136) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 1053942375476887606) (lf 3691421747) (lf 3691421747)) (node (lf 52232909840411) (lf 104465953783816) (lf 52232909840411) (lf 52232909840411)) (node (lf 3285391) (lf 936849887898239002) (lf 3285391) (lf 3285391))) (node (node (lf 85231410240267290920763402) (lf 125351037157400) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 104466155389082) (lf 1117002666804314176) (lf 104466155389082) (lf 104466155389082)) (node (lf 131407143297191) (lf 828750301761896460) (lf 131407143297191) (lf 131407143297191)) (node (lf 1053928081825431563) (lf 936836689732173856) (lf 1053928081825431563) (lf 1053928081825431563))) (node (node (lf 12013887651) (lf 1080949679992782876) (lf 12013887651) (lf 12013887651)) (node (lf 57729259986953) (lf 1080976068271849548) (lf 57729259986953) (lf 57729259986953)) (node (lf 16175194321) (lf 828750302298767380) (lf 16175194321) (lf 16175194321)) (node (lf 1080963973643681803) (lf 8781559997477323096102) (lf 1080963973643681803) (lf 1080963973643681803)))) (node (node (node (lf 42334217805837) (lf 126450683002891) (lf 972886383914582086) (lf 42334217805837)) (node (lf 24741897609229) (lf 900818887292551220) (lf 24741897609229) (lf 24741897609229)) (node (lf 14295916691) (lf 5682272789415183171592) (lf 14295916691) (lf 14295916691)) (node (lf 3293463) (lf 891817189890899990) (lf 3293463) (lf 3293463))) (node (node (lf 12013723795) (lf 1053941275965161496) (lf 12013723795) (lf 12013723795)) (node (lf 3557179428) (lf 8855392018564662329398) (lf 3557179428) (lf 3557179428)) (node (lf 6376054815) (lf 891787499318853640) (lf 6376054815) (lf 6376054815)) (node (lf 102263909990424) (lf 8781587012478017601562) (lf 102263909990424) (lf 102263909990424))) (node (node (lf 18143888187405) (lf 1117019159478976536) (lf 18143888187405) (lf 18143888187405)) (node (lf 1663171) (lf 136347495612480) (lf 1663171) (lf 1663171)) (node (lf 66527500738633) (lf 8781397853597086302220) (lf 66527500738633) (lf 66527500738633)) (node (lf 94567328825388) (lf 828759099465662500) (lf 94567328825388) (lf 94567328825388))) (node (node (lf 15369347237) (lf 8633895976193365557292) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 1080980466318360660) (lf 1663051) (lf 1663051)) (node (lf 1859763) (lf 7453250299084138692628) (lf 1859763) (lf 1859763)) (node (lf 1035930178205564986) (lf 972881984525893674) (lf 1035930178205564986) (lf 1035930178205564986))))) (node (node (node (node (lf 1335431) (lf 126452897726528) (lf 1071961176730878000) (lf 1335431)) (node (lf 11208532105) (lf 8633995055385167888428) (lf 11208532105) (lf 11208532105)) (node (lf 5167988748) (lf 1053967664244621398) (lf 5167988748) (lf 5167988748)) (node (lf 8121139304) (lf 7674755343157132083220) (lf 8121139304) (lf 8121139304))) (node (node (lf 647179) (lf 1080989262411497483) (lf 909835983359918150) (lf 647179)) (node (lf 7449468967) (lf 1026919677798563892) (lf 7449468967) (lf 7449468967)) (node (lf 52232641372183) (lf 828750301493461000) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244331) (lf 8781623039076013375510) (lf 3244331) (lf 3244331))) (node (node (lf 116558702747794) (lf 112155286831128) (lf 116558702747794) (lf 116558702747794)) (node (lf 135802505339063) (lf 102260353269818) (lf 135802505339063) (lf 135802505339063)) (node (lf 15369789635) (lf 6272559594774731063308) (lf 15369789635) (lf 15369789635)) (node (lf 131948911722507) (lf 7453277327278972731424) (lf 131948911722507) (lf 131948911722507))) (node (node (lf 1318945) (lf 819740899860201500) (lf 1318945) (lf 1318945)) (node (lf 125358554284226) (lf 8634031099575349706824) (lf 125358554284226) (lf 125358554284226)) (node (lf 62129856929895) (lf 1071961174314958860) (lf 62129856929895) (lf 62129856929895)) (node (lf 918833289090400308) (lf 7453250308979743342630) (lf 918833289090400308) (lf 918833289090400308)))) (node (node (node (lf 73735) (lf 1026930675263766600) (lf 114361961480272) (lf 73735)) (node (lf 58827026571307) (lf 9150611975841031946284) (lf 58827026571307) (lf 58827026571307)) (node (lf 7449862223) (lf 9150639022727563657306) (lf 7449862223) (lf 7449862223)) (node (lf 3195139) (lf 828750302432985110) (lf 3195139) (lf 3195139))) (node (node (lf 2214731785) (lf 810733698323546136) (lf 8781623067663315697738) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 9150666023434607001652) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901705) (lf 7453232278088559411208) (lf 8120901705) (lf 8120901705)) (node (lf 3244363) (lf 8781397861293667696666) (lf 3244363) (lf 3244363))) (node (node (lf 13745439023113) (lf 1117002666804314136) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622839) (lf 8634103149472806371386) (lf 16711622839) (lf 16711622839)) (node (lf 1892455) (lf 6272586616372495335436) (lf 1892455) (lf 1892455)) (node (lf 900805696709787676) (lf 972881983854805024) (lf 900805696709787676) (lf 900805696709787676))) (node (node (lf 1335331) (lf 1116978477548437532) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 8855473093253559795784) (lf 127007083520195) (lf 127007083520195)) (node (lf 131957436268718) (lf 7674521155976508391444) (lf 131957436268718) (lf 131957436268718)) (node (lf 1080962875944468532) (lf 104464745480230) (lf 1080962875944468532) (lf 1080962875944468532)))) (node (node (node (lf 1138699) (lf 981901276059746388) (lf 972891881070067792) (lf 1138699)) (node (lf 129205167038635) (lf 8855274923874838855732) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912656949392) (lf 7969624018563054534664) (lf 114912656949392) (lf 114912656949392)) (node (lf 3211535) (lf 7453250300183650320406) (lf 3211535) (lf 3211535))) (node (node (lf 7674638256168252833928) (lf 918828887084204056) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282405043) (lf 8043681236124437119030) (lf 12282405043) (lf 12282405043)) (node (lf 51683154018330) (lf 972878683709308936) (lf 51683154018330) (lf 51683154018330)) (node (lf 3187075) (lf 936853186433122330) (lf 3187075) (lf 3187075))) (node (node (lf 102814874558611) (lf 136347495612440) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844192430) (lf 1117004865827602496) (lf 105015844192430) (lf 105015844192430)) (node (lf 1071983720075411622) (lf 7969714092754625363980) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 1080949681804935196) (lf 972865487422292000) (lf 1080949681804935196) (lf 1080949681804935196))) (node (node (lf 29140078338083) (lf 9150611967044938924060) (lf 29140078338083) (lf 29140078338083)) (node (lf 57730333745161) (lf 8855419052257054507084) (lf 57730333745161) (lf 57730333745161)) (node (lf 132507124760752) (lf 7969714097152671875092) (lf 132507124760752) (lf 132507124760752)) (node (lf 900822189115768890) (lf 91266445197350) (lf 900822189115768890) (lf 900822189115768890)))) (node (node (node (lf 81000834017453136398098442) (lf 131948912230411) (lf 936859785918808138) (lf 81000834017453136398098442)) (node (lf 24741830492172) (lf 8855337974269622157364) (lf 24741830492172) (lf 24741830492172)) (node (lf 1744981) (lf 828744803935240200) (lf 1744981) (lf 1744981)) (node (lf 3244315) (lf 104463671820310) (lf 3244315) (lf 3244315))) (node (node (lf 7748434236364146507923) (lf 100059853537304) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 99517816152213) (lf 1035927976699150390) (lf 99517816152213) (lf 99517816152213)) (node (lf 6376071249) (lf 7969903241739952013320) (lf 6376071249) (lf 6376071249)) (node (lf 109960491499544) (lf 855774099891585056) (lf 109960491499544) (lf 109960491499544))) (node (node (lf 17594132365324) (lf 6641602571436743295004) (lf 17594132365324) (lf 17594132365324)) (node (lf 14161600707) (lf 1117012562409111616) (lf 14161600707) (lf 14161600707)) (node (lf 13282196226605860044872) (lf 7453250294686092181516) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 1035922479140667403) (lf 891813892295540772) (lf 1035922479140667403) (lf 1035922479140667403))) (node (node (lf 1368103) (lf 837764094462738476) (lf 1368103) (lf 1368103)) (node (lf 99740291179273090748661770) (lf 9150566961834990714964) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 991351) (lf 104465953882132) (lf 991351) (lf 991351)) (node (lf 1080966172666970123) (lf 7453376411968333201450) (lf 1080966172666970123) (lf 1080966172666970123)))))) (node (node (node (node (node (lf 548869) (lf 112155286831115) (lf 7969903260431649685546) (lf 548869)) (node (lf 10847144912193109417990) (lf 981879282807078956) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314784459) (lf 8855473099850629562452) (lf 129207314784459) (lf 129207314784459)) (node (lf 974935) (lf 101165002637332) (lf 974935) (lf 974935))) (node (node (lf 774704907479523466) (lf 1026940571136852058) (lf 972891881472720976) (lf 774704907479523466)) (node (lf 96768634470564) (lf 8633995059783214399540) (lf 96768634470564) (lf 96768634470564)) (node (lf 5704925204) (lf 7969669054559328321544) (lf 5704925204) (lf 5704925204)) (node (lf 3244321) (lf 891795196571336726) (lf 3244321) (lf 3244321))) (node (node (lf 46732801155093) (lf 1026920777309929496) (lf 46732801155093) (lf 46732801155093)) (node (lf 101167217803412) (lf 8634058111277509328950) (lf 101167217803412) (lf 101167217803412)) (node (lf 6308954144) (lf 936823495592640520) (lf 6308954144) (lf 6308954144)) (node (lf 9328836632) (lf 855775199403229216) (lf 9328836632) (lf 9328836632))) (node (node (lf 720662262378037388) (lf 9150359765465805717532) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14295834819) (lf 1117019159478976576) (lf 14295834819) (lf 14295834819)) (node (lf 60480320782378) (lf 7305703363693911605260) (lf 60480320782378) (lf 60480320782378)) (node (lf 1080958477897957420) (lf 7453376408669798318116) (lf 1080958477897957420) (lf 1080958477897957420)))) (node (node (node (lf 1335443) (lf 131948912050187) (lf 7674755358550294872112) (lf 1335443)) (node (lf 11879620745) (lf 8634031084182186917932) (lf 11879620745) (lf 11879620745)) (node (lf 14027432077) (lf 1117019159478976598) (lf 14027432077) (lf 14027432077)) (node (lf 136905775325369) (lf 936830093333495828) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 1187979) (lf 1080990361923141643) (lf 8781587036667273412678) (lf 1187979)) (node (lf 11745452199) (lf 8634058110177997701172) (lf 11745452199) (lf 11745452199)) (node (lf 48934106603593) (lf 7969714090555602108424) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244337) (lf 855771900465643546) (lf 3244337) (lf 3244337))) (node (node (lf 30238247673875) (lf 128649974513688) (lf 30238247673875) (lf 30238247673875)) (node (lf 135802505322663) (lf 900822185827434554) (lf 135802505322663) (lf 135802505322663)) (node (lf 15772442819) (lf 7453151215494289850380) (lf 15772442819) (lf 15772442819)) (node (lf 136348770959384) (lf 104465953980448) (lf 136348770959384) (lf 136348770959384))) (node (node (lf 35736342732817) (lf 837755298369716252) (lf 35736342732817) (lf 35736342732817)) (node (lf 47834058006599) (lf 1035937872303800392) (lf 47834058006599) (lf 47834058006599)) (node (lf 7449960527) (lf 8781541968785162420236) (lf 7449960527) (lf 7449960527)) (node (lf 98965375336500) (lf 104465954029606) (lf 98965375336500) (lf 98965375336500)))) (node (node (node (lf 1237127) (lf 981896874993221643) (lf 909835988728627270) (lf 1237127)) (node (lf 58827831861283) (lf 819754092523339828) (lf 58827831861283) (lf 58827831861283)) (node (lf 7583965263) (lf 9150639028225121796196) (lf 7583965263) (lf 7583965263)) (node (lf 3178761) (lf 720658410059857942) (lf 3178761) (lf 3178761))) (node (node (lf 5436219409) (lf 981870486713761816) (lf 114356189380688) (lf 5436219409)) (node (lf 16174686383) (lf 900819985864589366) (lf 16174686383) (lf 16174686383)) (node (lf 136354006204616) (lf 855777396815904776) (lf 136354006204616) (lf 136354006204616)) (node (lf 3318163) (lf 765696605356900378) (lf 3318163) (lf 3318163))) (node (node (lf 18143619751945) (lf 1117004865827602456) (lf 18143619751945) (lf 18143619751945)) (node (lf 3959832618) (lf 9150639005135377612858) (lf 3959832618) (lf 3959832618)) (node (lf 57731273252903) (lf 7453178237092054122508) (lf 57731273252903) (lf 57731273252903)) (node (lf 85771235803164) (lf 891800693458386976) (lf 85771235803164) (lf 85771235803164))) (node (node (lf 11208532131) (lf 8412670146501176623132) (lf 11208532131) (lf 11208532131)) (node (lf 126457193447558) (lf 8043735291414593568844) (lf 126457193447558) (lf 126457193447558)) (node (lf 62129856913457) (lf 828747003763834900) (lf 62129856913457) (lf 62129856913457)) (node (lf 100059853537291) (lf 7969885243834116915238) (lf 100059853537291) (lf 100059853537291)))) (node (node (node (lf 1155211) (lf 1117009264881107028) (lf 118759604682840) (lf 1155211)) (node (lf 8633859947400709554314) (lf 981883680853590068) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5839167571) (lf 828743704423596040) (lf 5839167571) (lf 5839167571)) (node (lf 3178773) (lf 891813891356016662) (lf 3178773) (lf 3178773))) (node (node (lf 1812127763) (lf 1035922479140667416) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 8486421108292781178934) (lf 12282388643) (lf 12282388643)) (node (lf 14698496154) (lf 972881982244192264) (lf 14698496154) (lf 14698496154)) (node (lf 94560952975371) (lf 7674737332057157451802) (lf 94560952975371) (lf 94560952975371))) (node (node (lf 981870491076804746) (lf 1117012562409111576) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 532528) (lf 1080980466318344256) (lf 532528) (lf 532528)) (node (lf 66527500755045) (lf 7969732107153134878732) (lf 66527500755045) (lf 66527500755045)) (node (lf 810742494416699403) (lf 828753601907441700) (lf 810742494416699403) (lf 810742494416699403))) (node (node (lf 11611185315) (lf 810742496698466348) (lf 11611185315) (lf 11611185315)) (node (lf 114912455614601) (lf 8855491109851092566092) (lf 114912455614601) (lf 114912455614601)) (node (lf 811059) (lf 7674584206371291693076) (lf 811059) (lf 811059)) (node (lf 102260353220619) (lf 7969786166841337839658) (lf 102260353220619) (lf 102260353220619))))) (node (node (node (node (lf 548875) (lf 9060401216) (lf 909828291610361904) (lf 548875)) (node (lf 12282355879) (lf 7527172396562072010796) (lf 12282355879) (lf 12282355879)) (node (lf 1053962173263995018) (lf 9150666041026793046100) (lf 1053962173263995018) (lf 1053962173263995018)) (node (lf 16712130791) (lf 972881983049498644) (lf 16712130791) (lf 16712130791))) (node (node (lf 918828892453707914) (lf 1053962168901124186) (lf 118760007336024) (lf 918828892453707914)) (node (lf 96768634421388) (lf 8043735278220454035508) (lf 96768634421388) (lf 96768634421388)) (node (lf 14295916693) (lf 5903651732698609958920) (lf 14295916693) (lf 14295916693)) (node (lf 3211559) (lf 909809595080851478) (lf 3211559) (lf 3211559))) (node (node (lf 83417800140907063963435012) (lf 1116992771199516696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 64874877435942) (lf 9150611981338590085174) (lf 64874877435942) (lf 64874877435942)) (node (lf 1859683) (lf 8781623031379431981064) (lf 1859683) (lf 1859683)) (node (lf 125351036649483) (lf 747685505382268960) (lf 125351036649483) (lf 125351036649483))) (node (node (lf 87971467526284) (lf 7822230220953321111580) (lf 87971467526284) (lf 87971467526284)) (node (lf 15369674947) (lf 918844280918343752) (lf 15369674947) (lf 15369674947)) (node (lf 131407411765419) (lf 909828289194442764) (lf 131407411765419) (lf 131407411765419)) (node (lf 98965106720820) (lf 7674755351953225105444) (lf 98965106720820) (lf 98965106720820)))) (node (node (node (lf 872488965) (lf 136348770959424) (lf 7969930285327948841008) (lf 872488965)) (node (lf 101166882275492) (lf 1053936877918928940) (lf 101166882275492) (lf 101166882275492)) (node (lf 6376005711) (lf 8486529214475047567450) (lf 6376005711) (lf 6376005711)) (node (lf 966766) (lf 81370840547348) (lf 966766) (lf 966766))) (node (node (lf 1433735) (lf 1117019160754192486) (lf 1071965570348073030) (lf 1433735)) (node (lf 16040452263) (lf 8634103146174271488052) (lf 16040452263) (lf 16040452263)) (node (lf 8120901719) (lf 855774098280972296) (lf 8120901719) (lf 8120901719)) (node (lf 3211591) (lf 7969714100451206758426) (lf 3211591) (lf 3211591))) (node (node (lf 84023517438318590189256710) (lf 954873077803057176) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653869361651925158) (lf 8412670162993851039802) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 57731139264549) (lf 666609717644263436) (lf 57731139264549) (lf 57731139264549)) (node (lf 810733704162213916) (lf 972878685319921696) (lf 810733704162213916) (lf 810733704162213916))) (node (node (lf 4362346513) (lf 8855274910680699322396) (lf 4362346513) (lf 4362346513)) (node (lf 56630151012419) (lf 8634058121173113978952) (lf 56630151012419) (lf 56630151012419)) (node (lf 110620845065368920025317422) (lf 972854492306014220) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 1026919677798285323) (lf 972878685722574886) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 9739988966106397196292) (lf 1035940073810214988) (lf 108864000032838) (lf 9739988966106397196292)) (node (lf 90068884532266470469812234) (lf 8043600170231632674868) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 7583965257) (lf 9150666050922397696102) (lf 7583965257) (lf 7583965257)) (node (lf 3293449) (lf 7969732112650693017622) (lf 3293449) (lf 3293449))) (node (node (lf 14026940557) (lf 1080949679992307736) (lf 130849266532446) (lf 14026940557)) (node (lf 16174686353) (lf 981884780365217846) (lf 16174686353) (lf 16174686353)) (node (lf 16644776136) (lf 855780695350837256) (lf 16644776136) (lf 16644776136)) (node (lf 3309929) (lf 792718203121172506) (lf 3309929) (lf 3309929))) (node (node (lf 1269787) (lf 1053958868151468056) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 109956934729792) (lf 105015911211163) (lf 105015911211163)) (node (lf 127008828350631) (lf 693631315408535564) (lf 127008828350631) (lf 127008828350631)) (node (lf 1035913685262712860) (lf 909815091967901728) (lf 1035913685262712860) (lf 1035913685262712860))) (node (node (lf 11476983971) (lf 9150539909450900865052) (lf 11476983971) (lf 11476983971)) (node (lf 44535120453641) (lf 1026932871938097228) (lf 44535120453641) (lf 44535120453641)) (node (lf 62129789796400) (lf 7969687075554907602964) (lf 62129789796400) (lf 62129789796400)) (node (lf 100061329932299) (lf 7674755353052736733222) (lf 100061329932299) (lf 100061329932299)))) (node (node (node (lf 1155085) (lf 125351037157387) (lf 130854232637544) (lf 1155085)) (node (lf 1417261) (lf 1116991671687970868) (lf 1417261) (lf 1417261)) (node (lf 6107586627) (lf 7969660047360073564168) (lf 6107586627) (lf 6107586627)) (node (lf 3211543) (lf 101165136855062) (lf 3211543) (lf 3211543))) (node (node (lf 12013707411) (lf 98961818288152) (lf 12013707411) (lf 12013707411)) (node (lf 6863008549520194945170) (lf 8412670160794827784246) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6376087631) (lf 7453376393276635529224) (lf 6376087631) (lf 6376087631)) (node (lf 100064618266648) (lf 909811794104107034) (lf 100064618266648) (lf 100064618266648))) (node (node (lf 18143888236565) (lf 1117018059967332376) (lf 18143888236565) (lf 18143888236565)) (node (lf 1597507) (lf 126450683002944) (lf 1597507) (lf 1597507)) (node (lf 66527500755017) (lf 7305658327697637818380) (lf 66527500755017) (lf 66527500755017)) (node (lf 94567328645164) (lf 855777398694952996) (lf 94567328645164) (lf 94567328645164))) (node (node (lf 125905692565667) (lf 7527091331768779194412) (lf 125905692565667) (lf 125905692565667)) (node (lf 14564270217) (lf 1026937269984608340) (lf 14564270217) (lf 14564270217)) (node (lf 2023635) (lf 7674593213570546450452) (lf 2023635) (lf 2023635)) (node (lf 1026922976333217803) (lf 972878685991010346) (lf 1026922976333217803) (lf 1026922976333217803))))) (node (node (node (node (lf 77978150488493595035746308) (lf 119856096297024) (lf 909831590145245232) (lf 77978150488493595035746308)) (node (lf 8486322024707295297670) (lf 918828887755554860) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388921869) (lf 1080983764853276758) (lf 44535388921869) (lf 44535388921869)) (node (lf 2039929) (lf 7969885233938512265236) (lf 2039929) (lf 2039929))) (node (node (lf 647185) (lf 1117012563684425818) (lf 130854635290728) (lf 647185)) (node (lf 7449485359) (lf 8855392017465150701620) (lf 7449485359) (lf 7449485359)) (node (lf 52232775720983) (lf 693629116385280008) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326247) (lf 936831192845123606) (lf 3326247) (lf 3326247))) (node (node (lf 117110136283283) (lf 1053944574500093976) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091763) (lf 8855491097756464660534) (lf 105015777091763) (lf 105015777091763)) (node (lf 6913024067) (lf 5903624713299868942348) (lf 6913024067) (lf 6913024067)) (node (lf 126453166161944) (lf 765699903891783712) (lf 126453166161944) (lf 126453166161944))) (node (node (lf 2080595991) (lf 9150395794262824747036) (lf 2080595991) (lf 2080595991)) (node (lf 15369674957) (lf 9150503904843137646664) (lf 15369674957) (lf 15369674957)) (node (lf 130857655943338) (lf 891817189219811340) (lf 130857655943338) (lf 130857655943338)) (node (lf 900818890580885556) (lf 828755801064947750) (lf 900818890580885556) (lf 900818890580885556)))) (node (node (node (lf 2483134469) (lf 109960491614280) (lf 1071953475720167472) (lf 2483134469)) (node (lf 101166882259080) (lf 8634058105779951190060) (lf 101166882259080) (lf 101166882259080)) (node (lf 7449731147) (lf 8855473103149164445786) (lf 7449731147) (lf 7449731147)) (node (lf 2031856) (lf 7453178242589612261398) (lf 2031856) (lf 2031856))) (node (node (lf 2214731789) (lf 1117021359777448042) (lf 8781587038866296668234) (lf 2214731789)) (node (lf 35737416622125) (lf 9150620987438333214772) (lf 35737416622125) (lf 35737416622125)) (node (lf 8120901717) (lf 828753600028393480) (lf 8120901717) (lf 8120901717)) (node (lf 3342663) (lf 855775199000576026) (lf 3342663) (lf 3342663))) (node (node (lf 100065692762246) (lf 1035937872303685656) (lf 100065692762246) (lf 100065692762246)) (node (lf 9076653868811560468630) (lf 1053944574500323386) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6980149284) (lf 675616916899020812) (lf 6980149284) (lf 6980149284)) (node (lf 85766202163211) (lf 891817190561988640) (lf 85766202163211) (lf 85766202163211))) (node (node (lf 1319068) (lf 1035913683047809052) (lf 1319068) (lf 1319068)) (node (lf 98531217785703672605851654) (lf 8855464086054305038408) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407411994799) (lf 828744804740546580) (lf 131407411994799) (lf 131407411994799)) (node (lf 1053941278180196404) (lf 891817190964641830) (lf 1053941278180196404) (lf 1053941278180196404)))) (node (node (node (lf 9740205143287027277830) (lf 1080976070084001868) (lf 111063023206474) (lf 9740205143287027277830)) (node (lf 129204361732267) (lf 9150404814656219037748) (lf 129204361732267) (lf 129204361732267)) (node (lf 132505178579089) (lf 855760904141242376) (lf 132505178579089) (lf 132505178579089)) (node (lf 3244301) (lf 7453232285785140805654) (lf 3244301) (lf 3244301))) (node (node (lf 11879587985) (lf 837764092583575576) (lf 11879587985) (lf 11879587985)) (node (lf 3959857203) (lf 1080963973643763766) (lf 3959857203) (lf 3959857203)) (node (lf 50033349713947) (lf 891813890416492552) (lf 50033349713947) (lf 50033349713947)) (node (lf 3309935) (lf 972878684917268506) (lf 3309935) (lf 3309935))) (node (node (lf 85232590831888008332066826) (lf 126450683002904) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 102816283967642) (lf 954875276826345536) (lf 102816283967642) (lf 102816283967642)) (node (lf 135805189808295) (lf 855771899526119436) (lf 135805189808295) (lf 135805189808295)) (node (lf 1053928084040663068) (lf 936836690403262496) (lf 1053928084040663068) (lf 1053928084040663068))) (node (node (lf 15235113123) (lf 1116978477548617756) (lf 15235113123) (lf 15235113123)) (node (lf 57730333810761) (lf 1117004865827684428) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175194289) (lf 855771900062990356) (lf 16175194289) (lf 16175194289)) (node (lf 1116992772475125814) (lf 936839988267057190) (lf 1116992772475125814) (lf 1116992772475125814)))) (node (node (node (lf 80999653353768227677749252) (lf 126453166162006) (lf 108864402604102) (lf 80999653353768227677749252)) (node (lf 26941055082509) (lf 8043681235024925491252) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698569923) (lf 5903633718300100444168) (lf 14698569923) (lf 14698569923)) (node (lf 3326231) (lf 909831588400414742) (lf 3326231) (lf 3326231))) (node (node (lf 14161207443) (lf 1080962874132037656) (lf 14161207443) (lf 14161207443)) (node (lf 3557179412) (lf 9150539923744552026166) (lf 3557179412) (lf 3557179412)) (node (lf 778271) (lf 891787499989942280) (lf 778271) (lf 778271)) (node (lf 4295163915) (lf 972862188216320026) (lf 4295163915) (lf 4295163915))) (node (node (lf 17594132414484) (lf 1080992560946429976) (lf 17594132414484) (lf 17594132414484)) (node (lf 1728707) (lf 1035947767908483136) (lf 1728707) (lf 1728707)) (node (lf 66528037642313) (lf 828755799320117260) (lf 66528037642313) (lf 66528037642313)) (node (lf 981879282806915083) (lf 855780697229885476) (lf 981879282806915083) (lf 981879282806915083))) (node (node (lf 15369412773) (lf 8855256905078282829868) (lf 15369412773) (lf 15369412773)) (node (lf 58829040083011) (lf 1117009263874195540) (lf 58829040083011) (lf 58829040083011)) (node (lf 1728691) (lf 765693307493105684) (lf 1728691) (lf 1728691)) (node (lf 1053944574500093963) (lf 104465013915690) (lf 1053944574500093963) (lf 1053944574500093963))))) (node (node (node (node (lf 1597575) (lf 126450682822667) (lf 7453376415266868084784) (lf 1597575)) (node (lf 12416589991) (lf 8855355984270085161004) (lf 12416589991) (lf 12416589991)) (node (lf 5369339916) (lf 1080989262411497558) (lf 5369339916) (lf 5369339916)) (node (lf 8121139288) (lf 909808495569223700) (lf 8121139288) (lf 8121139288))) (node (node (lf 385055) (lf 1117018061242564708) (lf 8781560015069509140550) (lf 385055)) (node (lf 11879702699) (lf 1035926877187522612) (lf 11879702699) (lf 11879702699)) (node (lf 65426780905495) (lf 855771899257683976) (lf 65426780905495) (lf 65426780905495)) (node (lf 3260715) (lf 82470352175126) (lf 3260715) (lf 3260715))) (node (node (lf 116560313360530) (lf 116553870213144) (lf 116560313360530) (lf 116560313360530)) (node (lf 105015642841255) (lf 1053944574500143162) (lf 105015642841255) (lf 105015642841255)) (node (lf 15369789603) (lf 6493920523659648335884) (lf 15369789603) (lf 15369789603)) (node (lf 131950724382744) (lf 7674638256163890004000) (lf 131950724382744) (lf 131950724382744))) (node (node (lf 35736342749213) (lf 8412535038512355262492) (lf 35736342749213) (lf 35736342749213)) (node (lf 125358554316994) (lf 8855392028460266979400) (lf 125358554316994) (lf 125358554316994)) (node (lf 7584211051) (lf 7453376395475658784780) (lf 7584211051) (lf 7584211051)) (node (lf 918833289358835764) (lf 8781415882289246978086) (lf 918833289358835764) (lf 918833289358835764)))) (node (node (node (lf 188423) (lf 1035937874518523976) (lf 118760007991384) (lf 188423)) (node (lf 32438613270563) (lf 8855473077860397006892) (lf 32438613270563) (lf 32438613270563)) (node (lf 1712209) (lf 8634112179761805312100) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 855771900197208086) (lf 3227907) (lf 3227907))) (node (node (lf 3288473609) (lf 819740897712504856) (lf 1071967769371328586) (lf 3288473609)) (node (lf 11216124826914795126800) (lf 837769590544482358) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5973286937) (lf 7969741112153366380552) (lf 5973286937) (lf 5973286937)) (node (lf 3260747) (lf 828755800259641370) (lf 3260747) (lf 3260747))) (node (node (lf 48929945346069) (lf 954875276826345496) (lf 48929945346069) (lf 48929945346069)) (node (lf 16711622837) (lf 8855464078357723643962) (lf 16711622837) (lf 16711622837)) (node (lf 57731273482311) (lf 6493947545257412608012) (lf 57731273482311) (lf 57731273482311)) (node (lf 918820090991050763) (lf 104464342827040) (lf 918820090991050763) (lf 918820090991050763))) (node (node (lf 2617548835) (lf 900805693153017884) (lf 2617548835) (lf 2617548835)) (node (lf 109964519030918) (lf 9150620998433449492552) (lf 109964519030918) (lf 109964519030918)) (node (lf 131957436235950) (lf 7969669061156398088212) (lf 131957436235950) (lf 131957436235950)) (node (lf 1116991672695062580) (lf 104464745562150) (lf 1116991672695062580) (lf 1116991672695062580)))) (node (node (node (lf 106507) (lf 1026937272333533268) (lf 114361558089808) (lf 106507)) (node (lf 102816082649251) (lf 9150422829054728552500) (lf 102816082649251) (lf 102816082649251)) (node (lf 1080978823225868432) (lf 5534689829625983565832) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 3244303) (lf 855780696290361366) (lf 3244303) (lf 3244303))) (node (node (lf 1204243) (lf 954857684640038936) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 9150485880549023481910) (lf 12550840499) (lf 12550840499)) (node (lf 50033282596890) (lf 101164197330952) (lf 50033282596890) (lf 50033282596890)) (node (lf 3219847) (lf 972881983452151834) (lf 3219847) (lf 3219847))) (node (node (lf 120407060603027) (lf 1026940568519524376) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819316918) (lf 116554004594752) (lf 12819316918) (lf 12819316918)) (node (lf 1108012517094375590) (lf 720652912501719052) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 1116978478555529244) (lf 8781623044573571514400) (lf 1116978478555529244) (lf 1116978478555529244))) (node (node (lf 55528894275619) (lf 9150620974244193681436) (lf 55528894275619) (lf 55528894275619)) (node (lf 14027399367) (lf 9150566957436944203852) (lf 14027399367) (lf 14027399367)) (node (lf 974947) (lf 720657310548230164) (lf 974947) (lf 974947)) (node (lf 918836583665713163) (lf 1071947978162028582) (lf 918836583665713163) (lf 918836583665713163)))) (node (node (node (lf 95118293082253) (lf 131950724382806) (lf 972888582937837642) (lf 95118293082253)) (node (lf 97318390292645) (lf 9150485879449511854132) (lf 97318390292645) (lf 97318390292645)) (node (lf 48933972369429) (lf 855766401699463176) (lf 48933972369429) (lf 48933972369429)) (node (lf 3277083) (lf 7453376400973216923670) (lf 3277083) (lf 3277083))) (node (node (lf 1220629) (lf 900819985864507416) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 1053942375477067830) (lf 101716973625493) (lf 101716973625493)) (node (lf 6376071201) (lf 909801897828368392) (lf 6376071201) (lf 6376071201)) (node (lf 112159514787864) (lf 7305649331493499338784) (lf 112159514787864) (lf 112159514787864))) (node (node (lf 88521223397525) (lf 6715389547731715719196) (lf 88521223397525) (lf 88521223397525)) (node (lf 15235342531) (lf 1035953265466703936) (lf 15235342531) (lf 15235342531)) (node (lf 1925227) (lf 7969759128750899150860) (lf 1925227) (lf 1925227)) (node (lf 1035922481624170540) (lf 909828290805055524) (lf 1035922481624170540) (lf 1035922481624170540))) (node (node (lf 56628540203047) (lf 9150422824656682041388) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918090) (lf 8634103163766457532500) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121147495) (lf 891813891221798932) (lf 8121147495) (lf 8121147495)) (node (lf 1080966174479351866) (lf 7674737340853250474026) (lf 1080966174479351866) (lf 1080966174479351866)))))))
set_option maxRecDepth 524288 in
private def p33365 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b7c325865d0d4a015c05282bf075248aa043c141017e070c14a804100ce09bc1388f83010e023c05480cf05fe41f433d86db0cbe029421690710d220efe02083bf078e191c29e86dd234d1a46015802903f60e5c09043bf80ae0f241df467b82820104325869100ae080c1e483cf0a7a0f1483843a78282039c0cb80610082055c33e867b0db61b7c32586710d22197402b91f1040602941d3853d08861b521e0c3c1027a1a069188e0a8783039c0cb80bf0386018414a8041231a46cc125853d0d3a1a6c35086db0dbe1b1c32586710cba1a048db919d00ae04bc05281571c163e0c1e483a702da4454838801b00520f028c6c0cb017e0184033826f231a382c8db80870c8e05b436e867902ad07160e285eaa46b05b40db5233a1fe39fa918c185036d48be1b783af0a7a407c916c04b078d0e967dc90171db63fcc6728e771b32010414a8061038602fc0cb80e7005e09cc12591b30d3a1a6c29e86db0dbe18fc325865d0d4a005c02980a5057e0e94915c4450dab41c487f907c8cff1b5433f522989e628aa361c6ab0d85489e36e8678a44b1b6c36f868b0d221a940f282032447159415f522181c204ec096521f80520e7a90ec2d70bd543b603590eca4370aac2e052198c0e18ba26bc4d70bd5485e02082028cc31984052521581b602c2909c46d21dd46b68d6807aa4230b1c058520f8d5a191a906d17d0d5d482e0b681b2840f081c05252098532459a903c6af0d771b7c35d520580d60a7c058440f80da103a901c2cd016146560529195025d104e0368412a403012415080b0a3ff00bc03d51fda37a1a728fdc0bf086647b28fcc03d079e0eda8fbc0bf0872151c8f651f58d8a11428f9c4570161199633280a4a3e300f40a0812ea3df160420051ed87aa190601e86408cb7196c052516ba2d6080a8f5c42723d30dcc2488398a33b00f48ce43bf86e60efa8f3c03d00ad4676019804ea2eb050405e82950d2b00f48c986c70d2a0804008800522e9464e01e864f0cea4672103d193040d45e600b80a522f218f28f2c6c70d4145ee035917aa3c703ac09ac047026947860e4828aa3bf03ac09946b78d561ada8d6d1ad0149477632e80a4a3b70e2487a51d9807a02d403b805123af46f432b51d588da13b426d51d385460d82124c06304911b5636a869ea3a31a8436386589397019c0668285010d253e4a78103020e272a4a7c94f021a23328e7c4690976120a331c6630149448e16b82f68d331a6489182bca39b181c8e5c4f30c6147262b3861c86930b6c1a4518d819646328e3c2d70691471606486448267011c18d8132a3870b5c17a51c18dba1a628dfc6db0d2146f636d864aa36f01048db51bb807e02948ca8130a37303640dd519b8d36466c15f51b78062013a32ac6df0ca945968b282bea36b196c34c80a502a609428d9c0630082070c8d2824b0d1e46c636f869aa327464c34851af808246928d6c65b0dba194a8c7c0b904ee0afa322c067010d18ee34686950c76191432386b5231d1ac632f80a48c83029432d865f0c76190432386b1231f463c02951ab8db61ac28d4c047063604e28d3c68d234b070c10151a3830a06ca8d0c371093a0eea8cfc0b1004204d28cec04f000604b28cdc6df0d49466603680b0a323464405251978db619c28cac67123271b6c32f51918cc2446c09646a98c8a1aa28c7c007076d46360338185010d462e36e866ca31300fc01980bd0282458e02780a522c6191a8c3c6d50cfd46161ef839aa3070c241af5171a2e21a328c0c197025945fe36e868ca2fb1b7c33d517b839209b2356c6dd0d5945e636f865ca2ef19fc36a86be8ce719cc36a8692a2eb04b402791738cda45c636e86468cd31b7c334516980d645a28b7c6450d2945b62898582a2d71a5405286450cc545a61548268a2cf070c1005165814a1a8c8b1c6dd0cb545862fe862ea2bf1814317416b80d205aa8aec5fd0c39074e0e881d30bf1456e0d28506a2b317fc2b7861aa2af17f43185155856a0d9a8a9c2dd060545460e6802ca29f1824318514d835a0da28a5c1a906d145260958310a28f03ec07c85f8a28b0d4c1aa82eb04cd450e2fc9141804e00a4295513f83ae0aac133513d8552099289dc2a704cd44e6304830ea26f129c89ac467090144ce0148398a263072c0e48356a25f0d4c1ab806b03920aa4133512d85fa03bc08d512b86f6102a894c06d06f6104a893d1271a0a0f34679512799ee34241e88cf0a24b0afc34691238dba1a8a890c04b0bf2153c1e34cf787ae0f2c67b511f808a034402d511d8d66446e36a8672a2330b7c18041cd839607342fc511780960efa88ac2ff0235444e078847aa223183c315510f89e21422886c0d10369442e0689109808a0fbc02d510781d60472882c0a90371440e06b82d0a2030a942df440b80da102a87cc06d06ea43e287fc04b07be0dcc1e050fd808a0f9c1e050fb808a03541f6805aa1f3108420550f787ce0efa87ac1f1005943ce30190f18982187a877c3f909b143b61558268a1d7073c13250e987f2137a873c55521ad439607880fb0311438e30084b30c3d438607d8166a1bf180c30f50dd88e611d401650db8c3e178c17a50d98572174a84ac2db068d3ef684a90770a923ef286bc1cf054e085a86ac4ed08da13625a7c4af097a2d3a869cb75095a2d52868c2b904f1) (ReplayFast.packedGroup 6 0x64406181412326039c323918b238233dc126860d068a0c3a91dc1c10066092c91cd1fd009d48de01e80c303220a4c031816f028e038c018804f0c8e1924913865b0cd2055c088846909de1362101c087040548ae01b81c1074b01dc8e8824a84073c2c0618fab052608a47b58fd304e2070412591b10d4a080c15f408780ae0e9404352258222129c097516786120c6c72b813d2301021e6b880b904e6459c7b592251bda05cc01a80770cae46f40438cbd009e04f47d591a91cad48969128faa8407172c10152259ae2459c7b580b904e60a4c03191df0452395c65e803f032e00bc0dd80d91f9e06dc0b680770cae194c32c91bd0cb61aa40298445057d459e05c8273033a018c0e0868d86d21a321d2d16700ae0e947d5522186f20ddc2fc5193a32646048f2911b04961934002804e874b0c2418d92311cae37b41d28cbd017e04f40189215809e45cc8c051ff85620d8a8b3d167197a02fc8ff9215246237b290ac0cb036605b490a80a51cad485601880e3032e04f402786470c92462c334812d021e482616a82f4a3ff02fc149803304e20704125869d236246f434586a500a6079415f85731fa5459e02b8fab074b01140658067052608a47b58fd304e207048b3824b23621a941d282be80af405c02b8ff2a3f7036422e51f9889610621e0c46909010cd624884c880af3ee41e0805706120cd28fbc24b0d3a46fc8db433583860a5419a824b04e636621e0c3c1202d1a460a0918087833fcc7dc83c100ae0c2432e8ce51db63ce436f86791cee478c705465d819606ea1e0d01707823ee402b83090cba3c547f680c900b63b0403080c303220a5402082291ee206fc100916f0cc61a44804465d83860a548db868f2362197412543c18782405a19ac69d237e0802196c32d0be20cd21e0cff31f72018c1e0468d85261a328d6c05f235945ae020916a840f010410351f180ca47ea8f7c29523ed18ee021863aa313064c8c451d980ca47ba8d0c4352341434e02f91d8969f2d3c86951b3832648828bac04b242933de0c991f08dbf064c8ba46dd885a47e236dc05f23fd1b6614c91b28daf0f6467b4053807a014a027c03d009d015601e805480a300f4028415580c20552100c041040101ee02f807a849f018c127424b80c6092a0abc06102ad056e030815a876f010c1db407780be01da1fec06507f90ed602183b48777010c1dd43b980860ee20acc06102b108160208204826300fc098412f807e04ba096c03f02590fee03283fa87ff01941ff407980be01e203ec05f00f91b46226841884a3018c128440180ca1002126c063049918fe36d863e8d9b1b6c366468b8db61a2a335c6db0cd5196e36e865a8c731b7431c46b98dba1ae2355c6ab0db11b3e35586d08d8f1b1c36b46898d8e1b3a31ec6df0c79190e36f8688802f190c00b463f8c7e005a31ec63d002d18e631c8016a36f0104904518181ce00fc8c0518d8322463289fc06b227d44ee035913aa27b01ac89e50f7809643da047c067011d022e033808aa1cf0124873440d80da1032208c06d0821085e024821684db01ac136426580d60992133c06b04cd09a60358268a1d701ac875426b80d609aa02dc04500b502260338088811b019c04650e180d243820b3c06902cd0596034816482d301a40b443c380960f0a1e2c04b078946961bd9116a1af012486b51678b8e3f5434cc2b10161015e05280568d1b1a641254679818606440e18061052a0104071814702de00c48db86470dba18e433c868d002e459c8c6465d8cba40ea235c46b0bd5459e0ab91a522ce145c2378345236b182c2f551a798d605cc62d518d80c2038c0b78154a103149c01646d581d604de02381368d43109c22f469b817e46da348c42f087240141f38ffc8d03032414386448cf70f8c7fe467180821a74912869a8cdb09cc6c7465f8cbe05c40b78d268cbf356c0b98dda8c9708a46b244439ea20f9c2a38f42878f092c35086c70cb2482c03b413984e609c46b240a5808e04e202bc0571f72405c76d8ff31cee0a5403081c30c963ce406180a51b3209cc0b8824b0d421b1c32c8077006e110a052d03b1db6192c79c80e7032e018432e80c901860a5402291b3014a050c02d907f07d20f1c841465d84e208a47c140a583860a540208045049646cc34e869b0a7a1b6c36f86710cba1a9409780a5057e0ecc83883c507ce420c2e5907c8c9701841e044439f0608a481d43c181a20a54022903b04520f047c1805b2106031c138907d23660f9c1e3c54720e10f0606881c3052a01141148f8300b6420c13891b30a8e092c838869b07ce1b7c83e86a50b960afa1d3c5471cfd0e960638203a1f63f3a043c2291f55015e1d28fb9202e3b6c7f98ce51cee40ec02b8141027a1a0479c4057874e065c05f81c300c20a5402082031c16015c1d780871e710ebe06581b280af080c7058197017e070c03082950082061479c83bf00ae0ebc067907d07b6420a1dfc0e7032e191c36e866d21aa47c21d7c0bf00ae0f241d7824b0d361b7c32e86a5014a0afc22185c308c641f21d7c06704de022c213907d0a024202101c0e7017e070c0308295008200c48db86470dba18e434691b5002e080c1b783af20e2012c1df43a7832e02fc0e18061052a01041e08f3902820e9c0b6816f1c16021e04391b3049614f434e869b0db6)) (q (ReplayFast.packedGroup 6 0x1b641388e4d02863e421d3d25d02860e9a277c1c309de030c149868f22fe46c4351824b04e23e4c7c785cb035a0b02277c1c30526460c100445182da08a402d80c30322070c020829300c611441f384ef0cc645ac8f2824b04e2494a277c293038613bc12582711c9a3e1c339843b061247fc7ca44ef81860a4c34e91bf235e494c0e182712336170c23080852499114606186850792019c0c881c3008213bc228468583860a4c00180e71c9a3a3c138867104951146061829300c6198c32d91e50d0a1b1412581b104de09c415c808b1f1e105422844ef808a070c14984ef049609c47c784310d323e52277c045018606440e182930d3a1a7c8df9187235e055c27790bd07d242dc21684471f0e49fe138919aa4b3064434f91b1230e47740ab84ef19fd42f605882b1216610c428190bc840706440e1829304060324635816f01c619fc1a19259015649f61ae846b86120c6c3398c828407070c149846b0406092c138927d18d6496609d9258a4fb08a46f2813b23523932101c1c305261a748df82010612080c635813b014a320a101c1c305261a748df82010612016c11482031bca04ec0528e4c84070a4c34e91bf235e070c100860b0d3e461c06182712336080c09d918d24f30d14188446b83860a4c235824b04de0674928c1890c89145e2cc851b0a5207ea235c1c305261a7434f91bf230e0804184851708d6494293bcd030a863402235c2930d3a46fc8d7805b04520f9c23592539f26151c7c3446b85261a748df91af0186070c138919b040605bc071846a8a2f070c149869d237e0804184869f230e145c928d25118d5145e0e182930d3a46fc10083090d3e461c06182290a2e466c1388de524a34634923c34306bd145e14980410186018c0c891b123ba111c28b523586e648b2221c0870386018c22180bf248e494c9238443010e015c0dd80ab01b202fc0e1829324ee48d48298d8f04e600bc125919b0d3a47948de865900a6112c36d5235a4f202fc0e1829300c6477c92881c31a6a065c073923524f70d0c1b0523584a21a7c8c3923502a949e60e1829324f6363c13992792382092a93dc1c3052649d493c8d27027a46a469a52798c8e194c05f8273005e1b6c03b919b00a605cc2258e1ca4ef02fc14992750c8e013c8f3802f1b520f6c6d65275838645fc8e0927184020944933c3090389490605f81c305261b64125919b0d3a15b492043c7817e0a4c0318273005e0f1a923c443017e021c020829300c6015c32e926724e2376c79591df248e390c05580cf032e3d2c1b18309236e45bc3319249885e3d3a923c65d00ae021c221926724e2376c8ef8e43028a3d348ef8e4301ce065c05f81c300820a4c0319247061246dc347869322de45f48d8911b0cc6092c098826f0c8a05b40ab84f91e9d491e8ef8e4300ce02fc923816d249209c478082ff24e718a41a0524981ce065c0e180410526018c36c824b23361a7c8d8918723ba05549248343015e0d72923c0bf03860a4c322924b04de3c041258033248d49c609e8e4323523caa933c65d0886021c02b92671e56070c8ef8e430ce60c249278f0123be390c07381970526492c937c16d24db0d7c1a1867f82aa19fc128526b86860552925d12d2495499e32e8443249e021c0e1829300ae376c071869b0062191c324917f238219a4100824b04a20c24137866d068605b432280ab06c9498e0e681faa49f02fc149827124751a363238649238219a4128866da386043a28bce1d1f1e038c28b4443810e070c03184430cda356c13980b90d1919b633680c70172493c62d466d8386018c336925118b519b6068926300b6499c82983e70cda49a692d86d8a4cf19b40e1919b24cb172c82c526381a208a4886816d24c348dc02d525f9b5248ac7c74443810e19746518443018e43ec7a544439e5603240e182291e023d4413886d92336110c2e58f4aa4bb42ec2a3909aa4b741642a39046874f0e9c74750b7a16a150c34c90b6a4b346a46415257885a45aa221c44300b5495605981baa4a7356c928c2730d1948de0e1813923360a4c36c9237245636b42e5924fa1f636a2926c1c3052609c412588e90d3a46fc2cc82010bea0c24925c35706bd466e149919b049549262d180b105623d4a28bc1c3052609c436c85170495491e3388f50a48b09bc921c1892389460615883608a2f070c149869d0d1647940208063007219c428b4673a36e19cc8c045178072005c0f285170a6148de7c985cb0a8e3e3c1f38f8688d7070c149869d237e0804305868b0cd6479402080630072005c0f181110a2e0bcc23542039c3e172c2a38e1d07ce384a0e2c34306b9021e0438f0b0186015c1018cbd038a35c41398171005e01dc32b8fab237a48dc0278ded0282477c72b41c5838a3eaa920d1bd23cd48fe8de804e838b48dc6f691df1cae050406181c504de09c47b582ff0d4a05b41df91e71fa23f3c91ec0cf2327109c0454fd187b63f4a1dfc0e70322191c91383bf02ad1a96091811b011e009c1cb81fa838b050401e80c303220a4c0318fd1038a0014125869d236246f435291dd23ce0afc1e484450b863f3c06786a0838b0a4c0c880c30282464c073804f0c8e462c91391c119ee055c0aa824b0c1a11b41a281c49fa30a4c061814124763dac17f816d024648f48f384911fa20f747e9523d8526) (ReplayFast.packedGroup 6 0x21c7ce420380ae19ec1018fa31d963f9466883b11e3a401c7ca9027200e02f40c8806107514036030900981ce40221d4c0cf0532070c0208427011609bc12586d90d3a46c429e91bd23ba43fc8f383a9203d402614c81c30082013c323917f0cb618e491791aea00f051c0a08df923be39827cac0bd032201847ca864723ce0f6c8154f95853201048bf865b235e10b429e9235203d0ec67658fe5235248c47308df9027a00c40308197076240ac065829900ce401c02a864722fe49d48d780af1f29401e0658e8f87921a4e213845c8d1b032c23143b18196019c81380c105320104027864724ea196c0578692840719ec02b82031f3a3b046658041052a018405f868d1bea477c72e819701ce48c478a81410dbe0c24747900507623dc480582ff23be397405f82952012191c327918b0d5204bc91e900d1ffa12649399006a01b09bc15f85c30b8e40341588f870b7a152c2cc5009a3ce0f241ee83d5200e47ac7fe43b1828201040df919d0066191c324863d231645fc1b7812f242e0ec429e922d1ff93a3e8ef8e5d1d82065c0308e8f1f1f10bc8044e8f8282196c32391e70d8b0f6c80546a3a31a043c350c2d7068d1a360188ec1017e018414a8041235239740cb813d242a1a6c18486470cb647fc806843d2011111605583608407111406791f70cf6015c3468203192a42f46e691df1c6e0504228c6a30d41080e22280cf0d1a47dc02b820308a2477c36281411d1e477c06786a30db214f42a392328d43030c06781c30526092c8cd869d0b8646f48f383c90d411b168ef80cf07661a8e13791928767064406181c300820a4c031824b24821b6434e91b11d1e14f48de919723ba039c67b91e707660f241e2909c88a3492c0ce80cf0d8a4942222c451019647dc33d80572162111464a8eed217a37348ef8e3702824934777444588a2032c85891f700ae111410144f986e6445a222c1910166070c02086a323be13e40a681411d123a2c2228e4d1f1e09bc7c8c2ff0922047c01380f101de07ec29c85f9063a49ca7c7c1c32336172c74744f98d46477c059924f1f223e3c92684f902da02047479099077e479c1e483cf23d24272352c373073113e613791df032202ac0e182930d4a393407386df061213e2352c2ff0d493e3e8ef8f9104de493c0c881c305263e3c74482ff01ce1b7c352830924dd494e015839a8d471a8c9259251249b02cc055829307b6479c85ad2750c8d42c62218eaaa133030c84c925307b60f6485d5099818642d485883bf07ba479a7c8c1910186070c020829300c6092c36c8f910d3a46c429e91bd23ba479c1d483c9078a4262351c6791c3911468fb867b00ae1a342288c95217a37348ef8e370282493c75986a31ddd42f60e18293028e1a6c323917f238208041a4825088a31a348fb805708a2080a222c29300c609c4019824b23361a748d891bd23ba11140294f918526018c125919b0d3a46c48de91dd088a479a228c19103860a4c92691df08a23a3c0a080e70dbe493c1848f9324de3e42228d1df0322030c0e180410526018c033925d02823a241ed85cb233609bc0458415217a10b42188e7f08a23a4292ed1df0186493c920826f0c8a05b43518f8f1c9a0f6c929c3bf23cd1a8e8ef80c305fe1a8c8f383db07ba3a2485886df061249ca351c1c30526191c8bf91c10d45493692692518cf2387a926c19d0d8a492e0a38141235236ea362c6c524811a368fb81c3052619ec02b8443192a3aac0d9923102da37348d480311c6e04f4070924f0d1a1a6a33dd0fb0cf5449614a85430b8e449490b52478a8e1b628fbc0871d7519ee02b867b1f46409c033804501921a4c76580611fca0a640e1902b23ee3c740c880c51f2a45aa8fbc0c9037547d624e81308d2710c43494f958a861a4e34c902c8cf7015c3498f9d200a031c7608061052a0104064804500ce016c11483c920163dc42e5867b04de022c20a81bb1e2a06447ca90bd8cb647d27cac43101620ac4806467b837e0a5415f86a7237e485c2a3867a8d271a4c75d8eed0386031c1148eef1d66172c93f4693809a080a28bc05b008a019c0e18f9507ce08bc934826f0c8a022c22986930a2e166429390bc9f2b016c0228f9504de08bc322808b00ce0e141c88393217a047c01381faa17b044c85bc1e900593e56061919b24ca414a2d1c0870886067402d85a307ce1b1493445a38886030c0c8819d010e070c020829300c6168c33191e50d8a092a2d1c443010e070c0ce85a30d8b09bc9284693924e0ae44bb45a38186466c22390528407110c0438057040602ac06480cf19f6030c0c881c300820a4c03185a30d03198c8b791e524e1168e2178cfe89f30d941a183570cfe0b7c17683a782da046a101c057010e110c10191df074e320c06181910386010414980630d02050c67e86c523be320c07382930b4632c417f8f9102da49cc18491b70d1e1a4c8be911b02ae04c427c8cfe9f23070c322924b04de0c248fb45a3838609c436c919b0a7a170c2d18d031f0f0ac42df46c58cc645bc8f286a384020944342c309248d1a0602b80870886080c8ef83a71906039c0c881c3052611ac9378057010e110c10183a708d6492c11844ef885a10c46778d0308a3012c34c43a7a3be030c0c881c30526016c114868102da1a1433f834308a213bc1f383f1074e))) (q (q (ReplayFast.packedGroup 6 0x41c20acc0e900ae334472682990386056406980cd01ae316c6518171032236ac6418cd923be3dac635834301c619fa6d5c19105460a640e180e724f619fa0accdab02b23e3e64191a919b1056666c829902b2316c7bc8ca3196305c41e3822519610566073819705460a640e181590cfe0d0c93e415980ce065c14c81c300c601040b6815904de092c8d8808923ba13bc2138cfa9ef3482c7594dab9b563e3c14c822b1ef205c47954f8f853208ac886816d1ef30f1c1138f7e9ed70a8c18d835c9b5736ac03380451e3b0a8c0584ecb8322065c7214ebb81ea0d5a340c2990386018c02086809d670a8c14c81c3032e039c33f834306ba0c243394e61808a019c0584e4d9bf2325270ec041236619d48b791b69bf308ac7694dad8bb219626d5c22b1b1d334667280570d2308ac81d424f832e39da0acc16d0c8903a602b8ebb1f3a04e465e824f1ae200bc05a8fb905461a446d48f0b032233446d680db1f9e3f4402890d30c8e08ec913815502b203a46d54dad85363f540c880b5005e013c3238649244e195403b826f04760b440aa81590bb203a47e78dab8a0213626d4c0571b13035c0dd4cd180ae3e7409c824f1ae23aec6688cbc9acb144429a4cd18d2202d41e38f6b044a3eaa348c16d02e23c2c33dc0d70365093e02b80cd00ce04e465e803d1d7601847ce867b1e16064405e824f1f720a8c34880331ed60a1404584271f9e0b447e885d723ce3f54323829b0862196a348c0bd0322013c323918b244e1b1472b80e70d22499c0aa46c5808e02c2127c0bd019a05b44e58f6b038200cc322804f04de191c91d91c10536093c7dc8fd50686460233dc67b1f551a8e15186788cf71a8c0338139197a015c33d81851bda00c43628647009e01540608fcf1f720a8c8ba8fc307aa3f4a362cebb01c6462c9138fb9054646a48b38e5706ba065c93546a382da19ee02b80cd036519e61b0867186c60b941ab413982723eaa336c16d01a6016c1138089072219ae08e812301de0c0232cc5bf0b7a168e2908598827308ac02bc13900ae403a28bc43922d511463558696888f011c34c40578272015c7f64443a4420e72220c329064217e21d9c2950a86171c2d743a58a361662101c66b0cad021e290855e80af04e4769808703860a5402b82730496479432c80b900c6010409c8443032205c433183a500fa336487d90530882466a02bc1391da604e46c78443010e04e402b820319b20ecc0a381411c02478c73443b38766033c829924d20b10ece22890530a02415a101c067088606440618087052a04e402b80c90406016c2d183a98752011403180411cd203ac09b8309236e45bc33180b10562416c218843b20a60f9c82343a98386018c0a1905507d20fc492d904724ae414a101c3a90272021c10184428753032409c85a28407032428b413980ae080c09c8fa31d963f946c4806107523c740c880b7088e3344803802f076637e48ef90091cc10ece80383b2888f36247d182991d963c740b880b7078e08a47bc43c784ea48aa1d4cfe503863b2c14c8d890752334405a802f078e37e48ef8e61032e40340a29029036e05b41d2826f04ea3e447bc43c7876604f48d48e60877f46f43359197244a01421d2c02f016a0e921d9c17301c600bc05a81c30532013c3238649238219a4125825104ea19b21d4cfe505323624114910d1ef205b413a922b0176409c88f83e720561b642a3901e8273080c02b8087052a0ea406181391d82351c0e1827304961a748de83b31b9a477c71b83bf192a00bc0a0804e877f030c76081c3052a351c139824b04523acc01b86711ddd0ece0618175006a0f1a09cc139076635f41df8147028237d48ef8e5c877f00bc0b881910186013c3238649244e19a41df8df523be397407386df212a05521dfc0e30d450ece14a81c3076600bc33d43b38cf2349c8ef8d350282493c6b282ff018634d433c8d270282493c6b283b31b5a09bc223816d077e479c1e483d509f2367a325c5390bf1111e08d8123004e12440fd8dab0a720e541ee8599127104e606181391afa332c0b88229088e00dc7b84447852a08a48058f71037e09dc03b86570cb21a2c8df86a903ca488c90b41398386030c0ce8295008204e43628da9088e035432591df1a6a016c0b88229246d36a662d8c83006a477c63544478186111c8ef8d3504e605c491582291c99111e061819d088d04e60e180c3052a010470e8da901aa08a402d813924c20f9c36c81711bcb367c2a38dac8c970a5432f8f8f0c9600d41148de49c3b039c03080c318b609cc0b89259049536a60e180c3052a08a409c919b1b5205c4915925f0b963e4a6d4cda91aca09c48cd85cb1b59111e32f8f8f088e00d43254447832201840618d271c3a09cc125919b2362111c8ee4f8f84e248ac01c8d268d8b070c06182950cf6316c32581c3052a09c412586711b5919ee0618171078f09cc1d243a9810e0a5410183a91d82351c75581c304e602e4125869d23ca46f432c867b192a00bc02986db2336112c1e380d91dd919ee114910d1d6605b491543a9810e0a54020820300ae110c6be8f1501720ea466583b100c2065c8dc8d7d005e40147c7865b0c8e1b1402943b1a35239721d4c0b9052a08a48868f7102da06fc13b803700ee195c32c868b237e1aa40f29217057e159480540879d76) (ReplayFast.packedGroup 6 0x146c29d467f84ba0d4233dc2d7069919ce0e482668cdb019402f863e8ccf0194031845e8c7f113420d455180c2017c235c1a902f1117e2898588888f0aa41a78364878f010435a91ab22de1ac40069216875b019421b865a86ff0dcc1f0911686df0dc41ea8329876e483c029430b807e12748d0911d026106ae29085928273483c02841338a4216f2087c5c50a8216ba074c0f905be0592049c0ed02fe059202bc2710382466a01cc0570072024c1d68ccb1b123c540a381411fda37d472e91df1fe5024e01c8057012602cc07480bd018206ec7a58f2b021e04cc72191df1e7104ce0a28f4d0bb618a431b410f878e3ce40998ebb1ed503a619480930072015c087813919b2024c05980e900ae089c02d83e7207606ac185836e8357024c059805b07ce015c07482a324b61b64137808b08a60b4209cc22b0356328a087c09300ae04e4062810e8273015c09c8329a4aa024a09ccf2b0456328a049c039027236a40498eab028e05047698dcd1c6e477c76d40939b5204e4074803900ae111c1bf846b23c63b2c15180db0532024c0a681411d163a3493a86810ca610f421c8e911cfe17648ba83e505a2117c033826f082a1b6c69a40939d960a8c06d82990386018c7218f4f028a3d343408329087a45d41f28f53004a17641e1809305a111ae01c81391b5211aa043c5bf010e16f2277c52921010dfe235844723c60a8c76584ef02820dfc34044ef854613bc340446b88d6111a28bc54b0aa217e2235d1e31e72050473b444788d60f1c8d4844689df49247a5446b9c02051c79544479c16051c79c43c7878e390c0a38dba878f04f40a08dda875314ac2fc437f9d1210bc746413981d2015c6d48139194632541bf819119ca0a8c34083a91a0610f467f43a9854636b21bfccd919f6339414c837f019a0ea21bfc29903220dfc1d4ccb118b50dfe14c81c30082018c03384ef23ba198c8d8916f049609bc31c9277242d0dbe6ad8f011ea23d0c13a924686533d447a18f4f0a8e066428b413980ae08ac769805701d208ac113832900ae00e407480d3027208ac033869100b60a64795819107510ca614c8d8f1e563dfc0b883c6827337e411380d3053208ac81d82a31cc2197c6c783c71efd043e67d822b20a503a601c8139197a36a4785814702823eac6f68e5723be3ee2048c37f06fa17e201cc05701d2043c05980950072024466580bd018202d478a90051afa468c1948f71044a3fb2194cdf50062019c0df8ff3054645d47fe900b07aa151c02a8159a2e2485a048c057075a00e6087809501d2015c01c80bd018202d40488eab1dda351c0ac92311b99056603380311db60a8c8ba92751dca191c02a83d51ddd02460878039016a02f405980910376356a049c26f0a7a1b62048c10f0072030405e8095016603a402b80910126468c7a58f2b044a3c040198158812702440878039017a48c479c4091821e00e407480570122030405e80950126376c7a5803102b30a8c7a8815900ce0f548ba8f4282b342d402a40938182024c04a80b302b2380482982a3012a49d4323803100aa0f2407186670386024c1b7816d1d6619fc0888e69068611f41ae83290642111a1b7c0b30365056615192750cce191c8d48159006201541b7920b05460f2401880e3038619fc088834308fa0d7418e8317088f109c1d8d22107310dbe8d48f791d1105667bc8dba8123043c01c80bd1e72043c01c80e900ae030483e8e0b0062420c04a80b3012205642ed82d1010a11820acc0b305e5024615282c7210a150c8d7868d22de0f2432780548073015c726810f016603a402b8cd1007205641b78c5b016e328c66c91df01210dbe1158d8f017643ec82941598072056466c80b323be320c8d18ca3018a33ec07381c301260254059846b24da05b4179c427011105668f180950126056411581c31cd2039c33986850cfd0566115866c807300e40ac91a71d663e3a0acc22b02b20bca185c0b71b1d0bce6c780b71e5505660c6910c807302cc01c8c6b05e6056466c80b3012a024c1798ca301c6070c33f83432352320c8c18e1c85e733648d480919ef2320a01cc0b3012a06ec11580670546070c01c8f2b018a414c2239175248609bc12586d90d3a1a7c8df9187236e0c241ae8343231a38842a48e128073024404a8f2b018a414c1138f7f1cd2070c0738e0100720bcc34e924504950bce0e18041237e18fc8d7836f0a7a43f492d415998d605bc651410f81d2015c0ac86a31f063fb41518ec1021e37d48ef8e5d032e039c1798d7d005e013c90a86470612489c1d8816d02e219ec78a42f39bea477c72e80e7032e0a8c06682251ee206fc019919d242a191c32483090616489c32182f3076307140aa42f382da191413782f703c5043e7608031021e35f40b991a91cba48541858f92821f00c402786490cd23b0407182251ee23e4408782f307623e4e018804f0c8e489c0718197068e05527c8c0cd02da05bc0d98f149f0705647f94dab85ba0c02351c15900ae332c1d6c22b1fd9056602b86a302b23b6a127d1d700f1056602b80e902b2093c1d6903a8c730a942eb82d0875b049431c829903864674323917f238246dc8d782510c1649e2127ce77049e40ec07383ad0c7308947c143ad8532070c031804100664674323918b22fe196c31c812f235e0dbc1d6853d245a)) (q (ReplayFast.packedGroup 6 0x1140d681bb195104ce2af81330ac149c640792710e0a02a402381ad0376391a938c7d3101e02a40dd8705035a05147ad48738fa621ca937c6050b4218b2439c04700960124832904d1cde3ec424c862b0c1e21cc2a3906a9fbb02a40238fdd24de05140a681bb1c7949be7ee80a9008e39b40a081bb1e5d3f7605481bb1fba011c022926b99ba050c63e50cf9fae433c6338047008a49a609d8c7ca19f011c7eb8fdd808a32727ebcfd70282051c6db4fd79baa04f471e47d38c521f4a660c1411e611f4e7ee86ef1982012c024804524d649a43e98fd7219e176411a526d99be39bc09e8e068fa7011c3e94fdd8dde011c7ee862924d649a43e9c7d3233621ca660c0a90092011c0228cc11cb205040dd8f0e9fbb02bc02580490a7a16fc7e4d0cf1fba3f242a08fdea19f433c8568543215d433e2a38549219d3f5e0258049218e428c2a38fd6a4d302bc02580490c1e157c2b0863502651bbe93486ef24d702bc0248047065a184419982e506c149a619e86efa29e1bba933c16103111f160d687c4a4cb1bec0d68802a45706b4407470da4ba1c32375d22b0dd5498638081ad1015497e024804705ba0cca92ec04b0092496e28c855ea4b3041c40f52578c9a1acc1e783b5000e014292ac58f0b221562928c295078d493e14a916a8c7718ec90b524d8be617dc0ec524b85ca0d4a924c1bf248f0a7490b52458192016a921c0ab0b814906212923b86ea102a91bc0e302e6055a0adc4d502b504c60cb80e7026148ce01f819b0cc548c61c185f8a45f0e6c1cf849107e543f607b8136938f43f42d7458b8b160e0c206494da45e25344648107138d2536081810d129948be4788993020a2a42375c6e30e020434375522ba4561cb40838742a457041408187a0a33f011c8cf52279212159c483522580ea05f2911c5130a61485626c85e50b05186e2fe861aa417179429a52078a36095c2ca520385c6045c18244d989e213628fec085051547de1c4802c8b4701b403585a283f3019c03581f9051947ae0f9830682b3056402951e9897a187a8efc06d00d617b42cc51d78c1614542f551b385b63e72225c44b0b99469e036806909cd468e276870aa33704ac7375195889a14128c9c5710c3946360fb853a9b8f37546e381711a41460e301861ca2e3438c438516783ea0a228a4c2d5221944f616a82f6a23b019c034818ca21b040c17b50fd8d8e198a7c2cd9b04ea3e127bbc27504e236126b1cd6304e63dda85ec5130a65374e1218dc580d6371485e817102e6374a85ecdc500ce01ac68e816f1aa542d625b8cfaa16303fc0c6509980da01a48145081a1024264376810d0e05426608281030f454206372872f020e1d126d9cdb31a2605c46da460d8c1a452283ec4670956120a82dc0ff05ed4166289824320af0fe42c4504780ce01a40c5502b83b6470a814c47109d13716033806b00d234f475181751b890dbe219836ea04f07cc146501f80ce01a4753cfd31d4d3f9623484f121dd3f4e7e98dd702e6355a753cfe51d4d403e2318428a01b167c771500b89e2136a804c021026d401e25b90dea00b11a42414fe59b9205d46a14fd382de05c46914d5d82e635727e8c4f10fd93f3e8b9812c9f4716948af4f9d84860d1a0eac1d503ae17e27cac43306e20eec90384009f27036c2304f91886e0dc42a483ba9f1f019421a865a9f0706fc0f14f7f869e05927bcc0d701613dc614f827f039209927b5c5690a6d3d4e2ba857117792ede2b5856f0ace2eda7a8c46909b53d3e2b885369e9b144c29a4f399dde02c403483569e570ae41b3413982720ed2785cd2b028a344a18ac0d9019634a2186c30d0bc60c52128c02f082e01e20aac555042d054e0cb80e702a9002621b8581053602ec20b80790ca6470435c83fd07fe002400a83ad02a60942780d23f0cad3bbe03582a901613bb605f804e8c7b18f43244ee5807e465276dd1fd04913b2e1398ec18386092275dc1c104ea0922759c6130bf13a4605585bc9d1b020c1454e8b85260704138824a858317241604e6981e604da456c34f2279229e03a841e9143033404548898486167c7fd4875810a063a40fc467094a120a3f9c5110a651df60f983008ea303b40b247158b3e18ba34ec69d0ea2018402f871502f11a7603280610d3a34d4444469d903e3a34453805f00c61a7403080630fe6058474688a70efa0184032805f00c63a2c69e825d1bda2282426c2a906c51df643a88ad1cd20184031877d031a05843f9c34b0fe51df6748877d010a2132748ce37103d3a2e032806303063a2c4508e8d1bda229a746c8750c6a22b2745c875115a18d4745840709cd3a2e453884d80ca017c31f884c9d13033c2304715834a1c5273fc085051d39de2f385349cd318d44534e61819e022a72ec3750731395e23884929c9b0b7c1ab4e3780be018c3484e2183f20c1270ec0851c2705840c646a38bfa1a8a705c2d5062138061bb83989bf307ac0164df584ba0d5a6f6c59f0b0d376e28d85929b77101c2714dad82c213926d4c2d305ed363e28f802c9a6b13c426e4d038bfa187a67fc2a906c133ee24185e10c3d33660d6850c8bbf177c298487590ea33463008ccb895e187a658c47109c53256162920298b7180430f46a38946187a34fc11906091a763be8691857209ea346c1f706011a1612e85948d03) (q (ReplayFast.packedGroup 6 0x10ae215842518cb012c84e403b803605941ed804b18c231a4632803b08564272634c0a9084a0222632c06300ca3ff41a7907098c3012c00d8295053240547bf8fe28077064c0a380bd006200ec8b1471382de012c77443ad85324622101c20303261c041d380470096051c05e8031079202a422e8415009e109c3248d330caa1c4a101c701074e0f24054845d08c6080c1df83ac910b00c491f43ad882a051c05e8031009600ec2ed85d5009e191c32486550e26361c6d3829508420eb46cf43bf81523a3a101c0a907921174380804b074e01247d48203084e35ba101c0470096012472a80e10152117420a8147017a00c40ba87130406195c23e83bf099a3f1a380c0450096011c64083a70e024a0c650819301c204ec097866f079222146788c598a02497a442c04500963284054845d18b200d44424c59882a1954022804b110a1c4e0ba8712910b109c62c4713816e01e2384c035016e080a380c3a7008a012c1e480a90fa633cc26786ef0e0233c428081bb19411c0602580450fa633cc26786ef0992011c64080a908ba4a0c650813b09da1c24238842109c51b6e323804e8a17127438243a7874e0f24054801f110a142c1cc84910db60f3c1ea845d1c4d1b6e02283c9003e0e6424880a90e021174636450b8f8a0e9c1e48da3008a221428580470db6127462f83d51b811b6e634850b110a0f2463083d518c2105421c80a90092011c7138df11b82108421384630336387c69783710db63e4438946db816a01940248df1015e00ec00e86af23561aec32a86b107fa1b6c14c857f04de099c6fb4c61808a105421c8049008e00ec00d8c6d18be3194210842718d60dc4639854723421abc35d83fb09a6135463081672506063a634c885008a0f3c1e68c72910b012c02288851b5e38546388c689b5f1f141d383c91b471244266c6290999334e2d0915e910b0e9c1e4850b0f8a02a422e84210992122c2718629072e128c2788885112a15d431047c5879202a402480450f8a32fe93e84628f8b011465f87c51c66336a3e2ccbf079e1f1265fc0450096335c70d9048874f429428590cf197e0e9c6694cfd817e0a5432d8ee50c8e000c02743a799fa0f24054845d082a012402380450076006c6d183d51c5a40cc7ed8e9b0842109c05f8295033642ec6d78f8f005e08c4329807905fe0e9a6d1ccfd079202a422e841508c6170c0258049008e00ec00d8e1720463a0c7e380bf03360a5421084272136368c03284351f1e00bc8b2865300f209dc0b691151f1533f61e487d299a749fc65fd0cf0a160f243e983c9015211740258049008e011401d8cd319e6321c65f8439033634342a38421084e33f462e91a101724942867d0cf214942860258045235e4282867c3c90152176c23150a58096011486786d725024294678528187a20f4c68450cfa502433c8525281809601148938d0ca49f070c8b551af87a6433e1ea83cf218542ae14c91aea14b012c66150a1a24e34340258045224e0f2c6844e3387aa418270dc3db209d386679683cf1e51178e2f182f69987330c1ec83db2155330e85083dd214931c61ed8e1a8e271754719456189321c12285c0450ac231c494086ef0ac20f2402580450a16133c679450b8dde493c2b0925f0a16433c3898cc30a923862389c59b009601242a0855d0e2606b440e50cf87921bbc0548045250e118c8678d04a50f0f2437784cf008a34142ea8d0e998701240228cc29c33166c377804b0092157470c470d8e46187c8ac86210bf61c4c2ba870ca50b146429d48998ade15d444c4e2f835e45aa2b0c5610dde4a149439289249e38ba944c3d321954a1e1e486ef219d4a161e486ef07ba0f542678e2f809642a22b0c56107aa38ba70cc621115515860258e188abb15842f6855ca50702a40dd527f809649fa940c6ef249d49fe93f83dd07a6413a93fd04b07aa419a93ec5db0469080e0ba82029a8b351475481731ab135160ba816f1a8949ee02580471c8204f46ec52738bfa18b2930c4070b25493e25e84ad110148ae0df924ea19f12442684e5983c214da101c079040604423e2c04b008a335c1e68ce08e03012c0228c73079a31a2377c7c50dde1c040a08e590946141a380c7c50e0202a437781bb1cb2128c8679265028e1314930922b090b119c24250cf808e391a194c015000a0ca23e2c047008a322437787c5025649cc40747c5815206ec0228ca90e0202a437781bb1cb2006c93287c5098a21cc08f833d219d1c0692f8700a4f3012c023804519160f3464052778096011465583cd194149d62888530a19f011c02290cea4e3181c31841278252049c8bc525f8096011492f90ad07b633d292fc3cf079a34427eec3cf20993a7e08384889cb33a7c3808e590096011468583cf21513966380843f1cb23a7c05480470df63f7419e81bb24ca1f24722812b106907fe8ce864703fe196a74fc701087e1f4c72cc04b008a0fca439c6110676497a3e9c7d3096212fc41a47d38df612b438247018fa61c0443980af067a0d8c84647018fa649c402392771d2a49d4023804b1d0a0f4c05481bb1c8e02f40a69265094a1c04023804b1d0a012472c86170152479c74f864f0722151c34484610b8615f293bd271093221cc19e804b015e0d8c83b52758096011c0228d0b1912126467a5271a4e2203c38292738152) (ReplayFast.packedGroup 6 0xa7c016828f01f2192a39dceff1e1213840a7823907ea06e47c5894f0e7638ac718845f135604347bf8f36935719ec4d54e319d96296a39dc6230c4a38c439d4923834a248a4a7cf0903720e7477f806d1e26053c11c83f503aa3c6c136829f1f1218dc7bb83e1129e38c622f894d10f612e42528954929f253c74b8f791c613e2e1fa814f04720d327c4c28f039209b415585dc8e77253c39d48038cf62d1a39dce031baa140470346eb880608e4036816304b21bac42f8f888dd709640b1814f080601b43758393005a007c3cb873b1efe200a375c403073a09640b1840300da00b4025804507e61bac25184889f1300b4430c01f1065217e03683f5072600b4430845f10bd3e0e375887a9eff04347bcc1a902ed3dde31a8a590ab93d4e25a84a514e922f60d688bc9e6f19ec85a8b229e370754136852b015e17e407c802c9e27073c153826c9d2f2c7c74b867b021a207c58e4b1f8cf62c7a784c0ab04da009c0b24eff81da0482776c1a917153b9e25a84b7094a2eb276dc4b5094a24c2765c10d09113b0625789489c633a5c52d4e2b896e129433d8b38952319ec59848a59522117c54a487b9bba388c2808e2a8eb31d64452887b021a16942798e309d5f120c750c5e905ed3a5e33d8ded135d296e33d89ac94b30aac2de434d94b616242f38513069a296252dc34b14b53a3e25a84b714fd1eb63d6845f0f693a1e25b84b911f13a0e0d4850c877f159c1df4e818182495a6b1cf771ac50b0606382c08617066c185410f8876043a72dc5f506a539562cf921482b706640ad4e3380663e0a716c5671ea5387e1518f789c3710dc8ec4e17808646826fbc02f21a537c607981349b5f15943f94155855e05526d1c2df06a136862c6913e9b3f0a9c8754d099a12022a699c37508191fbe69987ee9b0f08ac2ee4d5d8a9218ea26fc5e509bd35660b084e69a97058469bc4e50bee0d5a699c06100c619ea684c0ab04ce00ac2064d05853e08c2678c5150b11330e0b088aa86530ca41024c818bea157a63dc2df06a531c6155858f0b7518ee194863a8ac315846ae8eae98d73f5c66e4c698e4e1c0c254870698cb15cc2b6857718852eee2d0859f17752efe5df912698c30d5c13f912e8daf2efc68486d71a192efe8d78cc2976f15942b98571177d2ed65dc8bb717693176064808898b3096c14648ab88e2139244cc5f924422216292802c8f8b0d5c1b2474f839e44ea391c0fb09c205aa389c527080a164a386c0311dd9142e0e38216899b0974143442b80c2039c0cb9178877f17fc30e43ad85aa17aa1d3c549248d007e02380450856007c1d383ad250631da1d6c3d5008e4a0c72443a7808e10ac00f83a701fe0f240ce83bf079e0f541d6818f1d2e011c054804b0092118c2ea8d371cb63a842ae81750a921d3a1d6c3c9075a13321dfc3a70856011c02283bf18aa05d40ce801f01fe0f24054818f18b232142318045008e012463d804b0baa322c2ae85470e9d0efe022842b008e0efc285470187f645dc0ab450ba4f23212266c047079e0f5474b442b8e020f2421587c5003e0e9c0548049008a1c4c285813d0e1a133431487232506326c6528547115622641cb845c8e4704f41e4804b009215740548045250632942ea84628e1b01149418caa8a17007c285842b09461c32389c42b0792133c1d3813b003e142e28586ee8e03316400f83cf250649da371c5b10ab91a6e0c980c31dc91a4e18484468ac305d40b78d4a88570e9c215813d003e142c2b0842b074e04f437787228ac3007c21583d307aa1882215c3a70856007c09f8560885710ac02283a701fe1a4c65383c90d360eb462e8175031e1b8a34dc045194e31646824693803e428402280a9085606e41e4845d077e31740b68415033a342c1d3803501c2007c24e82bd101e19bc32a807901720db2215c3a7008a04ec9418ca6875b02a434942bd833612740974203833604b200fd283003d00ee15c836c803f1c041d3804b00763ca41018f1b003e0af47a4804b079202a41ed845d1e890af602583ad1e91007e02580471c82038407f927b00620f2400f8d59016a0af4215865700f210541128eff233a1924334811108fa0e62215c04b1ab202d407f927b11090af60258d5901fe49ec018816d1a8a3cdc00d81650686012c7bf8f13057a09d41128efe857b01240258f0903860a6405a92390491080e1d3804b0076012478480ff0e0249ec00d869b052a191c8e08f37040605b415e8d591a8a3dfc0b28f1306863b2a15ec3a70e0200ec025820302da03fc93d80491e121a6c32786a9052a02fc054864504de0da415e43ad87b6109c7a242038096011c72080e101fe49ec0248f090d3619243348655017e00c41e4811108fa080c7a2804b003e0e6420a842700f23562101c04b07b63d2201dcc590076080c38083a7008e012c74080e1028e02f401883c9214a013c3248669022211f4264403b84061c041d38147017a02a40258049003605b40ba816f00763f146d08ee70c8a05941378343075a272c1408f891ffe46740df82991db50eb600d81650686012c0248fc52042318434d864720e647047bf8ec11ffd00ee380804b008e0f6c743870107b6012c0248fcb074e05b438083db0e2605d40258da50e020e9c05480890c8a00ec4e5828107b6012c215842518ca3e3480080650759))))) (q (q (q (ReplayFast.packedGroup 6 0x17f430f84af13894a8e94782d305ea076c14392a1856a4a7e0d4836ca53b452c5315291a5220be294dc2cb050d4a6615a8286a52f084c2af529581120a2a77fc2cb1dfd4a3e0d48357029e4a3c2355293821a49fa948c5e9090d4a3e037917b0515072e0e58d32a51b076c17a5023a0462aea945cc5d051d4a2623c928182c6139293fcea1090d49e62528c1c99f7043467d5105894a3e0e27985068c970dec20641cb8c96352c0e54eff83ea0a1a338c1670ce1293e23685ea9017437c57c4803a1be293a0e5c64b03960d541ab82e5250e47fc1b182c50bb9072e0e588028e87473453246eb82ce0d5a0e5c64b1a6e058c0a784030dd6072c405874324fe3e0a0e5c06d192a49e401682870516072c211835105621772375c64b1a6e18d49408eff1f06108c3754f8385960a2a375c6eb220a132c7c152878846176c145528180da192c69b8163080649f293fc06f08d549f664a828724f7079c0165279992a3a3405852778c2a17e2129c391099e094c93b8473082549de12992390236124a92fc06d21ba124c1ba811500593c263038b3789f618c2595c611067a18aa58fc1a50a192bfe27891568b0f01b42c34923924626d2558c4bd14f3130449a4a598722133a466c1a9119920f641e89ab897a130449c483d978612b4615475980da1d642494803a472059a3acc0ed0b0f0dd4016434d89e63042129c23900da0fd4238840309ca053c41e8ab1069a02140af8391166e072412981d50eb20a3c058911701ae034c06d8875092218dc30786d7072e497c53c8a7a869b0e5c1a6847109ca20f42c383911356053c11c83f5100619ec52c4587869a11c4272883d072226ac201839708e213940368f091e26053c11c83f50372161c0ea826d166e0a7c07684930c52296e02d82348b0f183c30886231cae161c5958a5b163e06a457f520589e63cfa57fc0ff09222bfc27984ad1eb50d3623884e5107a053c11c83f5072e0d3259ec0ed02352ca61bf855c935711c4272883d1e122ac44d5802704da481415584210bb926ae23884e5107a01b40a7840304720fd459b839103aa0e5c2fd863524ee200c22f89ab23d22ca24d5c67b1355200e4018b2b0cf62cf293bc3f506992ca633d8b28967b38ac59e525f8b0e2cae33d8b2a8b0f19ec2c35257895e437a41ec403047201b41fa923f07220e5c41e4843803e210a41ed25108be007c41e5251803e2102923c0ff1ef148fe0b18259005948e60148412a42b053c33d51d9987a43546155115a22a2aea617c5a5185d115622a80b0a35f13c426c91a18bc218c28bdc2b506d92fbe2578beea2ef08e422f513f83b644ee165828ea24f1824317511588be2aca875c11f0319434e014811ea19f0e0c20950a588ce305a26fc4df0b111eb60eb87ac9fc72a3c7f18a94a14312dc6815023a046340a84dc0f302cd41ce06c8462a04712a45505021829e3de2805c5191f8d40060868fff835205f27fec5110aca14c27f1ce55152d3f2e2788e249f7b3ef4605427f846a09fc1194fc78c1e15627dec5a118092ef62cf85a51779301e2cf85a5180d3e2e27884f317d93b6e25c8eda9eff13ec8a74bbf8596177236bcbbf0dad29e622f8a788c97192c79bc375082538ae2ba915c9c3b13c47de4b3b89e2453a598c1a90a0d2296234900a8c972294325458788be161c59f859d1675296622f8ded167d26ae22f8b40914b02144d588a5031926ae4d5840302be021452c8b31051d29660368a5896632ac4164920495630074057826c94b3072459b49ab82c23874452c4e510c703c408f47a5903e1e923acc01d03923254147464b84720fd432584e50bde17cc23c875910c622945988ab114b23c4c201823907ea26ac1c991170ac637b46788c0696632a546f68a96914b100c11c83f5114a2cc431a8e2b08be3cdc6688c029e6f117c5f74b3184722ac63508b30914b08e403683f51f162292431c64b0eb23c4c27284790be617bc232840300da0fd44318ab11e6e29647c5823908be156c6f68cf118813cde715823907ea117c31a8f7e956308e41fa8f3715620e4c6f68aa3226e29f279bc23907ea3cdc715c421084a38aa79bc45f1e6d218e325875910c63c6a7c5c7ad166d218e11c886290f32eec5e0486390c621e4086881e966f09b4057802c935b043485a48798d4226b2431c6a1166d1eb60e4853a8eb3139423c85f30bde1d643d648338952316a3acc259047220cc52c8833080601b41fa87591f1600b46f688628eb320cc201806d07ea21e4090802d0092012c2b18ded0eb121e643c802c95ff44f457f4f91821a44f2419c63500da100c419802c9eff3e347bf91cd13a13e368e68c209f1747345f94f898952437a7bfc4b71eef0434241485fa39a30aa419c01f1eee217c4194f778dd6340c440d1cd110121e68e688789563117c2c3859f15611eb6272825908f208e420187ac9e6f473454e47ad80da0fd401687ad07262a4278dd1cd15413a5e2f284809c63076c17d464b884a192a600c4a518552cbe08682fa9523007c3cb464b8842192a4d5c45f1bda300239dc4b5096e2f0a375c4b7094a2202325c4e1080601b41fa86eb0e76192c0a78239114a2a4422f867b165d1cee375806d09c2100c39d864b9356192a715ce2b0bba3dc429d4e2b8bae0aac8bd828e935717b44a7c1f50a75192e0ea826d015e) (ReplayFast.packedGroup 6 0x12b45e94be98c6a2fa461e8b89178613c42248509035a25e2557c395072e2abc96d8cd11a0612f45d152dba35e0fe468184af097a2e3a557c5fd155d4b662cf8632a5a713044a950b3889242ca95ac613042614642ad52a389e62daa94fc3f9254d4a3e17685f89c6303fc718528785ca4a1428c8613225e17e403490dd042a42c688b855e86d714641b54a03986e2c14609859f0c12280a1b5d00b0abe0abc2de42f980da0dac325427d85f209f403790b09fff01d47ff527d85724a7a923c4f30a0948fe2d085d185721742684cd4b21d634228eccbfb163230128e8c02d05d622628bdc4f322b53d3e30285a114052c66278926e907b07847a7417982f220f4207417982f2042c41e863507ea47646818391135520f631a883d1a652abe4d5861e907b05e4085847109ca0e449288403251201b41cb8425005a0bac8bd883d155e2aec7158a7a907b11c441e91d1228a340c6238a43256e2c628e8cd03188e290c5e18c4d03c23daa8bdcc95247e0a2a8bbc5c10bb905e631a8178869b13c41a6516d98662cec58751458c2614942fc511586c645127c1c4f10c613aee02d82369d070d5c1a982a904cd2ace224850489b317a426c417982f23cda54ec1e10a6916262c48354934b009c175889906a223c630983628b1308e42c4482b8bea0d4240cc37507351efe2ba861c8ebf4a9c5c345e38a3e07ac29d417982f2042c1cb8d3288d7178c30f42538a3e07bc29d41798216330c129847109ca1d7c0bc83f50f7e20641c8846b130e27040f0917b22da15a42cd89df24122694109881da34a1572235c46b1e722832235c3f508e2139420a814f068645b422f829b08d63de407f81090926128c7418f4d0176078475d91d100f520663df810b1986094c23884e50ebe05e440c8f39130d2066129875f07ea452c5ae841d14191efe085875f1706330c4ee847109ca053c0d48f7901fe124c61084a31f0505e60a783f513d6265c5598a6f222a06a495a81788f1f083429281d88ebf042c66192890d46046c72b472d91e2438c54e42538e5a34cc201810b2512330c03683f504a64a1c3c7875f170620ac923475f80da0fd495189dd0ebe491a3c7c7bf14de4a3c4cb472d9a66100c085847109ca053c9448cc304a61cb43c79287103201b41fa916d0b3616942ee82cd192a4804025855d10392066036881924f91e3e66192a31a0612f42578391137d1cb6201806d0e5a1e3c93e472d880601b48bb872d24f9491e64a8b4d22d945de1fa81a925a645b49239176a51f00b4175928e9b5303fc6d452d781fe395a923c4a3248e395a96ad13d21be03fc2518492a5a7452c4c952d183c239da967c2e50c2217e2966c5f10abd4b2e1b18350a5930b941ac52c79a0613044a552b9895e2fc2958c469255f119c60c529d8d8e1ad273bce7705e945ee4c3917b13b9042e0858f36a52f053c11c83568bff17fc30f52118b4a181431651e9896a0f028dac1e121b546b616591fca2f7078485e4f638be217d42ac467182ce19c26fcc4f11ec519c6338835497e710fc5a64a0389e618b20e5c2d52369042e31a81cb0216280c699928900da27140b08d4b09ca17dc1a982a904ce00741b5c36b01612d362cd85dc940718d46998a0302160e4c5f98b6916c62d325f9cd331406042c036928908060fd45f9917b181a219c9538df9181145ee69983930bfa45ec8f48b9ca2f701b46999289072621842018d8f03b645ea6c7cd8f0a7545ee21083f505ea179c2c1859b22ab45542ee4bf39a66280c0858393153229cc5b1c5fd23d1280e31a81cb0216452c8bd8a03235a2da45b18bf2a35b340c5b44b639e722d8a8bdc10b253945de2cd850d087e45ec2ee410b8c6a042a3b2c6092395042e0e58d33021643ac1c987652142270489b89d6a1d74a240b08d4b09ca17dc1a982a904ce0dac00e8eeea0470b94810c61306653d4e0ed853a8ecb34cc085839321421d940868f5307ea18d45c48b55096a120c95385e9170e4ac417c4f538eca042c0868d33072618d477381a902ee4abc24147659a66042c1c98f530eca29827a9cd332142042c1c98f530352141c2798635154937e66fc92849a6f146442fc613252d042e850810b0c6a217a085d0a10216072c1fa90211a6e408c79c92b8a04718d44cb50218c6a3e3269bd1771a950dae04090ea821734cc0e5810b06d626b469b902103c22cba810c635148534de31a8c4686d7072c699810b06d60fd469b845f047204348108f3983c23d3269bc10d0c6a207c610436b839634cc4d6810b821618d4811410b82160daa3b2d13714c90dae31a836b148e401c5374763859e48421b5c3f5258e117c11c8d37029e1d8c1b5900713c5042e31a810b214229ba085c63507ea4b1c22f916d047234dc0a7810b0ec70dac4f5410b85ca08e41a8835b05361054085836b835211ac139836a82171d943b18f390b4e455c2358f79016613dc08591aca58f428455952c58c164722961c1e11ac94b0616a9138a57f166c95ec43f056a177295dc59b224d4ae631a8986a56f078490452b584ea3d32918c38124614ace942855d04321772958c1db25094abe232814f09c9408631a8d3720422832953c5150b4a160a684d2a71a12058487552ad8b361572955c1e1255301d413e52a78052103220ec07508394a9616a928c97e712bc5f949c5939e)) (q (ReplayFast.packedGroup 6 0x4b3a2d4c6350f410776893914f22720da40ee85a90b4e13dc7174b07a35e229427883f9229e2b8251bc7a106d628dc58b8519160e2eee0a7930890631e84307851907261f4c4184b178f42183c28c836b259e2c5c5c9815d218a1464967836b1c012c5e17288410a3220c251bc63506d62f6c5dd8c0b146e2c5c0a78e8f26152eee1b58bfb029e0e4c5dd4bfba05e0e346354bdb8c6a0dac5fd8b93029e302c51bc8a517b630ec61a8b79146e113491f4bfb87260b94874814f06d62eee60588a5187630d45bc8baf146e15b45dd4b0797f62294583876518292fee5fd8b3b15e521361ab884d06a54c363028ba690d31bbc279886897770ae486c85cf089e2eea58cc02713492c5e5838b1716322c42985cf5324112e4e17286111d0600ac5c95309a1d214ec169928c98d702bc1b18c6aa05f0e4c3e9902ea18b0e2423d4a7194e24312983c3f508354c162cf86090c594c0e2cf862ca58f473461652af81fe06223d0cbfd02c21e8495790e9071217dc20684e8a55f2ff43d092ae9a13058468484e6a55f0dac0b08e5d1c0213a27f2d0e905d60bb48fb4bfd8f424b1c7f2836b17fa4abc2528c18a55f4abc2405283841a157a7f2d283260630042528fe517ad4c0e1e0928386d64a0a963caff21424b1a980cfa316ed2f667d18bd8a58f0dac96352ff829e229297ec1ad06d944c68988b9b16c62ff2898d13125054bee083893ca3b3476474152f983120634065808aa50730345ca8bcaa4bb167c2e651d980560e6220cc3f9083144c668184bd171a2e6c5ca8b9c9d67146475950eb8a3e14748624831871a20c2817ce8f0a760e3489890c490634974418853a98174764605500f85aa180c1874e8f8bea147c7414c6b86a60d5497b82eb1565269608f865c91db30347d18c08908b211453f84b51531211674784bd14e51e863d0836b21d51f4e033806d014e403a3d2c41308511e861b5884511da211407f836b0fa64a0c3d287a091db0e34172884125c60d5c0ae811e908b1f4c1c9838d06d64474971884515222f8c86288ed06a20c745c948458fa60e4c4228a9111db0dac1c6902e908b0e3488e92e306d618dc08587d307263b9c26382e506ae21141b5838d223a4b8c172835702ba11ec1a8835b07262a440c790c5134a109c922813507861b5c63588eca5ef01a400c92dea187430c7ae850121952e4e013847b17254bd65f1835084bf00740ec825f01613b9e773928712a212c45fb52e38f5a2ace97190c48fa70dac1c984c715660d04941801b008a011c05487d3003e047c0dd8c6b0df54a0e8e8836b07260e345f190c5004e147c23d85f90c2a363c3d681c706a247fc85cd1170ab940be88e8be3218a009c28f847b0bf218540f5928495670dac1c984c71566006c05487d3023e06ec0c7842710f6218400f81070df52ace1728841071a4314013838d14e307ac6c74845830206ec22b8428908301a40118e82906307ac86247b597ee12b45d0479d826a0cb21b5c397071e0dac16f8119223a0c140f8902f250643121b5c397072a1e7431a845b19860e3c422836b25d61ea43778ab52182122c248911d218a2e4c313905e8f3b330c1ca838f072e1e7416f8119223a0c140f890c5003e20c4420883907f2435441a479d99861e723d4c44d089e29c23cec38f072e1044422839515664bac97891d1099e2f8c85c87a90f6a0fe43ce4ab3908a0e541cb8ab325e7053c874ce830f5a0d5a559d2f125d643a45598a7b172a29da874ca85150611b487452f1a5e212f42568aa4a5e329fc2578a74a5df2aac2578a9aa5db13b428250b38abe156410885bc956b2ad447684b114e92ad625f84ad11dd0dae9758ab52166183c894836aa1672a245548ab914fa0fe48594ab595122aa455c929f15694bae27984f115354ba69708d02a5cf2a245548b9515714b961de855ca5c702bc13352e1898212bc47750e9950e43a454248f79546438c47b50e9a3aa43a454150bf89e216941fc90bea5bf0d4c1aa806b17c54b7647584b114654b6e034806b06a94a3e4b384b118314a1e26084af097a24c28e8c0a7219306ec82350c597c600b4843c15d1d0540be88e818f0312022c0ae80a900593cfe81790890a063cfa817c4ff09fa3cea5f4c501205d2f9679e90870a0242325f1c2eb05da00b25eec61f1763180c3008acc8cbb062432e818c908b330c4224b9587f246ba5c9c2eb0a3e17e2557c3f91ca921161ca838f072e2abc5c98be508b62e541ca884517ba13cc30384ad0c5a167c5d84bdd872a2e8c25f8952908b21141ca8be30a0a13cc5ee4be3889a11245d84bdd908a0e3c20f850d00de06740c5818f00d205742478491182e167c86285b91832183c92e91d0908b0e541c7839717be2f7442288491722167c2278bcd09e612b486490c10b72122c28c860f251e47425cac4f1235e0fe45f192d9072a0e5c5ca84ad072e2f525f1c4f124220e541cb850517c6167c227862d0c0e2e3a5f1c39717d62f8c5ea860708da18b4250859b0746402a5f2c63517ca2f7c5d98b7d0892259c5f3c4bf19b12f9627891af24220fe45f28859250e453c5754b93955e0e541cb8be9172630ec5ed8baf089a2f4e60a8bc189e612b42824b93872a13c45c98bc1083e1424037819d0316063c0a780ff1d42136a5e0c44d08922f025c9c395072e2f9c5c9844f0a0a) (q (ReplayFast.packedGroup 6 0x1f4637790a112c51f3608c8303060a44bc0a788810fa2250442080c5067207a454090df23aa1f345394a81894612bc26084930e0a437253dc6010c062be23e8c88102320c148978161060629dc19c8119060a44bc0b089411082031486f87d114e529de25792d29103046418280c5128221044408a7383d242dc86e8493070e133a4b1c6ef12c6340a538c36305620ab42ae486990d2139a377c0c5239a1bbc8a6895c94cf47345814a3983b63d3251ac4f31831219e2788966900746d440145cfa17a173c1388866945f08e450ec59b0b09280e0a792ae93e70b3c22c85dc92c71304760493f867624fa4a0c027210d23d630384fb260523a61fc845e90bb0bb474140c5818a23a442e88f5172a47344b148f5928223d45ca91cd16e123d6278927116b12176474885d11ea254e8e6914d12a5258e31a8c28928313c44b192711281258e27881ad0a0e12c431a8bd4929313b44f9493f82320c0a47ac63516f523a6062885d11d223d22f0c5e109b523d62d3893f146a49c45b848e990ba23d42788f2b1292287451788e9089a28da4a4c4f11caa0fe446e8a03142d23d64b1894911e928de2588504946b13c496c4a3189723a7a503c4f10c65258608382fa925f0cfc31540c5818a053c31a885d125e25845038a3123aa28e2503c87312c6475496c8a2e92c721cc4718a031455258650291d5140d24be062814f10ba18d44978963134a25844b28c17140706b44f9c4b10a0d269627884f3182d258e4a488f512c3468426d48f585724bf44a988f512c5252615c92fd111924be31a892f0b4e24fc8ea84db16e21784981493f96d623d45bc492f96e647545bd48f58c0e4c0a44ac59f10cd21ce278922884fb078413e40c5818a21cc6d4865c911b13c427989528b4f13c495140c590ba21cc16f92eb23a2197417682e5026e18d40b683431e36223444a8ab51d32423477b9115007e054c0cb82b100c202ac1489187219a06ec23185a71eb643040628660912b0e4408f488d90e60b7c17682e523a20bac0ee888d03f62252452c59f057240da44ad1150156016c44a83550e9e341244ac2ad054608c2446c4c5134921ce741835703ae21cc967884c90e7197442e8e830056009c247847a90d30fd422f485d9b5a17dc2388161225e217488c833b1099219e289858490bb2c6474148598232063a418c4a52269202e0b090288f2f041c89e473b812248b20c4c11f03110dae4a48b99096224ba0eec73b03ba0dac684473b83ba058416f90e88ddf47345ba441b8a02106a25ac2b925f907761b581dd0c2e2ff425a86ef15fe428442e41dd896a0e4c39d81dd06d6303461e8c010781077625a81dd0f2e2a9c44686ee8f2f18d41b581dd10162a1c54a8ab9089a23d455084b925d91cee25a83930e7612d43cb8bfd112a1bba3cbc1dd10162a143cb863515511e5e2cf844d13d21744533473b896a0e4c25a836b0e762ff43cb88670ddd1e5e39d8bfd09e212d423486ef21de216239dc1dd06d6202c39d86350f2d1cee234873b05ca20c431a92e6906313c487793051491202e16f880a8ddf0b7c42090eb1fca1bbc29d480b867e1a32377c15d23b512d640586ef096a2ff41b588611061202e3778bfd096a202c434801f10630b7c874815d108243ac29d838d21e9202e16f873ba5e6229225ac36b0dde44c437784b50e760f045d79137182912d641886ef10d212d44058d0317bd202e3778bfd06d620c443484b505be3804224913710e63acc4058c1890e721cc5be915916ed21ce5f38fa312c121a68508bb290630dac3778a0317f91e5e5408a8f152a0fe47f146ef8dde18d43e9838d106207741b5879713ca2a545398a9710d2298a3cbc6ef0c6a1f4c1c6883103ba1e5c55389e9155229dc5338869889e167c2e847978c6a47a40ee879725fe40ba418d2e305be0d5c0ae88312232363c19d801d10d120c60f8887321e91bbe1b586ef13e62f1c5c68b5709e22524418893e93e71bbc4f98b91096a44d45e649f38dde47a44f94a0385be4bfc8ec49f3969613c476d892d106306b428346ef86d61bbc41889f30892280a439c87310d1280e4a48f8b0a09252625684bf129127ce5ce83f91caa18d45cf483186d610540ee883105be47640a788a50ddd21a616f8841005a2acc05783631b451bbe1b588690dde2d82434c86912662d4425c81ad0a0e252e2798ba290d30dac0ee8831089212d45e982df108212042328467003e43ac2fc860f1f46304a418c83110d22a541fc86351fc521a68f48b9514f520c65478a77096a44d454d41dd85e207723d0c027023d1bbe5cd894b0b5311245f341dd86d634241b58a370b521bbc29e8519162e20c43d081dd0b3e21a48938ace90d3449c4f98a7115c907765848a3911222dec16a81dd24111e865dd8b068ddf16a451b87a10dde21a451a8fa314052b9e2cf9126946b46bc27883f92422453c573486986d62e4c0a7886917b24c047d18c37146a167c538c44d0ba121a68d784f1114a0fe49088bc88ddf16a451b86ef06d62fec0a7806910d20e340ae8a710bea2f8c29d92a50fa129c6971835106c602bc538486989e222949088c07224e2bc2377ca370f420e4c17290e9029e21041b586ef17b62fe443490ea97f314ec96781db08ca4a442408107096a24ca5edcfa317f11bbe172884109e21bbc87584db08ca) (ReplayFast.packedGroup 6 0x1f742488bed031e34140558e0a8fbb146c29d838f03b607ac61d87dd153600b42488b18897b12f4352c4c10df9147e28f92850432131c1c785d72171147e3528a2717fa2fe416784c7071e0f0c22e91d1183a0454248805b0dae20fc572851f005920fe9288fa3107d386619682190a7638062fa85ed066130761678e0a8a3f147c0f5820b03b11a9670081db0f92089410c822703d6289c5fe8bf9059e131c1c786a50946474454d46a58f92022c352811509220f0c2c38c1c8d4b022c0dd86a49c17022c0dd818e9c030b1c167853b0a3e085c6c9c34100b608ca5fec2c7059e131c513851b0a76076c61d8bfd0fbb2a4400f91c30fb92ff684c80b097db022c7308c1497b345f432446a5830e39a43524a258bfa289254bc5530bf11a960c38c6b029e340c5ea44c7a266289c5ec8a970d4a131c5f692430bba48f48fd818b17fa05aa5f6c08b03763422263ca27059e2fb40458bf9098d1a9628c82130d4a2eba263ce01044e086411283991cba0dcc2638ee7183b419c8258fef1b26337482a8faf08660f542a380b5053218ea54bca271c02076c72e8c1d1dce2ff454b4e018a7617d42f683b0975f184c2af4a979a062ebc54b4a27818a146c29d81eb144e0e3c8e88b8d108636fe9438d028f932a4400f92090f91289e7008e5d07320dcc705808b247a032451384d11b7d382e0628e5d1bb60e641b98e01144e175468484d1037603446dfc6d71dce340c49e8a971d3e2e8241ac861003e49948828834971b2e340164da981e206326c5c5b10b6a09b26b3c0ab037534260c7818b01da047a682d1fb22ed33f6174816a999700b40ae92de994f11249234c6f9f3a30aa61cc18f0316044c61c4279848609e2635cfd7193a49a46334c3d8b62165261dd23b173530e6034802c986f146c94285b11736165461acd9f103930765cd8680983311140dd4c1780d201ac1ab4c15a4861772608cd631fc235e413b8f6e981705ac0c54c0182ba044c0c64bfd9c0234cc2714bfb97f63f9c6c582751ef52fee5fd827104ee35fa5fdcd6704e63dca53dc15f14f52fe614f826897df0a7c152859497db175c72e8dda97b32f643404be99f02364c13b901297cf2fa47904bdf839209aa5edc2df06052f6672e8b9a97ab246c4bc88f911d6090c33d48b5983222d46154bd3979e1bea592c4b716492f3e5e48ddd18de05046df4bcd81c204ba5e4cbc7190e051c7224bc7827604f46534bc3855209b25ddc38108152ece09a8332975f0bd48e182d5158928d62788a34944b181c5124ba3856217025cfcf5d1a1a40cc74d86df1fb52e763048e0a9737146c6ed859903922c225cace19193902be016845d015e45da5c9c479172310342714b8d822a057432e4b7d9cda33748098faf0dbe3cba5bbd0f515e62dda5bcc61315ca17e25bbc11306052d862798b3896af09ac5848dda964b12f45924b5186662d2e07b85f8968f0f341ed8cd69633057c97c4b178a7617d41804b098b3216cc1324b078a7617d428e851f060a2be6089802c95e70b84171802c956b0e3c55a4ae585ce0ba40164abba0fe339c80c8fbb1dbe41d4032819923dd2ae60208cfc956b04645554ab388ba1772555d203060a0b840164aa7968e16945a24aa185561eb4136491f8f6a247a54dd0dd005a04542494a9795322aac8f48a7e952b18cc8af84f118712a3e042842886d73b6c1b54a8989e22df2542c61115092a1e07780f10bf107762fe81dc950b0ba41974a818a36253a53dc47909c9294e28d825d0b2a294c0b08355056219e2529ca7b14a529f6544844914f929ee12e808514e707d41464a5384ba28ae28d923b0b31247e5158b688f6b1ed425487b5097624823dacb5f0966247a253c7b50972129a515cb75095624aa253c93d094e2572513c16109d128963028c2693eb02ac1b149ab8ad2313a45ac3f917ad200e23490a48fa30a8c1b146efa16e0c022e7c11f22390be689a8c2a83bb181c3048b02821715942ce85ce818b042c06281dd0dde311c17c84af18391f3625787cc8ddf1f4466186ef021607746688c11172a340c5e784bd07222e923e6c4c112a91c6625b8bee8217042c17682eb018a1f345128803116a26ac26083870e321c6c5f148b5916e22d44bc802d097e0e1c5e1480382161f344fa8a2705ca0b4c17a81e11005289e4fa87cd018a4b4452149f58f9a042c16f80c513ea2aea512c7cd02160b9416f86ef05f212dc54a8af3256e289a4fac2e521be294a3e6c9f50dde144c08582e50f9927d608582df25d21bba3e6ca9d10821f3213ec27d1a0527a62e59164910b148c44249638a4a4a0a4a0c16106a522060ed853482171bbc57f810a9083130425788e089b70bd40a785e909b5200e86f89f48f9b316c86f89f085f3340c377427d895e3a1c546410b8216330c3778a771a05042e37785fd1082200c085861f095e12dc5f6410b8dde1f344a081611b5a0d4c74183570bde17cc1ad801d04721d3c0858d03095e12dc511410b83c205842fe827d0c62179c27985330c5e139c2b385710b36042c17c85631849210637787cd018a21049778d0290831f340b08357047221a478d480390821bbc3e6888110821bbc3e68963100628944198a2a90831bbc3e680c51082258e0b0884c9103330c53d8803199628aa401c803095e4adc57c484193d24bbc40147cd8f9a)))) (q (q (ReplayFast.packedGroup 6 0x8160df82048bcf179c17a4a17942e0ee25ead20f17a93f9e25d88ee9fcb06fc7f1c295242d3f6e041828e9fab035c1474fc58392161a7e1c8f903c225ba7ddc9cf020e265a7d3caa5020e257255bc975020e2ada7d0c0cd031d3dee06780c907e53dce11c92989edf0ccc5a881349eb71d442744f3f84b20d5a79bc3c9250d3b6e1a0822e80133f147e68fa1001235ba752c29b05320a4c7d2401d8056008c00e92f4987b148461e4d419db63a946a04f2181da03c42724ef7867236aa76fc5b103553b6e0ba8d409bbb40e42a38fa69bb3309c4ba84ab1811357621d8d5c9b9f0aac13645e189e217843164dcb9b963f0c2a08fd49b97151c2a1909e9aab355469241719a56373c0b88ddc9aab37640b88dca9a8335540b78d409d4b05cc7524ebb913e1e240f087c099670ac42de4c79a4d605340a08e6c964b31e40a68b2498f332cc0a18c789d672a1c08d4e9f83aa0992747ccf509aa33ba6e0c1411b813a2626981669d0f0de41cd4e818b7a156a727c39b1c8f00a408d4e4587be13e2717c02f00a138661fa84e29c17018c0308d3c9b2700a41cd4d59805600a417792209a0b04ec69049b7919606b44db4be59e7e2f9267bc0d1037533061bd922c98b7003c50fc01522d5286e2798a19943206b40d488c4943324840d289b2942f4a742d74a15887a10c42824313807e01041894a0fa48a08b24f7c40709d12376157850a87ff0ffc51088dd18b6285a46eca1707fe237451043ff942e0ffc3b289ee87ff0cf431a8cc1142e287c5078573143215b450d851909e60ffc8a78a1513de0e3c28f4cc18c6a287c50b83ff142a13148888a1b0aca0e5450c43ff89e6181c50f84a507fd30ee8e68a16962f0cfc0fb8b16986f0b7c2fc48dd8966237260ec11922a524fe16e893e97fb084c3098bfb8a42156a5fcc2390d411b0620484e28d73435c117465388463a221ffc5050b8a18b21fec1db051d09362a48543209d092e1308255018901f6034867880f70dc4219804300ca065c33291dd0d8646c432a83fb0492054403e40098b020a5c21b8417001209cc003800507fa092c8f286c08013105c1398581052e031c21b800900f6194c8e086b9049a05441ff4bed8306059a5ecc03101c605bc05e815717b20142153c06b054e02c25eac43306e20ed25e9c19b23e92e4628d8594964b05047274b1983f608c255dc0bf00a5203e29086848e0b473438291cd229a203a559c13d028e391a550c2e506652a560a08f5a952339bc6608cde944f0fd42c949338b1e1032478c15123a921ce09e813b195521862fa85ed066518f631e8052908b0b6c187484381120a3a41fc68504ba20aa160c297058104e609d81389073024489041ff808207fa093c03f024d20d601f91908273064c5e6400382823a041e7911b19ee004c00181388fbb0b2c0f982368e0344cc08e46fb83ea4a1233cc0d90161173e16b910c8ac711a40828482894f14648c641319c0a337409e8e6c815f16546cf8562803f007c0fb853b0bea0c1408c91d1106a2c1a00fc0af003e011e04281f52275007e057839709a204c400d8045008e02a408f81bb10c2210c00f84b717a50ace034806d09d104c605781310bc60e342e782b30a36146429c8a7b094e09ac2f685f50be6173c2688ee7078619e48678ee701be134420a816d0df6412c83290551dae10e41b884d503321c0237dc6fb01fa20e422283190fb920e677384d1066e087c41c842717f621cc84648399dce10a40c28be48cf317b42fa802101e603b48678839041e19e41b0833090730cdc22287dd86c2016c16382308cf3088c10791f3029e10a436b8181179e24c48ea8932894f0d0425380ab058e3aea253c341042e364c167822e85670acc05785e3071a29ec2e742b38a76076c09884a7026202bc1c684d11072178c15980af071a173c33c86fb81d6197233cc0af071a0f0c09885e30cf20acc2e7802109a21f7457286fb2226197237dc4d10df6111402d85f9064e0c747d790671cda41948258cdd0a8e12741ea8ba68df714ec2688f37207e08a410d86fb09a2423c55d908c856714ec0ed81310566129e42284a723862c92159c1310bc619e4057838d0b9e03b407d80f901e6008426882b31073147c3eec3410f930d7c81f42b38bc609ac0a7853b24ee1f24159844506c20ab41638a5b063a17e2159c6fb05651f262cd924300b606ec5e7888d24e62f52159c5dd056647ca37dc2251c3119e62f180af026214ec61b8b9b0842131c77382650b2a166c6818a948b9f173c01642b3a07e086c15944c7858e16cc2ee4131815e03140988153880e3562098c0c5015e0e341cb813115222184421801f0df6041c8e78838826313441d8851b0686178c0b68ccb17c600b40ae83570cba09840758a871dce23c41e1861506120c747368ed7209641940a9849d0cfa465c09843b180d201ac056867925ed02be2f184c703ea0b2c77f92850a760a3c03585f50bda147428d807f076202bc00d8b8d15422aca28fc613042642c2263c7dd250a076c263838f0a32178c28f91d1153601240258baf0f91147e26387dd071e289c61b848b1722289c3ee851f0b36131c248848b0a324be40b580f90bf217ec317451f898e124428f85dd1cc246e40c747dd8bc6289c26391d10fba20fc1c78b19153520fe00f883e9633147c2638a2723a2) (ReplayFast.packedGroup 6 0x104021854708663af46ba8fdf1fb202e4139819913d10106033805d00d23f347758da7215e429c02080b904e6066421a89e8801301ac1ac806d1b96019c03485430a82002475c435986b2150c2a08f9a861700e4122849f00f640dc05688b7115e1e2435788010486170418546af816e01ca1fdc06b198e0874608430b815a01ac1b0830a86b3400c2a38f9e848b01ec01c903700d601a437088b7115e1abc165878906b214ec2fa83571002090c1fd8221045609121fdc0ad00d633242a085c119990d6601c80730dc201ec35782cb0f1222bc81b88b700da01ac0348219044e0d64121880125922e8c6e585a507f6151c67c46af815a029c033806b0d5d1b8605680a700ce01ac31a86af94e60b42122cf970a8e3faa03dc0731a6e00e2039c03900e601ec122822725090916357928504320912357d285044a33521acccc90a8e32d203dc039014e02b4357807305a20d6403d863510ad1abe01c806700d629ca1acc06700d629cc113822b015a029c168853b0bea0d6431a80ad06ba008c10b8ddd115d0d66056806b00d20d8c1ac42479a8a3552122c0ad00d601a442787c480e701cc03dc0ad06c501ce01c903700da019c02e806b00d2212c35786e1116e4b6c804880119c632446638c5719ca333c63f82450486091c05c843306e2065c073807b0cc245e41fc918700e6055a42bc0ad004622bc10b8ce30a8e32e2357c039109640dc42b86af0c6a22a2357c0ad007240dc2e08023042e1abc65d48a9815a170445488a30b3e33b242bd037015a433480546af8a8e1aba425c84b25b6215c6408c549823019c0358c10990340dc056806d00ce01ac01180690c6a0a2c2de84e72016085c64088890efe38743bc4c8180d63a3c454830b1165222603582b91112406c278888e98ab215c96d9037015a01b4033806b00d21fe431a828b0b7a1ffc3b684e71fa2229242bd2db0fb6127c3b79037104a02b4036806b0c6a20a432c8888909702b4011884b042e0874942484b893e1e2481b88b70fae3154457884b2366200224fc06700d6459a23dcfa50a8e409201cc0ad004600e424f847b10ae22bc10b8c8119063156033806b1bba08a462a4c83815a0d74033806b00463934641828b03f5320e7268eda990311ec44f8857115e159445c80ad0046085c11382cb045637741ae8e4d1d763df42a38f6690af11ec42b80ad00ce01ac03487c506ca213c72682230442087414487891d763db47ba82731ac131d6056835c90af01ac3eb806710ae088410e8c55851230443c44857a5761572427c5f11901212e035806906b2396c96646bd80ce01a40c3901f0e9911ee31a847a89d71b3c34b447b88f601b42f7806909d6477c30780670d7a10a41f687d28d7b16e4425447b88f6029c884447b815a0d8c00c80a700da0094010806b004601a4315833f0446016c19b808725be165c27382ef0a5617e423d83911095127e01c849f0c6a1844056806d00d601a419e862b0cb2165c27386bd0d7e212e410884f1096159442b484f80da213c45990bf1125213e2b2889b155e221a410c8a91146222c557884e8d7f01b4033842907e21f4a35ec213066d1ace1d88800893f20bc8a68726861716947fd412785960a22038c0ad016e0d8201cc071015a01b40358039024e22bc1b08ce50c6a16fc185849e824f33bc2a0915e807300e405bc2e5182d00e60388cef015a1abc2a38039016e228c093836325b5049e0568365024d02de036806b0b2d00e60568023042e01b4033805d00d601a42e0857f082e00e42fa84330f8a20841b48c571922331c0c880b70532493a357c0ad0046085c03580690d5e170420b85f50f8a32e2357c0ad0046085c0368cbd00d60fec6628541093f165c451441780da01ac2cc4127815a01ac2bf85c10616049a1fdccb50b023312185ccc70b0233b2093c06d19c901c6056806b00d201c409385f10c261f12093c071015a01ac0348127066e0fec2ac85f506150fee09380ad00da01ac32c4337815a04ca093c12719de18d4441849f093a18c2185c2130f89049e09380210269049e29e8cef00da019c012806918ea31546448c8309aa10e40cc8371024e0fec35e86bf2356461c1dd83b7246e12541e48c5f190e12441ce4127991201b4641806918ea13540338c55082e321409381e3a34e225a093c0a7082a18d4230407199de078c19b90090a7a01b4033805d00d601a462b8ce51922331c63f8ce9032e039c1b88433093a13541858e171f2a1abc359917d0d76446c0ad815707f604bc122824700e201cc0934caf815a029c033806b046e0a3416843378c1e0cf487541e3815a029c0f18613066d078e66a853d19de0d040368ce506e210cc0358cc700ce315c3eb82f120121c9c63f812b07761abc35a864322de42ac65c821b043e32bc6b180370382078a875c2130abe17d419743378426157c2fa919f066d393603580691c9943a670b920d02b53a3e3c388b304861ffa677cc9319ea13cc4414c9380d2324c0358cc900da33bc05686350cb2139c67c85971d1e16044474cbb99f2150c65d50cd8c6a16f2862c231217b491414750b9805211dc852c16509d1427e1c89286a10f00b40b192dea0ab00a412e82ed074a0d5c0b1840aa06f01ac03683a4a0670974266828d205f0334044502983e60a1a7f7c57308950b6616c810105ed)) (q (ReplayFast.packedGroup 6 0xbdc16b82d524fe1f9405b87ca848f1c4461e85670e2d0916036806700d2197c6e6407181720024038824505e2008408f806700d2061c840846a848b0024122857700e2091c8e89099206e0c2c235834502061c6c37e83930e0e1bfc8d19212868b40dc39e875707261d041fc90d50e8d0c2e3a5870b020611aa123c071001209142b880b90e2211ac033806901fe040c0c3874c80e3002430b824700e231a2123c009048a15dc2b882470e2212cc4384247872a1a92122c0090e3e091c05c828900ce01a407f818704890a26235800884f300243de85710aee1ec41c9879a848f12cc43f42458e3e040c3ae42418982340a020c0230081078e004881b0ae220a2038c4b30976216a004c00900e2078a11fd0990032019c0128021004608f608e8c39023d070600c8067004a008c61c40718012029c03890c90ec101c60048727014e019c010806902da06940da84f11abe3ac40b981511bbe2004726811a80830b2c0fd4009801200949168009004a445c01c804100e201b40338021026a029c0dd84c509460064012802300d230e408e833f09ce454c0e0823d0dca1d1c8cd8730847b02b41b0901e838313cc446886d0e8e158c42d40718c1e24ba020c0390c1e00840e09099098a18d431580710b460e448e8811b09260e542f9855b043e02b41b0806700d6008c145804103f630420e0c039047a029c0dd8021023e019c03481872102070411f82d70e5e06a46e283451b8508fe3c687e90fca496437a423d8f26204c18586f88383029c0dd806700d2008408f818721020bdc3d3881f0f4501ee0d6910480e302b4036806b0c6a196201cc0250761002603d8009007220bc03d8e4d015a0d84038407386720b74346407180f6002401c80a70e4e06ec0d69205110500e616e8339015a029c3088071233e0cc2004c03900f639340568023042e0d7400488010fea0cfc6ee4009807202b4011821700f639348048009009a01a41ae823f047a1f5c16d824504821c9c12380730a8e070473a424780f6029c033806905fe06ec0c38fd30ec109063eb860b015a01ec726835d0072008c10b8009009a01b40348233207607dc44f851109ae225c2f5846509d108f60568023042e029c11e423f815a01ec01c8023042e002402680a7115e08f619f8233046a07cc11dc63505a100e603d8e4d00120134056806d00d214f411d833f0072084c1b186350b4632bc2de84e703e6086411e87f9104a1e0444488b2847b08f43ed87e90ffe1db427988a4847b02b41b1823d04861de47848774847b019c0358d79005e02d4036806b1fe60dbc7f8423b8012013403d823d1c9a019c035902720121f5c400803d015a029c036806700d601a43c48c75105e090445c82d105723b247f090151b0a405c72f823f047610cc1b880b5005e10aa120c06b187a46cc45b423d9c9a200419c82dd04261df45d7823504661e2429082b503b609e445b407b801201ec4178247001201ec3e0806700d608f412080b70596127c4004241848e002403d87c1004a0904309821324b63aec8e186b28483002403d88af001201ec036806b1f4622dc2cb859b22bd08f6123800900f600f402680ad014e01b4033806b00d222e4144878905a20ae429f88af0aca227c81b88b70b76167481690251fd23b446c6847b08660dc4121823d048202d4017842b1002398c19292c88a7f008c309821324b62c62144c00900f6091c05b88010f82019c035836723860ad40ed8288893f40ac14443fb8cb2165a123c00900f61f043eb8727048e45243b04247801201ec12343379e4e05047324273827a37f2123c7c10fae0b5482d911c838304ac441407b80f607048e880ad014e06cc1b18021023604dc12380691c6a407c09e86e4848f01a46e442459db2151c75b41c180f602b4036806b00d2184419e863500e243ac32c859709ce09140e0900d11450916034889309e23b820e0c0690b423b8a03dd1d100f502e605381ba80f7029c0d98021023602b405380b92102467c84c806700d2091426281c10dca01ec37e41c180da04f40a38ab31c86390426a81c0848b0134123814b179102e6010811b015a0914595813706c602e2123c0ad00ce01a43728b2b06c63a9a122c021023601b40338069048a091c32f83d504e61bf42628707103e1c0a139c067004201a413981350f4e3f5c6d9833d02561e2a139c3d504e620142628813061749644064273815a019c01181a31a2e375405a802f067a0dbc29e8547042e3742122c02102361cbc1228735016e44f43984245868602b40108245026e0d7405c4245867a01c46fe41c187aa20ea05cc0671fa6375c6dc81410dc901ee1ea824680e700f4036806700ba01ac0348f991d6e35b47dc8e531f6e3da40e080b5005e039c1ea83710c7900e63078635066d0026122807b00e600e481b806d00d20c2c308833d0c6a18ac27380b706b2208481b849f00d201b42738359008202b41b080090b7614fc1fd806900da139c81b8e8f0ada09cc30285a1017114fe287853f0a760874649435987261f4a139d0370ee20e4c02040b980ce01a40cc80b91aa209cc76841998fda090c44740b9815a0d8403680b90fb61fe427888a481730d1426b908480831e043c38779155e0ffa004c06900da139c05685bb014e019c02e806b046a1afc23088211b960d64752800908f6) (q (ReplayFast.packedGroup 6 0xee41ea8d2e8dd305348f346e1886234a2366cd2104363462160c2c11a311afe02280d301611ad618a842f885e34b2359d22100591abe31a84ce8d57064c0c88d131be23452352c5471a5d17fe068831518a617fc01981c28d1b04dc6894667887234b20e1c0c100a5031e00480d1008a031c0e186670a8e346c15780b08ccf17fc216868d0771031e69880c70ccd1a3624a8d2c8387002406880450d6a45bc0e146679a3e08ac69041c381620a4415582af1a3a346c0e1865f8a8e485a31ec0c71a5d17fe1e783cb18a6442c695459d8556163c2e045778e7634922b1c3191a411586031924e89ef34742238d1489eb1084699445186120d8a160c2291a410566000800d02b1043e2289216818f15841608541079a0a5c2e480c7085a010c27a83b70d6a46ac34486c70af215f4087866709ee1ac227ac5c9052e031c2a083cd085a010c00784f507721ad48d586890d6215f427bc4f722ad13d60078297018e10b402185630d6213d49384563802a001c00785c9052e031c2b082bf04de15041e6842d008646f48df86cd00a6485c2be8c531a36087468c82711a3a1d3c2bf810f0d5619940d084f5095e141a2b0c541079a10b435391ab077213cc696453f801217142e38d291a3e0a8c8ba450b80fe063a26bc11d22a512f61659028893f35046e3446b8a1608da1dacf2f193a051471e4345828a052c0a68db486170c2c1a28983020e25f21a2c103020a2792185c8df11760434469404180820a320abc1972236461c09784ed02ad0a262d88bfa84f3004c1da4247859609160ed84cc847b03e40b241e381aa016a0e0c60726190666069805a82ef07ac340417180560e72038c119223900661098234801300240338069017201c40b881e3206e00640cc81770f561ef43db823f0ad6061c3d9872f0a3237144a782430ed105de00c81e302e202e40048177047e0c2c449856b250a222a0bbc1e303f206641a1903702e202e40bb80088333006405c81991c9a1fb40e08735068a1f6a0ccc01900e202e400487ab0f1a08fc9338288803302e401084d3003208f4823811a803300640f18171001239343ff856b094e1fd200cc4d30032066411ec0b900ce01a40c381e3206e05c403882790489066605c80190686078c81b8171001207e40bbc2470ad6129c0338069030e1d4c4518dd30efd00660b88071017200640338025004605dc0cc87bd18721d720ccc17703c601c405c80090032019c0128021004615dc0cc823c861707dc0f1419983320e543cd419982320e5439e417781fe0d0c0f1802102da054408d811d03f20e5c0bd81770dfe01d43744177872e134c81b8177033207e43b74177834605da0f1c171001211ac2b8830b0eba1c7c0f1847b83460da2185c30b01720702235c00922e21c42185c17100e200243de85710f61091e0338069030e1d747478dc482e302e482380b900e200240b8824705131cbc84c87a305121bb2123c0b902e208fc726824706160ec619c9152851308fc84c861700ce01a414443458172393411f830b21321f9437a810503460ce46ea430b847e02b41ae901e851312ec144424782e242643a2800910661d1a0ccc825102e202418587da82e305c4123834508d6066423d8e4d0ede209440b8809103641643ed4199817205c4123834508d63934036806908f6135c0cc8c3b0f021de4374849f0ed906661d8819909790ec6035806910921f8437f83b102a2068c751419980ce01a403a81990a7e1c6c3fc81a302a234e20ccc06700d61c2c0cc81a31aa514fe03a806d00ce41641fc86f50346356a26bc74b0e6a1d343a0875720b21caa25ec06d00d2221c3f887111136127e0a881a307f23aaa185c243061511ee033806b204d11ae004806d00d6165c215c59b22c10d16123817100e202e4004802100d6046c3d882450ace30f43d9424782e201c405c8021206e091c08d8244848f40dc0b880b900da01ac72681f9048e0d1437287350e821d5c395824307f23c540d68738868b393405c806d00d20d1461d87810dd21db41fc8151034a3aaa1a2ce4d017201b40338345076201d421586f50ff20fe40d28d5a885702e4033806902a2090c69c81a50e350ec63f0824310a50d16726806b00d20c2c3f086ff02a20694751430b80da019c035806900ea35f469e83f902a21fe2123ce4d00ce01ac385874b10921de403a8199034a354a122c7ab0e5e1e7c3db83f9048905c603880b90012185c033802100d2091c376872f023613040b8830b0f620e5c1c984d0861701c400485750f360e443d190812169091e0368067048e10a2144c4cb02e1091e0048453097a10fc12386fd163e1cf2123c00908a612f421f80b90c2e15bc2ba82470e9a2c7c388424780ce00840348397023a13440b884a70ea505c62b0817080e301c417880b9001200841859099051205b408d8245068a091c1cb83910e2215d437e43458512040c004807106160084178816d023602e4122846b2132002484f84c1048f0024035870b0dfe0fe438d9037048d0916036806700d2197c1228eab02ea351a144c0b900120a2482386e509661d1a144c0b90012019c03483450512061c86d85ff03b64a143a9434580e202e40338069068a061c144c0ff05110d16004806700d61d348da90db0e56049e0ed812686170bc4010811f0172019c03481872102) (ReplayFast.packedGroup 6 0x199435b854e802b005469884371a26065c03080011a4a004c06f801b00420a942dd80b10d7e035c06d8c531a2e34a40a0842d106a0c242e040978492348c1848097029e00a400d8021058210dc68980151a62347c04b82490612348c6968021003602c436e81970026018401f835d23ba45f406f924306ca163c1a1815a86bb09246918309012e0054698814f00023494014801b004210cc0588d272486163c160c36517c61f12124c0011a4a199c68f86dd086e344c0cb80610002349400980df237604b624e8d2c812f1cc400ac0951a3610dc6898197000234940098549087600541f28d22802b006c01085570002349421d80951a36152421b8d13032e018401f80130cc619948b786b7012e04b468f82c1074e314c00a8005077604ac8b1412d886e344c04a8d1b1a420004692843b032e004c030803f0cc645bc2a482252492346204bc0011a4a10ec21b8d13032e004c03080951a36152410340958042025405986dd2402347a04ac097086e344c0cb80610002349400980951a6234841118d2f18a615048f6409580c210dc6898197002600fc04a80970cc2446c0008d2501be009c157821706121c6a04bc0010cce349204ac0951a52348c15685bb086e344c0008d2501be006c01086791a5e02c468b86c301aa191c629918b02821cba04ac2131a460ab42dd84371a26065c03080011a4a004c04f82488003348c21b8d13007e025c09684511a3618f468a81970026018432686630d8e47748be8d2f0aaa34c4108853d00020c2406f80290036008429f835d06862f8c04a84790b5e15fc89483708c9b04b42288d1b042216ea31ec0f901f60252228c4371a261c5c0008d23002604b429e809708a20f9615182a91a3e347436e8560812f348c04b8c530052006c01083e501620ac469890f70dc10f9606a842f1a51025e21b8d130036008404b8f0b028218f468b8d311a460ac435a80b0812f0f9404b80290cf90f96000830907ca1be469445c1a3fe348a1f2c02901be028421b8d130c8e462c097911707ca34ac24b8d2c825b00a491640018052445c21b83c9025a446c326871118a619d468d80011a3e17041f08f0a8b831b748f3400180020a8421885c08ceb1c44629812d2236193433a916f0792004c39c87351a3e025c000471180860f9c1f48d170e2234a239ac3c900261cd4029473995761cd60028200825b10dc689812d0e2f066c696412d886e344c06f812d0e2e314c1bf8f0a8e2f010c1f487171a2d000639584371a26004c06f801b004202c48ba86bf0166035c6948c531a2e05040c9812d106a446c000864d00a20f6c69745c18b8234c2398cd310562348a395c2a31a451a0e1568d2285831b742a4922b058119f68f383c9222d10de21b8d228c83139420945bb803600842abc0b30161153e50f83ba8533150c69740f786a609b204fc43b013e314c1e786410a8234ba04ac54f0aae17e2009c02705220a642dd8d310d06085c0098d1301ea03dc200401380420a4400d80130b7634c401382990d06085c0588d2f0b6214f433e8d250146037c04a871b0e56314c1ea872f025605041dc8d211a2e1adc10d86510bfe3462397c2bd1a591cae02182230442035402c8d171a3e34a468285cb079a24ea38dcbd31a59025601082910036009c14c8683042e02c4697853d0cfa349405180950cee446c35b864d0d860f341b78d2c8d8734a418a80d51a2e314c0a083d523cd1a0e35482988cfb0a642e085bb1a61170601482be8b7716ec14c40138532004c69885bb852e0ca21b8cd2d02b7056c693401385320a4400d8021004e02c41b8826d1a3a0a4c68f85bb00261b322ddc2cf0b750dc6010829100360a640148be306e21704200c54d152d0dc6014834305320a4406f80f708f203ec68984131a2a349c2e0853d0aaa34948748d2c85330a4400d8021004e346c14e8295053234c468f8d1d01620dc41338c951d210dc66968d1b0532347414e8d310b1e349c2bf8d230e560d3c68a8343052a347c01082910d7e314c00d8e1f1a2e028c06f802909aa056c33e8683237a1b0c200800706e234941bf91171a560f2438d472b9a36348c14c8cff1a3910de8d48d20886310c421d84371a523494693806d22e91c7e15280b08e3702f40a680508e2f050c69547118a0634aa381c3c51a4917662ec84628dff0f7c8d246fd8a42163c2ad46dd818602fc68b804318a51aae1bf8d248d53158c691463d887610c421b8d251a52349c1f291a486df12741dc43299a3e087c69043258dfa349215fc55524590a6e1ea85470651031e06b86c4813f088431e8d1e8087442c6958d2f01a2016c87d83e31a52031c692401380c6155469280431a5e02cc05580a70026314c06a80d10d7e34a468b8d1f085a172c14982710d564592009c5551a4a34bc29e80b300660f54029836f0c8e193c69391c100261aa468f829304e23a2c15f857f0b960dd469484210819004e06d8d29002610b42188d250aaa34c2009c0d71a2e036c69480b323161ab429e80630dfe349436e80130e06027c14d8d231a6215342a983251a260504096830923fd0c9619281370e0f03d45a54703807a462432d8d130322345469183251cd11bfe06b8d1701b634a428186fd86fe34aa37cc4310deb348c124d1ff1a6107161498271038a0922376c6ad0ac6439c86b8d250a7a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11e408e45bb8b32164c15585be8aef124421a456f84c607622b1cf051ca2050465b42ad855a085a19dc33b1b5515868ab8d030aaf13fc1b445558bce14ca2a7c0950be627ba29fc3f51961147e03e855a89ef13bc2cc442d87de0e82001c42d000511460a38bd8886f0ba417391f6886b434c1ce4433804e0472218c0270056363c1ce442f84ba415452986ea8847486c5d1835087cb0cfc3be43c781da059a1ddc0cb01110ed619d9152874f2bcc2fc43838b324904146403f807e31941c185750ade31021c1cc65189214b463289aa86e300ac132826b05561c4a1b7c52901290d7612e828c86870e0c208432f985e30c2194c4730a3d0c96308862a863b16c440743198b6602c218bcaf306090c560f98ef6858329142268a2085271304149429b896e4ae214cc9e102062af2149c4b109722fda09ece6b1c0604f466d42498492431c2e39030849317142e49034840f13cc6094205840a2544252895c82970b9467e41318262081c6db814b18f9081e0a2813f18cd081625b8ec0840337c42678611066107fe6ed8e870b25025e0248096838b31e41da41c385c6044c710417b85aa4a34340415b8622125c8a7415987d6124a096ca39051d04a608992f8815309742cc40a3863a0d8a04fc02d0a52098c04ac4070b3101f62fa85ed065d013e0918c6a808b01141f78a9a809703b45f640438846398201fcbb51c5a2edc5e24013884a022a000cd230002010c68d40019a420004691829d1a6247fc0008d2f086e344c01f8c530096345c0a080130166013c68c919d0c8e45fc69180a306120c7418b8205053614f42bb404f80020a541128d1e8097000400980d71a3e348c1498d1d052e34c414a8d1b014610dc689803f18a6012c692804f0c8e04b4376404f8026035c68f804b1a4a000414a8d1b0bfe1b32025c0011a460a4c68e82971a620a5468d856321cd000600980010d6a000401f804b002603740278d270cce1bfc692404f886a34b2025c04b0002004c05584310de9012e00083090d52346c21784371a26004c01f8c531a520c5406d8d170dbe347a000c0011a36348c021c0131a420c644fa400585be0c12000c03f18a6000468c81bf002602cc0558d23000a191c8bf82010612010c8e080951a3e071468e9217086e344c04f844703fe065c68a4043800234640df80050c8e45fc1008d23002602cc01f8c53007a04a40ac865a800b000468c803f18a600cc21b8d13002602cc0278f0b0282345c18a815b0d55000600980a9000200148b7804300c6019468e8fc51a4d010e00984371a2602cc9198d2c800b004c21b8d13007e314c02181411a2e0c540bd8647000a3c2c90b82010a7a04a4095804b00fa3492002c03f18a6004c05480a7000206f4002802d02b60dcc692417b9a4600fc62984371a26010c00980b3007a45fc0ac865b0252065c8db8d151a3a0d3c222415980c601840068d1d1a2a1a4c10040a180c205ea021cd23013e010c04a8d1f086e344c00980b3007e314c01e865b0d62458c55c8647237e00148f3921707920eac29e8702813f10dc6898013016600fc629806300c2026468e8d150d261a5204acd23086e344c00980b3007e314c06b8d1703261a54184809500c6018427b4095886e344c00980d71a2e064c06d8d29016600fc629803d0cb6191c8f38095079e0c9204bc1c70d6502561ec86e88097004c05980968027004c021c4370e2e344a009c0a11a3a01ac04a80431a4a012c04f81c31a360a5401f8c530dba00f41b980130d62019469380b1055634c4103853d02b20f248d242078386346c14c869c8027010c6928013222d028604a80431a4a027c0e18d1b052a00fc62986dd007a018c2b086b10a7a0dcc1e18013807e314c04f81c31a36010c69283c907c2004a04acd2d1a46010c692804b087a10d46988d2705624662021c0010086028409a809482530c2400081290d19010e01f8c53013e1b740e18d1b052a1a940218d2e812b027c0e18d1b052a00fc62986dd012a14f4697866700850256689809f0386346c14a803f18a61b7401e82491a62152421d80950d3a45ac103865b000a04ac36d4249849234a404f81c31a360a5401f8c530dba34bc2a383d523e2349c1608d1d215645fc32391e71e160fac210845c858317546384249813e070c68d8295007e314c36e83cf085a1a9431d41c38d06012469780090161027e04f8d1e82b70f3c0e1409f9a5e1c14004872b016101f61b983e10785010e1ea863a807f00fc87d8d28807f010c68b85011a59004e14a86dd000246f48df91e70e72004c785401b87d6117200ac1951f1d004e1848136801f036c38f4001800234943338d2d02b6346c00786dd0651003e00a8d151a46003c184802702b6346c156821701f603e420084471a3a018c698853d086e344c0cd80011a4a127401f801301be006c7728665013e1adc694836f0492341403e8d16801f056c68d8d23055a10dc689819b0002349424e80151a2a03ec07c801301be009c5e986770d6e16ec8dd806300ca003c68e8d2707760d3c29e8f13042e164419385f88493088c69783d518a5056e1248d1f0e5616ec0ad40958a920252124c6dd02b710dc689819b0002349424e8013012f1a9404ac3c718b60eea00ac0011a4a10dc689803f002601840cb80951a36005468f80970dba14f4696849d0872) (ReplayFast.packedGroup 6 0x241a60acad12296267a233c4810912119c0868a4c982320940024b3fa3662cfa5fdd28b04612fb6543811c97c7146492d837321612f662cf921895332a6430f4bd38bc600b25e4ce19254d2f1e265867c977302ac23046ab8d5636fc5dbc39517692e8e1798ba2976b185c1028d02974702240668c1493970f8c10e925a8c8b19144e58c14971b06a44db4b7985e617725bbc38d0059206e1c6881a88af115c0584b35a2822a1a489cb350966244a472c8c9128601d447248f391e6438c54f4b518ec608c2355c6ab14f12d2e16584cc964b12bc60d46ab8ace1aac68184c1095e255a58cc38710752c1e165825d23f92be61a6863095e711c47ad430b929a07841854ae588e217e256fc5f30d2a056255dc45901612ae612c8286956b0d6c0584ab38be6148c54b8492935317cc34a8492934f269c27d89a8955739ac0a08cda953711e427144a989523f9a358c24112411aae6df80091a06186430b82050c2e1aac7c186b095331304257895a952f045c0164a7f94fe0cca28fc6130a3d29fe09a80eb22a5147e15182a50a3d1aae23886ab07220e1c016886d0a422e4a53cc7cd1a0529de6688b6c94e703ac1994a3988ce3dda50fc8290bf127a68978bdb13cb03b408e49b982c20b7c42649aba5f629fa4c9c97d15be18248e58bac930710242c9497d91721cbc86f473180e21cc24a0c11900e223e247fc085031522668ae88ff0ae2226247fc93521c62e9247cc7310925237e2db80b091a739e467381411e7923360ea826a917704ac73848b991fe438c56d48b78ffe124a459cf21023522be16182c90161229672b849308ea2292454cb2511523c0c0a28e3891532c9464c48a582d60632405c8191015228e53c8bb8913f04645ed489b9ab20e6a44cccd11755225e1b9884e91272064658488f841a4932445c233033208ba444cdf10cb9221e734865c8f1b04641d84663854a198a194c5f3065110ce21983048e0b1c143c647878e0a1e1a3b6c7050ed911e638284788df31c1437c48858e0a4542398c7050e61220e382927a8e8f1c143a346ff8e0a1bfa34ac7050d291d8e382876289ef1c1427b44378e0a10da18bc705062d10c6382843090ff1c1444243a78e0a0e9a18cc70506311ace38286b28d331c1434c48718e0a3c72436c70516f1216e382908690af1c1497a48538e0a332a425c705160d21263828b8c8b0f1c142c348458e0a2dda41dc705153520d63828af2905f1c1455a482b8e0a2aaa414c70515c911563828454904b1c1485b48218e0a2f8a40fc70525bd206e3828d8e8eb31c143ac48178e0a497a406c7051131202638291f6900b1c1477748018e0a3252058c705016100b6382802c8fff1c1486e47f982f210a2057c521015d1fd6042828c8bbf177c30e47f18e0a27bc0b18407069e13da3f6c25d105602a23f4cbef0fcb033416846c18e0a11e4360802c813f1c141cd89ef02c6027a277c70509dd1bbe38286ee8e7b1c140f490b70a4e1db20d5d1a503551cbe39e872e8fc3096404283770e0a332c016834f1b511f6e3828d4b1b5a096423c47d78e0a2be2007c7050eae097400785968e0f1c1c09a47cb82321a7c2fb84928f8b076c34047c189a6102a3dec1f70d011ede84b8fc10a8e41ea3b8c7711cf51ece16f89408f6349842f98dba8f571dc473c47a784c60d5a3d1c25d1bea0d542fa82e523fe1a123cfc47121c11e6e2c9859905563a7a3c9d097210616047fc478d950e123c8a8478b9e260a1a3c3c06901611e067b08503218d1dfe03a80008ef3017c0328d468eeb39341b04205852608123b8c771093a125c83a4771a0ee1264846476f877a3d8a3b6c5f908f311e423b802c8df317cc37c4245856a09123b4c52904b616523b0c1451ebd1d760a28f0c84e709cc66a475784ba0a2a3a9c16308f203f232fc1bf0cbd1d360bc8cb08e971d2c7ab84fd21851d2e27f90c2849b41bc1268fb285670acc2f984168e8f0d7c5f1884c8e8b0d7c81e474181b6118a39ed287096224f239cc06300be35ea39ac25d17211cc62fb847308ea42dc34f472fa50e257425f8bac8e57125424b8e748e3f17c42fa855a8e37191421447178c0a3e0a388c15106911c0e0a18c5e8dff094c8fb403f807e419a029c3c900a5041637f8fbb020a040c54c46ff92a2234408688f88df303f44424299853225ea37acde110e63922376c6ed1e3e171c7ac46ed8b96171479246eb932606a453446e99bfa3c9c09d8e648dc324a40d488ce8dbf3bb44f046dda1ae085c1578b9082df05bc1b446db8bea17c42fb81d51e26373c2ad46cd81f205a2250c46d09f61282228c19108a11b1e20190b88bb3036c2ec42a7816a38ba024c049054d0eee0c283ba8d87017c70542f3819e0bca12fc2eb04bd1afe1748b508d6b183c2ad46b194ee4a3a09fc13f178d1aae173914488d711ac11a46a987be1172195c2950cbd0c8e0148136812300a409b832306560242352c375084a0e6a34ac11511091a4e1b991848d1b1a340d281ad13711a3646689268b9b16842e646838392373a33ed23507e519e687e86d5092519de2b990d88ceb13d465846678ad249d2332c8450db24252331c2af0469196e08292248c9b0ab486b83508c7b18f462785a518a118f62cf85a118990cde19b8cd48c77058497c45ff8a42149413645e78726007a2e0c4071eb6)) (q (ReplayFast.packedGroup 6 0x70c37f48bd835222f2507c7ff04b24932417c1f7105d26ee143828f21ae283a4dac1ad1375248e4da81a9124527f635592268a3f0a8428f497d8c2e25f23edd1a70fb5128630384a08863008c2184003817a000a365c0710d95123e24788628ef300a45c9415b80c21de20abc60702b5039e073815690e3019c438425f8046097a42dd2db10b50a7614e8d5c90af4b6c42b4845908a10ca443c6d5110d26d64da81ad119120be038882e93db0574412499d851e267414649e38fea39fc4cec2c304d9266e2068af292d7373c2ae4965a4420e7a3e6c7cd0c41257e0f482ff116d1dd6056877491f32a5c41283069143084c53f488f93d244623e6d183096d18068ae80178d561f3400b84b3896e340a00bc8a10d56005c2b887cd15f61804259861e8f9b180c30f8017111e1f3245ccae712d5223e44788a1872a22e200bc0170d5623e2142c285114123e647c89078482243247cc603002e2a62473c71112c90f9e1f387fe896f12dc2578aec91bb1aac58685671625223e30b820521bd12ce57d84b3120d1f362b887cc905712bc580478b801217bc4b187fe87cf096444741d99cca051466a40458d562bd42b88aee802f22e40048017176a01140ec8119070e07cc41541d98d5622e400b8bb503b201141c8897e808b07645da801711721aac30b800905961e2c2ee899d1336079c1a083e711ce00a402288dd0469239e45c80170596185c35581d9133600244af8bb487cf1ffc92183e722820e4494a8dcf05da49da3c5c017059607645da88b90d56185c004878b13c6266a3c5c0171172114c0ec8ba308b20b2c5da86ab0c2e002447387ff07ce05648a0842b8c2a2a1a0ecc8b903b20e445da41d9802e0b2c0ec842b0bb90f9e1c3802c83b3005c45c81d907ce22e400b861703b20b2c5da86ab001223e43c589e383ce1ffc0ac811512bd23e60ec8017117211640448459059623e494a8f131c8a15720ecc01711722ed400489e315be27b412c81e7041a0bac0ec49ed80120e1c42449e3801222e400b845905964a5412a8aba92bf0e1c441424b9b46092c05843e7859607cc25e895f1e260f9c4d0c5d50ab9267616586fb16c5266e76d8999a1ae0a1a4c4c3f3077a0e7a4bfc2cb12fe12f24c0c6fb07262e8a3c5c78b1db525fe86b81f317f5257e3c5823091f30b2c147828b03ce362a473c1e710851cb62b389548e33002430c401791722edc00b461983ee212a103c4f1040d005e30c897f002e22e40628d0309460e4447c871912be239c3968b2492bf04644af48e78ace260426088e693034adc479497f802e0a6c681461991722ed41ca8d03002e23e4355897f0ace18642d2912692ff244c260892492272e341b4472d89821cb4620896a91f31aac26092268e33490c4f9429b8536159c38c485d82c621723a9c2ed0ea5186660a8557170118363a88302802f005c5da80091a06128c306811911f1183645c8bb51a06005c1ca80c50946186435592e10c1a448c8e180ff1cae124c232921d0a5e2be2306c91312864adc16a88d70c1a27f24afc08b1149250e2578ac08d97046418186bb870e20d233ac43303d20c2a2bcc617040910ce41a830086171f5c13dc8350605005e00b84a70866185c13d86ab1a060814233914f06ce449c18582b50b3619d42ee4467848222fa219c27b0d56266487988c084f7452c00b86ab117209ec21984a90c06187c25187b50722453c317859b0b4e395c33a8cb11b0e0e1c325922e84f7452c45c86ab08ce09ec2548603229e18bc2cd85dd0cea169a254c24111f909ee23382b504f6180c30f83910952087c8a7862f0b3615743258cb10b4d12a61af81b7229e13fc793446788ce180c3da861e88cf4284565443380120b7c88c8bdb062644bc07685b504224b9441243f784863c4213dc9ed157e2b54121827b00ea0e44564431386c60b7c88c867306a10c2e879888c82130b8421940178d5622e400b8393250a076c1e4853d0b8614b42bc86cb0d76042478d830b0c060e5430f84a914c50c2e524898913c617f420e92a907f20fdc70d862e821322e400b928503b60e5435581092412266c419899c821322e400b928503b60e5490481db0d562cbc4d04017802e042417bc6030c3e33442ab8a6482131aac080ccd11499005e00b81010212313c4da4109a56e313c4c04101802e1aac4bf401795a20c2c23382d50a7a170c45c83c90e1e15e434490df05ee128c07f81030202042417a8e57002e06fc807401785aa180c18980168e1f0b54301846f85ea14bc61c85ea802f250c4b5870f12be13c400b846f21dd2b463558c5b22962b4262dc6ab25a2315e66889f09343452c565497f933e268479c897e94a32aec2ee446791720e44185c46714a2180c30f830b14c7155c531430b88ce2944904846714a20b541854a518d5617f4878890286170c2c17b4467a00e1aac2338a51133e3d344d04a5188ce1aac4d68f1b1e9a2942233c6ab08ce278c949897e88cf1aac233898903c2267a233c6ab096e119a62ac4bd03e60b2c86b90c498a70574429818d06ae01fc4024c4f8aae340a620c2d523ae30e623292d497470b2c0fa8ba3051d2d8e0fa8eff21ae3b6a45cc8b90c062d8c61c861e91732d8c35588b898772bcc72b45578aae453a61cc6170e5d30c61c782e1152d2d1e5a38cdb07aa4122617cad1229a) (ReplayFast.packedGroup 6 0x81481f46bb8be6105c3ff466b836e248c4728d5e860f06dc33581f703d202bc35d83030dca0d7c057866b03ee06dc35d830303d20c1c35746bb83b60b7c17e835f0d76002429b86bc8dcb3934357c387152d19de0d4892a8cd702bc180911906be1aec183c00920850b8616f8bdb047f279442640e9921a334c48440d3a0fe3fd42c09090815f06dc05780a70eea016c069823f201206dc19b86f116761c2a069d00900ce01a46358ea70dc902be074877d0be20b7c0578677099202be074877d03e60b7c06987dd05c247ac05781b7152e0c1c618838b0cd61abc88889bb058640bc136828c8d5f0e2c22d88c88cd72064579430781d212448f540e9815e03a418382df111d0c1e07483070cd60c0c2f886778c5619da335c66b023a07dc014839c8cef3b9c3e4430781d213220b4c35f036e248c51d8ccd1e8103a60578601036e03a418382df22322f6c897831301fe1b540a780ab00b605a431a81c511a23de4495416985be0c4c88c80ab00b60b1c0f481690c9a08d2183c0e9060e18d41af8cce860f1abc074c0e905be44645ed81e903ee045c54b81670716224a0b4c8db16c503a618381e903ee1ffc07481690cee230e272835f064519de1af8c3482d305a402d80e9060e07a40578e91043a1ffc0fb835f09220c0c38f84e50647410c662904082d30c1c0f48c15005207dc05781b711860c8c1c58e57011e2b540b44323805207a40fb835f036e0c8c0e2867691870c1c0f48c1500521ffc0fb81b7118612441c58c6b011e05a42c390a491b7183c26748c386463052183c35f015e06dc183830124060b8447c88c31862236c49c805b0156335461ad111199d24e636a81c491b70d7c33bc9392222236c2c3838b15e6116c4a286769273180447588d112f649f449548c389220c1a33bc88d2111034e02d924501a60a3a057c0af0efa07cc4458677217a08da33bc2e105860b24640821685570b7c41a8371198d02be05781f703d219dc1554763987a3b7c2d88c348cef02bc0f487ff182a149c3b1838b0c6a19dc02d822701aa17742d889391185238e558896e918700a429388e28cef1d8c31a80af03d230541c585270ffe07dc33b82df0bf2185440c8ede8cef1d8c31a80af03d2305401487ff036e230c09b867696132c242c948e38b0e2c240ff4763815e07a460a87ff0ec60b7c01486c10052059a464c029026e1cbc26781c5190a0e2c61b47638a4e07dc0f4835f0ec6016c10e80ab1192238c307855f234a1e6a471c52711c5232639784cf207d1d8e4618029026e06dc3b1838b18d6023c0b448c3805232ea3b1c029026e149c0db82fd199217e42fd86770ec6223431847638c1e2a446628c448cef0d7c39784cf038a1d8a0b3c167109905a61af81b702d20c2c75388c11186233c46489450ced26965c68924815f02bc59a4763911a4232057c301060e30c4180830722320b8454b8cc90bea17c42fb89a50f36101489580af0ec6335405585b300b616546cf822c99ab085c44549a586020c1c17085f5134a02ac88c826506be1244667911118f1333e397903e999b3c642e58f3a934b0c04183911905c22a5c664835f134a223482049a580b60c04183911905c22a5c66481b70daa2a444d28c81040f081c6224c8191be320438f4ccba562120a664c40915e5196e522865b12f5331e2fa8c9510691c5638a8cb909e630aa363c6c7234e00b2662c207134932f62d0862e99771024852465b97d6303c32d89e0997307743184cb5840a32be2658c90993316fc6384c95880a1662649c0590469324651a906498fb47344ab4c51992231166708f33028239c2103c2070aca0d3259fc9a5152247344ad48e384ca31e2219ca4518a22d248d98b1a8617235459d88e283db10cc0f6830a84e709cc7324a3b94762c3459f8c448e031b5c2488700987f135468046f58dea051c6e04bcda2e62f32038c071187d09ee038811904f52e5e5e2844d172d21ce4398c8a815f16c4057492d927611344964c37928a22348604bbd98fa32da49cc615186d00fe397803e91b7236c49c472f99261cba43ccbbd10f1305641a8c14928b1124227894499274a1c61c4c91911a41aa644c44f13490aae1d0839d06ea1c4c01485270b320aac132811d17b5321644c893c9907320c2a1854720a1320e7d485411f69320610880b098fb3ea41e78fac98f316fc2ca4c7585560992638c5950b2e01b42774c699eba34340a08e9a98cb0a0c1ab4c5f8052047262dc9e51d05252e278894a988300c4017800091b7236c49d4c23843642c25a3cb47184530fe248827b871609ea61cc4bf095a2572614c39708b5308e6709061079e413a5b1ce4d05be2f6c5b185f50a46149460aca970605236e49b88db021624d24b4c56d12d130164ae81a513ad2ffe2248bea97f73f7482f4bb581b211825d1d10706052c464b88b110256308a5c9d27917fd12965c984a519a6308a5c9ccd318092e068e68c2896c712342fc4b358cd60c1a58fce970a6118362278b1e82df471c0b7912281d303a4306404180d6019c020828a964b1bfc00f4ad190a62b440164af98df62e8a55cc02b0596220c55c48b9917225b2577c23921292b7e2a8875a95ab04dc6354ad182ba1d1a565c587151d2b266228cd3187d29fe59a811c8387070c62a41f983ee07e44254a638542085a0e1c98103f2))) (q (q (ReplayFast.packedGroup 6 0x3c4c4b5467792460da45c146638ce64b2a2e5c5cb029a050c63f45cb993e051471f458184221d3c96545459362246c23d8b228a4717644b744a5891210ce4e78b6908f62542216c49104f50fc62779276869b25ec795892a864719dc46843138dea21cc639430399d63d040a38e108603393454b8c1085fb009419f863685c732c444642e19f0a3fe2167c3ef060d09ee62f839c84eb13bc427806b18e109964bc8f4d12dd02be8338f33028639c2038c6350c29009605780251c9a19d416f877d018a01c435e425782c211dc20484e8845f2414069c831120501c603886350b3602bc0128e4d0cea0b7c88c81f703b6034c8ff87b3244217ec3168cc50a6e0d32069c071015e0094726867505be183c9104071804a0b7c3be80af018a393431b8071062616cc06983188217449c57b40d380b20b3c2354071815e009444f80710c6a0b8c45c805b0cc501c601282df015e1df4062911903d2393433a86370626193403884050baa175c214808114b501c601280af113e44640fb83a0804b02bc4638071015e0094085825701a607cc16584bd1e2608ba069c02502160e2431a80af06be01c4085802504ae00ac13580d30c0227cc170837506e60e140458265154e0bf428885310a6a15048388ff11b2e160413a8a4284cb0d7c84b907b0606151431740d38c021b2c01483bd0ede0dd42ae8301043a081409b84cb01a5095e4f9802900561c4c293859318e2102413d877d03e60b2c12b876f042e08ba085c02500e202bc132810b0efa12f436d8c54821702bc0128635003e264c03882650c0200ac1af826b06ea0dcc1bc810b05c20c8c553866705f90c8e84b856906070bf45a2410b805215747b185590602236c10e8c39026e034e08580d312f1099629382650b261df41918c5485fb290462691b316290996014802b0e261bc4638840904ca02ac13dc08b07e100960158071015e009438982fd06060e3413d8385094a10b443c84330ae615a46258a3f168646cc589442d885a28ea252c35f208910ce1bb836b163d10b62cf8ac886ef301c7de430383e6278a17ec025070a01c401287130c020d7c17e899306e615747b18301043230e426790192122423c2e392c685fb148c1b98fc6804b0dcc01586e90e6210cc18180250efa07cc2f8830707de24ba012c731015e01c43748433060600a4015802510121b2c1ba835f04d60bf449785f10602076c09b8377085a0fb411384a514762e4c3c9859f2116172c80e44a59e9a12945c0442d905e0fca1bbd08f212239e406990750a822c4217ec02900561cc401288090dd202bc219830306ee1b2c1ba842d060e0bf4311922085fb0bf444744338dd21cc41bc860100e23f1c3b785590efa17ec38a84329187150c2a08fb6905f2ee43cdc3e908d51cc61af80af0dd2180403883790f36230c4178b170c7a1cc2461c0af06ea0ddc01483a10232230a3cdcfc70c6d1cc62688ee721211ba603886bd8a4e0cde1ba859280e302bc03888c685c71324888407186e601c2157c3bd066d01c605782af0dd201c431a85d50852019c13d8675070a0b8c4c942e196822c3c1708a3c8bb3482c24042e3a48a134436b4071815e231c05782af0dd218dc17185b9222201c41c284c885c7231c015802906f20e1417181f31596176473f46598cea149c1b8c37119290abe35e86350d7a2c5c37480af0e621b2c1cf83790f3623240f9860f0abe0abc6cf86588f371af43988b17015e1b2c374839f06f20ddc012802b060217c431583ef060e08cc11b82af0f360b2446f85bc8f371e6c74882d0919316ec2dc48c7a3a219d2398c6bd162e1ba405783a11b26046439888c3a3d6223e44792f8917302ac2df488f89c605aa427c5b909de16340568c988de3149c58446bd815e1bc44a086bc8fbb0a9416847c99cc247ec0c746638cc616fa378c0af099e1b2c26546e9815e01b41ba86748c97163c13543f18376302a189c5b10b6a0c4a1f4c0db05a10cde1bd85ba86470dec7b1430b9892334c62143038c0218f48af8302860f08dc53182328607180431e912716290be617c8c0c85c7166463a859285c346cc62342ab967231bc51941d9889e2e5a0b4c14306d1042e0ec903e815f0c1c17080af0de21f240f98169060618d415581f703e607a413582e30bea17c42fb830b0d8e429432590b301d222e4272814f0692246448b88d702162452185c30b064623ea155c5f50be217dc1af81b70f3601b441a82ab0812023c3668ea7117e2cec46341698f9202bc0f981e9060e04740b4826b0e163c84185c35f111a0c2c1918ff70486242a0b4c307023a02bc37881690c6a03a47908323911a453a0b4c60f0a422fb2057c7c903e60c1c19180af05be27a2057c0af0de21f240db830706be05a418182e3026e1ba2191c30705c202bc37887c903ee07cc1af8337060617dc2f885f50c6a105c41a879b08120c8a19bc0af0de21f2418381698c6a047407889e503ee230a057c6f1015e1f240f981b7060e183c88886350fba0cdc17e89e5225e05a219bc30305c604dc635821d07d2213a0b4c1f306be07dc0ed81b70daa2fb42878337044e0fc429a81688fbb14842d18bed06060b8c41a8137077a31ac10e884e8de30c1c17086f085370a6c30e46bd86be1af2378c35f060e1bc435e47c9860e2cd2385d1cd12211bc618384ca8d7b) (ReplayFast.packedGroup 6 0x8e408580e703e6425448784b11605039e0d0816d01cd06868a68167a2962342085cad9212a2c8a084cd03098212bc49084c10946452c2ab84b7128222fa02bc057004a0cfc0848025067e042c002805702da059c073ca6703e60b6c30483690c5e18c41b381ad035e068450a82970e4a1c84330831101ce0d220f9d14d1235059e56c860923962dd2085c057004a0cfc68181098946250410240fb8472053c2a740578afe009419f800506be0bf42e180fb021219dc2a28a6705b60d1c11c8c3d03e61444305830f02160da41b380c300ae18bc2a18532821706dc12f862f0a863d02084c1090bfa0d7c681808f021618742b3891304822492085c1b71246355c26088e482133b7c08485b1187a367c2ae912b0dfa17ec0db835f0c3e128c1028e570d260f8c36a85dd0b960ad41b38cd1124104264c98763021219dc33381f2821317f44c987bf047e187a07dc005004a0cfc07d81090722042c0b38385234e15342e081f30a2220d4440830482cf009419f80fb05fa0424085845303e6181413086310b364554544410b81f604241c881fe821303ec002835f004a0cfc4c981090496101c2a6810b02ce32c4268427b835a097a125c025067e1cbc1254261a2be07ca125c005004a0cfc4c9810922da03ec1af84cf02cd07ce38a897482cf06dc79e908f04be15a45c6410b894630ec7734109804a0cfc4c981091e6e15d40028025067e0d7c267908e821308fc86f8c2e81f70bf400285b10b461d8c22989f3098e02c2002c2fd01f604243d981c302120bf40f982cb051e001416f810b03062132085c10905fa03ec4bf810b0722042417e80fb18a9042e08481f3000a213c3d980fb004a0cfc62f811d0a5610aa084ce4d0212186408480c502120b7c726810b0d3e07a4568837924420dd42fd88d70b25042e012833f040a04240b38025067e26e4681827b0496166c085848901fe00140ed83c084970bf44f981091c9a09844178029011631c41258447031909860848e4d022631c413080b084f7340c012833f01f609ec2cd810b0536122407f800503b6176214dd15f1885059e16f82fd02ce16cc14d92cb04c639341c28ad085370b7c012833f01f61854221427b82120bf4012816704f60bfc11287c90bb909ee07d802505be393419f800502261e4c27783bd0b25059e72687130f2600144f6865c821303ec084827b0f7a059a13dc2df084508fe45184c311c5059e17e816702120b7c2d992cb0b1a098c07d80251c9a0cfc36d416781f6009419f8167000a076c11f827b1bb2359433b427b8bfa0a6a11fc167000a009419f81db0212166c681810b0bb219da0b3c02501fe0cfc084859b01f6059c252915f1bb1059e07d81fe821304240b381f70d020e54200416781f6009419f81670c021f5c37a8fa30d1a0da20b3c10901f6009472682fd067e059c0ed82ff03d208942ee823f0ffe056211fc1ff086619dc2ec8d651bb107fe2fe829b0c3d059e08482df000a08fc07d83f10e61042607d82df1c9a0bf4012827b021207dc2f183c68213009419f81ff0c020bf413d80fb05be1ba4726810903b60bfc0f482250cc61774055845d02ce257c1c584a306021d4c1f3847b16a90f9e3008677119214dc2b486f482cf06dc77384d108662f3c2914109804a0cfc17e827b01f60b7c72683c702120f9c11882c72596075c01381670c2a2b921f3d0d70edd0f1e3268b5084f7078c6c341ff85fa009416f86e91c9a09ec17f82250bba0f1c87c859703fe098422b43c79c9a1d4c41284ef130509ee012833f01f60b7c726800504f6480c63884ef04c6164c54b83bd8c2a48c213dc27b00090dee1e38e8284bf24ac0d289bc81f7009419f837b0c0203ec4dc825e81f70b7c72683e701f607cc42780050d5e08fa07dc3e705fa0dec16f8025067e03ec2da92cb0ce6099c200802b07221034658860104bf28d465c40fb87ce0bf416f837b0b0215741de8601004a1ba4726833f04be0bfc112912f104a17743a980fb087e0564102888e84bf0dec1f382fd05be16042ae83bd13e63934002840124062a5c43f825e8aa728d4318454d961e1d946104401800a0b7c0848c5a87cf0bf416f8e4d118e23e40f982cb051e001492282310aa610042a683e717d923e616f837b0b020bf446385b52596099c0158da1216217ec46bc59b0c5d231e17e88c703e60b2c5bc828e878317641e08c32918f0b7c1bd85811c9a009419f88c7099e257c40e82df240632c40b348c98c0224ac4de8a8922b5231e01281b7067e0b7c1bd85810aba18043748ee709a2231c0ed82ff04522f3c4a881f70a45231e0028c5f222d223e51a850486f70bf42d88c3d04c20dec4f98e4d01610dee4638025067e0bf42d88edf103a30f4131821b111e134477380050f7a09ec4dc879306f628d4538908c918f009419f82fd0b623b7c40e8c3d04c6086c4478ee71a05223e9018586909f0964427447b927a11ec4e046f58dea25d2439c5150b09213e0f982df25960b0c14347d797123e8c5c3479385be393401282ff02261f5c2778792905f001416f8e4d104a057442647b385be07cc12e84cd05864b2a1f8c2df0dd239341f880050ea60e1c41243f188e20b7c7268025067e045c1f847938ade098c3b7c20925951cc616f811702cd1c565c386f588f6277a374ce6910991b6e3ff92768d7b)) (q (ReplayFast.packedGroup 6 0xcee355915c8673393c24943318a5215ba197c02315710c5e2938c94862b001476d40a7814e2a6a185c00524c50be62928ab285c301ac3f042dda34e1b02160c06910410aae0668870853722cc72b4293881602a2089c02902260c5a132c25d0d0a237c63c42618b42112a125c5871535092622591f90b36289a120c20b0add07a623881e915c908f61c48852840f208441d802d0922314a0fbc263109107ce1ca801e83d308f427241c382a22aa20d7c25d0705059e3408016825312c48bd411d96762c0a033d22100cd042e1c887d30ffd042642092dc81e3259c1fc894681030fd43684067839a0ea202bc15f025100962fa86f8800b0094084800505ba184c450402580ae0cfc0338e4d05be00143088025244219d2012c05700ce0014308833f223207a416f83e517b63934012912f01da1aca012c08100ae001431a80670c220cfc5ed911905be0f947268b17004a100420b84d717462fb44f281b7041e086410e80f106ae27bc6d08455167e042c124811c8217081c4464081800a015c19f806701022f6a033c057067e2c5c0128067000a0c5449f86350c220ec419d80ff03b607a48e8810b0cea18ac2dc84a3038604741bb8485090611a4401832f1b5e304a08ed06f198a41b2033c00500ce020402b833f0496105a040c0570c220cfc248862a80e71314595406780ae0ed4002405780ce001419c9153062a0b7c72680250c6e015c33a80c50e2610142ea84290306020414d4057800a0ce40338315004a3bdc0f4915305be393402b837b225e11e407681af0ddd015e0028339004a019c77b81e922a6015c1028167023a132c4f280f113de3242033c067004a01cc0b38005062a0ce41d88ef701fe044c0f4824123a2081433a8261038711e40d7c40309c5019e012806700e701cc002831502ce06bc1fb80ff040a23b424184850bd20aaa0d7c073000a0ce4012816707ee08142e08cae822f0eac49e4073804a07cc0f483f7022e1b1c0128391000a0ce40b3872f099e324201dc4bf0c190096084803b00e60b7c88c889f03ee06bc2158024835f042403982df0efa00ec0628109007601cc44f8167038632d2039c03b0212009416e80730f1a10ac01d8109004a1e3403981af02ce3bdc0ed826503d20ec407f829323a2098423c83f117920be2130cccb11d907fe053805a835f00ec0848167035e009418a82dd00e60ec477b80ff0226076c0f481ff0cea098431a86f1040a132c6608409146a332c8548c0918062fdc3f98541243109860ed80ff08560c2a0d7c03b02123074002403b835e042488c82df0efa00ec8978bdb13ca04240d79119058207dc5ed82e1112500ee084803b0c6a06bc88c81f70662059c16f877d17b603fc0ed89e506ae08e4130403b821200940d791191c9a07a4160847905be00ec30892810e7900ee01d8331858204240d791191c9a07a45ed81170d8100ee0b38109035e0f1c16f877d17b603fc1028371070a06b401d42c1821206bc88c82c117b607a416f877d06f60cc401286110c6a023c0fb81db174610040db821d167e31446628a910cd636bc63e43319c9a045c3ff84ef259e0012160c167021206bc16f877d17b603fc0db8371146a0b040d68f3084c30f9c5f089dd255228f2125c02505ba184459584c517460ccc1258330835f0fdc1308109004a0b740d78443077a07cc0fb8a7e88870fdc13085ef0ea213920d7c3f704c207cc1598f21035d10ce5fb8c0907562e82200c02505ba2e8c19942618212009413083f708022c5c3088a7f04c2042401284010c6a18441fb82dd022e2ecc0f9821d1656131439d845b0e02252c43c81c10c5910060b38a35144a18c2130c109004a0b743de840104c210ae308896484c3059c0848025062a1ef420083f701fe07cc0ed830b03d20982185c3e70615105e2648b2a8803059c084802505ba0fdc08b81ff09de100430885fb0aa50fde08483f688033dbc2fc820b0d750fde8a9802481bb016406e43f1984e20c460443e78a6a1794288848718110f1e5ba883116d10f06293839a877b266c9188af286e30dc4495438593c2068c32d437191d6251c7ff88d085830dc4506403b8a1a00ec1604371937a2d7412f92248623087c1474305928a24b20b3c16703ee0c06340860085fb184c109828885c307a4372424183fe090216dc3190b290a6e55a835284c3487c1cf85870de1092e1078360848313bc1b8802c834300b420484f682cf0014355810902ce1dd4821416783e607a40ed8167000a04240d086ab22a61abc29b8ab0847f1aac30e41ff8eea105c09a8e0083e73bdc00241c39c9a095c33a41af83d211e465d8824834315e40b3c0050d561882085d1d10cb103ee1a480fb2129042619c800480cf29644a040579c9a0e2c54b4005800a015c0fb82fd0d02129c0e14005804a0cfc002805703ee1a0430085e306be09ac08481f710961c6403382e10f110426012833f00ae178c00281f70d0209ac300835f021245340db8a0d17122c8c12f83f682131804073c1671255015e0738025067e015c30082fd0212042c25e8239229a4254487410b81ce4534012833f00ae1804084897911d646cc487410981ce009419f800500ae18040f940e7804a0cfc00280570c020bf45c48ad91646039c5068aef0979039e56c91b31645015e012833f000a042417e8057097a) (q (ReplayFast.packedGroup 6 0x33fc1008dfd093e051c4db856919c1119e0db8466889700fc308844b08e2154c01644678ac2252c66f8e07028e119a1fbc1b7172a286c5fd8cde863f084c01f820b0a8a2cac1fb92450b02132421681b7248a00fc3088d930736161c91083790b7632c4172831f0d9a14cc2b09043093e248c2b489b687ef084c01f8b2b0ade15dc10581fb07ed15be7278213036e116c1e28d93168e04d4635846788ce24da2a2c213007e2cac2a292450ade16062bb857999ee063a2b7c213007e2cac2168213007e2cac264838b036e1514922847d0c22105410590fb091600b421480df0aa6101c2ae8561034a26d466989b68ac33ccc6628f308abb22342ae4545842600fc59584c90ac215dc25b83f6832f381444485451cda04c40cb81931dae3cbc81f8161183100fe267803e8ac32cac216838b036e082c0fd8b2b0c22084c1e1841508fa083c105823705a2033406d8b47091600b406f85530896252c66f8e071e62051c2aece071b2a1c24798455788b60c14446905e8aa70ba48a1420186c208022a6c6ab20cd1516832888d25d6041c7c5429d99be3cc47d8906d209a02f414e45379f8623aa23fc5ef08fd04c67368cdd061204c4702870d01c23f3a0c8c193032239b46f88ed68a6716e443c894b20d914be67f91d3051514ae3768f571eca172479145258c0a472a291c25300590df666083c306fa138a046c08d11d509862b68260811b251c0918105011a1dfc46844f78bc62dda268c61309a1135e2568ca689a3084c5f144c7a1da16343258b56898725a449a44bd8c221464109925b0d7e0dcc5e944b78c220b9c0fd44a98c22122c1c78a1e894f07844b040dd85ca0b2c3ab8df504ba01fc06e82da894b084c24240dd82ba13ba041c08301b912260c0828a890f486459c4485950a1e72234c21308d237c427284838c2211fe2f985f71edd11ee23491e3111111be6f888aa88d3084c8119021065a460438f446792623d3c49d444b88e236ea223d111042614841bf8bae88870e2c41d440185d203ac200442b942615a4520441785ca19fa202c8b90fb907660ec8bff17890cbe197802c8807220c507440184264082120c2e504810ffe34c8c7087ef08cc11b820f07e30b448818fa087cf176c21443e584b60bda00ec25900390f1e44188970d650ef65dd859885cf009c173820b17650ed6165875687630d0482143a98b664b2a1c2c039104207dc965437782ba0d5a1aec20d03f50bde53d82dc83871c4c2ca82630059067e8918a03238d055e1bb8852808b001402241019ae615246d240fba0f215247df4045a2ba070c07d86010afe01140cf810105ee055c95282aa82af159c2b8835d256e1e0c3c2815686bb4adc4c242f7833e45742b881c30ace0bdc3004101a2ba14b40e1857101f600243008045020223741ae815113ed0d762b8833f83c20cfa17bc57f0f7626543dc8156833f45740e180fb0ace15c40048601008a29b456b8b85256e282c0a8c25d055605440cf41c381f6180402281c30b623b7c18e835d08a6177415a83670c02070c07d831d09520bdc95b925714090d7630080450a4249848ae85670aea15c42bf881d03fa0d741c292c1131a1e543cc8156870b2bfc56e435d94c22b1c95b8a00838703ec8ae852d0386313c2fe90f113f9070e2b38575001218040228ad314d62d4c22984c7256e282412e82ab0706054618b835c81f70ec40e1815122ba15c4300857f008a0e141d48521076a03ec1de85cf0ae2239a1dec5670ae21fec3fe815681f703ec8a48918876b2c843888b7b17f202521d8c1c302a245742ba897d0c0201142298385075216c429085dd24c20ad41b392b707621c446688b6a87630b2c4fd43a9808a45742ba897d070a070c2b08567072226b45b24151a2ba05440804385838645740a886030aea25f42b88601008a0e144d780fb13b62cdc4ea43858ace0e141d48c3d047242544d3914e87532cec4ec43858ace101c76f839113923e244e941518ae2119c0a88ac30b9e24320a8c0450ace15d44be84670c02114c1c2840702a20ea42d892a10bb90ea657f8b0482a32afc567815123aa2b321c2c5670c023b7c1c889ad15e1070e022915d02020e14300857512fa070c975914e8387159c2b881c3080e3b7c1c88a9310662a7a1c2ccd113210d7617688828387297407d81c306910aae12e84cd06ba0c5c15588568583097418b867f05820d520e5c51103950e0e12e92ca86ef098c42b4371880e02a43f685f30fe1067e12e880f0b6e4b2a022c19f008a076c73b433fa1b64824415404599a20c04022833f2296274219fc301008a29da198c2eb06610b661fa82390b310a5e232921c808b011435585de83bf1484436404583be00148ae829705b21c3c18082970c06011216cc571120d0a5e2b888f683bf077c8ae80050c2e0a5c16c82d5256e0ffc165831503fa44e216cccd115050a5e6688ae283bf45740cf829705aa340c95b920903be0b641b39139224e0da4061912485b3180c19f87b4852f45740cf86011a0612a414b8c3d0472119c0b7894316964aac62b42978ace069e6688afc833f001417b810082af0da41b3819f034e45848ab8297087a271a022c5711a060dc45b38045139a21941b3914f05aa45245ce912705b20da40ab8297087a1a6a1b8d27f252611fc4d183ad0a5e482219fc2d508dd) (ReplayFast.packedGroup 6 0x6ac41b817715b6001419e803e82ef4aec0bb41f7800a29d20f8c1ab03ee05dc2d8863503e106ae268928503b62b6c002920914e905de0d58993042a2eac17e8176842b06ac5d6800514ea08545088243107a2e92121d2b503562eb40028a7515b608f616a915d251a059a10ac6fb0b8606ac0fbc899175906ae0bb852103563f1a0bbc17703e318045d641779752001441b81770c6a2eac0f88ae715b507c619e806682ef183c0028a750a324ad42ad8adb03fa4b0205cc3cf038d025e05c847308ea11c42fb85f30bde06dc2458635114a06ec6c480ab012e05dc20581f70b3105de2f784730be60e4422190b1042a0e1204bc5bd018a1ad404b828e80e311cc2f785f3072a42c423a85f7012e4a12024c375081618d4024872f072a0812024c375009205dc2ee893300e210342c5853b0c6a08f41ca81f0847b215c1cc80050a76076c2ee86350b36090c12f8579047a340c537914b132d097e790811e848717742d88635178d08f68e18d03090d01c602481770bba0dd420685b10b1614ec660863500e208f41ca84cb1ef508f602485dd0b1618d400f894f011d080e0f7802c8393038410141c7988201420bbc37500da05dc9448bd282ef0dd40bb8f710bae2e442064177856a0fd494283010d0218d41b3875f1711023690c88c4809334cc91d806d047a01240e381770b0e3c8417b80050c2217bc2728459072a0fac1f680f315760c6490381b9011905de0bb8d32811b04c4102808d0d56423a0e3c68100da146c21b84590eda072416d4071811602240f782f6809334cc91d80490a361a0403681eb08f207342724049847a1164699868100920f7c37180708093071c36e8049187908f669986812476146c0368e5d08e222ac0e6823d038e1d6412188db0db9090e25484ce847b34cc28d86812476397423888ab039a08f430881f1803e22ac23884cf0eb207c414d423d9a660dd428d86812476397423888ab039a445c371845d01b60354048861503d611ac3138758839b17e40e680f90b0d08b60d289b6840306944da41098c2e080400480170d5615d42908c3d0b6204241448559039e264c1f08b18821317ec10081090c3d08660628268841f084c5d7837310d9080630082fd0c36128c76f8c3d0c2e205c0e482630f960d7c1d841098946185c00b8c3d1dbe16c440b876903921f2c26084af02124b444774057841e015c1c981e880af015c0f440a3800a0d0202bc20f039201ac051845900ae201411e418b82860514655405781463984107806b039208044048395173643e402b91b91a11028e10781c900d6028c11e8f71098e1772051c201041e01ac0e482a9115a062c404851b25f2175c54391ff0632028c1938c92831717741428d890315083e31a801f03d108060628bde83d3072400281fa832f1cd412e831710ae20841588382832323ac121891a8297462c356849d087209e415e413f917206ea098cbcf068a04c409f814918ed04c61a2870318c5045e2e588d2820b1cac3b840939b12063a048c0ab08b9019e049803f80ce00fc309911105ce1cbc64880910802092a048d1110e5e324472b8e0508f6041201fc067012204c40a5872f007e045c648847f1b5a10d4184846f065a0d8422282c700b606ec5be414b80ce2caa098cb2b0e5e3244098837d2095019e04884cf00ce111c25284690c220b9c44584b7078e00a41748d93204237c40a58235248a43ec3d2414b98c2474a033c14b0122064492284cf090618444458227090a14bc172875700cd064626784b71115052e04884cf099206442bb861105ce222443083330d7e19740a585871961064604884cf0906184426481970322391c0f48233110644b453941e98c220b9c0fd822d090a478c55091d2832f18440f44191832e06dc04884cf09060f1430882e70c6a1324107838b005a20a45428553066637c46fa844506c20ac42318190832f02442678483078a1844264819703d311bc43092cf03d1065e0db84cf0c220b9c04884830c6a1324107838b061600b41168a850546101416880db03230fdc4a5829c81230244049c617099e4a1c2a6409184020244165844b0c6a133c39782cb202632441098093022e10d410581150495045e39784cf022e391c1e1904a8127324472b8e05032e0412048c2010c6a1cbc26782130122088410e924520ce2fa42158a3c8123080431a872f099e3244109820b063e02441be904b026207ec7c085370742133c238881908de202c2748093038904c672b8e05043210ca048c4cf0e5e06dc08b8f2f2096097c0c883c30122391c0988366863f1cbc267837d2096045c2218433043210d4702421993562adc1d58fa6822f1cbc26781b71e5e097c60281ad022e2e32100c31f08ce084c01f8b2b040210b42bb820b111208646c9824a8a6731ac182903c885b00fc59584c9094610b40db845b0a6611bc1be8c6b168e0c1492389308a670f14107421988b6155c09e926d1912252a107c1b708b6155c1fb894b19be381c0a38f308403084c01f820f04162cac100821908cf0884225c21d217908062bb8085099206341c5844b029621241004219842600fc595842d042600fc59584c907160f0c0db847d0c221054107820b089615844918467168e151410c88830ffe20a406f8553084e1084299828a8a8b084c1e18b470e8208da299c00f0aba))))) (q (q (q (ReplayFast.packedGroup 6 0xb5c7ce419585aa449c8a79209227210f40ca922a832f146c81b80a90b0e065c82a420f8a62143c1244205956a105a101c33d097907be95482d9083907a629f858281770b141344095817602520d0c6df06da2e2a0b9c31306360c0a080c1011b6104860c083ae82232ce448d812b158903c62bf8967014e435206fc4c50d46257406f80f109e6128c165921917e61412078c6a3098a0e544b7800500f24b4447540df8d4613141c8894712f6128c8ca86a3098a13cc4ae40cda10639f46758d9b20f20ec484740a781e225e204fd1a7014e0e2c23883970722027c002874c814f029c0f48111000a05cc15f81c70242469c27b863503de10a438d91c50196033405585dd248621fc06f820300560bac10688570f1e4b2c0d08309041e0c6c1bf820508ca04c45cf801709022542101c173234e071c12541efa34e05cc0e384f708a60e74015824a83d304448d38173038e13dc15f874f03d207bc2298431049507be214871b238a033411841c7804e21720dacc83049906860bc8173057e1c6c0b982bf13ea2ebc32287f8814f469c20381a10f62098c053831883430acc2a7836f034105ce8d381732512469c2718477065d06ce21483e704d2115a0b9c371022300140bc40f384aa097a071c3ed08d5037e8e280c1846a0d7411b40bb8a3602a40f79055081200b205cc0ed0306046a03cd1cd11dd014604282df0fe900f63ae8c9a802b1d2c3c090c28007000c1ac4011869e2f0a001cfb1063e000c87d8cb701e63eca001c0791d6a01a415380111f563ec40018de906820ba401e8031017a01443238015052202c203ccfb100223eac0018de909aa1144153401b8b1e43b2008c079000637a41a080111ad60ccc7d4801b1f5a02e405d817502e63c1475a910b196e2ef40e386471be20fda00dc01b00f100461ba8079000637a41a082e9084a02240b681b3196e00c400883c907d63eb406080510c9219a406f839f08fa038c08840df85d2109404582530b0e022453d924080230ba4212801108ba3eb2008c2e9084a022c044837507321a94296847d000637a40d98cb7006205b403c83331f5209bc0368341079e030402886490cd2190c08880df0022080c0f28f6683670ba411380799f620fd403c414b90420d5a03ccfaf1f5601e47d782e90842117423083c909ea1aa47d48fb3092a1012079c3d51c8a3ea205ccfad01720d147d740b99f5a02ec0018de9006a0d040a58cb701723eac78082508173052c65b8fad0176000c6f4803500de0d041998fa9177a02e40d98647036a0ccc7d484a301e6141a0dacfad0a023ec2071c0e101c60c020a5c2e9044d03ce1a0850102963c14728813501e606d2199c3e12349006e210801a836b10540018de91d6a05cc1a0844919ee32dc6fb826f00060ba497c81b480370ba400d432589a643e2153d0fb196d06ce15380b5049d000e001836b070a0fac1f683df036632dc7d48faf1ca212641c682e908c218d410241b386d6000c1c283eb1f5e081419286d48007000c1e38fae80f313f47d640039f5a01e4782800306663942001c36b07c23ea41f78cb7000612747d8407986d60f2417483ef07c206cc7d980091f5a32dc0608fa9068205b40c28d6b005e0a9c32386490caa01e412884151f560dd49178845064e0fde728814b1f610dae1fb838506d63eba1fbc38509910e361a08427084235ac1c68faa870b12447d78385078f3eb41a2c2e90a060d121c2c38505d212443548faf1f520f1c1e48fb307ee13d42308401080b170c2bf80091f520ba4058831905223ed4641843b142d100624a8fb087ef0f1c1f68cb7070a0ba43548fa909223ebc7d58fb10682125427f838d1e0a0eec6b543c7870a0ba422e438d87a60e321d8c3d309320e365ea82a6870b0ba487d8391197d0df64ab872d12b90d6678282e903750d061748341068b06ec782434185d20d0465b83591ca2050c1a24359868232dc17491e31bd205241a2cfaf044f0fbc445822714b50d06026819d029a3ebc0a38de90ac60cce002832781d607da18fc5011f590c2e07a813485d30ba47d68fb10a023c1406880d704690c0675a8df11ca10ba606a80db04690b9e31a85e685bf063411c921485b705843d142c7867a11a215fc15301890af60f382f6854b0af415285bc857b39fc34191fc85470804370422d845a2692023c04711fe01a443a80ed03ea206a023ca81008e0a8c1c682bc85472a3c06c82a2857b011c1ac852314f6104a151ca8f0726118a089c2df02ba30046328112853b0da41b3819d056a21d47188e7e833f067c1b4429b80fe3f542854289a386076c1b38f730d41067e0ce819e850b0d9c15a902b1cfd09e68e68c2684d30954145425f88aa2b2a0d0c1630341090e210845a842b168c46f4105820a1eaa104c901089a243207ec5f30bea03f20fbc491023d0746534856514d9070610481d1259505560aa802b057d06be02b853a812b146c529825d035e025481941ab8a32183c6114177a39a00fe0fb8177174a00fc5d381c1164e06ac2cd85a10b4a2eac5d48735142218d400f89bf175a05dc5d28b9104721a040ed92a9171e0e5c5cc8ee719f506ae01f81aa838300fc0e0862f02ee2e9401f8ba70b4a2ea40f8c51b1ea6470a0d5c1c10c5d05de01f81c1174e05dc8e48bac82ef18d45d5803f19a62e9a01fc1f10c2e) (ReplayFast.packedGroup 6 0x3fcc6cc86350ffa0ae480b829f0fc9004e03087d906921f1a008c0630026006c008805f1b02060478b837d0fb206b4379401b86fa13cc3f340138022003c02f8d9f003633fc00e833f09c223343078cc10d3a004c6ce8d6d0a92365a009c00f043202ac009401d801e006c6cf8591003a1ad434e8cc11f910076007801d0b22006c6cf86b51b3e3304080401d8b22003c00d80110306060405c86350fd200740c0852b008500762c8801b0c6a1fa46cf850109fe37c40588be710f63a4c09d801c816318a431186fd0d3a33040da401d8dce1bdc15c871c8023003c008801b001e00446cf801d04d6075c35a869d198202c48b480611dc502c68b48d9f00c202c42a48eb6816345a40308ed8803b0044007806100be164400e8d4d1df602e477886350fd23b3c2e486310c0e21f200ec011001e367c00e80b1053e036c11d40b18afe02c405cc6350ca502c6006809d0136018402f8d3b1aa2353c69f83b30a86043a00ec0110b22003c030805f003a352477a863500861fa41de8ecc803b00442c8800f0c6a0074021c4f310f90076226801d1c6e201c2789261102900763b9926109e21dda008c06100c63b1c03080630d86003c0218ec309fa3b1403080630c523afa007c00f01620d0a007c16b016202e4007806100be018c0088d3d04ba0954170801d06c6350a00ed0cf259d004605c816b00be018c008834f23fa36046bb8d890c52354c27f8d7e802300740ae816b01722b2c210800f80ba019402f8063085235f40ad800f04b200446cc40b9817205ac02f806502b6018c6be834f1b3102e6058816b00ba103c4578756816305ac0588161115600147098a7b023d02c600280b102d602e4032805f00c6101c1f28d7c817302c40af816b0171057e03080630fee19ec78d40b98c6a0a94023852f00ca017c0318d9d0b3e117c44e40b182d6018402f8063016234f467f8d42816318d4141815f016205ac02e81ed09c610241f2828d051602e404941ed82d614bc032805f09c2366205cc11f05fe07b2058c63502d6017423888ab02be0a0c2718409017206ec42c80b0817322ac0af80ab08e2138c204863505ba097c12d828d18f2183c44240b1837602c40c780b904be2fba0b5c635042a0d0c0b58215070201fc042805d078237d412e82ed07fe0d521e0c0650cda211c72a8850870301840328d35112108560b58381042a018403187db07ed0856042806100c608541e08ec319fe3b721e0c06100c611341a587de877b171c77943818ca6139a10ac2db00ca018c33683c082d718d40b5821502be0e040b0808508020f1a1c0c25f07ca16621bec06100c60d2a10ac2150687018403182f706961faa17bc06100ca34d210ac16b0c6a057410a82bd84be02a210ac635010a0f1c030806500c619b445884df112105ae31a8085042a0f1c1418343082200a41c0816b259e19b444887d51efe21f2141c3c700c2018c0b083fa842b085415e821515020214141863505ee1a743078521077a073217bc60523960df210ac05d080a18d40428375081a0a1c10a82f70815085603f8769042a4402206c18104b60a042c8802d21ca03e42fc86110c1e189435c44058c6a0214030806500c60f1c202866d11621ff433d845f0f7607e444e440582c2103a200c06100c60fee33683f786961ff21e3c06500c621541e0cded10a10df64378ffd10f90cfe91c816a82031a7402f806302020df46b48d6f0b3a15046ba41018d3a0cfc02f80631b061674080437d80be150c2a38da70b1e1ce219fc06500be37946b8427d80ca018c6f6424584ba1fb48ff8596821311d42388473070a00b2022ce2b12fa0424257804517b904260228bb1021108fe0028a64821343c449040458c0201140d38617047e09f40848cd113e2028c48286cb098206b4526836d048a436a084ccd10c06011411f852d0c2e464c54c810921be13041be918284fb185c668827d158243cc16c427d99a209f48a6890484fb18042bf81a70c064b14332423f8f9a15c42b38cd1047e069c8508b2d144600141448a8c847f428430081a719a22fc45fa831d1445069e2fe81a7047e01120d3c00522ba1aac2b38571078209f40d38109067d069e95b81a6878345742b8856704fa23dc08488f284fb001430b827d06764adc25940ad80d601b405683fa8763270c0d48b5c875f0dcc1cd437b89de0ebc1bd40c9a216016c064818e8173045405c839906650ebe1ba80a887334784147438d804600841994385805614a41c2436f80d60dba1c2c25b06dd0dee01688211e7d0dbe2058598866700b48e8811a834b22f40d2898a86472efc31b427b84f60c8a0c5cc6903160cca1b5c01d01890d760918009210238221acd1c30e150d160558462868312b40bb433399160534724431f80f2448c385431b878a1b5a18cc005153d0c4e6438d0b093a33ca181c56902ed03be013811501de0dea037c509033a063c037841e86030db495e850885d315c413c403d807a38ea16fccad0ec2392a16cc91b19a22442162c0df099d0afe19e8005057701cc03342b3851201e2157c36706d20aec0ca4095a06e0252089c02102250a9e4e59284848314a4120429191ee2af2085c10b092509d628d83c084d3149c157425f8a4209d2128ca81130109364438e6484972e4411c90d08493178c0fa8eff059626746e78b78844f)) (q (ReplayFast.packedGroup 6 0x13148ca8073159a44f496b85a68363001453280731656026c2518921058e041c8028138835f0d7c05840638146018a0d3c99714be23c45524197814609ec0db8f30832b495435e41938a8e3c3a0c8c94916e905ae267883a80c307ac0fa8edf0b621d8c1ba8587234a05ac030418386ce09c41a3416ba06e058c3a3885a8273254c09c41698ada05da0b3c0c50e15057e529800e82b7143c298414b8ae6083a04ac095013104e68e68b6a825f4a4c04d410f825201e2080c41704ba0a4c1ad80290ce103ee2b282e881e3168458640e789e603961a08506812b181428883ad224e44f45ce914f06d20d9c07285ad0b5604ec24d809481c301fc10240dd99a6002a00bc253000a065c00b40c385d61e9a05cd0bb2196135477c40b1820a00fc04ec09d0f6d02a667a8e8502823d1a053c00f0491005e0078eff059607d47898314801f253c05882510162003c31a8af9059607d404f80a9014e133c14781b905e6005400b8a35211902c62fa800f182e14741298852801f17d460b85190bda17cc0bc825308461cec31a84e3100217740078ab5019e14e4147400f8c02193400740a9872e3b9a053c2cd1fb5028682a825d074a1bfc72e403f807e2fc40028a9f1462255a01fc0a718360e5401f8b6f01422f442d4895681430c640538c1b0142011c4e980a917e2043475780a917e212e44ab40a9814e0e5c60d40a7814e02a419d82788153255c0548bf1000a28c454f40a9814e00142968877067a0aea053cb6f15fa001454f809986ce0da4061809881430c640538c25145a028460d883d04f202a457e8e590ae600fc0398957094e2fc2054c0a118364adc51640a78c6a028460d8a2d034e09e2050c0a112ae28b431a8c25096a2dba050c279000a028454f404586760112050c33b047a2bf204ec8c301f5026e8e68b5e8017002c15740998016065204ac00b0d350196635801080c706dc0e240578f5229f2028c44d0ba21a042cd81db0495010e03a900080370dac42940138016064c07081391dca19bc8cb86550d0e01dc15b81b0802324ac00280790026006c073829d0021006e009801b11d601444a380a70086107446840438086004c06240438026006c02880a712f2001403c870b0322010c8e18cf112de076c942827880a3004c4bc88eb000a01e402880c5044e1c2a028c00500f2015c4b788d12526014202bc01312f223ac0028f3900f1010e475800500f207841ac40138036001403c801300860b6402b8063012a1a040ed82f505a610bc032409584f225ec7fe896e80c7148400d801300ae25ec02182d900c644ac0548065869a23aa031c00b0a4214f40028079055e217c487405780860b6400d8013000a01e402b8edf0b620c7489588eb00c225bc95b82fd121d018687c92b280af09e402182d9000a01e439380571696076c904890f01ba039a02bc01b0026015c475800500f24b0c4b7405791d6251c28d868103b628ac0f7805711a1010e00280790086470c144853680270184009870a80c30014073805d12f60b9c030825d0a6e006c4b3800500f2219c17d80ff09b61972030c0610e4e039c02e897b062e20841ab815d09de00b40e1824107510186393800501ce01744bd91ad0036259c0fd80270a52070c02fc59b140d01762e1863680a30e5c4a84043800a07c403c401d81fe014200dc63700260b64393801b003a039c0b080c504ae146c0d7814a803b004c16c809f00361c9c04a801d0ef22c9200ec09f012a2be200dc01305b2027c002807912de006c4758e77048e004200dc96f000a4b4403c4013802623ac002807905ae3e744bc91c303b61a0429b4013800a0aca008c01300222542009c2f112f2257416280f11cae22ac07f80ed0236058418f401190622572007ca351f9209e2006c2df02860534646400b801e0cec007800d0c061874005816703b6006c00e8011224e166c39a92090025002e00d800b001e0034301861d0ad61a742b8801d00221dec95d880e8037006c71b800b801600360078cd10f9d002e008800f0c2e180c30e9127229e166c005853d0a86010c5c890d70146000a005c01b001e437c008857f001a002c04e8099013616bc3699197237e485c186849702d204ba021c00f0c0618741df8543201e010a00ec37d00361f0c893859b0022017c00e8ddb17220dd43d6805d22961cca02ec00f21be128c30b805d10761f8c25d82d880bf0114007401d800a0072021c0050f5d00763f787ae80231804007c0110dee00143c8805f001e040c0504013800a1d9a008c551001f003c39b80130e52004431a8e370eb5004e009800f00c2019400e8d350e9100762a8801300c2019469a88148027004c00dd1cd1021004e2a88013001e0174032805f00360dc439f801d0c7e1d6a00ec6350021006e007806100c60d2c39940138022019403186350026208c6f68826802700440078635002609f42a8875480272b7c007c00f002320b48a68724801f003c17b91cd10d5003e008800f018a006c308833d0025006e008800f018a054c00d8635003a1dcc3368784803b18d4032805f00c61a443ea88550c1218c420d83688037003c00880c505ee20540a988070c6a19b4413401385ca0174030806502c23b4c1ab82630b221db2008c01300220cf403280631fda33fc81d40138022003c032805f00c60d7c009837d0ed6) (q (ReplayFast.packedGroup 6 0x3a740a08d0e85ab00146698aac85a709e41818044859b091c83042a989e60d0459840558792015214ec3c923cd0a2e1e482d284eb0f241db425f87920ee212ac3c904a905de1e6817684b30f2c0bb4247879e05da11fc3d302ed082e1ed8176840b0f540bb41f987ae05da0f9c3d102ed07be227817683af0f640bb41cf87ba05da0e3c3ab02ed07062b981768273139409c419389d204e20b9c4070271058e204813882c3058409c415388ee04e2096c607149d03ce03480f28203359c36240ef838e03ba06fc1cf01bd038631a81f281bf082c0e040b7946e0042050c0a1244502a613092f1166213cc15b40a1872205dc1cb85730089027e144820e811309ac0d4824881070c6c0bb407f85ae0b5411f406b848e0b5c187823a80cb096412f91b303dd005e14b81e10539003e0078017009700140eb4017810602dc00b88010ead005e035800f01060b941ab80b7002e32c40b18409065d005e007806b002e020c05b80e1206631741728357187a09e403f838505ce012c080909b00ca17b410d873b00ca22dc13a80df04f602a40c98172810701ac007801713ea0ed404482db2476091200bcc3d04f20e4404181770556054c0ed80171ed60112041c2cd1d19003e035800f253501062248176801f0014041806b001e010481b80a08083010461e82790c0a18bc2cd87170d0a04e429392891105003e00281db04ae003c04f40cb85da0dda04fcf4d0089020e002806b010647f42ed833e8107020c12b800f008a144c440806b2535020e04f807f0726010422982cb0106177410291fe813f05dc04f81f9027101ae165825d04ae0d3c11c8005001e01140358869027101ae12e812d000a003c022806b04ae08e4065801d0741032e47480ca825b01ac0bb825d069e01fc47f8005013e04e409681f9a3d2026c8a589c481970ba41b4828280d7001412e8257001e011428982a900d608e450e8a5080ff0b2c60c81f9008a01fc3ab828b04ae08e428981bb01b20d0a03fc0cb00fe06ea065c1b901b2032a0fcc347036e057e0fc815e868f46e48c085dc8197032c14587570472001412b800f008a144c1a1cb4d0b090cfe5838179151d0cee07e84ee863b2f040bb43198e9a0b9a0ebc01d03ad0aee12b80a7008a44fc7a641d7a39a075c8a581ea825b029c12b8045003a05e409682f31e9a076c16585130bba28bc143412d87ce04b200ec0a700820aec042801d02f20f9c1cc815c803b0aec00e8317a39a0ae200ec01d05b3473415b42bb85760b64186d1cd00750b668e682b705120ae215dc2d9014e011418682bb052e0c5604a829e85770c3416c80a7008a0c5415b809505750c56661825702720b9c909430d85b2077412b80a7008a144c130825300760b546618a4f02710bfe1b481ad00210b660538257008a144c8e6825705260adc0eb828905720b94661813905ce0b6482b929709b9029e0f980a685ef173c00842f5998604e20d1c1a30021095e8e68256808b01147c641a7808a069a0cbc045032d0476022811c832301140c842eb808a2d82032c04500c90046022801085d301141d84111808a044213dc04504f5068602281a084f3011413c41d9808a0762173c04514690b8602286de8533011414c42dd808a18f216cc04511690b4e022857a858f01145fb42c5808a30b215dc04516050ae60228b38856f011455242b3808a2c8a157c04517150a960228bca853f0114575429d808a288214bc04515150a4e0228bd6850701145ae427d808a2faa138c04513c109ae022898684c30114537425f808a297a12cc04514ad095e0228c2a84ab01142be4253808a2b62128c0451451092e0228a44849301145064247808a27fa120c045169108fe0228ac4847b0114599423b808a27e2113c0451635085602289bc841f01144d84207808a28ca0f7c04513d507b6022899683d701144eb41e9808a303a0e1ca7b027106c62388138808b36fc5db804514f1042623884730be60dbc084415d8716081a0a9c0b7040903ce0ae808523fa0e64079414b89c604e2097c8ab0271040e26b8176808f499c09c403b80762dcc31a81d680770014532804716da04bc0bb857300763964502403b825e05dc227804716da15cc0028a6502062d642e98555056a076c73f89b300762482097c10316b20e4404d800502a62992081c23f008e2db40818b71029605dc097809b02a728c4490412f889a075c262807303862b3489e80ff1cae04e44908149221d040e22681d70a26167c557925d1fde04e42b28177007e06c456689210f2e07a2023c1d7008e2d640028a6502062dc4409812f1366054c37d8203140a2b3416a8f9d018a2c720a9c1d70c6a2dcc5b8859f02a600fa0f4c1e90135054e94f81390a2a18144398239254e352c1fa8b1d052e138a097c1d70c6a2dcc0238b59000a29940a9803f04c205dc1ca812e82a7075c4098203159a45244904047800a2994081804713664a4c0f5404796e2011c0628a05044e2c72081c23f02a626cc3e28103165e07ae1cb809a82a7075c081839302ee18d45b981eb02a6113c2d38505097e24820f5c1eb047d040e5ac800514ca040c4d9868103b6075c31a8b7303da11340f882fb163a03fc31d85a700dd07b652991c3163907ae0f88b1c82071a040ed800514ca0bec081892083af1ac45ba401da386448c0ed801c8387) (ReplayFast.packedGroup 6 0x31b471181cf1c4d03de6368e27040a385207ace6b20ba05140a18cdb223e3cb2078cf551e961354756404384fa0bc41258043008a07848e18241007209c41708075053205f2021c04301e209c2021c2af04fa092c021839503b2229a021c04303d103c601c81f10481030e5188010817700ec1628f2b040d00e601c84f11972017406280bb007213c45fe859b0c6502ee13c8717007102de013802b0a5202da036c06d032502de01682630f82166201cc1610072017406280b70186070c01640b782a6058c0c940518476089c1298051053d017e1b4809a80bb02ec022805f04ae144c02e81610c6e003c1a985f703260fd42c4405f80ba058412e8355001e18da02ec0b700ba37d42fa805f0d09017607880b70176011412b805d001e31ec92582d901ea0fe418a828281eb144c2c4405d84ae03c402e827d07f202ec022851309b203d205bc0b70c6d03d609682c4816f053c05b80f509e203dc07c8f51054903e6002801c81ef003c07b40f5801e03d412b80f7907e166c2f040f587f234d2078c0b70c6d02ee0af863680cb019482940b7810a18d400780bb00720b041b580b70226115c56540b78c6a003c1608179007202140d940918482001415782850521020670483c51bfe08140bb8c6703c6380a03fcd11187e325a038c0711e8a3d5c1028ca480e301c41238177195501c6650820b1e9101ae735813b1e59019682f84d51da9018e004820300c6002403885190c1e0e5c1c78395002e06dc5f1820d005a17e4543882101ea4a141af81ab043a14ca031c6fb001201c428c860f0bf214643078397071e00249428bd30e0a03e497c4017802e018c31a82e480c7391400b804900c6007c004806510fe1a540ac8d93084e18d4839818e80cb005c0248063003e183c004855f03a618d403580650bf101ae1c3838b08b50196016883b01f22a1c26290731b26109c0c34063803e005c30780090ffe39144b14049803e01241ef878b00920fac00b801f02b20f7c307863507220e1c87d800923c6018c035852100c901ae1d38eb280cb29c45da80ff177200242de8fc710fe0be4076881f022e0c7a031c01700920fac59540499c8a06dc031804900c1018e03190fb025e0c94032806b040a3d0c26a8ea880d7323c26a8ca280c7391400b804908b641cc0318e89004e03b408590fb00c218a479482051939019665482051e8d018e024879f0486052a030c92303820a8a024c635002f005c024845b08420b9402281c1003e10fc72282c50f160d040a592ed0589012600b843f00920b1403084ed016d018600b83eb009206c424980ff025e01840b081190482448c148406183620fac249801707220f7c097804904fa11847bd8f9300c21d443ab806280c309c421f88a7049501261ef801f0f160e441c3801f087e012414980810296002420c825703be0472024c01707223e4c1ef838707d60fb400f804900c2018e27a814a80c3052c09787590012077c10680a3046901261c88bb5001223d412b81df09da004405284b11d322a541894017803e39143c5807f00d601941798063000a10fc048806106ca01240228d9324a6161c17781651dbe052c07b82570a26001400b81270a690126031809100d60d94024814b03ba3e0a030c07f00c6007c722878b00d601941798005087e03c4022928500c20c640358065032d03c6002852d1b26494c2c38edf0296095c15d801680ff01ac0328005003e0e5c21080451dbe095c2898e4503ba1e2c0a5807f063218c203fc1dd034e01fc2f5846d023901ae00f82fd00c6019419484f5029609ec0088369032101960048063000a007c07881fd0422084c10680fb0be217ec0b583751dbe095c00e826725960384022851300ca2a7403540fb803e03c41068063001239140b585d506f21562078ce451342007a031c01f00120fac1ef8063163208344d04063872a0e44078801f07be1e2c0028045070e0fac1f6843f001203ec0ac814b09ea0bf4371820d005a03ac031801081f71f0476f8257002f144c29a8419002d03c61f6801f059603c411882370426028a078c01f07be1e2c1ca8045070e0fac1f6800903b6220c0f38b1902b203ac00881b71e9a071412b82fd0145007e07882d501f60b4c002839705ca029c16982830492007c21f88a7042903ee16a80f1072a03ec13c8005008a14441308a9d049103ee00280f1072a011413c851101f60fac004825b05e606841fe853483430ad416581a084b72c640f382ff003a096c94d42ff87222ee416285bf0ed20b7490c42dba29609aa053ca81014d0b5607882fe823304640ac40f18c6a0b6c17282d5061203c487f82e7063619e4082830e86370b5407882e505b6090c245830f1efe052a187c03f0606307a173c9f508c50b6e16a80f121fe0fb41c883eb06122ee41b180a52372041408b895a85ab03c431a82d505b62432172c39518510b6e07882d50c6a10fc56b8b0109e606b428442d580122cac262863508b60e5c15f40f181e215948e6803e81e30b6c16a85c305ce0e541728b2b01e2486457d42e785b60b542e1816908b60e5c172cb2b16150b6e16a85c3001213140b481c108b60e5c15f8b0a85ab0b540b48765007d0b5687f83eb072a0b6c16a42df8362124a16dc5650b860c241c88bb906c600fc33c810485ab0b5406e8b7f1e9e00ea006c00d05be)))) (q (q (ReplayFast.packedGroup 6 0xd60098035209201340178cdb000e001482f8053038607dc09b8e031cd600c40cd849d179a0152029c1b714363cb201ac013009a0f84017c00f222218ac1f985ef1982052a009c01320ba00bc82481f320c100be1e2800f2222004e2648053005e412419a8e03000e049c026924500b6442c0cc8d9101663cb4808803502ea417c097843900ba37c40e380131cd5014e00783350c6a41840268063003a41240939245221615e40308f2c809b13c482f402fa34a001c171905e800f01ac66d8007005e4694025402f805e3cb4003804d00d604f407a84c900ca06da026c06b19b6001c09a8029222e012a017c00500d6336c0a68147155600bc82e400780d6336c8308009000e01340298e6b028a0f8482e4053801e359c05280c70c220064185873a809b003c002806b19b63cb40a38aab009a380c6f8807301d606240914007800a01ac66d83f3000e3cb40a38aab005f0c9c7014007801e412483080070a82418c29e8635027d001e007806b07e61314081904920c2002466d802f0a5a0e4c14586c90d9e1ab4328810b04ea001c05480531b2202cc05e808b1e5a1bfc4a781010776060407e410ba09210e482f4103800a01ac66d81b702463cb40a38e02805f01ac1f9800520c2002466d802f1cd60c9c70181471e5a359c0528135018e417c0e18019025100be007816d00d60fcc262800519b604940a0813d1e5a0614869922f1b22105405a802f049e02a2035c10307de040c67b810b00d60cd4701410b82060fbc08584c90205042e0078df10206478c67b8f2d098a07fc92280a5057e061c31a8203054608b40b490608207003c67b8f2d20ba050c0a48e6b1c062cac36a404d809a051c55586d51c0503ee8a5803b000a043a073c33d001d03968a5809a81c3026c5fa8aed01ba2a32066c635001d030e0f08a3f039627da05dc6050c0e00fa054c0b500a5029e2a1924909d60952031c00f0c6a018a051c0a312da0c0c4b940a38382130a050c8cb118a3d3c467409f824e012c66b40918122012e093804b209d02466708cd7002e049a044caa30eca295203ad14d170901be007860f17c501b6739906d092e41a2034d06909fe41b202ec4f3007d0146007860f054d012e1059048808b05fc0db40438b7209a49164039a146430411f8d068023062c066400f800a18dc0618011014e003a008c005001e004401c8045050500e6008806f00750046025804300220adc08182968023004402180c300ea01a40088039001e03fc17d81db250a09e434080c304ae056418c92108087030c1ca800e8073012c061800f00720e540ec40398096030c008800f008609e428c8039072a0e3c0b582d902e603740284039809600e412b80690186003c303839500b900e60348039040d010e00880c30a7a010c12b82dd0a2a160c1fa815e8087012c02182b71e9e0a42021c00f0186010c2e6839502d101a6061800f071e00440e180c3001e00440d88bd300d201b201cc1eb24fa0b12008c0110096003c06184f10072022414981eb035214241ca80408113004400780390096030c03782e9072a039a037c00f01860e54081404b801e01161cb80c28023004478482b88023003c0618f09056e02ec0b780e103d5003e008914d001d00768d2815e801f007402582b3000a09840b2803b09e6003c141801d00960acc00282612432166c89180ff00de10fc191401d800a09240508260801f027c0618391001e007401d8b4f09410076044801d008a028c13540458112001405480c3001e13c41c8804505520242051c0050152028696880448123081c72c81a9166207e428440898096007400280a9001e02440508f0903d5003e00280c30146003c0548391008a022407392d1040d022602280c3003a028c00780a925a20222054c01d01860e4405481ec8147042c00e80c30722028c17582b3057204b407240a3822605e2050c36902de04b2048c03b042a23c4159401d821600740618391013e13e40b184f1099e1cbc854401d85e200e4061804504ae028c00e80a10121028e0228f39040e0464938409fa39a028c04f810b033e00ea051c09f0072011405180fb057209e490c854124e9028e04f803906be028c088824c81f7027c01c82b9074603ec90c4113829e471a07dc2132559027e07d804b02fa001416c809f05ee044c15c409f8096027a0bec04b042a0acc17b810a81f705f4186804501f6001496881ec82fb0b6c1244179825e030a0b2c2f7042901d626782de80bb030c0b281730b3e017431684f10232057c03a930682e70c74162416b836221b4034812e82cb0c74149416382e6057e0d8814a82b306c40ac411989e6081a061c637000a0b640af811901860b5c8e18163030609420b1d1c305ae20c40c182068233046401c83168233057c08c89c5058e06a430384f30c5a142495f836c82334a4c08c40c38186012c0af82890479057e00282610186026a0acc7510271054e0e08b1e825b06a41074065891a05fc032814a825313b401f4127824e08140bb8cda824f0b34670405da43207aa025c0050c6e003c02e804b023347340f5404b85b2012c8a5803a809713cc90c859b0096247c0d4830080972cc451c809a801f18dc0258637001e017496d8118823b02b408cc25d06a20bb41aa87ed1d12058c410411382520042085c00505b103ee0d1836881f3) (ReplayFast.packedGroup 6 0x318201ac00700a60cb403e8706804711fc003400380060fbc00e8007000a07fc0458066803b473405d803f019a007465e895a803b00ec0d683690075002e84e90ad09aa3ba2003c0a50016008c0fa8007003a000c01b81db019a00141f78035036e013c03c80a105f6043407240358016008c0018007006e14e41c480350726010c02a8a86808707d40018055228e4be201ac005006900760018037000a013428c805107260e241f0806b0b36007401acbd323a20d7200ec005150e451c97c81b7011e013c24f808c800f002c0668003000e0b94264400780060dfc0058007004601bc10e809e800f002c01181f5019a001c00e83c5006a0d143cd4035824e012c071401d800e000c264800b004607d406680ab08d60f141f48090800f000c264800b019a447c1e2805b01aa27d41cb8007003a012481c402380164a1401a85e3060e008c445403580164a1400185e3059d008e10b80ab00b5002e005914d0619002e011800b045e033401a805700861d944aa40578eca256a021c00500f2159406e803b09e641aa01ac00500f202644924023819a008c00580e90046033400180370016028c8a7904300ba13c47c381b101ae010c0da4023800600dc002802301b215dc001910b04e5008e01190fb0016000c01b83c5000e00d4024c003006e05dc7388f330276124404040358006399c7948491027637fa011c005000600dc2bb8c6a8017002c8a6800b000600d401b80cd000a00ec04d84f3243201240119259148d008e01185c5146d012601d92590111002e0018035006e033429e84a3001600ec89a809a8017001403c800b09e6453c069400b92b6002c482404180821134024891d00f2002c1044049889a012402b8a3115c1015e005803b24b2026a024ca830eca2922020c08900822b5c580820900f62bd2020c0990076026c92c8928806b033429e803508b6015c003804103de2d6c04c8ae8806b013406680030fa600d403a8049010a13e405f8065151e05742488195012647f2032c075006a0194024c003019a01cc02d804905a218e41508b2880e7000c06680ab092203241f88049800a030201ac0cd0006128c00280af009201cc01a913515463b2c4ea4073800a0334024853d0006128c03980e10a1a033c37540e1863a00ea067c1a90016267a024c00720e6033c0708923009103860e08f33143641aa067d073054601260248f32815f07bc0db82a31e6605dc27c8f2880eb132400140738006128c00281530a0a13cc070406d824606dc1af894d1246375a034cb0d0eca307a032c0cd00060014839857710e9015e002845b00ae001a011c8bb00750076001803708b60c140034003804600742f780730006001c0678065019a0fb41ef80a5038a01a48328e6f209a1264009406989e2052c2108074804701cc0018007019a0b9c067903f1e4e13fc820401581f62652001c0cd00e610fc01180cf00ca00545f28f870086000c2a180691e69010e1af80df0559008e03980a5019a019407a8073004600fc057806d008647fc08240af819e019406680f70b8a02ba07bc43f12e6171400a40f580ca0f1407a81f904b2413a07ac065078a412c0bb906681c7016c66b40db88ea11cc20180c481b327d40dd40cfa372019406780d1a23e020a067c06500e60294066813f01a2033c33e80d907c606ba06cc21d0442266206bd1a502950346039801d0be2033c068806506a2435c67b827e81a30d7c4fa88050fa2213424481b8819f01946b38073019a440c67b846a818f031419b885280eb2ee47c980e2804701d44b9401180220354063807313ea2f92008c5e301a200440b892530106036c067842102be0e64039802b004620840558027109a4b2c74482630431004606680d10106033c01584450786031c01381350bc605c4121801f002103460159117017d00e601c80d119ea096468540d183ae091c85440c781b203440159117010602fe0268962817b43040a18e94816706b425c809a801f1ad40074097812e003a054c1ab001d022e101800e80e72cac007406ba016003a032d111001d018e312800e80ab188c00740538c22003a026c60f001d00de262800e803b18ac00740098c52003a000ce27006e385400483e30001002601b8e15001203e42648fcb0039002600480550cf9002600780070c52003c01b8e150a7a018c6fd8c6d017e0024003833d000a388c052804d0c6a36f40a2829d0c8e193c8bf868904aa171c71481550a9637bc1188fe31c1a06f418f82b113ea32cc13281fa806f0e8c01b805301ed00de0318dfb000e088c11480011bde379c14a85470cbe1a5c35b83ef1c4600dc12f84391c4900de0078007067a12640528dbc8003001c1118def0452379c0df80631bf60a547139245000200dc7f2832b0a7a0f1470a4037806e09dc34791bf0c861a9c0f281c1231d018e0078007067a1f447064053801e014c1f94055801e014e3148006809b389c63680bf0a5a388c07c8389014a36f40a2829d0c9e1a24145853d245900d607289cc8037055c00d403181ae0402017c0e5131d004e4ad926f007d001e0038cf7001e001c0098031005e1d12018c03120be01340b080528063417c0268005025e014c0e18188805f0fbc595400780260134017905f00a6070c01a830919b6001c09a8e6b00c6380c01881c922e60152031c00503ed)) (q (ReplayFast.packedGroup 6 0x449480031502249c5ec803a80070004002800900f2013c00188d901363e4490488c103b61a0449391b302cd0026002800100f20024186800701ba0072004c001000a01e40048007121900264b6809512510006002800300120004083914d013500268a687428003002c002801b001a00040048007196603641af800b000a3c6c00780890022167c6fc401180060d7c0b088630271003e02384f11bbd00360018009000e02940008cb301b2002c0028123005e12e40d28de11bc636d40448011001d0026004800c8023171466c400d8006001400a90d30f42001c36a800d0046359c09f8217245a02c2006c003000e005400680010016001400b86d521a61e848e88117008600ac73f8853050e09b45dc80108003001c000835f0026005600a80091c1d005600184b90166017a009c003001a00140098a81006d004e001800b000a001c000835f002e004c0068e7f010a00a46848023002a04fc04e87132459005e0018123036e06946eb4013801a00d401f8043000e0014005800106be09bc0098281002e006400dc1ad0e8500660018f071bae327c6ab8efd024600cc05a8e3302da1a2c32b8076802f000c1af8023036e04fc04990d3002a48b404e4015804606741b48a6a8027001401a803f001a0b0c0038001015a2a042bf826f00261fd41468015004600c409083bb067631e200ac003007e010c003800500020d7c00a811f01d6002408b4015800e0014005800106be0034540857f04de38446eb8deb1be606b40e886d88027000c1af812300da06dc6eb8deb1be60a8c7fe86d88003000c0068005000e097400982c3006a0b241c182ab0bea0bb463c811f0a7a1184020800080270034266802b04ba02b4002800700260054065888306ea0af200ac25d015a001c08e89f5252a05447c340138006097441f8c71014a03640658123001204c2007c005000e291c095803a801b0014001800d013641f401d400d8006002c003800d149a41f4525400d801a002c3b28018801b0014005914d14d9002e8a680030076026c2558eae8007001c006800b00060024025800e80230024007c35f17c900360068049008600ac0058003070e00240258005072a0114066800f015a13341988821116e00b458c87ff0bf203fc076852106ae368400980171d420052007c003001a0f8c024804300560e1c0028045019a00240078011092611942f985f70abe305c2dc8a0f01b6005e00580030012012c0028395000e03340098069002a030c73b40138a5608b47fe89228023011424783330236075414380c4801f000c0068059008600ac1c88009004e008445b8b19108603ba006c00b00060e1c004804b000e19e40028395008a03341f99235001e124c1c68821101a17e441c8517022a03b42878521025e0d5c3208239001a076c01a80110a56248c44a868c802314d4034400d84620ad4008818b1152003400b85c501e2004c27d8a18802f0804053803c802702f4078401189e20d9c47e8929260a249a007c0090016000c1f98011246a0e1c1c880cd0be617dc23a81b1182e00b405b80df1966003a008c003070e001400492db0036207c59e879f0925002e00180090096001c1c880cd1772005c1b190931e8213fc8474003800613e487d80030056010c922828f03fe012400380090cf20114066805b015627d400887ff010e00940d7801300160e3c340826710ad004e004838b08521d6440f400b8012000c02d801103fe1ffc00389f50056010c922828f000a0e6c19c8379018d000e00380090cf201440028045019a004c001800b003e0ebc03880530316226c0308009007213c417a4053819a0c1440c800902be13c486390c1039e341a00fc4f9001603343e980090716004c0018051008a01c44b18443005a22dc491806102b62a1a005c013008a13e44b180cd08b61f4c004838b09f2005c210802d116e057c076800a8027001c004867900a203341e2808308b6007c210818b02be002c278814f23aa004a028c0cd0012008c83980d080070e54942838f0005013e00388fc8097012c8dc8cf707e5013605d862c80970e1c011922c800702a400140498446000a022c0630005010e1158002807f087c0014035844a000a015c229000500a610d800280130024001400b817201fc11f800a804b013409940238006002402681b723a2359c01180cd004a26a40148493012e11cc042883b021208347404029804a00140db91d10046061408a802900560ccc4418c58805700a4012804d036e045402280230df600148e8800700560e2c58c837b113500a602681b7004a06148e889a91ace008c06685bd21660dcc014402580461bec00291b9000e036401a8025006f434c1cf402980060134543855b11060c42012cd67036e008c00380d9014a46e401a803705361e1c37d91d1004a0e7c0268023000a001c066802b0052161c6ac8373048a42ca01bc0030df608a44c483a0806b1bec6b381b7009a02145478375006a024c0c68e7f23fa0e7407987230bfe073201ac00523a200dc3fa90d323a2013401a811e806f000c0268225110647f401ac01b0bfe2a1a011c007019a0c348a6801d0eca256c79588e0803b473448240199e56279a003c0e70007000c00e80070426006428f8023065a408c1b04023800e00741098023000608cc00c803523a6110419085211be2) (q (ReplayFast.packedGroup 1 0x400280790016001c06e8f2b11a9002e002800100f2000c004800b0b3e037400386fb120a13cc026400b8012000437d8a8112e214944ac40038012) (ReplayFast.packedGroup 0 0x6680070002002c0018009000a01e4486817b12ee3e8c04c400b8006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33365 : (runProg 6 (evenMask 217) (s33365,get4 s33365 0) p33365).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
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
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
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
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h46 h48 h54 h58 h61 h63 h64 h66 h76 h79 h84 h96 h98 h103 h107 h112 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u111 := (R (R (R (R (R Z2452 u79 79) u103 103) u107 107) u112 112) u127 127)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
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
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s33365 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4416,(R Z7671 u116 116),(R u1 Z4 1)⟩,⟨(R Z938 u20 20),(R Z5235 u96 96),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,Z5776,Z1897,Z1897⟩,⟨(R u57 Z3021 57),(R Z7131 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z288,(R Z4614 u107 107),(R (R Z7784 u31 31) u111 111),Z288⟩,⟨Z1105,Z5363,Z1105,Z1105⟩,⟨(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),Z6757,(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2157 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3447,Z7273,Z3447,Z3447⟩⟩,⟨⟨Z446,(R Z4802 u76 76),Z446,Z446⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z5478 u107 107),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u48 Z2463 48),(R Z6872 u116 116),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨(R Z4010 u76 76),Z7405,(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩,⟨⟨Z680,(R Z4924 u96 96),Z680,Z680⟩,⟨(R u65 Z1703 65),(R Z5639 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2735,(R Z6979 u111 111),Z2735,Z2735⟩,⟨Z4240,(R Z7527 u28 28),Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4452 u96 96),Z7713,(R u65 Z28 65)⟩,⟨(R u84 Z1002 84),Z5266,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u98 Z1951 98),(R Z5805 u107 107),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7162,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z315 7),Z4695,Z7823,(R u7 Z315 7)⟩,⟨(R u71 Z1161 71),(R Z5386 u107 107),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2210 u171 171),Z6786,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3524,(R Z7292 u116 116),Z3524,Z3524⟩⟩,⟨⟨(R Z491 u66 66),(R (R (R Z4829 u76 76) u96 96) u107 107),(R Z491 u66 66),(R Z491 u66 66)⟩,⟨Z1379,(R Z5518 u96 96),Z1379,Z1379⟩,⟨(R u121 Z2544 121),(R Z6891 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨(R Z4041 u76 76),Z7440,(R Z4041 u76 76),(R Z4041 u76 76)⟩⟩,⟨⟨(R u48 Z768 48),Z4962,(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u98 (R Z1764 u66 66) 98),Z5670,(R u98 (R Z1764 u66 66) 98),(R u98 (R Z1764 u66 66) 98)⟩,⟨(R u63 Z2830 63),Z7017,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z4274,Z7581,Z4274,Z4274⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4498,(R (R (R Z7738 u28 28) u31 31) u111 111),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1030,Z5305,Z1030,Z1030⟩,⟨Z2033,Z5854,Z2033,Z2033⟩,⟨Z3322,Z7195,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4738 u76 76) u96 96),(R Z7843 u111 111),(R u7 Z341 7)⟩,⟨(R Z1207 u20 20),(R Z5422 u107 107),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u48 Z2261 48),(R Z6815 u111 111),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3668,Z7337,Z3668,Z3668⟩⟩,⟨⟨Z551,(R (R Z4850 u76 76) u107 107),Z551,Z551⟩,⟨(R (R Z1443 u76 76) u96 96),Z5575,(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨Z2619,(R Z6922 u28 28),Z2619,Z2619⟩,⟨Z4080,(R (R Z7459 u31 31) u116 116),Z4080,Z4080⟩⟩,⟨⟨(R u1 Z817 1),Z5000,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1814 u103 103),Z5702,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R (R Z2877 u103 103) u127 127),(R Z7051 u116 116),(R (R Z2877 u103 103) u127 127),(R (R Z2877 u103 103) u127 127)⟩,⟨Z4308,(R Z7604 u31 31),Z4308,Z4308⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4574,(R (R Z7761 u28 28) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1064,(R Z5340 u96 96),Z1064,Z1064⟩,⟨(R (R Z2080 u103 103) u112 112),Z6732,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,⟨Z3386,Z7242,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4775 u76 76) u107 107),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z5454,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2339,(R (R Z6846 u28 28) u116 116),Z2339,Z2339⟩,⟨Z3966,(R (R Z7367 u31 31) u111 111),Z3966,Z3966⟩⟩,⟨⟨Z635,(R Z4878 u76 76),Z635,Z635⟩,⟨(R (R (R Z1603 u79 79) u96 96) u127 127),(R Z5609 u96 96),(R (R (R Z1603 u79 79) u96 96) u127 127),(R (R (R Z1603 u79 79) u96 96) u127 127)⟩,⟨(R Z2664 u116 116),(R Z6949 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z4116,(R (R Z7486 u111 111) u116 116),Z4116,Z4116⟩⟩,⟨⟨Z882,Z5054,Z882,Z882⟩,⟨(R u98 Z1846 98),Z5741,(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨(R u57 Z2940 57),(R Z7080 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4380,(R Z7634 u31 31),Z4380,Z4380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4428 u96 96),(R Z7675 u111 111),(R u1 Z11 1)⟩,⟨(R u84 Z944 84),(R Z5242 u96 96),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1914,Z5781,Z1914,Z1914⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z7135 u28 28) u116 116),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z295 u66 66),Z4631,(R (R Z7788 u31 31) u111 111),(R Z295 u66 66)⟩,⟨(R Z1125 u118 118),Z5370,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R Z6761 u111 111),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2162 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3489,Z7278,Z3489,Z3489⟩⟩,⟨⟨Z457,(R Z4808 u76 76),Z457,Z457⟩,⟨Z1341,Z5485,Z1341,Z1341⟩,⟨(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R Z6876 u116 116),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2478 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z4018 u76 76),Z7416,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z4937,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u98 Z1741 98),(R Z5648 u96 96),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),Z6986,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩,⟨Z4248,Z7547,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4460 u96 96),Z7719,(R u65 Z32 65)⟩,⟨(R u84 Z1010 84),Z5275,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z5811 u107 107),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u128 Z3116 128),Z7166,(R u128 Z3116 128),(R u128 Z3116 128)⟩⟩,⟨⟨(R u71 Z319 71),Z4700,(R Z7827 u111 111),(R u71 Z319 71)⟩,⟨(R u71 Z1169 71),Z5394,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2245,(R Z6790 u111 111),Z2245,Z2245⟩,⟨Z3550,Z7300,Z3550,Z3550⟩⟩,⟨⟨Z499,(R (R Z4835 u76 76) u96 96),Z499,Z499⟩,⟨Z1386,Z5526,Z1386,Z1386⟩,⟨(R u121 Z2551 121),Z6896,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z4055,(R Z7446 u28 28),Z4055,Z4055⟩⟩,⟨⟨(R u48 Z774 48),Z4971,(R u48 Z774 48),(R u48 Z774 48)⟩,⟨Z1771,(R Z5676 u107 107),Z1771,Z1771⟩,⟨(R u63 Z2840 63),Z7022,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z4282,(R Z7590 u28 28),Z4282,Z4282⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4524,(R Z7749 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1044,Z5316,Z1044,Z1044⟩,⟨(R u48 Z2041 48),Z5860,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3352,(R Z7200 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R u71 Z361 71),(R Z4745 u76 76),(R Z7847 u111 111),(R u71 Z361 71)⟩,⟨(R u84 Z1220 84),(R Z5432 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6822,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3793,(R Z7344 u31 31),Z3793,Z3793⟩⟩,⟨⟨Z559,(R (R Z4859 u76 76) u107 107),Z559,Z559⟩,⟨(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),Z5584,(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1470 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z2632,Z6927,Z2632,Z2632⟩,⟨Z4091,(R Z7472 u116 116),Z4091,Z4091⟩⟩,⟨⟨(R u65 Z843 65),Z5016,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5712,Z1818,Z1818⟩,⟨Z2888,(R Z7059 u31 31),Z2888,Z2888⟩,⟨Z4322,(R Z7615 u111 111),Z4322,Z4322⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4590 u107 107),(R Z7765 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1073,(R Z5346 u96 96),Z1073,Z1073⟩,⟨(R u57 Z2089 57),Z6741,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3413,(R Z7251 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z405 1),(R Z4780 u76 76),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u121 Z1277 121),Z5461,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z6853 u31 31) u111 111),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨(R Z3984 u76 76),(R Z7381 u116 116),(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩,⟨⟨Z650,(R Z4889 u76 76),Z650,Z650⟩,⟨(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5615 u96 96),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1629 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2669,Z6959,Z2669,Z2669⟩,⟨Z4192,(R Z7492 u31 31),Z4192,Z4192⟩⟩,⟨⟨(R u84 Z892 84),Z5200,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1853,Z5748,Z1853,Z1853⟩,⟨(R u57 Z2947 57),(R Z7097 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4388 u107 107),Z7642,(R Z4388 u107 107),(R Z4388 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4435 u96 96) u107 107),(R Z7692 u28 28),(R u1 Z15 1)⟩,⟨(R u84 Z950 84),(R Z5249 u107 107),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1922,(R Z5790 u107 107),Z1922,Z1922⟩,⟨(R u121 Z3048 121),(R (R Z7143 u31 31) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z302 7),Z4639,(R Z7793 u31 31),(R u7 Z302 7)⟩,⟨Z1129,Z5376,Z1129,Z1129⟩,⟨(R u98 Z2177 98),(R Z6770 u31 31),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3501,Z7282,Z3501,Z3501⟩⟩,⟨⟨Z462,(R (R Z4817 u76 76) u107 107),Z462,Z462⟩,⟨(R (R (R Z1364 u28 28) u31 31) u155 155),Z5499,(R (R (R Z1364 u28 28) u31 31) u155 155),(R (R (R Z1364 u28 28) u31 31) u155 155)⟩,⟨(R u57 Z2509 57),(R (R Z6881 u111 111) u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨(R Z4028 u76 76),(R Z7425 u31 31),(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4943 u107 107),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u98 Z1749 98),Z5655,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2764,(R Z6996 u28 28),Z2764,Z2764⟩,⟨(R Z4263 u96 96),Z7553,(R Z4263 u96 96),(R Z4263 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4470,(R Z7724 u111 111),(R u1 Z37 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5282 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u7 Z1987 7),Z5824,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R Z7171 u111 111),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u103 103),Z4711,Z7833,(R (R (R u71 Z333 71) u79 79) u103 103)⟩,⟨(R u71 Z1175 71),Z5405,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 Z2249 48),Z6800,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3645,(R Z7304 u111 111),Z3645,Z3645⟩⟩,⟨⟨Z519,(R (R Z4840 u76 76) u107 107),Z519,Z519⟩,⟨Z1390,Z5547,Z1390,Z1390⟩,⟨(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),Z6900,(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2581 u34 34) u54 54) u58 58) u178 178)⟩,⟨Z4064,(R (R Z7450 u28 28) u111 111),Z4064,Z4064⟩⟩,⟨⟨Z779,Z4977,Z779,Z779⟩,⟨Z1779,Z5684,Z1779,Z1779⟩,⟨Z2852,(R Z7036 u116 116),Z2852,Z2852⟩,⟨Z4292,(R (R Z7594 u28 28) u111 111),Z4292,Z4292⟩⟩⟩,⟨⟨⟨Z163,Z4539,(R Z7753 u28 28),Z163⟩,⟨Z1049,Z5321,Z1049,Z1049⟩,⟨Z2053,Z5869,Z2053,Z2053⟩,⟨Z3359,(R Z7217 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u71 Z365 71),(R Z4749 u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1232 u96 96),(R Z5437 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2294 u76 76) u112 112),Z6833,(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3800,Z7352,Z3800,Z3800⟩⟩,⟨⟨Z609,(R Z4866 u76 76),Z609,Z609⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5590 u96 96),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2656,Z6931,Z2656,Z2656⟩,⟨Z4103,(R Z7477 u116 116),Z4103,Z4103⟩⟩,⟨⟨(R u65 Z851 65),(R Z5023 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1826,(R Z5720 u107 107),Z1826,Z1826⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z7069,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨Z4338,Z7619,Z4338,Z4338⟩⟩⟩,⟨⟨⟨Z262,(R Z4600 u107 107),(R Z7776 u31 31),Z262⟩,⟨Z1077,Z5352,Z1077,Z1077⟩,⟨(R u121 Z2115 121),(R Z6745 u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3425,(R (R Z7255 u28 28) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z422 65),(R Z4793 u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1288,Z5468,Z1288,Z1288⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6864,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨(R Z3992 u76 76),(R Z7389 u111 111),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩,⟨⟨Z654,(R Z4894 u76 76),Z654,Z654⟩,⟨(R u1 Z1672 1),(R (R Z5621 u96 96) u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2677,Z6965,Z2677,Z2677⟩,⟨Z4208,Z7506,Z4208,Z4208⟩⟩,⟨⟨Z899,(R Z5213 u107 107),Z899,Z899⟩,⟨Z1862,(R Z5756 u107 107),Z1862,Z1862⟩,⟨(R u121 Z2957 121),(R Z7105 u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4400,(R Z7653 u31 31),Z4400,Z4400⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4446 u96 96),(R Z7701 u31 31),(R u65 Z24 65)⟩,⟨(R u84 Z997 84),Z5262,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R Z5794 u107 107),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1945 u34 34) u46 46) u54 54) u166 166)⟩,⟨Z3079,(R Z7155 u111 111),Z3079,Z3079⟩⟩,⟨⟨(R u7 Z308 7),Z4674,Z7818,(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z5380,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2198,Z6779,Z2198,Z2198⟩,⟨Z3517,(R Z7287 u111 111),Z3517,Z3517⟩⟩,⟨⟨Z485,(R Z4823 u76 76),Z485,Z485⟩,⟨Z1372,Z5504,Z1372,Z1372⟩,⟨(R u121 Z2535 121),Z6887,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨(R Z4034 u76 76),(R Z7435 u31 31),(R Z4034 u76 76),(R Z4034 u76 76)⟩⟩,⟨⟨(R u7 Z720 7),(R Z4953 u96 96),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 (R Z1760 u66 66) 98),(R Z5663 u107 107),(R u98 (R Z1760 u66 66) 98),(R u98 (R Z1760 u66 66) 98)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7003 u31 31),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4267,(R Z7569 u31 31),Z4267,Z4267⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4482,(R (R Z7734 u28 28) u31 31),(R u1 Z43 1)⟩,⟨Z1023,Z5289,Z1023,Z1023⟩,⟨(R u7 Z1995 7),Z5830,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3317,Z7188,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z337 7),Z4724,(R Z7837 u111 111),(R u7 Z337 7)⟩,⟨Z1197,Z5412,Z1197,Z1197⟩,⟨(R u48 Z2255 48),(R Z6809 u31 31),(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3661,Z7325,Z3661,Z3661⟩⟩,⟨⟨(R (R (R Z544 u76 76) u79 79) u107 107),(R Z4845 u76 76),(R (R (R Z544 u76 76) u79 79) u107 107),(R (R (R Z544 u76 76) u79 79) u107 107)⟩,⟨(R u84 Z1422 84),(R Z5557 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u98 Z2596 98),Z6917,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨(R Z4072 u96 96),(R Z7455 u31 31),(R Z4072 u96 96),(R Z4072 u96 96)⟩⟩,⟨⟨(R (R (R Z808 u79 79) u96 96) u112 112),(R Z4987 u96 96),(R (R (R Z808 u79 79) u96 96) u112 112),(R (R (R Z808 u79 79) u96 96) u112 112)⟩,⟨Z1790,Z5696,Z1790,Z1790⟩,⟨(R (R Z2872 u103 103) u127 127),(R Z7044 u31 31),(R (R Z2872 u103 103) u127 127),(R (R Z2872 u103 103) u127 127)⟩,⟨Z4301,(R Z7599 u31 31),Z4301,Z4301⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4546,(R (R Z7757 u28 28) u116 116),(R u84 Z186 84)⟩,⟨Z1054,Z5334,Z1054,Z1054⟩,⟨Z2075,Z6724,Z2075,Z2075⟩,⟨Z3378,(R Z7224 u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4771 u76 76) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u57 Z1245 57),(R Z5441 u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6842 u28 28),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3825,(R Z7363 u31 31),Z3825,Z3825⟩⟩,⟨⟨Z623,(R (R Z4872 u76 76) u107 107),Z623,Z623⟩,⟨(R Z1499 u125 125),(R (R Z5599 u96 96) u107 107),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2660 u116 116),Z6939,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z4110,Z7482,Z4110,Z4110⟩⟩,⟨⟨Z859,Z5031,Z859,Z859⟩,⟨Z1836,Z5727,Z1836,Z1836⟩,⟨Z2914,Z7075,Z2914,Z2914⟩,⟨(R Z4371 u96 96),Z7626,(R Z4371 u96 96),(R Z4371 u96 96)⟩⟩⟩,⟨⟨⟨Z269,(R Z4606 u107 107),(R (R Z7780 u31 31) u116 116),Z269⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5357,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2128 121),Z6750,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3441,(R Z7261 u31 31),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z430 65),(R Z4797 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5473 u107 107),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨Z2412,Z6868,Z2412,Z2412⟩,⟨(R (R Z4000 u76 76) u96 96),(R Z7393 u116 116),(R (R Z4000 u76 76) u96 96),(R (R Z4000 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R Z4899 u76 76),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5628 u96 96),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2689 u20 20),(R Z6973 u31 31),(R Z2689 u20 20),(R Z2689 u20 20)⟩,⟨Z4224,Z7516,Z4224,Z4224⟩⟩,⟨⟨Z908,Z5220,Z908,Z908⟩,⟨Z1879,Z5763,Z1879,Z1879⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7122,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨Z4408,(R (R Z7658 u31 31) u116 116),Z4408,Z4408⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4422 u96 96),Z7672,(R u1 Z5 1)⟩,⟨(R Z940 u20 20),(R Z5237 u96 96),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1902,Z5777,Z1902,Z1902⟩,⟨(R u57 Z3022 57),(R Z7132 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z289,(R Z4616 u107 107),(R (R Z7785 u31 31) u116 116),Z289⟩,⟨Z1108,(R Z5364 u107 107),Z1108,Z1108⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6758,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3449,Z7274,Z3449,Z3449⟩⟩,⟨⟨Z452,(R Z4803 u76 76),Z452,Z452⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5479 u107 107),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u48 Z2472 48),Z6873,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨(R Z4012 u76 76),Z7407,(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩,⟨⟨Z683,Z4927,Z683,Z683⟩,⟨(R u65 Z1704 65),(R Z5641 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6980 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,⟨Z4241,(R Z7533 u31 31),Z4241,Z4241⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4455 u96 96),Z7714,(R u65 Z29 65)⟩,⟨(R u84 Z1004 84),(R Z5268 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1954,(R Z5807 u107 107),Z1954,Z1954⟩,⟨(R u128 Z3103 128),Z7163,(R u128 Z3103 128),(R u128 Z3103 128)⟩⟩,⟨⟨(R u7 Z316 7),Z4696,(R Z7824 u111 111),(R u7 Z316 7)⟩,⟨(R u71 Z1163 71),(R Z5387 u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,Z6787,Z2242,Z2242⟩,⟨Z3545,Z7295,Z3545,Z3545⟩⟩,⟨⟨(R (R Z492 u66 66) u76 76),(R (R Z4832 u76 76) u96 96),(R (R Z492 u66 66) u76 76),(R (R Z492 u66 66) u76 76)⟩,⟨Z1381,(R Z5519 u96 96),Z1381,Z1381⟩,⟨(R u121 Z2547 121),(R Z6892 u31 31),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨(R Z4042 u76 76),(R Z7442 u116 116),(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩,⟨⟨Z770,Z4963,Z770,Z770⟩,⟨Z1765,(R Z5672 u107 107),Z1765,Z1765⟩,⟨Z2831,Z7018,Z2831,Z2831⟩,⟨Z4276,Z7582,Z4276,Z4276⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4506,(R (R (R Z7739 u28 28) u31 31) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5308,Z1032,Z1032⟩,⟨(R u48 Z2035 48),Z5855,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3325,Z7196,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z342 7),(R Z4739 u76 76),(R Z7844 u116 116),(R u7 Z342 7)⟩,⟨(R u84 Z1209 84),Z5428,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2262,(R Z6816 u116 116),Z2262,Z2262⟩,⟨Z3670,Z7338,Z3670,Z3670⟩⟩,⟨⟨Z553,(R Z4853 u76 76),Z553,Z553⟩,⟨Z1447,Z5578,Z1447,Z1447⟩,⟨Z2620,(R Z6923 u31 31),Z2620,Z2620⟩,⟨Z4082,Z7468,Z4082,Z4082⟩⟩,⟨⟨(R u1 Z823 1),Z5010,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1815 u107 107),Z5703,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2878,Z7053,Z2878,Z2878⟩,⟨Z4315,Z7612,Z4315,Z4315⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4578,(R Z7762 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1067,(R Z5342 u96 96),Z1067,Z1067⟩,⟨(R (R Z2081 u103 103) u112 112),Z6733,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z3388,Z7247,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z392 1),(R Z4776 u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),(R Z5455 u107 107),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z6849 u31 31),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,⟨(R Z3974 u76 76),(R Z7369 u31 31),(R Z3974 u76 76),(R Z3974 u76 76)⟩⟩,⟨⟨Z644,(R Z4879 u76 76),Z644,Z644⟩,⟨(R (R (R Z1604 u79 79) u96 96) u127 127),(R Z5611 u96 96),(R (R (R Z1604 u79 79) u96 96) u127 127),(R (R (R Z1604 u79 79) u96 96) u127 127)⟩,⟨Z2665,(R Z6950 u31 31),Z2665,Z2665⟩,⟨Z4189,(R Z7487 u111 111),Z4189,Z4189⟩⟩,⟨⟨(R Z885 u20 20),Z5193,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u98 Z1848 98),Z5744,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u57 Z2941 57),Z7081,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4383,Z7636,Z4383,Z4383⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4430 u96 96),(R Z7676 u116 116),(R u1 Z12 1)⟩,⟨(R u84 Z945 84),(R Z5244 u96 96),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1919 u103 103),Z5783,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z3033 57),(R Z7139 u31 31),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z296 u66 66),Z4632,(R Z7790 u31 31),(R Z296 u66 66)⟩,⟨(R (R Z1126 u94 94) u118 118),Z5371,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u98 Z2164 98),(R Z6762 u116 116),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3491,Z7279,Z3491,Z3491⟩⟩,⟨⟨Z458,(R Z4809 u76 76),Z458,Z458⟩,⟨Z1355,Z5494,Z1355,Z1355⟩,⟨(R (R (R u48 Z2479 48) u64 64) u176 176),(R Z6878 u111 111),(R (R (R u48 Z2479 48) u64 64) u176 176),(R (R (R u48 Z2479 48) u64 64) u176 176)⟩,⟨(R Z4020 u76 76),Z7417,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4939 u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u98 Z1743 98),(R Z5650 u96 96),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2757,Z6988,Z2757,Z2757⟩,⟨Z4256,Z7548,Z4256,Z4256⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4462 u96 96),(R Z7721 u116 116),(R u65 Z33 65)⟩,⟨(R u84 Z1013 84),(R Z5277 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u7 Z1981 7),(R Z5812 u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7167 u111 111),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u71 Z321 71),Z4702,(R Z7828 u116 116),(R u71 Z321 71)⟩,⟨(R u71 Z1171 71),Z5395,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2246,(R Z6791 u116 116),Z2246,Z2246⟩,⟨Z3613,Z7301,Z3613,Z3613⟩⟩,⟨⟨Z503,(R (R Z4836 u76 76) u96 96),Z503,Z503⟩,⟨Z1387,Z5528,Z1387,Z1387⟩,⟨Z2556,Z6897,Z2556,Z2556⟩,⟨Z4056,(R Z7447 u28 28),Z4056,Z4056⟩⟩,⟨⟨(R u48 Z776 48),Z4973,(R u48 Z776 48),(R u48 Z776 48)⟩,⟨Z1773,(R Z5677 u107 107),Z1773,Z1773⟩,⟨(R u63 Z2842 63),Z7023,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4284,(R Z7591 u28 28),Z4284,Z4284⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4532,(R Z7750 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1046,Z5317,Z1046,Z1046⟩,⟨Z2042,Z5863,Z2042,Z2042⟩,⟨Z3353,Z7201,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z362 71),(R Z4746 u76 76),(R (R Z7849 u111 111) u116 116),(R u71 Z362 71)⟩,⟨(R u84 Z1221 84),(R Z5433 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6823,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3794,Z7347,Z3794,Z3794⟩⟩,⟨⟨Z561,(R Z4860 u76 76),Z561,Z561⟩,⟨(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R Z5587 u96 96),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1471 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z2651,Z6928,Z2651,Z2651⟩,⟨Z4092,Z7474,Z4092,Z4092⟩⟩,⟨⟨(R u65 Z845 65),Z5017,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1823,Z5715,Z1823,Z1823⟩,⟨Z2897,Z7061,Z2897,Z2897⟩,⟨Z4332,(R Z7616 u116 116),Z4332,Z4332⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4591 u107 107),(R (R (R Z7766 u28 28) u111 111) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1074,(R Z5347 u96 96),Z1074,Z1074⟩,⟨(R u57 Z2091 57),Z6742,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3415,(R Z7252 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z415 65),(R Z4782 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1279 121),Z5462,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2347 u111 111) u125 125),(R (R Z6854 u31 31) u116 116),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,⟨(R Z3986 u76 76),Z7382,(R Z3986 u76 76),(R Z3986 u76 76)⟩⟩,⟨⟨(R Z651 u79 79),(R Z4890 u76 76),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R Z5617 u96 96) u107 107),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160),(R (R (R (R Z1630 u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2671,(R Z6961 u28 28),Z2671,Z2671⟩,⟨Z4199,Z7495,Z4199,Z4199⟩⟩,⟨⟨(R u84 Z894 84),Z5206,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u98 Z1855 98),Z5750,(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7098 u31 31),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩,⟨Z4391,(R Z7645 u28 28),Z4391,Z4391⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4436 u96 96) u107 107),(R Z7693 u28 28),(R u1 Z16 1)⟩,⟨(R u84 Z952 84),Z5256,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1923 u103 103),(R Z5791 u107 107),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u121 Z3059 121),Z7152,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4640,(R (R (R Z7794 u31 31) u111 111) u116 116),(R u7 Z304 7)⟩,⟨(R u7 Z1132 7),Z5377,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6772,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3503,Z7283,Z3503,Z3503⟩⟩,⟨⟨Z472,(R Z4820 u76 76),Z472,Z472⟩,⟨(R (R Z1365 u28 28) u155 155),Z5500,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R u57 Z2512 57),Z6884,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨(R Z4030 u76 76),Z7427,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩,⟨⟨(R u7 Z710 7),Z4946,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u98 Z1750 98),Z5659,(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z6997 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨(R Z4264 u96 96),(R Z7555 u116 116),(R Z4264 u96 96),(R Z4264 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4474,(R Z7728 u116 116),(R u1 Z38 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5283 u107 107),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u7 Z1990 7),Z5826,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),(R Z7172 u116 116),(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3235 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨Z334,Z4712,(R Z7834 u111 111),Z334⟩,⟨Z1177,Z5406,Z1177,Z1177⟩,⟨Z2252,Z6802,Z2252,Z2252⟩,⟨Z3647,Z7314,Z3647,Z3647⟩⟩,⟨⟨(R (R Z540 u76 76) u79 79),(R Z4841 u76 76),(R (R Z540 u76 76) u79 79),(R (R Z540 u76 76) u79 79)⟩,⟨Z1391,Z5549,Z1391,Z1391⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6910,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4067,(R (R Z7451 u28 28) u116 116),Z4067,Z4067⟩⟩,⟨⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R Z4982 u96 96) u107 107),(R (R (R Z805 u76 76) u79 79) u96 96),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨Z1782,Z5685,Z1782,Z1782⟩,⟨Z2855,Z7037,Z2855,Z2855⟩,⟨Z4296,(R (R Z7595 u28 28) u116 116),Z4296,Z4296⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4540,(R Z7754 u28 28),(R Z164 u20 20)⟩,⟨Z1050,Z5323,Z1050,Z1050⟩,⟨Z2068,Z6713,Z2068,Z2068⟩,⟨Z3372,(R Z7218 u31 31),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z366 71),(R Z4768 u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5438 u96 96),Z1235,Z1235⟩,⟨Z2295,Z6835,Z2295,Z2295⟩,⟨Z3821,(R Z7356 u28 28),Z3821,Z3821⟩⟩,⟨⟨Z615,(R (R Z4868 u76 76) u107 107),Z615,Z615⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5593 u96 96),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2657,Z6934,Z2657,Z2657⟩,⟨Z4104,Z7478,Z4104,Z4104⟩⟩,⟨⟨(R u65 Z853 65),(R Z5024 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1827,(R Z5721 u107 107),Z1827,Z1827⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7070,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩,⟨Z4350,(R Z7621 u116 116),Z4350,Z4350⟩⟩⟩,⟨⟨⟨Z265,(R Z4602 u107 107),(R Z7777 u31 31),Z265⟩,⟨Z1079,Z5353,Z1079,Z1079⟩,⟨(R u121 Z2117 121),(R Z6746 u116 116),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3427,(R Z7256 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z424 65),(R Z4794 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,Z5469,Z1296,Z1296⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6865,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨(R Z3995 u76 76),(R Z7390 u116 116),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩,⟨⟨Z657,(R Z4895 u76 76),Z657,Z657⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5622 u96 96) u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2678,(R Z6969 u116 116),Z2678,Z2678⟩,⟨Z4211,Z7508,Z4211,Z4211⟩⟩,⟨⟨(R u84 Z901 84),Z5214,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1869 u116 116),(R Z5757 u107 107),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u121 Z2961 121),(R Z7109 u31 31),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨Z4403,(R Z7654 u31 31),Z4403,Z4403⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4448 u96 96),(R (R Z7702 u31 31) u111 111),(R u65 Z25 65)⟩,⟨(R u84 Z998 84),Z5263,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z5802 u107 107),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z7156 u116 116),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z309 7),Z4680,Z7819,(R u7 Z309 7)⟩,⟨(R u7 Z1145 7),(R Z5382 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2202,Z6780,Z2202,Z2202⟩,⟨Z3519,(R Z7288 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R Z487 u66 66) u76 76),(R Z4824 u76 76),(R (R Z487 u66 66) u76 76),(R (R Z487 u66 66) u76 76)⟩,⟨Z1373,Z5506,Z1373,Z1373⟩,⟨(R u121 Z2538 121),Z6888,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨(R Z4036 u76 76),Z7437,(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩,⟨⟨(R u7 Z723 7),Z4956,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u98 (R Z1761 u66 66) 98),Z5664,(R u98 (R Z1761 u66 66) 98),(R u98 (R Z1761 u66 66) 98)⟩,⟨Z2825,(R (R Z7007 u31 31) u116 116),Z2825,Z2825⟩,⟨Z4268,Z7571,Z4268,Z4268⟩⟩⟩,⟨⟨⟨Z88,Z4484,(R (R Z7735 u28 28) u31 31),Z88⟩,⟨Z1025,Z5300,Z1025,Z1025⟩,⟨(R u7 Z1996 7),Z5832,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3318,Z7189,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z338 7),(R Z4734 u76 76),(R Z7838 u116 116),(R u7 Z338 7)⟩,⟨Z1202,Z5413,Z1202,Z1202⟩,⟨Z2258,Z6811,Z2258,Z2258⟩,⟨Z3663,Z7326,Z3663,Z3663⟩⟩,⟨⟨Z547,(R Z4846 u76 76),Z547,Z547⟩,⟨Z1424,Z5572,Z1424,Z1424⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),Z6919,(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩,⟨Z4074,(R Z7456 u31 31),Z4074,Z4074⟩⟩,⟨⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R Z4988 u96 96),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1791,Z5698,Z1791,Z1791⟩,⟨(R Z2874 u103 103),Z7047,(R Z2874 u103 103),(R Z2874 u103 103)⟩,⟨Z4303,(R Z7601 u31 31),Z4303,Z4303⟩⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u76 76),(R Z4556 u107 107),(R Z7758 u28 28),(R (R Z189 u66 66) u76 76)⟩,⟨Z1056,Z5336,Z1056,Z1056⟩,⟨(R (R Z2077 u103 103) u112 112),Z6725,(R (R Z2077 u103 103) u112 112),(R (R Z2077 u103 103) u112 112)⟩,⟨Z3382,(R Z7225 u116 116),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z370 71),(R Z4772 u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u57 Z1248 57),(R Z5445 u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6843 u28 28),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3854,(R Z7364 u31 31),Z3854,Z3854⟩⟩,⟨⟨Z625,(R (R Z4873 u76 76) u107 107),Z625,Z625⟩,⟨Z1590,(R Z5605 u96 96),Z1590,Z1590⟩,⟨(R Z2661 u116 116),Z6940,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4111,(R Z7483 u111 111),Z4111,Z4111⟩⟩,⟨⟨Z864,Z5033,Z864,Z864⟩,⟨Z1837,Z5728,Z1837,Z1837⟩,⟨(R u128 Z2924 128),Z7076,(R u128 Z2924 128),(R u128 Z2924 128)⟩,⟨(R Z4372 u96 96),(R Z7628 u116 116),(R Z4372 u96 96),(R Z4372 u96 96)⟩⟩⟩,⟨⟨⟨Z270,(R Z4610 u107 107),(R Z7781 u31 31),Z270⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5359,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R Z2131 u107 107),Z6751,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3443,(R (R Z7262 u31 31) u111 111),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z431 65),(R Z4799 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5475 u107 107),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 Z2413 63),Z6869,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨(R Z4002 u76 76),(R Z7396 u111 111),(R Z4002 u76 76),(R Z4002 u76 76)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z4901 u76 76),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1698 65),(R Z5629 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2690 u20 20),Z6975,(R Z2690 u20 20),(R Z2690 u20 20)⟩,⟨Z4231,Z7518,Z4231,Z4231⟩⟩,⟨⟨(R Z915 u66 66),(R Z5222 u96 96),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1893,Z5764,Z1893,Z1893⟩,⟨Z3018,Z7123,Z3018,Z3018⟩,⟨Z4409,(R Z7659 u31 31),Z4409,Z4409⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4424 u96 96),Z7673,(R u1 Z6 1)⟩,⟨(R Z941 u20 20),(R (R Z5238 u96 96) u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1903,Z5779,Z1903,Z1903⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7133 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z293,Z4626,(R Z7786 u31 31),Z293⟩,⟨Z1114,Z5365,Z1114,Z1114⟩,⟨(R (R (R Z2160 u34 34) u58 58) u170 170),Z6759,(R (R (R Z2160 u34 34) u58 58) u170 170),(R (R (R Z2160 u34 34) u58 58) u170 170)⟩,⟨Z3469,(R Z7275 u111 111),Z3469,Z3469⟩⟩,⟨⟨Z453,(R (R Z4804 u76 76) u107 107),Z453,Z453⟩,⟨(R (R Z1339 u94 94) u122 122),Z5483,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),Z6874,(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2475 u46 46) 48) u64 64) u176 176)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7413 u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨Z689,Z4934,Z689,Z689⟩,⟨(R u98 Z1739 98),(R Z5644 u96 96),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6983 u31 31),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,⟨Z4243,(R (R Z7537 u31 31) u116 116),Z4243,Z4243⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4456 u96 96),Z7717,(R u65 Z30 65)⟩,⟨(R u84 Z1007 84),Z5269,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u98 Z1957 98),(R Z5808 u107 107),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u128 Z3104 128),(R Z7164 u111 111),(R u128 Z3104 128),(R u128 Z3104 128)⟩⟩,⟨⟨(R u7 Z317 7),Z4698,(R Z7825 u116 116),(R u7 Z317 7)⟩,⟨(R u71 Z1165 71),(R Z5388 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u48 Z2243 48),Z6788,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3546,(R Z7297 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z493,(R (R Z4833 u76 76) u96 96),Z493,Z493⟩,⟨Z1384,Z5522,Z1384,Z1384⟩,⟨(R u121 Z2548 121),Z6894,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4043 u76 76),Z7443,(R Z4043 u76 76),(R Z4043 u76 76)⟩⟩,⟨⟨(R u48 Z771 48),Z4964,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨Z1766,(R Z5674 u107 107),Z1766,Z1766⟩,⟨(R u63 Z2836 63),(R Z7020 u116 116),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4278 u107 107),Z7587,(R Z4278 u107 107),(R Z4278 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4522,(R (R Z7740 u28 28) u31 31),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1038,Z5310,Z1038,Z1038⟩,⟨Z2036,Z5857,Z2036,Z2036⟩,⟨Z3326,Z7198,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4742 u76 76) u107 107),Z7845,(R u7 Z343 7)⟩,⟨Z1212,Z5429,Z1212,Z1212⟩,⟨Z2282,Z6817,Z2282,Z2282⟩,⟨Z3689,Z7339,Z3689,Z3689⟩⟩,⟨⟨Z555,(R Z4856 u76 76),Z555,Z555⟩,⟨Z1464,Z5579,Z1464,Z1464⟩,⟨Z2621,Z6925,Z2621,Z2621⟩,⟨Z4084,Z7469,Z4084,Z4084⟩⟩,⟨⟨(R u1 Z830 1),(R Z5012 u107 107),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R (R Z1816 u103 103) u107 107),Z5705,(R (R Z1816 u103 103) u107 107),(R (R Z1816 u103 103) u107 107)⟩,⟨Z2884,Z7056,Z2884,Z2884⟩,⟨(R Z4318 u96 96),Z7613,(R Z4318 u96 96),(R Z4318 u96 96)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4579,(R (R Z7763 u28 28) u111 111),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1070,(R (R Z5343 u96 96) u107 107),Z1070,Z1070⟩,⟨Z2083,Z6735,Z2083,Z2083⟩,⟨Z3390,(R (R Z7248 u28 28) u31 31),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z396 1),(R Z4778 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),Z5456,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),(R Z6850 u31 31),(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,⟨(R Z3976 u76 76),Z7377,(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩,⟨⟨(R Z646 u79 79),(R Z4880 u76 76),(R Z646 u79 79),(R Z646 u79 79)⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5612 u96 96),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨Z2667,Z6953,Z2667,Z2667⟩,⟨Z4190,(R Z7488 u116 116),Z4190,Z4190⟩⟩,⟨⟨(R Z887 u20 20),Z5198,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1849,Z5745,Z1849,Z1849⟩,⟨(R u57 Z2945 57),Z7089,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4384,Z7637,Z4384,Z4384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4432 u96 96),Z7677,(R u1 Z13 1)⟩,⟨(R u84 Z947 84),(R Z5245 u96 96),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1920 u103 103),Z5784,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u57 Z3034 57),(R Z7140 u31 31),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z297,Z4634,(R (R Z7791 u31 31) u111 111),Z297⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5373 u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2166,Z6763,Z2166,Z2166⟩,⟨Z3498,(R Z7280 u111 111),Z3498,Z3498⟩⟩,⟨⟨Z459,(R Z4810 u76 76),Z459,Z459⟩,⟨(R (R (R Z1362 u28 28) u31 31) u155 155),Z5496,(R (R (R Z1362 u28 28) u31 31) u155 155),(R (R (R Z1362 u28 28) u31 31) u155 155)⟩,⟨(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R Z6879 u116 116),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2480 u46 46) 48) u64 64) u176 176)⟩,⟨(R Z4026 u76 76),Z7419,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z4940,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u98 Z1744 98),Z5653,(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2758,Z6991,Z2758,Z2758⟩,⟨Z4260,(R Z7550 u116 116),Z4260,Z4260⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4463 u96 96),Z7722,(R (R u65 Z34 65) u66 66)⟩,⟨(R u84 Z1017 84),(R Z5280 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u7 Z1984 7),(R Z5814 u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R Z7168 u116 116),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191),(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z325 71),Z4703,(R (R Z7830 u111 111) u116 116),(R u71 Z325 71)⟩,⟨(R u71 Z1172 71),Z5403,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2247 48),Z6792,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3642,Z7302,Z3642,Z3642⟩⟩,⟨⟨Z514,(R Z4838 u76 76),Z514,Z514⟩,⟨Z1388,(R Z5542 u107 107),Z1388,Z1388⟩,⟨Z2560,(R Z6898 u111 111),Z2560,Z2560⟩,⟨Z4058,(R Z7448 u28 28),Z4058,Z4058⟩⟩,⟨⟨(R u48 Z777 48),Z4975,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1776,(R Z5678 u107 107),Z1776,Z1776⟩,⟨(R u63 Z2843 63),(R Z7025 u116 116),(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z4290,(R Z7592 u28 28),Z4290,Z4290⟩⟩⟩,⟨⟨⟨Z141,Z4535,(R (R Z7751 u28 28) u111 111),Z141⟩,⟨Z1047,(R Z5318 u107 107),Z1047,Z1047⟩,⟨(R u48 Z2044 48),Z5864,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3355,Z7209,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z363 71),(R Z4747 u76 76),(R Z7850 u111 111),(R u71 Z363 71)⟩,⟨Z1224,(R (R Z5434 u96 96) u107 107),Z1224,Z1224⟩,⟨(R (R Z2292 u76 76) u107 107),Z6828,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3795,Z7348,Z3795,Z3795⟩⟩,⟨⟨Z564,(R Z4862 u76 76),Z564,Z564⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5588 u96 96),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2652,(R Z6929 u111 111),Z2652,Z2652⟩,⟨Z4100,Z7475,Z4100,Z4100⟩⟩,⟨⟨(R u65 Z847 65),Z5018,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1824,(R Z5717 u107 107),Z1824,Z1824⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7062,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩,⟨(R Z4334 u107 107),Z7617,(R Z4334 u107 107),(R Z4334 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4592 u107 107),(R (R Z7767 u28 28) u111 111),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1075,(R Z5349 u96 96),Z1075,Z1075⟩,⟨(R u57 Z2095 57),Z6743,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3422,(R Z7253 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z418 65),(R Z4787 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1280 121),(R Z5464 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2402 48),(R Z6855 u31 31),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨(R Z3988 u76 76),Z7383,(R Z3988 u76 76),(R Z3988 u76 76)⟩⟩,⟨⟨Z652,(R Z4891 u76 76),Z652,Z652⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R Z5619 u96 96) u107 107),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2672,(R Z6962 u31 31),Z2672,Z2672⟩,⟨Z4200,(R Z7502 u28 28),Z4200,Z4200⟩⟩,⟨⟨Z895,(R Z5209 u96 96),Z895,Z895⟩,⟨(R u98 Z1857 98),(R Z5753 u107 107),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u121 Z2955 121),Z7101,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨Z4392,(R Z7646 u28 28),Z4392,Z4392⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4439 u96 96),(R Z7698 u31 31),(R u1 Z17 1)⟩,⟨Z958,Z5258,Z958,Z958⟩,⟨Z1924,(R Z5792 u107 107),Z1924,Z1924⟩,⟨(R (R Z3069 u107 107) u127 127),Z7153,(R (R Z3069 u107 107) u127 127),(R (R Z3069 u107 107) u127 127)⟩⟩,⟨⟨(R u7 Z305 7),Z4642,(R (R Z7795 u31 31) u111 111),(R u7 Z305 7)⟩,⟨(R u7 Z1135 7),Z5378,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,Z6773,Z2194,Z2194⟩,⟨Z3505,(R Z7284 u111 111),Z3505,Z3505⟩⟩,⟨⟨Z473,(R Z4821 u76 76),Z473,Z473⟩,⟨(R (R (R Z1366 u28 28) u31 31) u155 155),Z5501,(R (R (R Z1366 u28 28) u31 31) u155 155),(R (R (R Z1366 u28 28) u31 31) u155 155)⟩,⟨(R u57 Z2518 57),Z6885,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R Z4031 u76 76),Z7428,(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩,⟨⟨(R u7 Z714 7),Z4949,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 Z1752 98),Z5660,(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨(R (R Z2767 u118 118) u125 125),(R (R Z6998 u28 28) u111 111),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z4265,Z7556,Z4265,Z4265⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4478 u107 107),(R (R Z7730 u111 111) u116 116),(R u1 Z40 1)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5287,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1992 7),Z5828,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u128 (R u126 Z3301 126) 128),(R Z7179 u31 31),(R u128 (R u126 Z3301 126) 128),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4714,(R Z7835 u116 116),(R u7 Z335 7)⟩,⟨Z1182,Z5409,Z1182,Z1182⟩,⟨(R u48 Z2253 48),Z6806,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3649,(R Z7322 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R (R (R Z541 u76 76) u79 79) u107 107),(R Z4843 u76 76),(R (R (R Z541 u76 76) u79 79) u107 107),(R (R (R Z541 u76 76) u79 79) u107 107)⟩,⟨Z1392,(R Z5553 u107 107),Z1392,Z1392⟩,⟨(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),Z6911,(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2585 u34 34) u54 54) u58 58) u178 178)⟩,⟨Z4068,(R Z7452 u28 28),Z4068,Z4068⟩⟩,⟨⟨(R (R (R Z806 u76 76) u79 79) u112 112),(R Z4985 u96 96),(R (R (R Z806 u76 76) u79 79) u112 112),(R (R (R Z806 u76 76) u79 79) u112 112)⟩,⟨Z1787,Z5693,Z1787,Z1787⟩,⟨Z2858,Z7038,Z2858,Z2858⟩,⟨Z4298,(R Z7596 u28 28),Z4298,Z4298⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4543,(R Z7755 u28 28),(R Z165 u20 20)⟩,⟨Z1051,Z5324,Z1051,Z1051⟩,⟨Z2069,Z6714,Z2069,Z2069⟩,⟨Z3373,Z7220,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z367 71),(R Z4769 u76 76),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),(R Z5439 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2310,(R (R Z6839 u28 28) u31 31),Z2310,Z2310⟩,⟨Z3823,(R Z7357 u28 28),Z3823,Z3823⟩⟩,⟨⟨Z620,(R (R Z4870 u76 76) u107 107),Z620,Z620⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5596 u96 96),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2658,(R Z6936 u28 28),Z2658,Z2658⟩,⟨Z4107,(R Z7480 u111 111),Z4107,Z4107⟩⟩,⟨⟨(R u65 Z854 65),(R Z5026 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1828,(R Z5722 u107 107),Z1828,Z1828⟩,⟨(R u128 Z2912 128),(R Z7072 u28 28),(R u128 Z2912 128),(R u128 Z2912 128)⟩,⟨Z4359,Z7622,Z4359,Z4359⟩⟩⟩,⟨⟨⟨Z267,(R Z4603 u107 107),(R Z7778 u31 31),Z267⟩,⟨Z1082,(R Z5354 u107 107),Z1082,Z1082⟩,⟨(R u121 Z2119 121),Z6748,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3428,(R Z7258 u31 31),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z427 65),(R Z4795 u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5470,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u48 Z2408 48),(R Z6866 u111 111),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨(R Z3996 u76 76),Z7391,(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩,⟨⟨Z663,(R Z4896 u76 76),Z663,Z663⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5623 u96 96) u107 107),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2680,Z6970,Z2680,Z2680⟩,⟨(R Z4220 u107 107),(R Z7512 u28 28),(R Z4220 u107 107),(R Z4220 u107 107)⟩⟩,⟨⟨(R u84 Z903 84),Z5218,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,(R Z5758 u107 107),Z1871,Z1871⟩,⟨(R u121 Z2962 121),Z7112,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨Z4404,(R Z7656 u31 31),Z4404,Z4404⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4450 u96 96),(R Z7704 u31 31),(R u65 Z26 65)⟩,⟨(R u84 Z999 84),Z5264,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R Z5803 u107 107),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1949 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7158,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z310 7),Z4683,(R Z7821 u116 116),(R u7 Z310 7)⟩,⟨(R u7 Z1148 7),(R Z5384 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2207,(R Z6783 u28 28),Z2207,Z2207⟩,⟨Z3521,Z7289,Z3521,Z3521⟩⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R (R Z4827 u76 76) u96 96),(R (R Z488 u66 66) u76 76),(R (R Z488 u66 66) u76 76)⟩,⟨Z1374,(R (R Z5512 u96 96) u107 107),Z1374,Z1374⟩,⟨(R u121 Z2541 121),Z6889,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨(R Z4039 u76 76),Z7438,(R Z4039 u76 76),(R Z4039 u76 76)⟩⟩,⟨⟨Z758,(R Z4957 u107 107),Z758,Z758⟩,⟨(R u98 (R Z1762 u66 66) 98),Z5668,(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2826,(R Z7008 u31 31),Z2826,Z2826⟩,⟨Z4270,Z7572,Z4270,Z4270⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4490,(R (R Z7736 u28 28) u31 31),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1027,Z5301,Z1027,Z1027⟩,⟨(R u7 Z1997 7),Z5833,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3319,(R Z7192 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z339 7),(R Z4735 u76 76),Z7839,(R u7 Z339 7)⟩,⟨(R Z1203 u20 20),Z5415,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u48 Z2259 48),Z6812,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3665,Z7331,Z3665,Z3665⟩⟩,⟨⟨Z548,(R Z4847 u76 76),Z548,Z548⟩,⟨(R u84 Z1429 84),Z5573,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2613,Z6920,Z2613,Z2613⟩,⟨Z4076,(R Z7457 u31 31),Z4076,Z4076⟩⟩,⟨⟨Z811,(R Z4989 u96 96),Z811,Z811⟩,⟨Z1794,Z5699,Z1794,Z1794⟩,⟨(R (R Z2875 u103 103) u127 127),Z7048,(R (R Z2875 u103 103) u127 127),(R (R Z2875 u103 103) u127 127)⟩,⟨Z4304,(R (R Z7602 u31 31) u111 111),Z4304,Z4304⟩⟩⟩,⟨⟨⟨Z194,Z4558,(R Z7759 u28 28),Z194⟩,⟨Z1058,Z5337,Z1058,Z1058⟩,⟨(R (R Z2078 u103 103) u112 112),Z6727,(R (R Z2078 u103 103) u112 112),(R (R Z2078 u103 103) u112 112)⟩,⟨Z3384,Z7232,Z3384,Z3384⟩⟩,⟨⟨Z386,(R Z4773 u76 76),Z386,Z386⟩,⟨(R u121 Z1265 121),Z5446,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6844 u28 28),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3866,(R Z7365 u31 31),Z3866,Z3866⟩⟩,⟨⟨Z631,(R (R Z4874 u76 76) u107 107),Z631,Z631⟩,⟨(R (R Z1600 u79 79) u96 96),(R Z5606 u96 96),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2662 u116 116),Z6942,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z4112,(R Z7484 u116 116),Z4112,Z4112⟩⟩,⟨⟨Z869,Z5045,Z869,Z869⟩,⟨Z1838,Z5729,Z1838,Z1838⟩,⟨(R (R Z2927 u116 116) u118 118),Z7078,(R (R Z2927 u116 116) u118 118),(R (R Z2927 u116 116) u118 118)⟩,⟨Z4374,(R (R Z7630 u111 111) u116 116),Z4374,Z4374⟩⟩⟩,⟨⟨⟨Z271,(R Z4611 u107 107),(R Z7782 u31 31),Z271⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5360,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨Z2136,(R Z6754 u28 28),Z2136,Z2136⟩,⟨Z3445,(R (R Z7263 u31 31) u116 116),Z3445,Z3445⟩⟩,⟨⟨Z436,(R (R Z4800 u76 76) u96 96),Z436,Z436⟩,⟨Z1322,(R Z5476 u107 107),Z1322,Z1322⟩,⟨(R u48 Z2459 48),Z6870,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨(R Z4004 u76 76),(R Z7402 u31 31),(R Z4004 u76 76),(R Z4004 u76 76)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4921,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u65 Z1700 65),(R Z5630 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2691 u20 20),Z6976,(R Z2691 u20 20),(R Z2691 u20 20)⟩,⟨Z4235,(R Z7524 u28 28),Z4235,Z4235⟩⟩,⟨⟨Z917,(R Z5226 u107 107),Z917,Z917⟩,⟨Z1894,Z5766,Z1894,Z1894⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z7128 u28 28) u31 31),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨Z4411,Z7667,Z4411,Z4411⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4427 u96 96),Z7674,(R u1 Z7 1)⟩,⟨(R Z942 u20 20),(R Z5239 u96 96),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1905,Z5780,Z1905,Z1905⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z7134 u28 28) u111 111),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z294 u66 66),Z4628,(R Z7787 u31 31),(R Z294 u66 66)⟩,⟨(R (R Z1124 u94 94) u118 118),Z5369,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),Z6760,(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170),(R (R (R (R Z2161 u34 34) u46 46) u58 58) u170 170)⟩,⟨Z3471,(R Z7276 u116 116),Z3471,Z3471⟩⟩,⟨⟨Z456,(R Z4807 u76 76),Z456,Z456⟩,⟨(R (R Z1340 u94 94) u122 122),Z5484,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R Z6875 u111 111),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176),(R (R (R u48 (R Z2477 u46 46) 48) u64 64) u176 176)⟩,⟨(R (R Z4016 u76 76) u107 107),(R Z7414 u31 31),(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩,⟨⟨(R Z700 u110 110),Z4935,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u98 Z1740 98),(R Z5645 u96 96),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z6985,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,⟨Z4244,Z7546,Z4244,Z4244⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4459 u96 96),Z7718,(R u65 Z31 65)⟩,⟨(R u84 Z1008 84),Z5273,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u98 Z1963 98),(R Z5809 u107 107),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨Z3107,(R Z7165 u116 116),Z3107,Z3107⟩⟩,⟨⟨(R u71 Z318 71),Z4699,Z7826,(R u71 Z318 71)⟩,⟨(R u71 Z1167 71),Z5393,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2244,Z6789,Z2244,Z2244⟩,⟨Z3547,(R Z7298 u31 31),Z3547,Z3547⟩⟩,⟨⟨Z496,(R (R Z4834 u76 76) u96 96),Z496,Z496⟩,⟨Z1385,(R Z5523 u107 107),Z1385,Z1385⟩,⟨(R u121 Z2550 121),Z6895,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨(R Z4044 u76 76),(R (R Z7444 u28 28) u31 31),(R Z4044 u76 76),(R Z4044 u76 76)⟩⟩,⟨⟨Z772,(R Z4970 u107 107),Z772,Z772⟩,⟨Z1770,(R Z5675 u107 107),Z1770,Z1770⟩,⟨(R u63 Z2839 63),Z7021,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨(R Z4280 u107 107),(R (R Z7588 u28 28) u31 31),(R Z4280 u107 107),(R Z4280 u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4523,(R Z7748 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1041,(R Z5314 u96 96),Z1041,Z1041⟩,⟨(R u48 Z2038 48),Z5858,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3351,(R Z7199 u111 111),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z344 7),(R Z4743 u76 76),(R (R Z7846 u111 111) u116 116),(R u7 Z344 7)⟩,⟨(R u84 Z1215 84),(R Z5431 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2289 u107 107) u112 112),(R Z6820 u31 31),(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3756,(R Z7340 u111 111),Z3756,Z3756⟩⟩,⟨⟨Z557,(R Z4857 u76 76),Z557,Z557⟩,⟨(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),Z5582,(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157),(R (R (R (R Z1469 u30 30) u31 31) u61 61) u157 157)⟩,⟨Z2623,Z6926,Z2623,Z2623⟩,⟨(R Z4088 u107 107),(R Z7471 u111 111),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩,⟨⟨(R u65 Z840 65),Z5015,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1817 u103 103) u107 107),Z5709,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨Z2885,(R Z7058 u28 28),Z2885,Z2885⟩,⟨(R Z4319 u96 96),Z7614,(R Z4319 u96 96),(R Z4319 u96 96)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4582,(R (R Z7764 u28 28) u116 116),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1072,(R Z5344 u96 96),Z1072,Z1072⟩,⟨(R u57 Z2086 57),(R Z6738 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3412,(R Z7250 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z398 1),(R Z4779 u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),Z5459,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R Z6852 u31 31),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,⟨(R Z3983 u76 76),Z7378,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩,⟨⟨(R Z647 u79 79),(R Z4881 u76 76),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R Z5614 u96 96),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160),(R (R (R (R (R Z1628 u28 28) u30 30) u31 31) u64 64) u160 160)⟩,⟨Z2668,Z6955,Z2668,Z2668⟩,⟨Z4191,(R Z7491 u28 28),Z4191,Z4191⟩⟩,⟨⟨(R u84 Z891 84),(R Z5199 u107 107),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1851,Z5747,Z1851,Z1851⟩,⟨(R u57 Z2946 57),Z7090,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4387 u107 107),Z7639,(R Z4387 u107 107),(R Z4387 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4434 u96 96) u107 107),(R Z7691 u28 28),(R u1 Z14 1)⟩,⟨(R u84 Z948 84),Z5247,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1921 u103 103),Z5786,(R Z1921 u103 103),(R Z1921 u103 103)⟩,⟨(R u121 Z3046 121),(R Z7141 u31 31),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R Z298 u66 66),Z4636,(R (R Z7792 u31 31) u116 116),(R Z298 u66 66)⟩,⟨(R (R Z1128 u94 94) u118 118),Z5374,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u98 Z2171 98),Z6764,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3500,(R Z7281 u116 116),Z3500,Z3500⟩⟩,⟨⟨Z461,(R Z4811 u76 76),Z461,Z461⟩,⟨(R (R (R Z1363 u28 28) u31 31) u155 155),Z5497,(R (R (R Z1363 u28 28) u31 31) u155 155),(R (R (R Z1363 u28 28) u31 31) u155 155)⟩,⟨Z2507,Z6880,Z2507,Z2507⟩,⟨(R Z4027 u76 76),(R Z7420 u111 111),(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z4942,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u98 Z1746 98),(R Z5654 u107 107),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2761,(R Z6995 u28 28),Z2761,Z2761⟩,⟨(R Z4262 u96 96),Z7552,(R Z4262 u96 96),(R Z4262 u96 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4464 u96 96),Z7723,(R u1 Z36 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5281 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u7 Z1986 7),Z5823,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R (R Z7170 u111 111) u116 116),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191),(R (R (R u63 (R (R Z3233 u31 31) u61 61) 63) u64 64) u191 191)⟩⟩,⟨⟨(R u71 Z328 71),Z4704,(R Z7831 u111 111),(R u71 Z328 71)⟩,⟨(R u71 Z1174 71),Z5404,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 Z2248 48),(R Z6797 u31 31),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3644,Z7303,Z3644,Z3644⟩⟩,⟨⟨Z515,(R Z4839 u76 76),Z515,Z515⟩,⟨Z1389,Z5545,Z1389,Z1389⟩,⟨Z2564,(R Z6899 u116 116),Z2564,Z2564⟩,⟨Z4060,(R Z7449 u28 28),Z4060,Z4060⟩⟩,⟨⟨(R u48 Z778 48),Z4976,(R u48 Z778 48),(R u48 Z778 48)⟩,⟨Z1777,Z5683,Z1777,Z1777⟩,⟨Z2848,(R Z7032 u116 116),Z2848,Z2848⟩,⟨Z4291,(R Z7593 u28 28),Z4291,Z4291⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4536,(R (R Z7752 u28 28) u116 116),(R Z162 u20 20)⟩,⟨Z1048,Z5319,Z1048,Z1048⟩,⟨(R u48 Z2047 48),Z5866,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3357,Z7211,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z364 71),(R Z4748 u76 76),(R (R Z7852 u111 111) u116 116),(R u71 Z364 71)⟩,⟨(R u84 Z1227 84),(R Z5435 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6830 u31 31),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3799,(R Z7350 u111 111),Z3799,Z3799⟩⟩,⟨⟨Z599,(R Z4864 u76 76),Z599,Z599⟩,⟨Z1487,(R (R Z5589 u96 96) u107 107),Z1487,Z1487⟩,⟨Z2655,(R Z6930 u116 116),Z2655,Z2655⟩,⟨Z4102,(R Z7476 u111 111),Z4102,Z4102⟩⟩,⟨⟨(R u65 Z849 65),Z5019,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1825,(R Z5719 u107 107),Z1825,Z1825⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7064,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩,⟨(R Z4335 u107 107),Z7618,(R Z4335 u107 107),(R Z4335 u107 107)⟩⟩⟩,⟨⟨⟨Z247,(R Z4599 u107 107),(R (R Z7768 u28 28) u116 116),Z247⟩,⟨Z1076,(R Z5350 u96 96),Z1076,Z1076⟩,⟨(R u57 Z2100 57),Z6744,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3424,(R (R Z7254 u28 28) u111 111),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4790 u76 76) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1282,Z5467,Z1282,Z1282⟩,⟨(R u48 Z2403 48),Z6863,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨(R Z3990 u76 76),(R Z7386 u116 116),(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩,⟨⟨Z653,(R Z4892 u76 76),Z653,Z653⟩,⟨Z1659,(R (R Z5620 u96 96) u107 107),Z1659,Z1659⟩,⟨Z2674,Z6964,Z2674,Z2674⟩,⟨(R Z4204 u96 96),(R Z7503 u31 31),(R Z4204 u96 96),(R Z4204 u96 96)⟩⟩,⟨⟨Z897,Z5211,Z897,Z897⟩,⟨(R u98 Z1859 98),(R Z5755 u107 107),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u121 Z2956 121),Z7102,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨Z4399,(R Z7648 u28 28),Z4399,Z4399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4440 u96 96),(R Z7699 u31 31),(R u1 Z18 1)⟩,⟨Z969,(R Z5259 u107 107),Z969,Z969⟩,⟨Z1928,(R Z5793 u107 107),Z1928,Z1928⟩,⟨Z3071,Z7154,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z306 7),Z4644,(R (R Z7796 u31 31) u116 116),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5379,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2196,(R Z6777 u116 116),Z2196,Z2196⟩,⟨Z3506,(R Z7285 u116 116),Z3506,Z3506⟩⟩,⟨⟨Z476,(R Z4822 u76 76),Z476,Z476⟩,⟨Z1368,Z5503,Z1368,Z1368⟩,⟨(R u57 Z2521 57),Z6886,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨(R Z4032 u76 76),(R Z7431 u111 111),(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩,⟨⟨(R u7 Z716 7),Z4950,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 Z1755 98),Z5661,(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7002 u31 31),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4266,(R Z7568 u28 28),Z4266,Z4266⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4480 u107 107),(R Z7731 u111 111),(R u1 Z41 1)⟩,⟨(R (R u84 Z1022 84) u116 116),Z5288,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1993 7),Z5829,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),Z7182,(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128),(R u128 (R (R (R Z3315 u96 96) u112 112) u127 127) 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4716,Z7836,(R u7 Z336 7)⟩,⟨Z1184,Z5410,Z1184,Z1184⟩,⟨(R u48 Z2254 48),(R Z6808 u28 28),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3651,(R Z7323 u31 31),Z3651,Z3651⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4844 u76 76),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1393,(R Z5555 u107 107),Z1393,Z1393⟩,⟨(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R Z6915 u116 116),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178),(R (R (R (R Z2586 u34 34) u54 54) u58 58) u178 178)⟩,⟨(R Z4071 u96 96),(R Z7454 u31 31),(R Z4071 u96 96),(R Z4071 u96 96)⟩⟩,⟨⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R Z4986 u96 96),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨Z1788,Z5695,Z1788,Z1788⟩,⟨Z2864,(R Z7043 u28 28),Z2864,Z2864⟩,⟨Z4300,(R Z7598 u31 31),Z4300,Z4300⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4544,(R (R Z7756 u28 28) u111 111),(R Z166 u20 20)⟩,⟨Z1053,Z5325,Z1053,Z1053⟩,⟨Z2072,(R Z6722 u31 31),Z2072,Z2072⟩,⟨Z3375,Z7221,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z368 71),(R Z4770 u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1242 57),(R Z5440 u96 96),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2313,(R Z6841 u28 28),Z2313,Z2313⟩,⟨Z3824,(R Z7358 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z621,(R (R Z4871 u76 76) u107 107),Z621,Z621⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5598 u96 96),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2659,(R Z6937 u31 31),Z2659,Z2659⟩,⟨Z4108,(R Z7481 u116 116),Z4108,Z4108⟩⟩,⟨⟨(R u65 Z856 65),(R Z5027 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1835,(R Z5723 u107 107),Z1835,Z1835⟩,⟨(R u128 Z2913 128),(R Z7073 u31 31),(R u128 Z2913 128),(R u128 Z2913 128)⟩,⟨Z4364,(R Z7624 u111 111),Z4364,Z4364⟩⟩⟩,⟨⟨⟨Z268,(R Z4604 u107 107),(R (R Z7779 u31 31) u111 111),Z268⟩,⟨Z1088,Z5355,Z1088,Z1088⟩,⟨(R u121 Z2126 121),Z6749,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3430,(R Z7259 u31 31),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z428 65),(R Z4796 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5471,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u63 (R u48 Z2411 48) 63),(R Z6867 u116 116),(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,⟨(R (R Z3999 u76 76) u96 96),(R Z7392 u111 111),(R (R Z3999 u76 76) u96 96),(R (R Z3999 u76 76) u96 96)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z4898 u76 76),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5627 u96 96),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2683,(R Z6972 u28 28),Z2683,Z2683⟩,⟨Z4223,(R Z7513 u31 31),Z4223,Z4223⟩⟩,⟨⟨(R u84 Z905 84),Z5219,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1877,(R Z5759 u107 107),Z1877,Z1877⟩,⟨(R u121 Z2963 121),(R Z7116 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4407,(R (R Z7657 u31 31) u111 111),Z4407,Z4407⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4451 u96 96),Z7712,(R u65 Z27 65)⟩,⟨(R u84 Z1001 84),Z5265,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R Z5804 u107 107),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166),(R (R (R (R Z1950 u34 34) u46 46) u54 54) u166 166)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z7161 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R u7 Z314 7),Z4688,Z7822,(R u7 Z314 7)⟩,⟨(R u71 Z1158 71),(R Z5385 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2209,(R Z6784 u31 31),Z2209,Z2209⟩,⟨Z3522,(R (R Z7290 u111 111) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R (R Z4828 u76 76) u96 96),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨Z1378,(R Z5517 u96 96),Z1378,Z1378⟩,⟨(R u121 Z2542 121),Z6890,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨(R Z4040 u76 76),Z7439,(R Z4040 u76 76),(R Z4040 u76 76)⟩⟩,⟨⟨Z761,Z4960,Z761,Z761⟩,⟨(R u98 (R Z1763 u66 66) 98),Z5669,(R u98 (R Z1763 u66 66) 98),(R u98 (R Z1763 u66 66) 98)⟩,⟨(R u63 Z2827 63),Z7016,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z4272,Z7577,Z4272,Z4272⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4494,(R (R Z7737 u28 28) u31 31),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1028,Z5304,Z1028,Z1028⟩,⟨Z2030,Z5853,Z2030,Z2030⟩,⟨Z3321,(R Z7193 u31 31),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z340 7),(R Z4736 u76 76),(R Z7841 u111 111),(R u7 Z340 7)⟩,⟨(R Z1205 u20 20),(R Z5418 u96 96),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u48 Z2260 48),Z6814,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3666,(R Z7333 u28 28),Z3666,Z3666⟩⟩,⟨⟨Z550,(R Z4849 u76 76),Z550,Z550⟩,⟨(R u84 Z1435 84),Z5574,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2616,Z6921,Z2616,Z2616⟩,⟨Z4079,(R (R Z7458 u31 31) u111 111),Z4079,Z4079⟩⟩,⟨⟨(R u1 Z814 1),(R Z4993 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1813 u103 103) u107 107),Z5700,(R (R Z1813 u103 103) u107 107),(R (R Z1813 u103 103) u107 107)⟩,⟨(R (R Z2876 u103 103) u127 127),Z7049,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨Z4306,(R (R Z7603 u31 31) u116 116),Z4306,Z4306⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4566,(R (R Z7760 u28 28) u111 111),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1060,Z5338,Z1060,Z1060⟩,⟨(R Z2079 u103 103),Z6731,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z3385,(R Z7239 u31 31),Z3385,Z3385⟩⟩,⟨⟨Z387,(R Z4774 u76 76),Z387,Z387⟩,⟨(R u121 Z1268 121),Z5452,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R Z6845 u28 28) u111 111),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3868,(R Z7366 u31 31),Z3868,Z3868⟩⟩,⟨⟨Z632,(R Z4877 u76 76),Z632,Z632⟩,⟨(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R Z5608 u96 96) u107 107),(R (R (R Z1602 u79 79) u96 96) u127 127),(R (R (R Z1602 u79 79) u96 96) u127 127)⟩,⟨(R Z2663 u116 116),(R Z6943 u111 111),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z4114,Z7485,Z4114,Z4114⟩⟩,⟨⟨Z873,Z5049,Z873,Z873⟩,⟨(R u98 Z1845 98),Z5730,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u57 Z2939 57),(R Z7079 u111 111),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4379,(R Z7631 u111 111),Z4379,Z4379⟩⟩⟩,⟨⟨⟨Z287,(R Z4612 u107 107),(R Z7783 u31 31),Z287⟩,⟨Z1103,Z5361,Z1103,Z1103⟩,⟨Z2140,(R Z6755 u31 31),Z2140,Z2140⟩,⟨Z3446,Z7272,Z3446,Z3446⟩⟩,⟨⟨Z440,(R Z4801 u76 76),Z440,Z440⟩,⟨Z1328,(R Z5477 u107 107),Z1328,Z1328⟩,⟨(R u48 Z2461 48),(R Z6871 u111 111),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨(R Z4008 u76 76),Z7404,(R Z4008 u76 76),(R Z4008 u76 76)⟩⟩,⟨⟨Z679,Z4922,Z679,Z679⟩,⟨(R u65 Z1701 65),(R Z5638 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2719,Z6978,Z2719,Z2719⟩,⟨Z4236,(R Z7525 u28 28),Z4236,Z4236⟩⟩,⟨⟨Z935,Z5233,Z935,Z935⟩,⟨Z1895,Z5775,Z1895,Z1895⟩,⟨(R u57 Z3020 57),(R Z7130 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4412,Z7668,Z4412,Z4412⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33365 ok33365)
