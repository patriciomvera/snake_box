import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s36126 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 94567328481320) (lf 765696601867157530) (lf 57349)) (node (lf 22542605918217) (lf 105564659515436) (lf 22542605918217) (lf 22542605918217)) (node (lf 14497161414) (lf 138001997799494) (lf 14497161414) (lf 14497161414)) (node (lf 1933488) (lf 792723697592205320) (lf 1933488) (lf 1933488))) (node (node (lf 95118293049477) (lf 954865384912748602) (lf 7969786163542802956324) (lf 95118293049477)) (node (lf 7449600047) (lf 12483117114) (lf 7449600047) (lf 7449600047)) (node (lf 119311307415701) (lf 1103472078725873686) (lf 119311307415701) (lf 119311307415701)) (node (lf 1941693) (lf 122052099571720) (lf 1941693) (lf 1941693))) (node (node (lf 1237015) (lf 109961632350236) (lf 972885284000301124) (lf 1237015)) (node (lf 1531963) (lf 900819987072614454) (lf 1531963) (lf 1531963)) (node (lf 761941) (lf 134702523793446) (lf 761941) (lf 761941)) (node (lf 3309867) (lf 6051207677487115059220) (lf 3309867) (lf 3309867))) (node (node (lf 1302559) (lf 704552) (lf 1302559) (lf 1302559)) (node (lf 13624729795) (lf 8486529200181396406336) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 693631310173929480) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391845) (lf 7969885233938512265236) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1597575) (lf 125353654517800) (lf 882790196339834906) (lf 1597575)) (node (lf 58827831894059) (lf 837764094731173932) (lf 58827831894059) (lf 58827831894059)) (node (lf 5033730061) (lf 16845832200) (lf 5033730061) (lf 5033730061)) (node (lf 2056419) (lf 972868784883023880) (lf 2056419) (lf 2056419))) (node (node (lf 1433739) (lf 1008916276754251848) (lf 7969786164642314584102) (lf 1433739)) (node (lf 11215908654132681310224) (lf 126457259802696) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 48934106603593) (lf 137999044313114) (lf 48934106603593) (lf 48934106603593)) (node (lf 3449251) (lf 7305577262904345001996) (lf 3449251) (lf 3449251))) (node (node (lf 5972877321) (lf 7822284264148849655836) (lf 1071978769453793374) (lf 5972877321)) (node (lf 12685107373) (lf 8412724203990356328502) (lf 12685107373) (lf 12685107373)) (node (lf 15034212510) (lf 138000118644778) (lf 15034212510) (lf 15034212510)) (node (lf 3244351) (lf 7453178241490100633620) (lf 3244351) (lf 3244351))) (node (node (lf 14966841503) (lf 900822184887795752) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 8486511190180933402696) (lf 125907571875973) (lf 125907571875973)) (node (lf 1071983720075411622) (lf 855765297221763080) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3309935) (lf 738672804677025814) (lf 3309935) (lf 3309935)))) (node (node (node (lf 11074117765) (lf 12886007872) (lf 122058139484192) (lf 11074117765)) (node (lf 59926672416811) (lf 94565114232876) (lf 59926672416811) (lf 59926672416811)) (node (lf 7449731147) (lf 1130485979237498892) (lf 7449731147) (lf 7449731147)) (node (lf 8121147479) (lf 999895880608120840) (lf 8121147479) (lf 8121147479))) (node (node (lf 5435957257) (lf 126452897726550) (lf 8191246172719034187814) (lf 5435957257)) (node (lf 1499191) (lf 15033172058) (lf 1499191) (lf 1499191)) (node (lf 6510288969) (lf 137999715434528) (lf 6510288969) (lf 6510288969)) (node (lf 3244303) (lf 7305604284502109274124) (lf 3244303) (lf 3244303))) (node (node (lf 85232590831888008332066826) (lf 954848888949997596) (lf 909835983359918150) (lf 85232590831888008332066826)) (node (lf 106115691372719) (lf 8265096210403906191418) (lf 106115691372719) (lf 106115691372719)) (node (lf 15101313244) (lf 16845832296) (lf 15101313244) (lf 15101313244)) (node (lf 3195211) (lf 6125057704176870785044) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 109957203165224) (lf 15235063971) (lf 15235063971)) (node (lf 127007083520195) (lf 8412724220483030745172) (lf 127007083520195) (lf 127007083520195)) (node (lf 59930564976683) (lf 882787994900283400) (lf 59930564976683) (lf 59930564976683)) (node (lf 3187075) (lf 828755799991205910) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1138699) (lf 868359) (lf 118754235842592) (lf 1138699)) (node (lf 6936768500368374268044) (lf 109963377180726) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107603027) (lf 1130488178797658132) (lf 6107603027) (lf 6107603027)) (node (lf 136905775325369) (lf 891820483057057800) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10403111059) (lf 10469310492) (lf 855785096081817648) (lf 10403111059)) (node (lf 100617327796375) (lf 7822257256844736544822) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232909905995) (lf 138004682096672) (lf 52232909905995) (lf 52232909905995)) (node (lf 3211553) (lf 828755799320117260) (lf 3211553) (lf 3211553))) (node (node (lf 15944730714125) (lf 8486529180390187106332) (lf 1071978764487606352) (lf 15944730714125)) (node (lf 106115691389105) (lf 8486403099391829803072) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930430971941) (lf 1130534361642156102) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424599) (lf 765693305882492948) (lf 3424599) (lf 3424599))) (node (node (lf 1026915284114751620) (lf 136347495612456) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964745) (lf 126450951569494) (lf 48933166964745) (lf 48933166964745)) (node (lf 1941677) (lf 84667764260872) (lf 1941677) (lf 1941677)) (node (lf 85771235426332) (lf 882787997316579350) (lf 85771235426332) (lf 85771235426332))))) (node (node (node (node (lf 286739) (lf 100064886702120) (lf 891797393312579610) (lf 286739)) (node (lf 57727112241161) (lf 11543461932) (lf 57727112241161) (lf 57727112241161)) (node (lf 7181295691) (lf 137998104625160) (lf 7181295691) (lf 7181295691)) (node (lf 811091) (lf 909817289648668680) (lf 811091) (lf 811091))) (node (node (lf 774704907479523466) (lf 1026922978950807610) (lf 972878685588357156) (lf 774704907479523466)) (node (lf 16040468655) (lf 12885606464) (lf 16040468655) (lf 16040468655)) (node (lf 9002984002601856041108) (lf 1130500273559961622) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7986733119) (lf 122052770775048) (lf 7986733119) (lf 7986733119))) (node (node (lf 84023517546408279781031942) (lf 123155772080156) (lf 972886383511928902) (lf 84023517546408279781031942)) (node (lf 1414164371814629418) (lf 9150485880549023481910) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15101304989) (lf 1130514568285077542) (lf 15101304989) (lf 15101304989)) (node (lf 3178801) (lf 7010438369321756573716) (lf 3178801) (lf 3178801))) (node (node (lf 6375612447) (lf 15435874344) (lf 6375612447) (lf 6375612447)) (node (lf 15235375299) (lf 8265096218100487585864) (lf 15235375299) (lf 15235375299)) (node (lf 108203214782563847118798918) (lf 891789696731021320) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539301) (lf 8191264177221939052564) (lf 3539301) (lf 3539301)))) (node (node (node (lf 1335443) (lf 11543830572) (lf 90166933094432) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 864785692495446060) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436383245) (lf 138001863180296) (lf 5436383245) (lf 5436383245)) (node (lf 1859763) (lf 101166478606344) (lf 1859763) (lf 1859763))) (node (node (lf 1695879) (lf 116557292945492) (lf 882806693175001126) (lf 1695879)) (node (lf 12953460909) (lf 14227816532) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769431) (lf 1130500273828397082) (lf 66526963769431) (lf 66526963769431)) (node (lf 3178761) (lf 8191020978444014092300) (lf 3178761) (lf 3178761))) (node (node (lf 5972959241) (lf 8412580074508629049372) (lf 891820483728162884) (lf 5972959241)) (node (lf 12684992669) (lf 7379562422871689527354) (lf 12684992669) (lf 12684992669)) (node (lf 1843297) (lf 1130514568956166192) (lf 1843297) (lf 1843297)) (node (lf 3375425) (lf 738671705165398036) (lf 3375425) (lf 3375425))) (node (node (lf 6509830173) (lf 1035930175722176552) (lf 6509830173) (lf 6509830173)) (node (lf 1026930679425286276) (lf 1035937872572366920) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500755045) (lf 81369229328392) (lf 66527500755045) (lf 66527500755045)) (node (lf 3391859) (lf 82468741054486) (lf 3391859) (lf 3391859)))) (node (node (node (lf 13221798021) (lf 14228185172) (lf 891820483057057824) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 1035922479141044268) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13893198023) (lf 134702523580428) (lf 13893198023) (lf 13893198023)) (node (lf 974903) (lf 108863999754248) (lf 974903) (lf 974903))) (node (node (lf 11879456909) (lf 136348502523990) (lf 8191327237512327004198) (lf 11879456909)) (node (lf 11437512784544503578662) (lf 16643981402) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 136904298930389) (lf 16443179040) (lf 136904298930389) (lf 136904298930389)) (node (lf 3227927) (lf 747674506507845644) (lf 3227927) (lf 3227927))) (node (node (lf 102815008792731) (lf 9150539909450900865052) (lf 108858631127110) (lf 102815008792731)) (node (lf 7084410014100092207262) (lf 1026922976333447226) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 6913040483) (lf 1130525565012131902) (lf 6913040483) (lf 6913040483)) (node (lf 3490125) (lf 738671708118220820) (lf 3490125) (lf 3490125))) (node (node (lf 12013887651) (lf 109958276907048) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 1026937270387376212) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13355938164705535475786) (lf 972859988789870600) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 3416479) (lf 882806692101259286) (lf 3416479) (lf 3416479)))) (node (node (node (lf 614411) (lf 16644137080) (lf 828753601907441700) (lf 614411)) (node (lf 8707709974640019669132) (lf 123157516910646) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 116562394103954) (lf 1130496974890811412) (lf 116562394103954) (lf 116562394103954)) (node (lf 1121531563521802424) (lf 999906875724562440) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161240211) (lf 900805692213231644) (lf 101166881767472) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 8486340043499488362550) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12765570287955625001034) (lf 134702523777060) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3309861) (lf 891813890684928012) (lf 3309861) (lf 3309861))) (node (node (lf 51129505521677) (lf 837764092583575592) (lf 51129505521677) (lf 51129505521677)) (node (lf 106115624304816) (lf 8265096213702441074752) (lf 106115624304816) (lf 106115624304816)) (node (lf 107598678076771388835266596) (lf 138002266128458) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440987) (lf 891813891221798932) (lf 3440987) (lf 3440987))) (node (node (lf 88858040197222780681601030) (lf 136347495645224) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535120437257) (lf 1035951066443415642) (lf 44535120437257) (lf 44535120437257)) (node (lf 61030076833871) (lf 91262015504392) (lf 61030076833871) (lf 61030076833871)) (node (lf 819740903416971292) (lf 8191246163922941165590) (lf 819740903416971292) (lf 819740903416971292))))) (node (node (node (node (lf 1106053) (lf 109960223064104) (lf 828753601236353050) (lf 1106053)) (node (lf 57727649128457) (lf 11543593004) (lf 57727649128457) (lf 57727649128457)) (node (lf 99740291233317385788735498) (lf 137999044263944) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 90166933094408) (lf 2023669) (lf 2023669))) (node (node (lf 647215) (lf 1116994971498381370) (lf 882795693897973796) (lf 647215)) (node (lf 12819226791) (lf 126456722931776) (lf 12819226791) (lf 12819226791)) (node (lf 48934106488855) (lf 1130512368188047382) (lf 48934106488855) (lf 48934106488855)) (node (lf 210014640521278) (lf 666609712812425228) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 100065692762246) (lf 136349911810076) (lf 972888582535184458) (lf 100065692762246)) (node (lf 105015911276699) (lf 8412670160794827784246) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690034775) (lf 1130534359494672422) (lf 53332690034775) (lf 53332690034775)) (node (lf 3359031) (lf 8191029990041315360788) (lf 3359031) (lf 3359031))) (node (node (lf 4228112407) (lf 864791188308672552) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 1008916274136924232) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407143526567) (lf 675621309442588680) (lf 131407143526567) (lf 131407143526567)) (node (lf 3457383) (lf 81370840432660) (lf 3457383) (lf 3457383)))) (node (node (node (lf 872488965) (lf 94567328825388) (lf 91266444738592) (lf 872488965)) (node (lf 6862972516324592599178) (lf 900814490588217388) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12249124504285802430476) (lf 138003205521416) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 958565) (lf 93463857414152) (lf 958565) (lf 958565))) (node (node (lf 7600842271574581133446) (lf 1035944471588290644) (lf 972878685722574886) (lf 7600842271574581133446)) (node (lf 1466419) (lf 14227947604) (lf 1466419) (lf 1466419)) (node (lf 8120901719) (lf 1130512368456482842) (lf 8120901719) (lf 8120901719)) (node (lf 3326217) (lf 675616912067182604) (lf 3326217) (lf 3326217))) (node (node (lf 1261056276323008520) (lf 7822320292945868685340) (lf 909834883848290372) (lf 1261056276323008520)) (node (lf 4362592315) (lf 8412580091001303466042) (lf 4362592315) (lf 4362592315)) (node (lf 53332689952801) (lf 138001461477438) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522881) (lf 101165002129428) (lf 3522881) (lf 3522881))) (node (node (lf 87046201075363972919820304) (lf 105558888153128) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 1026937269984608340) (lf 1630279) (lf 1630279)) (node (lf 66527500754985) (lf 693636807732150280) (lf 66527500754985) (lf 66527500754985)) (node (lf 3252619) (lf 6125057705276382412822) (lf 3252619) (lf 3252619)))) (node (node (node (lf 319495) (lf 1138778) (lf 909835981346619424) (lf 319495)) (node (lf 97318390292645) (lf 1008900881645305900) (lf 97318390292645) (lf 97318390292645)) (node (lf 16040714439) (lf 1130514566540247052) (lf 16040714439) (lf 16040714439)) (node (lf 16712130791) (lf 122058139484168) (lf 16712130791) (lf 16712130791))) (node (node (lf 1812111379) (lf 136348770959450) (lf 828759099868315690) (lf 1812111379)) (node (lf 101717107957911) (lf 136354475212896) (lf 101717107957911) (lf 101717107957911)) (node (lf 123159866671304) (lf 138002265882656) (lf 123159866671304) (lf 123159866671304)) (node (lf 3522841) (lf 855760899175350284) (lf 3522841) (lf 3522841))) (node (node (lf 711654513434574986) (lf 1008892084881145884) (lf 8781650087062056714310) (lf 711654513434574986)) (node (lf 864796144030826654) (lf 1035930175722438714) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15369789635) (lf 1130514570298343492) (lf 15369789635) (lf 15369789635)) (node (lf 3375445) (lf 828753600833699860) (lf 3375445) (lf 3375445))) (node (node (lf 55528357437477) (lf 1008922871206674472) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453701) (lf 126450683035734) (lf 44535120453701) (lf 44535120453701)) (node (lf 1941613) (lf 84664543035400) (lf 1941613) (lf 1941613)) (node (lf 3539325) (lf 101165136936982) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1663115) (lf 954863185889493046) (lf 8191102056431446442020) (lf 1663115)) (node (lf 3288719399) (lf 105565599039546) (lf 3288719399) (lf 3288719399)) (node (lf 102762974708232082422267924) (lf 1130512368053829652) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 208914994790492) (lf 972886377069330440) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 117108525670547) (lf 1026906483658653724) (lf 104465953325118) (lf 117108525670547)) (node (lf 9076653869361651826838) (lf 7822284278442500816950) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810525) (lf 137999715794980) (lf 1810525) (lf 1810525)) (node (lf 3260711) (lf 101164465848332) (lf 3260711) (lf 3260711))) (node (node (lf 121506572230805) (lf 1035922479140667432) (lf 121506572230805) (lf 121506572230805)) (node (lf 4765294659) (lf 1116998268757917760) (lf 4765294659) (lf 4765294659)) (node (lf 1099008066820260036) (lf 138004682096720) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3318163) (lf 999900282278887444) (lf 3318163) (lf 3318163))) (node (node (lf 127005875298467) (lf 1035953265466703912) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333810761) (lf 136347495776346) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911055) (lf 108856349032456) (lf 16040911055) (lf 16040911055)) (node (lf 900805696709787676) (lf 972859988790345750) (lf 900805696709787676) (lf 900805696709787676))))) (node (node (node (node (lf 1597573) (lf 9328836648) (lf 999900282681540634) (lf 1597573)) (node (lf 1400875) (lf 8412535047308448284716) (lf 1400875) (lf 1400875)) (node (lf 5436432453) (lf 137999849668616) (lf 5436432453) (lf 5436432453)) (node (lf 2056439) (lf 855775192826560520) (lf 2056439) (lf 2056439))) (node (node (lf 1302673) (lf 1026926277485690944) (lf 8191327236412815376420) (lf 1302673)) (node (lf 35737416605737) (lf 13422477384) (lf 35737416605737) (lf 35737416605737)) (node (lf 103367511432038939215151126) (lf 1130525562327777302) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227907) (lf 6493920523659648335884) (lf 3227907) (lf 3227907))) (node (node (lf 1543675913) (lf 7822239228152575868956) (lf 12348883024) (lf 1543675913)) (node (lf 9224227824150619963546) (lf 100061598629942) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6376054863) (lf 1130512369530224682) (lf 6376054863) (lf 6376054863)) (node (lf 3391803) (lf 6272586620770541846548) (lf 3391803) (lf 3391803))) (node (node (lf 12819095707) (lf 1008906378532012072) (lf 12819095707) (lf 12819095707)) (node (lf 125907571876035) (lf 1117002666804428872) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407143297191) (lf 747678904554258440) (lf 131407143297191) (lf 131407143297191)) (node (lf 3391851) (lf 6125012669280108625942) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1409392645) (lf 94567328989228) (lf 107764488110112) (lf 1409392645)) (node (lf 837765199679471754) (lf 954857686116761644) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 6376005711) (lf 138004682096648) (lf 6376005711) (lf 6376005711)) (node (lf 2007253) (lf 855780690384781320) (lf 2007253) (lf 2007253))) (node (node (lf 3288473613) (lf 123154362794070) (lf 7969849215037097885734) (lf 3288473613)) (node (lf 12282388627) (lf 15301640278) (lf 12282388627) (lf 12282388627)) (node (lf 66526426865737) (lf 134700510019610) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260685) (lf 6125012663782550487052) (lf 3260685) (lf 3260685))) (node (node (lf 50029859659795) (lf 8412616103305648078876) (lf 8191327254005001420868) (lf 50029859659795)) (node (lf 96111964126363120197550110) (lf 7822320309438543102010) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12986944727638820388896) (lf 16845832272) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3227975) (lf 81369229426708) (lf 3227975) (lf 3227975))) (node (node (lf 2886000675) (lf 1035933474257109032) (lf 2886000675) (lf 2886000675)) (node (lf 98531217785703672605851654) (lf 1008922871206723668) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 57731139051561) (lf 765694402843820040) (lf 57731139051561) (lf 57731139051561)) (node (lf 3449251) (lf 7010510428015306260502) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1630343) (lf 15301959780) (lf 999910174259494944) (lf 1630343)) (node (lf 130303739125901) (lf 1035922479409578028) (lf 130303739125901) (lf 130303739125901)) (node (lf 6510223433) (lf 137998105378828) (lf 6510223433) (lf 6510223433)) (node (lf 13872496543863466164312) (lf 909831583300042760) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10134659219) (lf 1117018061242564708) (lf 101166479114282) (lf 10134659219)) (node (lf 101717107859607) (lf 15435907174) (lf 101717107859607) (lf 101717107859607)) (node (lf 1117015867454554312) (lf 122053643190304) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277083) (lf 6493992581253686394892) (lf 3277083) (lf 3277083))) (node (node (lf 1286173) (lf 8412724189696705167388) (lf 1071967769371410506) (lf 1286173)) (node (lf 175926223028272) (lf 8486529196882861523002) (lf 175926223028272) (lf 175926223028272)) (node (lf 1035953273856082082) (lf 1130514570432561222) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3490133) (lf 747678908983590932) (lf 3490133) (lf 3490133))) (node (node (lf 94569074278532) (lf 6040502312) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852103) (lf 1035951066443415638) (lf 48933703852103) (lf 48933703852103)) (node (lf 893029) (lf 855768595756695560) (lf 893029) (lf 893029)) (node (lf 3441023) (lf 855766399552307222) (lf 3441023) (lf 3441023)))) (node (node (node (lf 3020136461) (lf 1008906381149601846) (lf 828759099465662500) (lf 3020136461)) (node (lf 4228243499) (lf 12482986042) (lf 4228243499) (lf 4228243499)) (node (lf 119311307530389) (lf 137998642249748) (lf 119311307530389) (lf 119311307530389)) (node (lf 2007277) (lf 111056043720712) (lf 2007277) (lf 2007277))) (node (node (lf 116558702747794) (lf 94568469331996) (lf 1071961177267748926) (lf 116558702747794)) (node (lf 136352328261814) (lf 8486367065097252634678) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 1130534359360454692) (lf 6241869853) (lf 6241869853)) (node (lf 3424553) (lf 8191327223218675843084) (lf 3424553) (lf 3424553))) (node (node (lf 990895282651873428) (lf 12482723880) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 13356277955) (lf 105560230543424) (lf 13356277955) (lf 13356277955)) (node (lf 1099008066820014244) (lf 1130534363252768862) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3490145) (lf 855765300040679444) (lf 3490145) (lf 3490145))) (node (node (lf 1035927981061849222) (lf 1117019159478976552) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754527527676485861384) (lf 1117018059967381604) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1949932) (lf 122052099178504) (lf 1949932) (lf 1949932)) (node (lf 1026906486276390940) (lf 8781623039076013375510) (lf 1026906486276390940) (lf 1026906486276390940)))))) (node (node (node (node (node (lf 155653) (lf 1105960) (lf 792718200034033690) (lf 155653)) (node (lf 57727112241189) (lf 109962706092076) (lf 57727112241189) (lf 57727112241189)) (node (lf 14497161412) (lf 138002266234954) (lf 14497161412) (lf 14497161412)) (node (lf 974965) (lf 101166075904008) (lf 974965) (lf 974965))) (node (node (lf 6346382602072256233604) (lf 102263910219834) (lf 792723701350400036) (lf 6346382602072256233604)) (node (lf 11879702699) (lf 136351925076026) (lf 11879702699) (lf 11879702699)) (node (lf 121510330671253) (lf 1130493676490096662) (lf 121510330671253) (lf 121510330671253)) (node (lf 1810621) (lf 6979977224) (lf 1810621) (lf 1810621))) (node (node (lf 3691175955) (lf 116558702215196) (lf 999906881764573252) (lf 3691175955)) (node (lf 34638576115755) (lf 8265042165009354391606) (lf 34638576115755) (lf 34638576115755)) (node (lf 6241820701) (lf 138001058676774) (lf 6241820701) (lf 6241820701)) (node (lf 3391789) (lf 6124994653782087483412) (lf 3391789) (lf 3391789))) (node (node (lf 2214846491) (lf 737320) (lf 2214846491) (lf 2214846491)) (node (lf 14161600707) (lf 1026926275271098432) (lf 14161600707) (lf 14161600707)) (node (lf 56631493189671) (lf 76967961526280) (lf 56631493189671) (lf 56631493189671)) (node (lf 3424613) (lf 8191246162823429537812) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1204363) (lf 126453166161960) (lf 84669375315994) (lf 1204363)) (node (lf 58827831861283) (lf 8412553061706957799468) (lf 58827831861283) (lf 58827831861283)) (node (lf 6241738765) (lf 104461456883720) (lf 6241738765) (lf 6241738765)) (node (lf 2056403) (lf 999890383049900040) (lf 2056403) (lf 2056403))) (node (node (lf 1695883) (lf 1035937874518523976) (lf 8191147093527231856678) (lf 1695883)) (node (lf 11879702701) (lf 13422641224) (lf 11879702701) (lf 11879702701)) (node (lf 66526426882133) (lf 1130493676758532122) (lf 66526426882133) (lf 66526426882133)) (node (lf 3514795) (lf 7453151215494289850380) (lf 3514795) (lf 3514795))) (node (node (lf 2214764553) (lf 864776896133988380) (lf 130854232637544) (lf 2214764553)) (node (lf 12685107357) (lf 8486511180285328752694) (lf 12685107357) (lf 12685107357)) (node (lf 123160269275294) (lf 1130534359763107882) (lf 123160269275294) (lf 123160269275294)) (node (lf 3277119) (lf 693635711844433940) (lf 3277119) (lf 3277119))) (node (node (lf 999903581552459926) (lf 102260353220648) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 125908377182341) (lf 9150593976835685220424) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108012517094375590) (lf 882786895388639240) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3342703) (lf 747680004065984534) (lf 3342703) (lf 3342703)))) (node (node (node (lf 13221601413) (lf 12886040640) (lf 12348882976) (lf 13221601413)) (node (lf 24741897609229) (lf 1116987273641639980) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989319) (lf 1130488178260787212) (lf 6375989319) (lf 6375989319)) (node (lf 8121147447) (lf 96764002959368) (lf 8121147447) (lf 8121147447))) (node (node (lf 3288604689) (lf 126453166162006) (lf 909818391173873702) (lf 3288604689)) (node (lf 34638307680295) (lf 15301640282) (lf 34638307680295) (lf 34638307680295)) (node (lf 8120967257) (lf 137999849668640) (lf 8120967257) (lf 8120967257)) (node (lf 3260687) (lf 7453178237092054122508) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897477251082) (lf 8265096193911231774748) (lf 8781560015069509140550) (lf 85232590957989897477251082)) (node (lf 106115691372703) (lf 9150539925943575281722) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101313240) (lf 1130512370872401982) (lf 15101313240) (lf 15101313240)) (node (lf 3293515) (lf 7231862348601457147924) (lf 3293515) (lf 3293515))) (node (node (lf 11476983971) (lf 1008916274136809512) (lf 11476983971) (lf 11476983971)) (node (lf 127007486189767) (lf 8486511196778003169364) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030076801099) (lf 891795194289242120) (lf 61030076801099) (lf 61030076801099)) (node (lf 3219847) (lf 8191120063133374562326) (lf 3219847) (lf 3219847)))) (node (node (node (lf 106507) (lf 868363) (lf 122052770775072) (lf 106507)) (node (lf 8707709976289488486564) (lf 116560447045686) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107619411) (lf 134700106776596) (lf 6107619411) (lf 6107619411)) (node (lf 136905708437720) (lf 909834881834975240) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12013723795) (lf 819740897712603164) (lf 891813893100847152) (lf 12013723795)) (node (lf 105015642742935) (lf 837769592289312822) (lf 105015642742935) (lf 105015642742935)) (node (lf 52232909905947) (lf 1130494776941264932) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277089) (lf 828759097855049740) (lf 3277089) (lf 3277089))) (node (node (lf 51129237069837) (lf 9150620974244193681436) (lf 999917871512141912) (lf 51129237069837)) (node (lf 106115557171377) (lf 900825485704495168) (lf 106115557171377) (lf 106115557171377)) (node (lf 57731139018789) (lf 138002265931850) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490135) (lf 765693307493105684) (lf 3490135) (lf 3490135))) (node (node (lf 125355869642884) (lf 123151745499176) (lf 125355869642884) (lf 125355869642884)) (node (lf 57729259986953) (lf 1117019159478976598) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676909) (lf 999883785980035080) (lf 15906676909) (lf 15906676909)) (node (lf 774704907143184412) (lf 7453376400973216923670) (lf 774704907143184412) (lf 774704907143184412))))) (node (node (node (node (lf 548883) (lf 102263909990440) (lf 909811792090497050) (lf 548883)) (node (lf 26940786647049) (lf 123156845821996) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181393995) (lf 134700106678280) (lf 7181393995) (lf 7181393995)) (node (lf 811059) (lf 90165322481672) (lf 811059) (lf 811059))) (node (node (lf 774704907278172292) (lf 1035930177937129530) (lf 999900283352629284) (lf 774704907278172292)) (node (lf 11745452199) (lf 12885639232) (lf 11745452199) (lf 11745452199)) (node (lf 9003002017000365523092) (lf 134702523662358) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7449862207) (lf 130849266532360) (lf 7449862207) (lf 7449862207))) (node (node (lf 100615985488019) (lf 125354795368476) (lf 999907981276201030) (lf 100615985488019)) (node (lf 1414164371814629402) (lf 954863182332723254) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 14832803997) (lf 137999850012710) (lf 14832803997) (lf 14832803997)) (node (lf 3244337) (lf 7305586274501646270484) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 868392) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 8412670170690432434248) (lf 1613893) (lf 1613893)) (node (lf 108203214782563847118798886) (lf 909804095508938760) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359079) (lf 8781559987581718446100) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1597587) (lf 11543863340) (lf 101166210138144) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 864785693569187884) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6241787917) (lf 138001997414408) (lf 6241787917) (lf 6241787917)) (node (lf 1728691) (lf 855777391849848840) (lf 1728691) (lf 1728691))) (node (node (lf 1433759) (lf 116557561380948) (lf 891813892429758502) (lf 1433759)) (node (lf 11879686289) (lf 123159530176596) (lf 11879686289) (lf 11879686289)) (node (lf 6510288983) (lf 138001058578458) (lf 6510288983) (lf 6510288983)) (node (lf 3211529) (lf 666609717644263436) (lf 3211529) (lf 3211529))) (node (node (lf 1261056276323024916) (lf 8486367050803601473564) (lf 7969885260326791331908) (lf 1261056276323024916)) (node (lf 864795044787617948) (lf 7822284280641524072506) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 53332690051105) (lf 138000521101360) (lf 53332690051105) (lf 53332690051105)) (node (lf 3408193) (lf 747678904554356756) (lf 3408193) (lf 3408193))) (node (node (lf 53330676293661) (lf 102261695397928) (lf 53330676293661) (lf 53330676293661)) (node (lf 8412670170696942895236) (lf 9150620998433449492552) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 972858889278226440) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424627) (lf 972859988789952534) (lf 3424627) (lf 3424627)))) (node (node (node (lf 882795696851353733) (lf 14228217940) (lf 107757508788256) (lf 882795696851353733)) (node (lf 11068532859376786292748) (lf 94565114265644) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14966972619) (lf 138001058463756) (lf 14966972619) (lf 14966972619)) (node (lf 7986798679) (lf 111063023042568) (lf 7986798679) (lf 7986798679))) (node (node (lf 11812348044) (lf 136348770959446) (lf 972868785957175334) (lf 11812348044)) (node (lf 11437512784544503578646) (lf 125359358771296) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136903762026697) (lf 16845832224) (lf 136903762026697) (lf 136903762026697)) (node (lf 3277079) (lf 765688905285763084) (lf 3277079) (lf 3277079))) (node (node (lf 102814874558611) (lf 85767947468828) (lf 8191327255104513048646) (lf 102814874558611)) (node (lf 864796144299327662) (lf 1116994970223034426) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7181475939) (lf 138001460822078) (lf 7181475939) (lf 7181475939)) (node (lf 3178833) (lf 7969732111551181389844) (lf 3178833) (lf 3178833))) (node (node (lf 15235113123) (lf 1117002666804314152) (lf 15235113123) (lf 15235113123)) (node (lf 1035941177416278150) (lf 1117009263874359380) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13355938164705535475754) (lf 999881586956746760) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 3441021) (lf 101165136740374) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1155211) (lf 837769595577647158) (lf 7453232293481722200100) (lf 1155211)) (node (lf 8707709976289488437388) (lf 125356540198966) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 134702523645972) (lf 1744981) (lf 1744981)) (node (lf 136905573990584) (lf 107759119400968) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7748434236364146507923) (lf 85767678656540) (lf 882809992917844030) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 837769593363054646) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12765570287955625000986) (lf 1130507971080994852) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3162407) (lf 909828289194442764) (lf 3162407) (lf 3162407))) (node (node (lf 10478164982626875768844) (lf 94563771711528) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 106115624272048) (lf 9150539929242110165056) (lf 106115624272048) (lf 106115624272048)) (node (lf 107598678076773038304034852) (lf 1130534361910591562) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3473755) (lf 909828289731313684) (lf 3473755) (lf 3473755))) (node (node (lf 88859811084653856798556166) (lf 1026943867054456872) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57730333745221) (lf 123152416637018) (lf 57730333745221) (lf 57730333745221)) (node (lf 7449960527) (lf 96760244731912) (lf 7449960527) (lf 7449960527)) (node (lf 837755301926486044) (lf 891795196571336726) (lf 837755301926486044) (lf 837755301926486044))))) (node (node (node (node (lf 1138821) (lf 109960491499560) (lf 828755800259641370) (lf 1138821)) (node (lf 10920940888539839889416) (lf 136350985551916) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 13826089098) (lf 16844587016) (lf 13826089098) (lf 13826089098)) (node (lf 2056437) (lf 765703198936973320) (lf 2056437) (lf 2056437))) (node (node (lf 81605370723245044590002182) (lf 900825487650652224) (lf 891802893152731172) (lf 81605370723245044590002182)) (node (lf 16040452263) (lf 12885770304) (lf 16040452263) (lf 16040452263)) (node (lf 52232641470535) (lf 1130514567211335702) (lf 52232641470535) (lf 52232641470535)) (node (lf 3162371) (lf 6051198665889813790732) (lf 3162371) (lf 3162371))) (node (node (lf 100066162565254) (lf 6863008536317934354460) (lf 999910180299456586) (lf 100066162565254)) (node (lf 105015911211163) (lf 8486457137089800208438) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338139) (lf 1130500274902138922) (lf 6510338139) (lf 6510338139)) (node (lf 3424567) (lf 675621314945531924) (lf 3424567) (lf 3424567))) (node (node (lf 6375596055) (lf 900819985864507432) (lf 6375596055) (lf 6375596055)) (node (lf 6778691653) (lf 1026930672914841672) (lf 6778691653) (lf 6778691653)) (node (lf 127008828350631) (lf 693635708220506120) (lf 127008828350631) (lf 127008828350631)) (node (lf 3178857) (lf 972858890352525332) (lf 3178857) (lf 3178857)))) (node (node (node (lf 1409359877) (lf 94567328858156) (lf 101166881308704) (lf 1409359877)) (node (lf 783720904639398026) (lf 9150485875051465343020) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1695823) (lf 138003608223752) (lf 1695823) (lf 1695823)) (node (lf 958549) (lf 999892582073188360) (lf 958549) (lf 958549))) (node (node (lf 1187857) (lf 116557561544788) (lf 999900283486847014) (lf 1187857)) (node (lf 3959873587) (lf 136353669906516) (lf 3959873587) (lf 3959873587)) (node (lf 53332287332425) (lf 1130514567479771162) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 828744804203675660) (lf 3178765) (lf 3178765))) (node (node (lf 1269787) (lf 900805693153017884) (lf 972885277557784644) (lf 1269787)) (node (lf 4362592311) (lf 8486367067296275890234) (lf 4362592311) (lf 4362592311)) (node (lf 53332287299617) (lf 138001998348358) (lf 53332287299617) (lf 53332287299617)) (node (lf 3547567) (lf 855765297221861396) (lf 3547567) (lf 3547567))) (node (node (lf 1335331) (lf 105559156588584) (lf 1335331) (lf 1335331)) (node (lf 47834058006599) (lf 1035944469373567060) (lf 47834058006599) (lf 47834058006599)) (node (lf 57731273269289) (lf 82465519747080) (lf 57731273269289) (lf 57731273269289)) (node (lf 3375481) (lf 6493992586751244533782) (lf 3375481) (lf 3375481)))) (node (node (node (lf 581639) (lf 15033491552) (lf 108857020432416) (lf 581639)) (node (lf 97318390292621) (lf 8486529189186280128556) (lf 97318390292621) (lf 97318390292621)) (node (lf 16040845519) (lf 137998105182220) (lf 16040845519) (lf 16040845519)) (node (lf 16712130743) (lf 12348882952) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812127763) (lf 1035951068658057312) (lf 855785095679164458) (lf 1812127763)) (node (lf 105015777091751) (lf 126459138850916) (lf 105015777091751) (lf 105015777091751)) (node (lf 136354476007636) (lf 7852392480) (lf 136354476007636) (lf 136354476007636)) (node (lf 3162395) (lf 891789696731185164) (lf 3162395) (lf 3162395))) (node (node (lf 837756402579759242) (lf 1035913683048022044) (lf 1071965570348154950) (lf 837756402579759242)) (node (lf 860289795624386718) (lf 102261695660090) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15369789603) (lf 134703328395332) (lf 15369789603) (lf 15369789603)) (node (lf 3391829) (lf 7010510426915794632724) (lf 3391829) (lf 3391829))) (node (node (lf 88255274378863047984037892) (lf 1026937269984591912) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933166964805) (lf 7114276950) (lf 48933166964805) (lf 48933166964805)) (node (lf 7315742821) (lf 747682203089190920) (lf 7315742821) (lf 7315742821)) (node (lf 3359103) (lf 1071957876451164182) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1155085) (lf 100064618528822) (lf 747687705076613156) (lf 1155085)) (node (lf 4228259887) (lf 109963645616186) (lf 4228259887) (lf 4228259887)) (node (lf 102762974726248130400518164) (lf 1130514567077117972) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2056429) (lf 999907975236206600) (lf 2056429) (lf 2056429))) (node (node (lf 117108525670533) (lf 1035913683047612444) (lf 972881985465417790) (lf 117108525670533)) (node (lf 9076653868811560468630) (lf 864791190053584950) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510321755) (lf 1103500666968145956) (lf 6510321755) (lf 6510321755)) (node (lf 3309863) (lf 7969885229540465754124) (lf 3309863) (lf 3309863))) (node (node (lf 103914386137229) (lf 94565113888808) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 1008911876090445888) (lf 5033746499) (lf 5033746499)) (node (lf 1099008066820260004) (lf 122053643272286) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3375457) (lf 101165002719252) (lf 3375457) (lf 3375457))) (node (node (lf 127005875364007) (lf 125351439925288) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933703852041) (lf 8486529217773582450784) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040911023) (lf 111055640723464) (lf 16040911023) (lf 16040911023)) (node (lf 954848892238331932) (lf 82470352060438) (lf 954848892238331932) (lf 954848892238331932))))) (node (node (node (node (lf 1138823) (lf 9328869416) (lf 101165405372442) (lf 1138823)) (node (lf 32438747504683) (lf 7084387488397454164012) (lf 32438747504683) (lf 32438747504683)) (node (lf 5436432397) (lf 138000118136840) (lf 5436432397) (lf 5436432397)) (node (lf 2023651) (lf 891803990382395400) (lf 2023651) (lf 2023651))) (node (node (lf 1433745) (lf 1035933476740448320) (lf 999889284209819684) (lf 1433745)) (node (lf 91880723694654925561987088) (lf 13422510152) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 103367511432038939215052822) (lf 134700241584150) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3252619) (lf 828743704692031500) (lf 3252619) (lf 3252619))) (node (node (lf 5972877333) (lf 7379535384781250838556) (lf 999917876880851032) (lf 5972877333)) (node (lf 9224218816401005428890) (lf 1008906378532274230) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 105784551419033653416149022) (lf 1130514568553513002) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440955) (lf 828747003763834900) (lf 3440955) (lf 3440955))) (node (node (lf 14966579355) (lf 1026920777309929512) (lf 14966579355) (lf 14966579355)) (node (lf 125908377182403) (lf 1008916274136957000) (lf 125908377182403) (lf 125908377182403)) (node (lf 135805189808295) (lf 765693303332175880) (lf 135805189808295) (lf 135805189808295)) (node (lf 3441003) (lf 828747003898052630) (lf 3441003) (lf 3441003)))) (node (node (node (lf 2483134469) (lf 12214919222) (lf 108863999754272) (lf 2483134469)) (node (lf 1417261) (lf 94564040491052) (lf 1417261) (lf 1417261)) (node (lf 7449747535) (lf 666609718516678668) (lf 7449747535) (lf 7449747535)) (node (lf 2023543) (lf 891809487940616200) (lf 2023543) (lf 2023543))) (node (node (lf 5435957261) (lf 123151745466379) (lf 8191210143922015158310) (lf 5435957261)) (node (lf 12550824099) (lf 15435874390) (lf 12550824099) (lf 12550824099)) (node (lf 5973385289) (lf 137999044902938) (lf 5973385289) (lf 5973385289)) (node (lf 3293453) (lf 6272586616372495335436) (lf 3293453) (lf 3293453))) (node (node (lf 50031738740763) (lf 8486403079600620503068) (lf 972885278631592004) (lf 50031738740763)) (node (lf 106115691405495) (lf 8265042167208377647162) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025212121) (lf 138003206307928) (lf 123710025212121) (lf 123710025212121)) (node (lf 3260743) (lf 972858889278324756) (lf 3260743) (lf 3260743))) (node (node (lf 11208532131) (lf 1116998268757737512) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 1026937269984641108) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66527500509225) (lf 792716001010696200) (lf 66527500509225) (lf 66527500509225)) (node (lf 3473785) (lf 7969741119849947774998) (lf 3473785) (lf 3473785)))) (node (node (node (lf 2751602697) (lf 15436144742) (lf 118753162035232) (lf 2751602697)) (node (lf 103915728511141) (lf 1116987273641803820) (lf 103915728511141) (lf 103915728511141)) (node (lf 12396644407632502259728) (lf 1130534357749841932) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1693419988264583272) (lf 104458973855752) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10403094675) (lf 126453166194790) (lf 855777393057972266) (lf 10403094675)) (node (lf 135802102669479) (lf 136354877866086) (lf 135802102669479) (lf 135802102669479)) (node (lf 52233044189259) (lf 138003608223776) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293467) (lf 828752500785184780) (lf 3293467) (lf 3293467))) (node (node (lf 18143888236565) (lf 8486511165991677591580) (lf 999917870841004112) (lf 18143888236565)) (node (lf 175926223028256) (lf 900825484362317888) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 138001997496390) (lf 1876069) (lf 1876069)) (node (lf 3539285) (lf 8781397857995132813332) (lf 3539285) (lf 3539285))) (node (node (lf 125355869642914) (lf 123151745466408) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874311) (lf 1117015860944044118) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693613) (lf 882790193923571720) (lf 7315693613) (lf 7315693613)) (node (lf 3473791) (lf 7305793441184017317910) (lf 3473791) (lf 3473791)))) (node (node (node (lf 80999653353768227677749252) (lf 1035927978913873974) (lf 7010555471708161441828) (lf 80999653353768227677749252)) (node (lf 7449468971) (lf 123157785346106) (lf 7449468971) (lf 7449468971)) (node (lf 117112149942421) (lf 1130534358286712852) (lf 117112149942421) (lf 117112149942421)) (node (lf 2007261) (lf 999910174259494920) (lf 2007261) (lf 2007261))) (node (node (lf 116558232961156) (lf 100066027552796) (lf 891820490707484740) (lf 116558232961156)) (node (lf 16644513974) (lf 864791191127326774) (lf 16644513974) (lf 16644513974)) (node (lf 6510321749) (lf 1130496976098770982) (lf 6510321749) (lf 6510321749)) (node (lf 3457321) (lf 972854492306014220) (lf 3457321) (lf 3457321))) (node (node (lf 990895282651873420) (lf 12885426216) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 13624713411) (lf 1116998268757950528) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 138004682096744) (lf 1892455) (lf 1892455)) (node (lf 3514795) (lf 7453367392674450538516) (lf 3514795) (lf 3514795))) (node (node (lf 1035927981531652230) (lf 136347495776296) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119310502125765) (lf 16845283336) (lf 119310502125765) (lf 119310502125765)) (node (lf 15973843120) (lf 6979584008) (lf 15973843120) (lf 15973843120)) (node (lf 1035913685531148316) (lf 999881587628425238) (lf 1035913685531148316) (lf 1035913685531148316)))))) (node (node (node (node (node (lf 286725) (lf 1138728) (lf 101165404782618) (lf 286725)) (node (lf 26940786663433) (lf 116559775957036) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663051) (lf 16845283408) (lf 1663051) (lf 1663051)) (node (lf 974947) (lf 855774093314916360) (lf 974947) (lf 974947))) (node (node (lf 702640716170477700) (lf 102263910252602) (lf 855785095276511268) (lf 702640716170477700)) (node (lf 11879702695) (lf 109964048269376) (lf 11879702695) (lf 11879702695)) (node (lf 9003002018649834406084) (lf 1130494776001740822) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1126034063100707004) (lf 999917870841004040) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 3691241495) (lf 10469687324) (lf 107764488405060) (lf 3691241495)) (node (lf 34638576050203) (lf 8412616117599299239990) (lf 34638576050203) (lf 34638576050203)) (node (lf 761885) (lf 1130507971215212582) (lf 761885) (lf 761885)) (node (lf 3457325) (lf 6272568606372032331796) (lf 3457325) (lf 3457325))) (node (node (lf 2214846487) (lf 15033172008) (lf 2214846487) (lf 2214846487)) (node (lf 15235342531) (lf 1116998268758081600) (lf 15235342531) (lf 15235342531)) (node (lf 61029808136231) (lf 792710503452475400) (lf 61029808136231) (lf 61029808136231)) (node (lf 3457381) (lf 891794097059708948) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1335435) (lf 136348502523944) (lf 747687700647411744) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 8486340038001930223660) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7315480589) (lf 138001460477960) (lf 7315480589) (lf 7315480589)) (node (lf 2056371) (lf 91266444738568) (lf 2056371) (lf 2056371))) (node (node (lf 1302663) (lf 1117002667811340360) (lf 792724800862027814) (lf 1302663)) (node (lf 12953460911) (lf 136352864600136) (lf 12953460911) (lf 12953460911)) (node (lf 5973401685) (lf 1130494776270176282) (lf 5973401685) (lf 5973401685)) (node (lf 3547567) (lf 666609716033650700) (lf 3547567) (lf 3547567))) (node (node (lf 5972959253) (lf 864776896402423836) (lf 7969876249829001691198) (lf 5972959253)) (node (lf 12953559213) (lf 1026920777712959542) (lf 12953559213) (lf 12953559213)) (node (lf 123160269275294) (lf 1130507971886301232) (lf 123160269275294) (lf 123160269275294)) (node (lf 3309887) (lf 7969687075554907602964) (lf 3309887) (lf 3309887))) (node (node (lf 4362346527) (lf 102260621656104) (lf 4362346527) (lf 4362346527)) (node (lf 1026937276696404162) (lf 8486529204579442917448) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1108016365720617126) (lf 891794094777597960) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3482023) (lf 101165136347158) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 13422878792) (lf 104458973855776) (lf 11074183301)) (node (lf 59926403964941) (lf 1008900880974168108) (lf 59926403964941) (lf 59926403964941)) (node (lf 7449731143) (lf 137998104789004) (lf 7449731143) (lf 7449731143)) (node (lf 974951) (lf 104465953177608) (lf 974951) (lf 974951))) (node (node (lf 5436088337) (lf 9060565078) (lf 8781559997477323096102) (lf 5436088337)) (node (lf 34638307581975) (lf 15435874394) (lf 34638307581975) (lf 34638307581975)) (node (lf 8120901705) (lf 138000118136864) (lf 8120901705) (lf 8120901705)) (node (lf 3293455) (lf 7969687071156861091852) (lf 3293455) (lf 3293455))) (node (node (lf 85232590957989897410068490) (lf 8412670146501176623132) (lf 972886377069412422) (lf 85232590957989897410068490)) (node (lf 105015911309487) (lf 102260621885498) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101296856) (lf 1130514569895690302) (lf 15101296856) (lf 15101296856)) (node (lf 3342667) (lf 7305649324896429572116) (lf 3342667) (lf 3342667))) (node (node (lf 12013854883) (lf 1026930672914726952) (lf 12013854883) (lf 12013854883)) (node (lf 927851487757353094) (lf 9150593983432754987092) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 61030076604459) (lf 909809593067159560) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375485) (lf 7969786155846221561878) (lf 3375485) (lf 3375485)))) (node (node (node (lf 221195) (lf 1138794) (lf 130849266532384) (lf 221195)) (node (lf 8707655931444491223180) (lf 12214517814) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14295916739) (lf 137998641659924) (lf 14295916739) (lf 14295916739)) (node (lf 136905708437688) (lf 107757508788232) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14161207443) (lf 837755296490520604) (lf 101166881570864) (lf 14161207443)) (node (lf 135802505322647) (lf 8264979114614571089974) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232909840411) (lf 1130496975964553252) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293473) (lf 855785093665898508) (lf 3293473) (lf 3293473))) (node (node (lf 18143888187405) (lf 11543085096) (lf 1071978764487688286) (lf 18143888187405)) (node (lf 869299194305118384) (lf 9150485886046581620800) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 107598678076773038304280644) (lf 999910175803162698) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359067) (lf 855785094202769428) (lf 3359067) (lf 3359067))) (node (node (lf 1368103) (lf 126450683035688) (lf 1368103) (lf 1368103)) (node (lf 48933703852101) (lf 136347495776342) (lf 48933703852101) (lf 48933703852101)) (node (lf 1957999) (lf 84669374873608) (lf 1957999) (lf 1957999)) (node (lf 10470088732) (lf 891795194960723990) (lf 10470088732) (lf 10470088732))))) (node (node (node (node (lf 548899) (lf 105562176487464) (lf 972862187813208090) (lf 548899)) (node (lf 57727649128485) (lf 125355869110316) (lf 57727649128485) (lf 57727649128485)) (node (lf 58829979639883) (lf 137998641561608) (lf 58829979639883) (lf 58829979639883)) (node (lf 679987) (lf 972867685371379720) (lf 679987) (lf 679987))) (node (node (lf 385035) (lf 1035930178205564986) (lf 101166076461092) (lf 385035)) (node (lf 12819226795) (lf 123158187999296) (lf 12819226795) (lf 12819226795)) (node (lf 9003002018649834291348) (lf 138001058545686) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 210014640652382) (lf 5534689831825006821388) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 819742003734659206) (lf 126454307012636) (lf 108864000032838) (lf 819742003734659206)) (node (lf 105016045559979) (lf 954863182601158710) (lf 105016045559979) (lf 105016045559979)) (node (lf 123160135106716) (lf 1130525563401519142) (lf 123160135106716) (lf 123160135106716)) (node (lf 3260721) (lf 675621313334919188) (lf 3260721) (lf 3260721))) (node (node (lf 4228112411) (lf 16643981352) (lf 4228112411) (lf 4228112411)) (node (lf 5704851525) (lf 8486457146985404858440) (lf 5704851525) (lf 5704851525)) (node (lf 108203214755541699262988326) (lf 76971182751752) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3408231) (lf 972858889278717972) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1597603) (lf 837764098019508268) (lf 972868784883023904) (lf 1597603)) (node (lf 102816082665643) (lf 900814489246040108) (lf 102816082665643) (lf 102816082665643)) (node (lf 12249124504285802479684) (lf 138002265882632) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 9224480056518695862450) (lf 891806189405683720) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1695903) (lf 116557561413716) (lf 909828290939273254) (lf 1695903)) (node (lf 12953460881) (lf 125358553464916) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882121) (lf 1130507970409906202) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227913) (lf 8781316788803793485836) (lf 3227913) (lf 3227913))) (node (node (lf 1261056275651919880) (lf 864776897476165660) (lf 891820485338775620) (lf 1261056275651919880)) (node (lf 1564735) (lf 864793389076840506) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 1130525564072607792) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440961) (lf 765693303332274196) (lf 3440961) (lf 3440961))) (node (node (lf 4362346513) (lf 900825483422728232) (lf 4362346513) (lf 4362346513)) (node (lf 1026937276495052932) (lf 116554273046612) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 57731273498665) (lf 999880487445102600) (lf 57731273498665) (lf 57731273498665)) (node (lf 3473779) (lf 999881586956828694) (lf 3473779) (lf 3473779)))) (node (node (node (lf 73735) (lf 1106006) (lf 999906875724562464) (lf 73735)) (node (lf 11068532857727317475340) (lf 1116987273641672748) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 16040714443) (lf 1130507969470382092) (lf 16040714443) (lf 16040714443)) (node (lf 7986798647) (lf 12348686344) (lf 7986798647) (lf 7986798647))) (node (node (lf 1204243) (lf 123154631229530) (lf 999890383721447462) (lf 1204243)) (node (lf 11437512780695877238806) (lf 126458870415456) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136904298930377) (lf 138001460477984) (lf 136904298930377) (lf 136904298930377)) (node (lf 3424537) (lf 792710503452639244) (lf 3424537) (lf 3424537))) (node (node (lf 102815008776339) (lf 1008892084881113116) (lf 972886378143219782) (lf 102815008776339)) (node (lf 864796144299327646) (lf 1008908577555562554) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 7181492323) (lf 1130534361105285182) (lf 7181492323) (lf 7181492323)) (node (lf 3244369) (lf 738671709728833556) (lf 3244369) (lf 3244369))) (node (node (lf 8338730055520019054755) (lf 116554004594728) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035941177349128326) (lf 123151745499222) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 13355929156955920744490) (lf 82470351585288) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 3473789) (lf 972878684648833046) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1269899) (lf 864791188308672523) (lf 747687703466000420) (lf 1269899)) (node (lf 1433647) (lf 12214681654) (lf 1433647) (lf 1433647)) (node (lf 102762974726248130400632900) (lf 138001058529300) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056379) (lf 909835981346619400) (lf 2056379) (lf 2056379))) (node (node (lf 1220629) (lf 85767947091996) (lf 891817192172601406) (lf 1220629)) (node (lf 9076653869361651925142) (lf 9150422830154240180278) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12765570287955624935450) (lf 1130512369127571492) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3211559) (lf 972878683977744396) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 1008900880973791272) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115490054320) (lf 1008911876090413120) (lf 106115490054320) (lf 106115490054320)) (node (lf 125909316706469) (lf 138003608223824) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490139) (lf 101165002522644) (lf 3490139) (lf 3490139))) (node (node (lf 88859811120685952419553286) (lf 1035951066443415592) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 48933166948361) (lf 1117015860944044122) (lf 48933166948361) (lf 48933166948361)) (node (lf 7449927759) (lf 12348293128) (lf 7449927759) (lf 7449927759)) (node (lf 900805692213133319) (lf 7969903249436533407766) (lf 900805692213133319) (lf 900805692213133319))))) (node (node (node (node (lf 1204357) (lf 116557292929064) (lf 855785094605422618) (lf 1204357)) (node (lf 10920940892388331929608) (lf 7379517379178834346028) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13624688778) (lf 134701180551176) (lf 13624688778) (lf 13624688778)) (node (lf 2007267) (lf 792724797103849480) (lf 2007267) (lf 2007267))) (node (node (lf 1187979) (lf 105562176667712) (lf 8191264186018032074788) (lf 1187979)) (node (lf 16040583343) (lf 136352327729216) (lf 16040583343) (lf 16040583343)) (node (lf 52232641372183) (lf 137998776270870) (lf 52232641372183) (lf 52232641372183)) (node (lf 3187075) (lf 6124985642184786214924) (lf 3187075) (lf 3187075))) (node (node (lf 819742003734659206) (lf 7084369465202851627036) (lf 111063023288394) (lf 819742003734659206)) (node (lf 9224227824150620029098) (lf 954863183674900534) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510338135) (lf 138001058709546) (lf 6510338135) (lf 6510338135)) (node (lf 3522871) (lf 6051225691885624573972) (lf 3522871) (lf 3522871))) (node (node (lf 6375858207) (lf 954863182198259752) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115941660810297348) (lf 1035937872303800392) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 135805726941383) (lf 81366008102920) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342697) (lf 999880488116797460) (lf 3342697) (lf 3342697)))) (node (node (node (lf 2483101701) (lf 1026915282369413164) (lf 972874282441244704) (lf 2483101701)) (node (lf 837765199746654346) (lf 954857685043019820) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 5436465227) (lf 16442523656) (lf 5436465227) (lf 5436465227)) (node (lf 2040053) (lf 93465468026888) (lf 2040053) (lf 2040053))) (node (node (lf 1140957193) (lf 9060434006) (lf 101166210678822) (lf 1140957193)) (node (lf 12550856883) (lf 737366) (lf 12550856883) (lf 12550856883)) (node (lf 66526963769429) (lf 137999044706330) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 7969669056758351577100) (lf 3195149) (lf 3195149))) (node (node (lf 50029859676187) (lf 900805693421453340) (lf 999906875724660804) (lf 50029859676187)) (node (lf 4228341815) (lf 864793390150582330) (lf 4228341815) (lf 4228341815)) (node (lf 12986944728738600517712) (lf 138002266783818) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195205) (lf 891794094777696276) (lf 3195205) (lf 3195205))) (node (node (lf 2617548835) (lf 1008911876090232872) (lf 2617548835) (lf 2617548835)) (node (lf 56630687899719) (lf 116555346788436) (lf 56630687899719) (lf 56630687899719)) (node (lf 66527500738633) (lf 738672804676943880) (lf 66527500738633) (lf 66527500738633)) (node (lf 3408249) (lf 7969732112650693017622) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1237127) (lf 15033524320) (lf 999907975236206624) (lf 1237127)) (node (lf 130304007577771) (lf 1026915280154820652) (lf 130304007577771) (lf 130304007577771)) (node (lf 1071978770998051014) (lf 999876090942701580) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 882809985133166600) (lf 16577781943) (lf 16577781943))) (node (node (lf 3422773267) (lf 1117015861950873696) (lf 909828291207708714) (lf 3422773267)) (node (lf 105015777091735) (lf 15301689444) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354006204616) (lf 16844980256) (lf 136354006204616) (lf 136354006204616)) (node (lf 3195163) (lf 909804095509102604) (lf 3195163) (lf 3195163))) (node (node (lf 837755303000948874) (lf 85769021243420) (lf 111057654382666) (lf 837755303000948874)) (node (lf 1581121) (lf 8412724206189379584058) (lf 1581121) (lf 1581121)) (node (lf 15504007363) (lf 1130525565414785092) (lf 15504007363) (lf 15504007363)) (node (lf 3424597) (lf 7453232284685629177876) (lf 3424597) (lf 3424597))) (node (node (lf 125905692565667) (lf 1035944469373550632) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729259987013) (lf 136347495645270) (lf 57729259987013) (lf 57729259987013)) (node (lf 893035) (lf 765696601867108360) (lf 893035) (lf 893035)) (node (lf 3383707) (lf 7305766419586253045782) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1946296333) (lf 100064886964278) (lf 6494019616045590200356) (lf 1946296333)) (node (lf 7449485359) (lf 116560715481146) (lf 7449485359) (lf 7449485359)) (node (lf 121510599237843) (lf 1130525562193559572) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056413) (lf 108858631045128) (lf 2056413) (lf 2056413))) (node (node (lf 85771907383428) (lf 85769020833820) (lf 999903583229689918) (lf 85771907383428)) (node (lf 136902151184567) (lf 8265006136212335362102) (lf 136902151184567) (lf 136902151184567)) (node (lf 6241869909) (lf 1130525563267301412) (lf 6241869909) (lf 6241869909)) (node (lf 3326247) (lf 891789699013197836) (lf 3326247) (lf 3326247))) (node (node (lf 846763051944411276) (lf 1116987273641295912) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 5570650179) (lf 1026926274868363328) (lf 5570650179) (lf 5570650179)) (node (lf 1099004218327990436) (lf 134705073422430) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408225) (lf 7305766418486741418004) (lf 3408225) (lf 3408225))) (node (node (lf 819750800901554310) (lf 1117018059967332392) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729796874249) (lf 1035953265735155812) (lf 57729796874249) (lf 57729796874249)) (node (lf 131407076245678) (lf 5368971272) (lf 131407076245678) (lf 131407076245678)) (node (lf 85771235803164) (lf 8191327228716233981974) (lf 85771235803164) (lf 85771235803164))))) (node (node (node (node (lf 1204359) (lf 123154362794024) (lf 8191210137324945391642) (lf 1204359)) (node (lf 58826892337187) (lf 7379535393577343860780) (lf 58826892337187) (lf 58826892337187)) (node (lf 6241738821) (lf 138000520839176) (lf 6241738821) (lf 6241738821)) (node (lf 2023635) (lf 909818389160312840) (lf 2023635) (lf 2023635))) (node (node (lf 1695889) (lf 109960223178824) (lf 828755801064947750) (lf 1695889)) (node (lf 11215841098488869093392) (lf 123158724870216) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1777753) (lf 137998776467478) (lf 1777753) (lf 1777753)) (node (lf 3318163) (lf 7010429357724455305228) (lf 3318163) (lf 3318163))) (node (node (lf 2214780937) (lf 9150422815860589019164) (lf 118759604682840) (lf 2214780937)) (node (lf 9224227823600260169882) (lf 1026920777310191670) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15034212558) (lf 138000118448170) (lf 15034212558) (lf 15034212558)) (node (lf 3473723) (lf 7010456383720266088468) (lf 3473723) (lf 3473723))) (node (node (lf 12819095703) (lf 1035927976698888232) (lf 12819095703) (lf 12819095703)) (node (lf 125908377215173) (lf 1035937872303833160) (lf 125908377215173) (lf 125908377215173)) (node (lf 1108016365720846534) (lf 792714901499052040) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3457387) (lf 7010456384819777716246) (lf 3457387) (lf 3457387)))) (node (node (node (lf 2483200005) (lf 12214951990) (lf 12348686368) (lf 2483200005)) (node (lf 26941055131685) (lf 1026915279752052780) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302214727) (lf 1103463281961631756) (lf 5302214727) (lf 5302214727)) (node (lf 991351) (lf 96762392346632) (lf 991351) (lf 991351))) (node (node (lf 2214731785) (lf 123154631229526) (lf 855775195645329446) (lf 2214731785)) (node (lf 12550824083) (lf 868438) (lf 12550824083) (lf 12550824083)) (node (lf 8120901717) (lf 1130534358689366042) (lf 8120901717) (lf 8120901717)) (node (lf 3162383) (lf 828747003226963980) (lf 3162383) (lf 3162383))) (node (node (lf 50031738707987) (lf 9150485866255372320796) (lf 8781623064364780814404) (lf 50031738707987)) (node (lf 106115691405487) (lf 8486403096093294919738) (lf 106115691405487) (lf 106115691405487)) (node (lf 123709958095064) (lf 138003608961118) (lf 123709958095064) (lf 123709958095064)) (node (lf 3342663) (lf 999880487445200916) (lf 3342663) (lf 3342663))) (node (node (lf 11476967587) (lf 954873077803057192) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821735768159698950) (lf 116555346821204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757368004680) (lf 101165136265224) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3506553) (lf 8191102048734865047574) (lf 3506553) (lf 3506553)))) (node (node (node (lf 4899282953) (lf 15435874315) (lf 6979977248) (lf 4899282953)) (node (lf 97318390243469) (lf 102266795671606) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728595) (lf 1103464382010146836) (lf 1728595) (lf 1728595)) (node (lf 1693419988264583256) (lf 999903577189629960) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 12013707411) (lf 1117019160754192486) (lf 8781505956480817807402) (lf 12013707411)) (node (lf 105015642841255) (lf 16643981418) (lf 105015642841255) (lf 105015642841255)) (node (lf 52233044189211) (lf 16442523680) (lf 52233044189211) (lf 52233044189211)) (node (lf 3522845) (lf 738667311682322444) (lf 3522845) (lf 3522845))) (node (node (lf 18143888236557) (lf 1008892085552283676) (lf 118754235842640) (lf 18143888236557)) (node (lf 175926222913568) (lf 8265042170506912530496) (lf 175926222913568) (lf 175926222913568)) (node (lf 55531981545509) (lf 1130525565549002822) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359063) (lf 7305676346494193844244) (lf 3359063) (lf 3359063))) (node (node (lf 1026915284114751620) (lf 125351037157416) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120453641) (lf 1035953265466703958) (lf 44535120453641) (lf 44535120453641)) (node (lf 892973) (lf 891797393312530440) (lf 892973) (lf 892973)) (node (lf 3506559) (lf 882787995705966614) (lf 3506559) (lf 3506559)))) (node (node (node (lf 86321394720901) (lf 1035927979182309430) (lf 7305703376888051138596) (lf 86321394720901)) (node (lf 4228243495) (lf 125356808634426) (lf 4228243495) (lf 4228243495)) (node (lf 121510599237829) (lf 1130488178931875862) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007229) (lf 111057654333448) (lf 2007229) (lf 2007229))) (node (node (lf 954848892909928580) (lf 102265050841116) (lf 909834889216999492) (lf 954848892909928580)) (node (lf 136352328261814) (lf 9150449851752004452406) (lf 136352328261814) (lf 136352328261814)) (node (lf 794717) (lf 1130500274633703462) (lf 794717) (lf 794717)) (node (lf 3195179) (lf 5682272796012252938260) (lf 3195179) (lf 3195179))) (node (node (lf 8117414155484147122316) (lf 13422362664) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14161584323) (lf 8486511185782886891584) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 666609712007053320) (lf 61029942616135) (lf 61029942616135)) (node (lf 3539297) (lf 882786896194338836) (lf 3539297) (lf 3539297))) (node (node (lf 8486322024707295297670) (lf 100067101294636) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 118760746303684) (lf 137998776573974) (lf 118760746303684) (lf 118760746303684)) (node (lf 15973843120) (lf 747687700647411720) (lf 15973843120) (lf 15973843120)) (node (lf 85771235967004) (lf 738675003700281370) (lf 85771235967004) (lf 85771235967004)))))) (node (node (node (node (node (lf 548869) (lf 100064618266664) (lf 855768595756744730) (lf 548869)) (node (lf 57727649128487) (lf 11543429164) (lf 57727649128487) (lf 57727649128487)) (node (lf 6107553867) (lf 138003608412254) (lf 6107553867) (lf 6107553867)) (node (lf 974931) (lf 891802890870751240) (lf 974931) (lf 974931))) (node (node (lf 774698310208405636) (lf 1008908580441292858) (lf 882806693040783396) (lf 774698310208405636)) (node (lf 12819243183) (lf 116561118134336) (lf 12819243183) (lf 12819243183)) (node (lf 9003002018649834406036) (lf 1130496975025029142) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 7986864223) (lf 118754235842568) (lf 7986864223) (lf 7986864223))) (node (node (lf 5838921751) (lf 10469720092) (lf 108863999836230) (lf 5838921751)) (node (lf 32439015923739) (lf 900819988146356278) (lf 32439015923739) (lf 32439015923739)) (node (lf 15101305045) (lf 1130512369261789222) (lf 15101305045) (lf 15101305045)) (node (lf 3522861) (lf 828744804740546580) (lf 3522861) (lf 3522861))) (node (node (lf 4228128799) (lf 15301640232) (lf 4228128799) (lf 4228128799)) (node (lf 14161633475) (lf 954873077937373256) (lf 14161633475) (lf 14161633475)) (node (lf 65427854647335) (lf 855760899175186440) (lf 65427854647335) (lf 65427854647335)) (node (lf 3506533) (lf 909808493958610964) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1597579) (lf 136348770959400) (lf 972867685371379744) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 837764095804915756) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7315529797) (lf 134703328296968) (lf 7315529797) (lf 7315529797)) (node (lf 1859795) (lf 1071947978161569800) (lf 1859795) (lf 1859795))) (node (node (lf 1433735) (lf 1117002668079775816) (lf 855785095410728998) (lf 1433735)) (node (lf 106114751766673) (lf 14227783764) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332287348809) (lf 1130496975293464602) (lf 53332287348809) (lf 53332287348809)) (node (lf 3383707) (lf 7969660049559096819724) (lf 3383707) (lf 3383707))) (node (node (lf 5972860937) (lf 8265006121918684200988) (lf 999903577860980798) (lf 5972860937)) (node (lf 12953559197) (lf 1035927976967716918) (lf 12953559197) (lf 12953559197)) (node (lf 14966964382) (lf 1130512369932877872) (lf 14966964382) (lf 14966964382)) (node (lf 3350935) (lf 693635713455046676) (lf 3350935) (lf 3350935))) (node (node (lf 4362346525) (lf 1026922976333217832) (lf 4362346525) (lf 4362346525)) (node (lf 954873085387358340) (lf 9150611991234194735176) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 9076870067985174806694) (lf 909808493555515400) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359091) (lf 891795194289324054) (lf 3359091) (lf 3359091)))) (node (node (node (lf 13221666949) (lf 13422911560) (lf 104460584468512) (lf 13221666949)) (node (lf 26941055082509) (lf 1026915279752085548) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449862223) (lf 1130494775330652172) (lf 7449862223) (lf 7449862223)) (node (lf 974935) (lf 107764488110088) (lf 974935) (lf 974935))) (node (node (lf 5436219409) (lf 9329000534) (lf 91266445082662) (lf 5436219409)) (node (lf 65425170161703) (lf 868442) (lf 65425170161703) (lf 65425170161703)) (node (lf 123709622493385) (lf 138000520839200) (lf 123709622493385) (lf 123709622493385)) (node (lf 3326223) (lf 738667307118886924) (lf 3326223) (lf 3326223))) (node (node (lf 87421711769747) (lf 954848890023739420) (lf 999907975236288582) (lf 87421711769747)) (node (lf 105015911309471) (lf 1008908577555529786) (lf 105015911309471) (lf 105015911309471)) (node (lf 1859683) (lf 138001460625470) (lf 1859683) (lf 1859683)) (node (lf 3457357) (lf 7453223277486374420500) (lf 3457357) (lf 3457357))) (node (node (lf 15235080355) (lf 1035937872303685672) (lf 15235080355) (lf 15235080355)) (node (lf 8486430125394151096454) (lf 8486529211176512684116) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 58830516477995) (lf 82468740972552) (lf 58830516477995) (lf 58830516477995)) (node (lf 3391869) (lf 855785094336987158) (lf 3391869) (lf 3391869)))) (node (node (node (lf 352267) (lf 16644104312) (lf 6494001601647080685604) (lf 352267)) (node (lf 8707709976289488486540) (lf 12214550582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14295916691) (lf 1103472078591655956) (lf 14295916691) (lf 14295916691)) (node (lf 1121531563521802424) (lf 972885277557686280) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 12013756563) (lf 864776894657396764) (lf 999900284157935664) (lf 12013756563)) (node (lf 135801968320663) (lf 8412553067204515938358) (lf 135801968320663) (lf 135801968320663)) (node (lf 50033349713947) (lf 1130500274499485732) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178789) (lf 882806691430170636) (lf 3178789) (lf 3178789))) (node (node (lf 51129505521685) (lf 819749693805658152) (lf 51129505521685) (lf 51129505521685)) (node (lf 106115624304824) (lf 954868679890862144) (lf 106115624304824) (lf 106115624304824)) (node (lf 107598678076773038304280612) (lf 1130525565817438282) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391835) (lf 882806691967041556) (lf 3391835) (lf 3391835))) (node (node (lf 56628540153895) (lf 7114276904) (lf 56628540153895) (lf 56628540153895)) (node (lf 57729796874309) (lf 1026943867054456922) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449960551) (lf 90162369658888) (lf 7449960551) (lf 7449960551)) (node (lf 10470121500) (lf 7969885235038023893014) (lf 10470121500) (lf 10470121500))))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562444922920) (lf 6493992588950267789338) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 126455380754476) (lf 57727112224777) (lf 57727112224777)) (node (lf 58829979607107) (lf 137998775795720) (lf 58829979607107) (lf 58829979607107)) (node (lf 13651122103079349665842) (lf 999889283538255880) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 385031) (lf 102263910383674) (lf 882795692287361060) (lf 385031)) (node (lf 16040452267) (lf 125357211287616) (lf 16040452267) (lf 16040452267)) (node (lf 52232775720983) (lf 1130507970141470742) (lf 52232775720983) (lf 52232775720983)) (node (lf 210014640652350) (lf 5682263784414951669772) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 86871553228934) (lf 10469851164) (lf 1071965575314260038) (lf 86871553228934)) (node (lf 105015911276715) (lf 8265096208204882935862) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 137999850209318) (lf 1826911) (lf 1826911)) (node (lf 3309873) (lf 7969669061156398088212) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 837769590141796392) (lf 6375596059) (lf 6375596059)) (node (lf 6778593349) (lf 9150539933640156676168) (lf 6778593349) (lf 6778593349)) (node (lf 131407143526599) (lf 999876089398525960) (lf 131407143526599) (lf 131407143526599)) (node (lf 3424615) (lf 999880487445594132) (lf 3424615) (lf 3424615)))) (node (node (node (lf 7158066364012550996100) (lf 954857688331354156) (lf 999890383049900064) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 8486403088396713525292) (lf 102815948431523) (lf 102815948431523)) (node (lf 12249124504285399777292) (lf 16844980232) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 991349) (lf 909820588183601160) (lf 991349) (lf 991349))) (node (node (lf 1695919) (lf 1008922874092453972) (lf 101166210482214) (lf 1695919)) (node (lf 864788446912544912) (lf 126458065109076) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5973401673) (lf 1130511268944838682) (lf 5973401673) (lf 5973401673)) (node (lf 3293449) (lf 5682272791614206427148) (lf 3293449) (lf 3293449))) (node (node (lf 1261056276323024904) (lf 9150449837458353291292) (lf 909834882237677636) (lf 1261056276323024904)) (node (lf 35738356244535) (lf 8265006138411358617658) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018337) (lf 138000521297968) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506497) (lf 792714901499150356) (lf 3506497) (lf 3506497))) (node (node (lf 6510092321) (lf 954868679756480552) (lf 6510092321) (lf 6510092321)) (node (lf 1026937276696404100) (lf 1008922871206690900) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 66527500755017) (lf 81370839941128) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506547) (lf 82470351667222) (lf 3506547) (lf 3506547)))) (node (node (node (lf 188423) (lf 1138774) (lf 107759119400992) (lf 188423)) (node (lf 11068532859376786243596) (lf 8412724198492798189612) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 14966972615) (lf 1130512367516958732) (lf 14966972615) (lf 14966972615)) (node (lf 7986667575) (lf 118759604551688) (lf 7986667575) (lf 7986667575))) (node (node (lf 1543675923) (lf 9329000538) (lf 8781650069469870669862) (lf 1543675923)) (node (lf 101717107957927) (lf 15033253984) (lf 101717107957927) (lf 101717107957927)) (node (lf 1117015867454554312) (lf 138001997414432) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3490073) (lf 101164465258508) (lf 3490073) (lf 3490073))) (node (node (lf 6862900449933387776138) (lf 1116978477548617756) (lf 999907975907491910) (lf 6862900449933387776138)) (node (lf 864796144299262110) (lf 1026922976333479994) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15504023779) (lf 1130512371275055172) (lf 15504023779) (lf 15504023779)) (node (lf 3342673) (lf 6272640663966070390804) (lf 3342673) (lf 3342673))) (node (node (lf 1351717) (lf 116554273030184) (lf 1351717) (lf 1351717)) (node (lf 1646665) (lf 125351037190230) (lf 1646665) (lf 1646665)) (node (lf 13355938164155175485482) (lf 1071939182068416520) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3506557) (lf 999900282413105174) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1400971) (lf 900819990092513334) (lf 7969741127546529169444) (lf 1400971)) (node (lf 3288719403) (lf 136351656640566) (lf 3288719403) (lf 3288719403)) (node (lf 102762974726248130400632852) (lf 1130507970007253012) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 893021) (lf 108857020432392) (lf 893021) (lf 893021))) (node (node (lf 5704491029) (lf 1008892084880736284) (lf 909831590682116158) (lf 5704491029)) (node (lf 9076626847213796245654) (lf 7379562420672666271798) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 12765561280206010400794) (lf 1130514568150859812) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3227943) (lf 999900281742016524) (lf 3227943) (lf 3227943))) (node (node (lf 103914386186389) (lf 1026915279751708712) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 1026926274868330560) (lf 1597507) (lf 1597507)) (node (lf 130307497435301) (lf 16845176912) (lf 130307497435301) (lf 130307497435301)) (node (lf 3211615) (lf 972878684514615316) (lf 3211615) (lf 3211615))) (node (node (lf 88859811120685952352403462) (lf 1117015860944044072) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729259970569) (lf 126450951569498) (lf 57729259970569) (lf 57729259970569)) (node (lf 13503516619794991923246) (lf 104457765650440) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 900805696441352220) (lf 8191264178321450680342) (lf 900805696441352220) (lf 900805696441352220))))) (node (node (node (node (lf 1335429) (lf 9060401192) (lf 882806692369694746) (lf 1335429)) (node (lf 10920940892388331913224) (lf 7822239236948668891180) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 113263322349706) (lf 137999715434504) (lf 113263322349706) (lf 113263322349706)) (node (lf 2007219) (lf 101166210138120) (lf 2007219) (lf 2007219))) (node (node (lf 1187975) (lf 105562445103168) (lf 90166933454884) (lf 1187975)) (node (lf 1450033) (lf 116561655005256) (lf 1450033) (lf 1450033)) (node (lf 103367511432038939215151174) (lf 1130522263792844822) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3195139) (lf 6272559594774731063308) (lf 3195139) (lf 3195139))) (node (node (lf 2214780949) (lf 7379517370382741323804) (lf 118759604551760) (lf 2214780949)) (node (lf 9224227824150620029082) (lf 9150539923744552026166) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6376087639) (lf 1130507971483648042) (lf 6376087639) (lf 6376087639)) (node (lf 3359035) (lf 6125012668180596998164) (lf 3359035) (lf 3359035))) (node (node (lf 10671579287) (lf 100061598367784) (lf 10671579287) (lf 10671579287)) (node (lf 117111478853827) (lf 109958277021768) (lf 117111478853827) (lf 117111478853827)) (node (lf 135805726941351) (lf 738671705165299720) (lf 135805726941351) (lf 135805726941351)) (node (lf 3359083) (lf 693636808134836246) (lf 3359083) (lf 3359083)))) (node (node (node (lf 4630585349) (lf 1035922481624170540) (lf 104465953177632) (lf 4630585349)) (node (lf 837764100167843978) (lf 8412670155297269645356) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 5436465223) (lf 16845176840) (lf 5436465223) (lf 5436465223)) (node (lf 2007269) (lf 101166881308680) (lf 2007269) (lf 2007269))) (node (node (lf 2214731789) (lf 9328869462) (lf 1071957877524906022) (lf 2214731789)) (node (lf 12282388643) (lf 15033172054) (lf 12282388643) (lf 12282388643)) (node (lf 6510288981) (lf 1130525562596212762) (lf 6510288981) (lf 6510288981)) (node (lf 3244301) (lf 6051225687487578062860) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 8265042150715703230492) (lf 107759119499332) (lf 50031738724379)) (node (lf 4228341807) (lf 9150449853951027707962) (lf 4228341807) (lf 4228341807)) (node (lf 12986944728738600517664) (lf 16443179088) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3211591) (lf 909808493555613716) (lf 3211591) (lf 3211591))) (node (node (lf 2885984291) (lf 1026926274868150312) (lf 2885984291) (lf 2885984291)) (node (lf 98530627489893313900199942) (lf 1117009263874195540) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738601) (lf 747680004065902600) (lf 66527500738601) (lf 66527500738601)) (node (lf 3424633) (lf 828753600967917590) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1368199) (lf 15301927012) (lf 108858631045152) (lf 1368199)) (node (lf 95119232770189) (lf 9150611975841031946284) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436465225) (lf 1130525561656688652) (lf 5436465225) (lf 5436465225)) (node (lf 2039929) (lf 891817184522125320) (lf 2039929) (lf 2039929))) (node (node (lf 5570256915) (lf 1117015862219309152) (lf 999900283755282474) (lf 5570256915)) (node (lf 135802505339063) (lf 136354743648356) (lf 135802505339063) (lf 135802505339063)) (node (lf 136354476007624) (lf 138003205521440) (lf 136354476007624) (lf 136354476007624)) (node (lf 3244315) (lf 972854491231813644) (lf 3244315) (lf 3244315))) (node (node (lf 837756402512576650) (lf 1116978477548650524) (lf 972888577166475338) (lf 837756402512576650)) (node (lf 35738356162593) (lf 9150593969139103825978) (lf 35738356162593) (lf 35738356162593)) (node (lf 15504007331) (lf 134703328591940) (lf 15504007331) (lf 15504007331)) (node (lf 3473749) (lf 8191102047635353419796) (lf 3473749) (lf 3473749))) (node (node (lf 125905692565637) (lf 116555346772008) (lf 125905692565637) (lf 125905692565637)) (node (lf 40136939708425) (lf 1026943867054456918) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742765) (lf 101165404733448) (lf 7315742765) (lf 7315742765)) (node (lf 3408255) (lf 8191210135125922136086) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1946263557) (lf 100064886997046) (lf 828755800930730020) (lf 1946263557)) (node (lf 3154468903) (lf 12482953274) (lf 3154468903) (lf 3154468903)) (node (lf 119311307530437) (lf 134700107366420) (lf 119311307530437) (lf 119311307530437)) (node (lf 2056381) (lf 1071965570347876360) (lf 2056381) (lf 2056381))) (node (node (lf 954848892909928580) (lf 1116978477548240924) (lf 104465953521726) (lf 954848892909928580)) (node (lf 12886417590) (lf 8412580088802280210486) (lf 12886417590) (lf 12886417590)) (node (lf 761947) (lf 137999715991588) (lf 761947) (lf 761947)) (node (lf 3408169) (lf 8191264172823892541452) (lf 3408169) (lf 3408169))) (node (node (lf 990878240020267148) (lf 12214255656) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 6644392003) (lf 1035933474257322048) (lf 6644392003) (lf 6644392003)) (node (lf 9003074083391570215076) (lf 138003608305758) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440993) (lf 7453340371076686266388) (lf 3440993) (lf 3440993))) (node (node (lf 1035923583015338118) (lf 126450951569448) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745161) (lf 9150621013826612281444) (lf 57730333745161) (lf 57730333745161)) (node (lf 16040960177) (lf 118753161641992) (lf 16040960177) (lf 16040960177)) (node (lf 85771235835932) (lf 972859989864153110) (lf 85771235835932) (lf 85771235835932))))) (node (node (node (node (lf 1335431) (lf 123154631229480) (lf 882790194729222170) (lf 1335431)) (node (lf 58827831877675) (lf 837764094462738476) (lf 58827831877675) (lf 58827831877675)) (node (lf 7315480645) (lf 16443179016) (lf 7315480645) (lf 7315480645)) (node (lf 2023603) (lf 91264834125832) (lf 2023603) (lf 2023603))) (node (node (lf 1302667) (lf 109960491647048) (lf 828759099599880230) (lf 1302667)) (node (lf 11215908654132681342992) (lf 125357748158536) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 53332287348821) (lf 1130534358420930582) (lf 53332287348821) (lf 53332287348821)) (node (lf 3350935) (lf 7231790286609372577804) (lf 3350935) (lf 3350935))) (node (node (lf 5972959255) (lf 7379562406379015110684) (lf 122058139566174) (lf 5972959255)) (node (lf 12953559227) (lf 1116992771199778870) (lf 12953559227) (lf 12953559227)) (node (lf 123160269275294) (lf 1130525563669954602) (lf 123160269275294) (lf 123160269275294)) (node (lf 3522875) (lf 7305604288900155785236) (lf 3522875) (lf 3522875))) (node (node (lf 14966579351) (lf 864793387331960872) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 8412724213885960978504) (lf 117111478853765) (lf 117111478853765)) (node (lf 1108016365720846502) (lf 101165002031112) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3285391) (lf 8191048005539336503318) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 12483387450) (lf 118759604551712) (lf 10000375941)) (node (lf 26941055131661) (lf 1035922479141011500) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989323) (lf 1130484879725854732) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 972874282441244680) (lf 8121147495) (lf 8121147495))) (node (node (lf 3288473609) (lf 125353654517846) (lf 7453376409769309945894) (lf 3288473609)) (node (lf 837769598262853778) (lf 16643981398) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526963769417) (lf 134701180551200) (lf 66526963769417) (lf 66526963769417)) (node (lf 3211535) (lf 7010456379322219577356) (lf 3211535) (lf 3211535))) (node (node (lf 85231410240267290920763402) (lf 954848888681562140) (lf 999906876395864132) (lf 85231410240267290920763402)) (node (lf 106115691405471) (lf 900822187169611834) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709958095064) (lf 16443179112) (lf 123709958095064) (lf 123709958095064)) (node (lf 3408201) (lf 81370840039444) (lf 3408201) (lf 3408201))) (node (node (lf 12013838499) (lf 109956934729768) (lf 12013838499) (lf 12013838499)) (node (lf 113812943986883) (lf 1117009263874228308) (lf 113812943986883) (lf 113812943986883)) (node (lf 13282196222757233557544) (lf 855766396733407240) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3539321) (lf 747680008495218710) (lf 3539321) (lf 3539321)))) (node (node (node (lf 79791760605864921497911300) (lf 15436177510) (lf 999917870841004064) (lf 79791760605864921497911300)) (node (lf 130304007577741) (lf 105565330604086) (lf 130304007577741) (lf 130304007577741)) (node (lf 5839167571) (lf 1130485979774369812) (lf 5839167571) (lf 5839167571)) (node (lf 1693419988130267224) (lf 1071961172301299720) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 14161191059) (lf 136348770959466) (lf 891806191687614506) (lf 14161191059)) (node (lf 105015642841239) (lf 7379535399074901999670) (lf 105015642841239) (lf 105015642841239)) (node (lf 51133398212635) (lf 16845176864) (lf 51133398212635) (lf 51133398212635)) (node (lf 3178785) (lf 828753600296828940) (lf 3178785) (lf 3178785))) (node (node (lf 51129505521691) (lf 9150593952646429409308) (lf 122052770775120) (lf 51129505521691)) (node (lf 106115691421873) (lf 8412616123096857378880) (lf 106115691421873) (lf 106115691421873)) (node (lf 59930430971973) (lf 138001997692998) (lf 59930430971973) (lf 59930430971973)) (node (lf 3408215) (lf 7453250299084138692628) (lf 3408215) (lf 3408215))) (node (node (lf 125355399856260) (lf 126450683002920) (lf 125355399856260) (lf 125355399856260)) (node (lf 57730333745223) (lf 125351439925334) (lf 57730333745223) (lf 57730333745223)) (node (lf 1941733) (lf 909811792090447880) (lf 1941733) (lf 1941733)) (node (lf 3539327) (lf 7969876227838769135638) (lf 3539327) (lf 3539327)))) (node (node (node (lf 95118293082253) (lf 100064887128118) (lf 7453277329477995986980) (lf 95118293082253)) (node (lf 7449468967) (lf 126456320278586) (lf 7449468967) (lf 7449468967)) (node (lf 121510599237781) (lf 137998775877654) (lf 121510599237781) (lf 121510599237781)) (node (lf 1941725) (lf 118753162035208) (lf 1941725) (lf 1941725))) (node (node (lf 116558702747780) (lf 105563585773596) (lf 107764488208452) (lf 116558702747780)) (node (lf 16644571321) (lf 900819986804178998) (lf 16644571321) (lf 16644571321)) (node (lf 6510321693) (lf 101166210785318) (lf 6510321693) (lf 6510321693)) (node (lf 3244331) (lf 675621310113693716) (lf 3244331) (lf 3244331))) (node (node (lf 990895282651824268) (lf 14227767336) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 15235326147) (lf 9150593972437638709312) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 675616911396012040) (lf 61029942616103) (lf 61029942616103)) (node (lf 3375461) (lf 891794095449096212) (lf 3375461) (lf 3375461))) (node (node (lf 26940786663461) (lf 102266124582956) (lf 26940786663461) (lf 26940786663461)) (node (lf 13490503876) (lf 138001460928574) (lf 13490503876) (lf 13490503876)) (node (lf 1949872) (lf 765702099425329160) (lf 1949872) (lf 1949872)) (node (lf 1116978477548142599) (lf 747682203089240090) (lf 1116978477548142599) (lf 1116978477548142599)))))))
set_option maxRecDepth 524288 in
private def p36126 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30c296bc05501b2044296ac6750a8119763178461097a13d432e46a38d461d62911c28524454b4e8e58536a55f4abc968c66d15014b3e336836106954abe9578a6ca59b18f432d52cb80da19b40ab81530cee19d4014801501b6076412e817ea5931f5c3b3c7c90ecd4abe96491fd255e1f5a964cac70a2e2af2957c7c90e324aba963c5e50bf51ede3dc87b6a58b1b1404952c3995a48d464752c198fa4a6c62f52bfa46a32aa95ec7630ef61f723a9c7c90ea54aee20b8d44a57308e468b4b3586aa19b495d92b8945719b459a4a278cda289c1988a2a966b2cd495dc33506622bea95cc33315d54ade32385150d214ad66a284411a994ace0cc8352a46b065c91a52b180da19b406d816d02a94abe159833506154ab608e811918c91f4e3ea87d32411293665385c5196514862908c109487290c52652ab86e6003a94cc443087e4a62954c66d033a0b541a9529b81b64922916c099013e48b2948c6730c0148f602a819d24791bc69488c7d030631fa2f6c0510d861bc404985ed03dd1a6e68d91bd1a311a56028827501261b0434d86ef0d7a1a54384929aa46701bc146866d046a08e411d81b324654a6e336929b246d4a9e049870f246d4a963d886eea54702fc05c8c08a543067416a929e8d5b1ec4356529f80aa044a94ecc2d237a30aa94dc2c106960d5415052999a1246f468346c9809e024c36481088e2f1f5438b5297815a0d4a94ac07108254a4e0358086a52306140c58ca08d6b1f0c35a5231a4620a728c5cca5196616148de8cb08f4f183c338918b0f4d4a3e3538690a51b18bc353920881070104041528b8dda4a263e186fc8e1f1c3c377528780a249d2942c6bd0f821aca941c043010d4a0622084451ab11a7e39e80930d3e1b1a93fc6c1012549a604986bd0d821a5434d86a90e7249a402f527d81260ee4360927b8f621ce293cc05100a6341a93bc1b3047149d60dc81eaa4e70dcc24a83bca4e300a411c523580da48d2937d1bd1ab949b665891bd19651b26364870f8f621b0214fc0930d8a0a7c34ec69d0e1d49ae0c5818f193149a600383b8a4cf1714649526580ca019c65352638522015c16981f48db31e7c36c52618ce617f292fc66d038608e292ec66d06c20b4c1a5523384e20144336809324661b041aa869b06961bbc16081e8a4b701ac04252598f821baa92bc7c30da9495633b86730cda099c135806f051a494e0de8238a4a31f0c35f522f812648bc36f524f8cda31ee036815298b731ec0ae806b18b549361a9828706d9489e312861900aa015c1779226a497026415752498332484a923c79f0de1491633681e380de078a8cfc071233d490e34e86f2a47f139491f52418fae1e663e48798a47f104c6b5523d85aa043291dc6f301261a7436252358cda48d20f1c28d0469076e0ed801703c548e60369234a46f06e40f4523581c2055a919c29b2463024c384922f8f821af263dc15902b6057463d8c5b245b00fc041522b888610fc914cd61237a35aa913c66d014a029c1a9522580ae0a44911c1bb03e9488624080faa43f45dc32c521d8ce617e290dc05906f20f2290cc019242f00b40ec4a438a2e290a90ac68f0d4f1f4c35387c58f8a19c2909c66d242301b40ab517b889e149a1a6c63d22f50d2e1a680ab06951c56056834e8d4b1a9438a520f838a071c31646638c6a132c331465d88de1d6432e86a38d461ef2906c6390d09482e27f81a90a6d482631e86908d431edc350872d06b1192e32583b5092d481e0578524a40b194c31a82f50ccd480e3bc86a30e5e0d6a900d1f70a6d47fe0e0802ea3fb192434851fb835e0d6a388c7d50e2147e629a91f78ea61f243ba51f58d421cb28f9c62f0cb947c608382ca8f571eac30747558f721d52367c6a30d9d47be02e84af1b9147b61b085fea3d71d443b2c7d50ec947a631a8662a3cf1a8438982caa3cb13ac30787690f721eaa8f1c49723c31d443aec7d50eb9477e336831706320aec11951dd855a0a9405851db805200ac2ac51d98c9e12ac8ebc107093147561938684a3a70a2c11951d18c3618542648662a39f19648e6c53523971edc3dc8776a39318dc2b8867f0909471e31984a108be11b28e2c01500560e9a8e1c047075d47060df81bd236946fe18b91b500de06f41468232a37b01c42248381082d0f7e1ef8e7f07b639c21efd1af1d060f7c73751bb81ea00a40ef4001800a000413881eb23730a748dbc6eb0f821c2218dc66d06420c6a8dac66d063546ce04c809d0a3d46c61928684a35f0fc41ec8e74a35b01641e251ab8e7646a63cf86caa34f028c054802ea34b18c42b591a38ce21e0c3dc87ca838306fc0e0862ca343016422483c4a33f112c20b519d80b2198c32883cca33717e430082892333114c05846698ca219a2335c4cd0cd5465e31a866aa32b1f043a54521985a1394619451d8a4202b428e51938ce20d643e387c90e55464632184c30cb9463e1948684a31b13dc20585d509d219c43b2918b8faa1f128c4c28f0469461e317865b0ace46163da87818f921e028c1c249230319c438287a50f9945fe27b840b09dd45f627984eaa2f7196c8bcc68f22ef1ecc8bac7d50fa545ce3178641096219728b8c0e902a145be31786430cb945b62328467005d45ae159832f061145a60e1828b03f9459e279851108c613a232cc62f0cb1) (ReplayFast.packedGroup 6 0xce439087230f621e7c37785ed03de4b0467046958d2a4cda385c27f009a02fc9a046cb84e202b405585f50af607ac8db82a08d2b04749be8cdb269e4d8c4368ca126f61b2c34a827104ee331c66282a924891a564368ca100ca060405680ab013e01343368ccb06c2331c05f869519c217d42bd82a10e161ec437781eb24ea4d4a9bcc23919891a56663844724661a54662534f823a21b49a7937d26f232829bec1a119994de69b1811d26f24dee1048cdea6f304749a78cdb06aa1b2c666536b878e0f3c02f52478f921ea430746cb81a64d8c08e80ab009a19b41a582c10d963344923827104ee331c6629321188a106c66a5247809a034c3658cd1087e01940c093550de61dc4362935b01251b2e0c080ad0156027c33691bd082e333c01684950472042466286cb04ee491c91b534fa6c60474080886d0c4a186419682c505e64d3c59a936b19424db49ba93778cda263e198898ea6eb08246bb536d84fa4db29b9c1b9060a4dc611d8224a6db01949b68ccf19aa060402680c107ba10dc9b7c0930d7a1f0428e874b0a52116a9b6d1bd081633429b5c32d020221b428781a2965b0ccc9a74af38cda2bcc19a8b2ca6c3011407a533f85520da299ec30506714bd6356870aa57302ac04f866d036606e495c51f5806247d2960c57b0be947d60ae807a9983348c98a8cf898cb4bd465448bb815a027c209486d90da4cfc9b1933f033602b4055809f26324dac45d936118c922ee33a806700d2331434d84950a82347429888ba98cb4c6499f933d267e066491a8181013e0134336935d25820474666936d18ca09e401880db0126055435e81590f821acc03d823b048647d4660536d988a4ac463251f5837647d40ec536ba67e066c9a85369815a02ac21e84411aba35e49b3c5990be94d962e28d66a6c704746615361887e111c221922b0bea16642098d58a6bf0a04691535d817a4d6e0608cd4a6b34c6433985fb0b3234646938ccf1a8609e405f935786ae0a829a1c11d19a14cf608e8cc4a6730f5c1dc52e38af607da4cbc53108b521b60cd8199246a060405680ab009a4ce44cb8c7f191e326405e827d267621b499e80930d821ec437792770402320c98a8c87037207bc2bd85f525c549de055809f0cda48dc0f49277190d21b691a8199132e323c13e8c7f017a4ce4312861903ca0bcc026867706d23224102835710da4d0a9aac0ab013e19b491b81e926a749dc66249978336265c9a8c11d19b54d1e93b8d1e9637111c91549979636265a387c70f03d92c6e99c92350332189430c81e505e6066c33a85170a26150458d4997a68e4ce491a81990c4a18640f282f3132d4d3e336833115c54d3666891bd199d4d1e1049346a697331498a8cc0a69302f466f5347823a337a99cd339267d4d161048d4aa68748d463f8199191e0d5c0cd8c99267606049a0c0930d7a1f0438482a0a67f48d4056809f267e31042098c930836325299fd23518fe4ac40918c5ea67b019c0318c872642310299dc43f0886324c8de8c90a67306641629337823a333299ac4131a894cce69282c51911494e336828725654946007809324a21a5a689c7710e01339e3368ce71a2601bc929533185aa4b3a997c0d926514cb614485f4a64f4c9c65e5315837a4c52995c05502214ca602a819f021d4c9e1828d22a64b06f4133532381b248f239ec7270e794c86035866d04a608d2942d28501254c7e0de81d8a63b1afc04951958126116c8ca86bca6370a242fc531980de4bba98bd2f106b94c56336806f04a208da960c11925814b6614985faa4c706ec9314cd7a5b2335a989c65705f54c46182813ea61f195c17f530d860a0892985c4f308c6144427553078cda4c1a984c05724454c1e0cc9305850e0d3a981c06704494b3631792cca60317c490e415380da19dc33a866d050a0abc04c80c902a6484c06d817ea5b70a641ae51f580da19dc33a866d002a011402092da8df347d437c52ff86620d6297ec28304714bbe33692eea4bf318491a92af0c4a186492f92fd05ea4bfc0cc82f3246a4b6466b8199033602b4055930318fe333466d81190d1631949808ce0a60748d496c8cd70332066c05680ab0246047462f92c319321a2c64f9301a5aa17d42cc84d309ae12041ff52ffa55a318238cc7c90e314ab690980db246a4ab297ecc61246a4abc312861905da4a6c956d2ad18be4b060918c7ea4bf3184957898b246a01b433b86130c4a188430c86730cda4b6466b92fd25fe048c08e8c5f2582497c64452ffa46a4b6466b806d0cee184c31286210c3219cc3368cc718fe0464632929b24bf4ac406d82f302ae0a1404c925f055e09a40dd804503be03ec2408570a5fb0844976ccdf023a3272630d2911822318463e811d19414b8615481d898c34bb463080d9131619dc33a92fd194a0804651804501ea05ec03580c925c14bf695782d919554bee1bc83c4a5f31c043b886baa5ef00c401a8c4325eb328c979c0c904ba0aba041c06b0192097404152f18f6e1cb2976d2ed18214bbe0e1828b04714bb60918ca0a5d72ac4974c0ef121d4b9e294851ca5cb3264971c68b193d4b8612e8086a5bf0a140fa52dd8cb64b4633887b50f921f1a37dc7a50df54abe95792d1066a29b296dc17f02a948be91781b0a5b34b6463f8129181d4b66090811f1825335e64b8cd7023a)) (q (ReplayFast.packedGroup 6 0x19405e86cb081a02b405585f50c4218642d18d6d237a10d46b346cb83da0a849ba440d8302024c36087b10dde02ac04f866d0bd249d49a341ed8d0e02b405581110bea15ec4368181013e013433686cb03da328405e840d0dd608e401681b3082e17a40348cb28dd7499465381b90bd1103621f844324d907b63658687015a02ac08885f50af60604026806503da10349ad85e9087e110c9a6440d8156027c33681b303724de20f6c0650d96103434380ad015604442fa857b0302027c02686210c3219b405e85a3076246f437581b3001206e411c869b087e139404986bf0d821f0c3d886d50dde051419a81ec8dd717a421c86e7887e358a365c40d02220a8443682050402082466f8cbb1a5e02b405585f50cea188430c866d0b4633dc2a08d6f237a4c542988d691a4213942f6c3051699103634380ad015604442fa857b081a067415085ed030201349618ccd2572352403280bd0d964d142f446cb887e110c6a291bd1a851a1e055840d033a0a842f6886d0cee19d4365827d04e209dc9618ccd1a92345c69293211a9605ec62685411a8e082434346cb815610340ce82a110da19dc33a8ca519863414686827904e633ec67e9321262a343c0bd8c4719c61504685820f0d0f057429888ee822310340ce811102bf057c13f82811a09057e688827d1a9904469ae840d033a0a8443681810156027c026866d0222344465e8ce11a9a35e4915806501261af43e086a90dce057c6918239046a06cc0de823b19f2080401a85e900be074c2d58d7a82bf21b465e80650302013491580930d7e1f0c37e86d5015a026404f83050372089411d8c5b247e050a088d35d081a0674150886d022234346a48cb702be347c18286870882111435dd26f1acd1a1e0af8d1f037221b465b8065030202b404f804d01261afc36087c30f621bf439c822b0b8a359c8de84171aba0dbc1bd8585058f4ce46aa415f90da32dc0328181015a02ac052809f009a19b411c802d036606f420b8cf51ace080401a84410bd2024c2bd85850d7a35743e082c682234d74206819d0222057c34386bb0d16341235dc0ab0d961aec102820119cd1b2e0ce868b25711aee2238181009a01940ce85e90b0a1a2c2bd80ad0156029404f866d1a86345c11c802d07991a1e206819d10da1a2c656415f881a0674088844710da0604033815f194a32b46508ca9040a0d5c3854111888e4d744368181015a027c026811124be32943439265194e293404985c5237a105c360918b19620dbc1bd87b1195e1ce499c468790da060405680ab014a027c026866d04724c8498a802d0366310c65180630062080404985e90d7a15ec2c287c119620b1e354936a8223111c9ae840d030202ac052809f009a19b403280930d821ec4377815f058e330c662934b04720804014935505820442163c44726ba060402680650126057c35e87c10d6610340ce868b00ca02ac04f866d1a2e08d4990823b23ea31320afc44726ba0604026806501261afc3e187410dfa1b54206819d015a027c2098065088e060433686bb0d16341495c8bff1a8a13942e28b53044e1044183868702bd0b0e16382c30f4d1aee33686bb19991b162e28b528d77334418285c509ca2d4a206c5ed10da31f41508c99013e02b433680ab081a321c11c802d082e324c2728c85037a320c100867518fe32542a0853113c517a691d81ea881b17b41508c992676321434a886d18fa01940c080ad0156013413b85e9193e17d42bd840d03d61bcc3b886c50126030464a45e98bda321413b82a119324cec34a886d18fa01945fe8181009a19b445d8c9309ca17145a98687060e31fc05e80930d7e1f0c36a86fd0e82089c208815f8bba002c1ba83770f4e057c0a042a18bda067c64282a1081b082464e42a18bda067c64281a1191e31fc312861905e60a8459a8b2d0d2a21b463e806504fa02f40c080ad009a17a437987710d8a024c2069295192517a613e833303d10a862f6819f190a1a544368c7d00ca0684647827d18fe02f4312861905e6060405680ab009a0a840f5857b0bd217d46448c9f0b0a32448de8c930882024c35e86bf0f821f0c35986fd15f6321c18285c5045517a634a886d18fa019463f80bd191e06040268677052e0da451586cb193e17a438546958156027c33681b3037208e464342a1809a17b40cf81a1191e21b463e8c8518fe02f434a827d0dd61f0438486bb05424cca35dc19f0bda31fc05e886d18fa019464281a1191e09f40c0804d0de61dc436280930dde1ec437f86bb015a02ac310861915f6321c0dc8305045617ac64f85f50b4632548de843519252bee436819f18fa019463f80bd0156027c3368235264208ec8fa8c408d2b019413e8181015a02ac04f866d24ee1bcc37787710f621b14390809306720c146438239005a105c6498435192917b60c080ab009a189430c8101023a4d8c9a78695065a09f416282f30bda46dc9a080b526922bec9aa8c450dde4c843d88cc50e424cf29a4c32d020221b40d15341865a040443681a303020b1413e85ed236e013457d93550de61bbc3b887b10d5e1c8419c8305269600d466a805f07ea337a960c441088a4d3257dc2c5236e0cb433b836915e64db457d51b790da32822f6c86d041232ec1048201040a0b1413e8181015a02ac0268065198e4d249a581b9060a) (q (ReplayFast.packedGroup 6 0x2bec34d413d8cda358c68d843900de4bbc11c8687036606f4671413b827604f49a88c98827b1d3c272813b268631d209dc13d027632a46a68d49052a47d69548d3ca36f35b40328435236e347c13b92a6a36f35b421a8065246634b499091958836315a6a6c0650cda0c1468f806f25de0a3c67882391a1a359c0d981bd04fa33d410080351ada013406084350bd2024c2bd86bf0bea1f0c228869725563572654c4e519521d3c692cd45052a4aa469a4ca989ca04ec032866d060a32a48db806f25de0a3c11c81b3037a338c678c66d19db01bc1478239005a113420b4ce3809a35646b18d0919de1144060843904fa08042fa857b0bd132a6182813b15f7110c27280650e9e1a1e026866d1a36358c03792ef051e0304343486d8b4617d23a7c071089a104a343c23907ba34240de827d19de17ae0498201006a102636086ad00bd0b1e9b38d5a822335e424a8c9e81074d74088886d015a02ac1638083196246f49b38cf083db327c6a680d3060a0512041c083058e21b4088931924ca060405680ab009a19b40f681a1033e1034692840915f646f467186870daa1f0c35f809319524ad41828b53023a17ac67046878282050c0698305191d102669281ed0342020c16380ad0cda46543a78687237a4ad41828b530bd610249144687a52a1a1a3a7d1951a4a02ac0568111058e07b40d0840d033e020c948886d263249940c08099009a024c35f87c30daa1bf43a0874f19da46f48fa80d3028a0c1499b51f5991e324c2078ce699db350c1828ceca32b338c0f64d25815602b408881ed26ce2bea0f6c1ed2439316e98c8d148e9f33846a68c5b060a08ec0a28009044907b608882c7245621b498c9265030202b4055804d03da47d43a7819d0e4e1034363c6c7012531d664c84e51925020e1638111015a02ac63a81a1033e10340418afb237a4d9c654811d1a4932a664f844119252bee0cf82c724451036206827904f6350c9b38d4c881b4c6468b8d1926ce2bea041c08318ea067c0d082c710da044498c9265030202b4055804d01261afc3e186d50dfa32a48de936719c6103409f800901a608ac9338c9e881b31d467181a10a1e0c142064ce382224c646718cc49953324468c8d4301a64c42041cc75033e020c91f8ca91a4b4b046704ca9858e02b46548441252a33f608e8c929953101c914408398ea067c0d08111263248fc0418c5f95f64652041cc75033e48fc09b8159058e4a444368111263249940c08099013e013404986bf0f861bf46548ced237a020c6708cd10b8a08a403c823b01123112041c13702b2067c948886d02224c64932815b02ba047462f8c4101063492676c159199e056c0ae8c71189e020c9168cfd19d932a608893191952331291fc2c7022202b405593672447333c08e8c9098eb31d490e91f5a522044443681a324ba0b1c05680ab26ce34ca63ac111058e48ac98c91b710da49940c0804d033a47d41828279012631d435e86bf0f821f0c3a586d50dfa07b409f80090456488c6ae8d79237a4d92911c2c7244548ae05680ab24562c6c6ae93690e1548ae9b38d5d0872356a63ac15902224c6416391b7033a47d413c830510da49940c0804d01261af435f87c10f861d2c37e81ed245635746bc8cdb237a056c0ae8d6718ea315c2e2922d047608a2915d1f524471394345922883db0b1c08880ad01564d9c6ae8ccf1abe07b46ad51f59a8635248de84e51a8946de34d84e51a3d465668b827b1a991036206937c858f0b1c90e518ba4ca462c0a280d325c9462e99383050d16347a6bdc48109a135ae24084d89a5f33140ad8c689a4b321c6208c83245a33f60db937099f3005c0fb4cf182224c64436925f149b293465e4ce78b8a1042042c099013e0212671c1112632067c654c11d190d2bee13c935e858f02b404f82c7087a10dc2098d62858f02b405585f50af60444436931924ca060404f804d15f60b1c6908d6f04f20f7404986c10f621ce420983b906e635a2163cafb015a02ac2fa857b10da044498c809f009a0f8c1638ca907720dbc1b9841719a132a693281810e721ec43608093117709e466242c7809a027c056818102224c644369265015617d42bd8afb07c61d3445d8ca908b614a416387390f621b0404982790a3a347a163c04d07720dcc28e82c6995322ec6b6819f1947047464a48bb809a027c056818102224c644369265015617d42bd8afb07c61d341969291014a143c0d189971a3a09e445d820f19e234e416c92228e9b1d343a787b10e4e1ce436383b901260dbc1b98279082e346a644d265194e32d413c8bff8a62465257dcafb1a9606749764afb95f63334948811124ba332a57dcafb0a1e0684206c11d08192cd6973845a95f74a440888afb1a92497469e4afb87c602b405585f50af6013459a819d023a2bea59ac0ad013e351c298845b0e9a1ec439c83b906de0dcc95d4afba522044443681a324ba3232207c279060a002c0068145081e08aa515d2951ab122ee0269268858f02b404f804d1ace46f420b8d5d06de0dec163470ba37a359a365c4950d911a1e9408d61087a35aa206cd49033e323a150c6bd012504460888cc3017a21b465280650d0e060402682a11a1a4a6404986bd0f821d2c6878d0b03db14c41fa845a82231a1c05680ab022217d42bd82a110da01340f68cb719b6) (ReplayFast.packedGroup 6 0x17c0a2814104020c143434d0f9aba1a2c6b04c59831a04d40328083009a19b443682890bea01648de857b190631646868d0f19f60fd413c830501261af43e08b450e96145422d4c59831a04d403280830cda09f468383f51ad2348420d830518b2221406480b09a0f013404986bd0f821d2c67082091aee337e4cb8cde99c3013404986bd0f821aa402f80050bd1320e336806f046a313e15580b08bdb04442f68d4308a24872626c68b1acd222e3458d671a3e17ac8ca45ed822201342f6921c8d0f4d2c0d4845a8bdb06342198065089a11446ac8d0704fa024c35f87c30dfa09f404e80a300ca106420d8d4f189e17ac0218d1926e6021a088c3b102221376436921c827719d42a081350cda35e467081e90a6217b2088c1111a9234140c7921d086e0194026844d1a8a04ec11485811a9504ee39c87b10d82024c20d8277189a17ac68b411187ba10dc1d88065010601340c6868702be1154049813b022202a4051810f00561052088c065031a013404986bf0f861b5405780a3026a04cc336918b0222137498a8239092a320c0d9888b190904ee36087b10e72028c1ee8437009a04ea623c04d0d7e1b043e187b10daa1ce469283b68d0f11340c6843700ca01346af809304f209f43438cfb0bd6106c6234d5f889a02a41ee8437026a020c02686bf0d821f0c3d886d50e7234941db84e31abe327664e85811a1a12546424c9d9aee125464e51b78152357e0878d2f831a02bc05180650cda00a406680d9047205140a083051a5d34960c6813500ca002c1b98145060a1a1a09ac135010634942934d5586de0dcc20b8d629a5b04cc33681830de23334694c2e306a5349e0648ce2882f01c420b4d25826a348e229921c99eb113c6ad4ce380ae0a140584c45998a17ac6224c5398a617ac68e486d8c4218644364ccf85264d9a660c6210c320a242fa917b0b4532a604185230a520a4c9b385f518ae349c6af821126b1315e14282c726ce116c1fa8d5e91cb01342fa857b11ca35ba436c28910d9300e2298d70966b4c6459a4b478106149a59acd1d07ba2cd2445c04d0b0a08042f44693850201940c6804d01261b043d887390106346c67d869322f63462349c585045234720f4c6c10f621bbc691806f25de3444196815f010601343368cc1050608040da823903d2007c01482c1058a043464f413988a6149a089c69300ca06341829261237a35e46ae844504f6013404986c10f621ce4377811300ae1afc3e186fd050a35b409c84e30af607dc0d985e7045504e60388138822735e413d8d5d0106013431086190cda34342d381b90b0a07bc44582c1058a044c64c4693817a336a2f5c28326410b0e041866d050e1a4c1a74241a4ba34e209ec531199d04ee1db813986de105209ad21d0e9e04f46b384df09ce301c09d8065009a35b40608435026a09b41448293052a0a3c6968d0d1a92347c10281b9031a024c35f86c10f861ec437e86ef246208ac91b82410b8e0b0a09ac13d1ace35b421a8139026a347c2f58afb8306336a2f5c5f50af604f46b3843501820194041804d0cda103c6a483530bd608a46ae93671a1a35dc13b81b911cb08242f44229886a01341b98228881f17d42bd843501820194026827901261afc36087c30f621b5437e87390dde103c2718d5d26ce34349118d7689c70134114c3dd077104d609e8d6d018204ec0328083009a19dc339866d00de4bbc11a82391a1a08ec00f81bd016233d415582011a5a09ac138923100fe04d44724139827a359c6b680a3013a11446ae837307ba138c6a481391a3e08a48fa926a845319b4041834f027a359c060813b00ca0134114826f1a5a1a4e1b08d3c845310d411445eb9ace10d40608065009a1ce43d886c1012609dc68682e319b6047463a4139810619b41a982c11ada0304032804d25de08e468681b3037a33d4100803500be1aa43e08693001e04e48db44e3827a11446ae83dd013a028c21a80c102760194026818d09ba347c13c822981261afc3e186fd0816106420d82291aaa315c11d928289bb013433692ef047234340de827d0bd633d209ec13d052a02bc05084e5266a04f4149828904da02bc05084dd09c613940c7813b00ca2bec2098b46881310240494b47809a300c6b18d291a12030421c81b9040a024c2f486bd0d7e1b043e087c30f621c2437e86ef053a08ac0f485d70a9a0b0a57dc13d051e13940c78afa827b2d1c94a8b47027604f427280830cea19b46a28d63069e4a44628854119a214c44434c51a3ba0d849134b47827604f427286750cda11442268d591a4a31d424a85130a822d1a09ec74f027a09e467184e5031e04ec032804d18ea358c06980c10872024c35e86bf0d821f043e187b10e961b5437e87390dde04fc62885f50af635346ac93671a120b140dc81ee98a3358c21c80a3015202742288d5907ba32a4628822499c704ec09e82790e9e13940c78065009a358c060843901261af436087c10f621d2c39c86ef19c617d42bd8d4d1ab24d9c6848d692447082493a4d4d8872030402683dd08b614441dd4ce380ca13946b180c1031e013421c80930d821ec439c86bf0f861bf436a80550106028c04e84511ab20f74654822518a204fc066810e995301340d9800d03720ee49718d0898a3056411d808900f2314209ec4e5031e019409e8cf115f7)))) (q (q (ReplayFast.packedGroup 6 0x2fc6638113000e02f4349413d816a02f46224135a4ae1cda089c007018202d405f81350cda34ac6a38c53060a269402d800681af2cb4579400d860a0b145714007a522001c142800d0866035c0af80d7086610f494a8d6281af10cc21b843b086a48a46678a2a801b001c1428083027a00340038285010619b406b835305c6044a0afc2c72439044e6518cd481af035c0068007050a4c6409a8113058e351c0af8686822733d408982411a8e1a2c30942419ae2044e2288d5a81af00340038241001a001c142931900ca013406b811318be024c6a3840f00ca001c98c8285001a035c0af8113809a17d468e857b1a8e35546b7827907c649f206bc00d000e4c64032804d01ae07a462f80931a8e1afc3e18741001a07a40039319026a019422d81130896300c3858d6283d3114c6b640d7801a001c98c8135009a035c6a3800d02bd035e032866d089a358c6a38c0501ae3472006c007050a020c006813d831a34b2006c00d000e07a409e925d168e34f209ec00d0d76001c04182850cda0d3c0f481350cea143c2a086e718a20aa4467821f106500360f48007050a0194041804d001a103404986bd0f821c243a5813d05861a1c6a4917b1a851a1e98c81350106149c309c66d1aba347c6bc91bd060a1b146b342c3999e32a46ae413d80ca01340f48007050a003420680930d7a1f043a5921d03d2001c667813d18ad00360f4800d05864872207c6bf0f861d0400393190106149c089c13500ca35e468f81130e16359a161c007050a4c645a38d49026a19b468f840f060a1c3c6b3400da43a0f740039319026a0194026800d199a143c1618bfe801b001c14281e90bea15ec98c850f07ba04d4032804d0cea19b42a086870c2633140498305001a1c3e44284128d0f14c44cb88cd0e9907a600381e924ba1a1c90e84511a651a1e343921c8e170dcc67346bb800e497462d468783d2001c92e84531a7a07a40038083050a19b41a982e308a619d42a0832d1a5a4c6409a8065009a1a1c35d80930dce08845f5851517a51b9e3368b4d0a2a2d1235dc44d03d2001c04182850cda0d4c17186bb19fa334235dc6c10f621ce41ee81e9000e020c142866d06a60b8c1a7809d0146015c026837304520edc2bd8495083633e462082a9010d1a1e33a8541198a321c2988495179907a60f4921c88b74c6468f86bd0f821d2c59a41e9800e4c6409a8065009a19b4229844d08a20f140f48d43180234646ae8d5901af0c1413c8b53012617042e386890d7e1f0c36a814301ae05121e2c18d031e35220f4c065009a0f1404981e908b609e4698445b800e4c640f48d14858719d4298854105850f160f483dd08a61af43e0874b08b634f422683dd1a62145462341e9889a114c00382852632015c09a8065009a07a404985f103f607dc16c81bb078a1aec13c8c8f1a961a1c67546bb9a42321c6728687892a083c4ec4613917633320f4c1e9000e0f741428057001a15ec0fd82d9199a336c63f8495188d07a60039319026a019402686750a8207a404982c30a620f166a482791a3d0b0e3368b4d17d6088419b8d1683d3001c1ee828500ae1af43e0874b001a15ec0fd82d9132e047464c400d8d821ec439c86bf0f861b5411484e31a4a3512003c083000e10cc006921d10da45ec0f4400d886610dc293800a800f001c343800d0cda001c1438083069e04d433a85270a820b0c6618d0d0a62233462842c3878a19b41438083069e0d8419681350c2618641618c510cca206c4688209069b18bc1a646878cda0a1c041834f06c234e2161c69301060a1c3368353058219d42a0868705851a4e04182870cda0d3c1b08cca8d0f0194026827f01261af43e0874b026a14c45f585e70bda01744cb400da43a020c00382870cda0d3c1b0800d1a7117b63878092801b001c22983c508a219b41438083069e0d840068d32878b063c57d400d800e19b41438083069e0d846818453000e19b41438083069e0d840068d3c827709dc91b400d800e1134336828701060d3c1b08065001a09dc69a866d050e020c1a78361083634542f58c4a801b0f7404182870cda0d4c160804d01261af436087c10f621d2c39c86ef0276138c00681ee8277160466f4007800e04ec6a341ed8a0a1e9a09dc007010604ec219852703d22c6c6bc844508821c2c68741e9886621b48de86e71ad904ee09d8007168e04d431086190cda028c057844f08a6112c6018cf51a16358c2d3858517de2d442e283310d262ddc1548234827706340328007027607a4041886d051201646418d0b1a3a09f40dc88e48277001c09d81e99ada057e3458d7081af141406b80d50f4d04ee0c6800700ca013422684511ac6342c6ad837304fa024c36087b10e7204ec1dc83e31add04ee2c08d6e800f001c0418d230a4d044639b87c30e81001e03281110bda002c0038d491a0a350c0c78059243a020c14485f5190615ec6a58d1707ea09dc683400b887210d435d40078bda044462c815f1a1e001c686868b1a21001e8de8065031a013404986bf0f861d0409a80070276002c343818d00ca04d435f87c30daa0c140a280cd00b2020c08781ec82770f3c02c836f0789001e8de86bf0f861d0409a8065000e07a409d868799ce31320f4d1bd0017222c0f440078d7e1f0c36a86bd0f821d2c354818d026a019402680070016) (ReplayFast.packedGroup 6 0x306c1128c2f185630dc13c843500a60dcc1e2c3db24f90cde041800b26320cda181c451199d07a6037918882bf0a3c2fa410d89ce137c3d3400b80164a4206bc6c30125002e00580071821002e0058083800e3092005c00b243900363458c3280170c0c032800d030202b4055809f0c4a18642fa857b010634246b4805104fa002c1798c9301a60b1406b8305037207bc37986ef0ee21ec466886db0e4204fc0d3933c81af19b468d815f046a080c15493771321002e6b183b1030202b4052819f19a210346b3800b01261af43e0874b132e0f3c1f392fb1aa1020e00680ab013e001c33b86750c4a1864336808305e6103c2f58235055205ec06b8c19058a0f1206bc0d703d204dc086440f8c4a186404182f3000e054c1828c19000e07a41628c0e878b325420d8c4081070f142f5808283d319b40f443c5801a067c19bc6750a82001c2908c3318360c143734303801a02b426e41e995d6102c571413d88c64632086c66d12260cc448a400d801a17ac0038c2d0107001c617841b18110036006921d021a32b40418240821b0f14041d17b0105003690e8007001a3042043c689060604f2006c08702a604348bd800c821b189430c82f3021a4994436808303d235146828d431a92323c24a84e5163227640f385f117a107a6041886d060a10cc93c86750a820cdc63a81e901a634246ac8d67081a103a19bc66d15c61b9c68682c5193107a6219866d09ca31d46868cdb03d2034c16280c515ca024c35f87c30daa06a409f400d8c4a186417980070cda30646078c250a420032163ca4d18c1021e90e80071822054c003808710da45ec619917b000e148433a917b0a82001c37383051849021e0a9810d08a6021c163840d066e336c06281e8881b358c0628cd0866f0c1433a854109ca1b9a163cd47018a3332112c007182603146174153800e306a086c10d04f209dc682410d8d36345a043c45124f2114c219926501261afc36086c30f861ec43cf86d50dde1c8c043810d02a60b041128c61195a32cc20580d6844b10cc228927901261afc3e186fd0daa1af43e0874b08a6027414482af047608941828d47199a35246a18d4b07b6265a0a9c43308a249e404986c10f621bbc0a9843308a249e404986c10f621bbc35f87c30dfa1b54228927908a6027414482af0476089418282c6844b089400481b9028a34242728d0c821b114c0038337058230440038c2500aa001c08685211a5d0cde1aa845124f20cdc99e8153994a054c658433788a249e4163cd051a86054e00381b903de160461b40878d7e1f0c36a8d171a36329c68f84e5236d020e229886c800f001c04192ac800f021c0a980830cda0a441a982d3000e32aa161d30724a60d841774153a522021c00380830c4a18643368287069e0d4c1b092bf05dd044e0898c9e827b138426d87a6810f4a44043921c82271714643408788260a2400380830cee19d433680870586021c0038083058e044c0a9886d027a45ec0054153800e020c02b8ccf19c6477465882ab02a504f614480870bea15ec09e935d000e020c02686250c3221b402c917b1906477412080d705e648d46528cbb04fa08243754113876210dc1ee886d168e044a163c06d00d601c4621841b1965044e00382412632015c9ae8083009a338c8ee82ab02a632dc6448ca0810f04f49ae8007010619b40518433089a114c12082c7010e32d40f48d63246a055c0348c95019a12545a2833702250b1e003845101461a4a043c00708a609042268433014604f49ae8289010619b404382c71966359c0338279246a055c64980cd092a2d14089c3350d91021e22d9319000e114c12084330152028c9ae8289010619b4043923502ae00a406d81f70af6044c13c840d190d021e034845b26320f740038453048210cc04e80a326ba0a2414b804d194e09e4049841908361af46578c430f82010c04386a9055232ec97b8c65041e017a22dc00708a60904226843301464d7414480830cda116c68482c71966359c13e80670c25116e0038453048210cc0518289010619b422d923502ae00a411c868704f21a6e13e8cfa8d0f0dcc03483dd26ba013408980930d821ec439c8c9d076d116e0038453048210cc9ae8ca504fa044c2c08cba827b04f4209c007258632b4336806d0106055c06d811918dd04f61448007010619dc33a866d0d0e04f4161ccb500da493c0ab801d01b6116c058413d8d0e001c04186770cea19b4209813d199e32c4036924f02ae338c06d845a827b4d74343886d237a104c14485f50af604f413c8067000e020c660824100160b0c6848d6907ea341a209c28926ba1a1c2fa857b027a09e40338007009a10dc5a3824101260b0c35e86c10f821ec43a587391a9a32dc6b3806d08251a1e22680a30d0d1a4e041866d196248d40ab8c9101b604646384687800e020c33682c3196648d40ab8c9301b604646394613a46a055c64980cd081f0b14365413d827a4c64207445b819205fa207c007194e48d4643866d00da020c0ab80db081b0464634413d827a0a240038083081a21b42fa8059076215ec641869b1a3a33ec6908069086a09f41fa917b0482341a206c2890146113416182c7800e020c3368cb31a3649c40ab42c3800e102c92f42418322065464c9235196d057e68d931519dd044e02680690d3e08a2003c007017a)) (q (ReplayFast.packedGroup 6 0x9c42bf85ee8f630a548cc47af889e0f2a3d6c44f23591e3e1aa878e8f570de48d647a986f20e9a3d3c02d07511e9631a86848f471a0430047a1a37207aa3cfc49502111e768e081d88f2f0de40ab4795803e07623c8c04124b51e3e16082f684cb0a5422880b084c3099434082608f170c9c0bc4785a34615a23c1c19d253d1dee1bc83a88ef300fc04547718ce21c8c1ad437f86fe0df4316476d8d961c8429a476381b2043a3b0c0d926c11d661e784d685e3010494942e985d2187c17845e980a217a22f6c0510bd91d36033930c8e9310e44cb474784e64d5a21fc43f24e51d1631a919c8e8701148dd47418cda46fa271c43709c5148600385208e7301140ec473587e646ba335c6350cd5017e026805e8ad318c42b4413f80ca04fa0a0c0650281051603281448773014c1dc407b80c601ea1dbc053076d0ef602983bc8777014c1dd414380ca050a0f7c05103dd07ae02881ea8213013c08444718c6611c2239c63308e511be319846e8457019c115441180d2104232dc62f0cb5197e317865e88db18cc236456b8c6215aa2b2c6310ac9159e31885668e671ee43d547318f721e3a393c7b90ec11c4e3dc87128d9b1ee436647258f721e0a364c7c90d911c0e3e48702801f1ec400742a18f820a82391c7330e611c7e399871e8e0f1ccc38346dd8e661b72368c7330da11c863bd87788e1f1dec3b6470b8ef61d8a384c77b0eb11c163bd87488e031e943ce46ff8f4a1e4237ec7a50e8d1bce3d287848de31f543cb46ef8faa1e2a375c7270f451ba639387948dcf1dc43d046e38ee21ba236ac79f0dc51a5e3e186968da71f0c39a46718fa219c2365c7cf0ce11b263e386708d8b1f3433846c38f9619c2307c7af0c1d1a663d6860e801f1a6400746978d2e003a19cc305031a09e419c413b80a204ea360c05725bd1afe32886628d7b01bc8e946698c6a19a2045c06b011515ce31b857283eb015c0fa441580e210520fec05703f907e602b81f883ef015c0fb41fb80ae07ea11cc06f047108c60378230846701bc119423580de08d211bc06f046d0c5e3368316890f18e424343c780b20f1a08ac055022902260358088821f015408745718c6e15c22bcc6370af115d631b85748aef18dc2bb448d8c721232244c6390911121631c8484891718e424546658c6a1992333c6350ccd0c76336831c863319b418c43158cda0c5235dc06d22e105460368150829f01b40a7415580da05521e4c05907910f2e02c83ca801b1014006445b80de116a120c18d04811ace003929c8d3719448f4469587024682349c05722d11a260038c388d0f001c6194613800e30c22f5c007185d139e0038c2c89c3001c61544df800e30a226ec0071839136e0038c18881f001c60b43cd800e304a1bbc007181d0dd60038c0c866f001c60442c7800e30da161cda702c2362a14dc7a50e0905de192826282eb05dc3418174844f089c0ae815b1d45089e76a81611e6d089613980c306ae0a6a0abc0590799044e3b88724801b002c3128619001a48d4161400d8016003496784128127145451d40878e4e1d12006c41305820034005866d050e0d841a781a1000e30642908087000e279c9798c17040630da043c0071826318433b867502f630240ae8954801b0034005866d050e0d841a781a126621bc40348087262a17ac922823b000e30446098521182e3024069803b02ba02dc03d81410d661f0436940878cda002c1438361069e4cc4378809f000e306460d82770b8a0b1c61c400d801619b41438361069e0684056809926621bc419b829700d20cb46428c7d18fe2ff434a8c9918ea10fc157823b010e321c006827716f2089c5a986ff0e020c1c1ac87b10ee21cac37787430f9207bc20887a90c8a0dd41bb860e810f002c998866d050e0d841a781a118fa31d45fe8c7f052e0cb433b86750bd605ec620815d124a10942119192801b01a4643811304ee17d464a857b018a48ec0f7400b8826001c6128007185a003404993190cee0da40059235000e30746078c1306ae021c08b8c0c810f001c60d8c1d17f619dc339866d2562036c6048267242608fc5138a290336286c2e085c7010e30ca049c00b246a189430c82f30cee00341b482f6801b0034041403d80560eb2006c00d0016001c616840f1872001c98c8c1b088209e491a8c0f009e304c0c38069044a024c35f87c30d2e001c91a8c0f009e01a4036866d0d1630cc0cd917b02ae4b2c61580cd01b6305c1b98c0d036e00f4007440f800e304c0c38069050a4c6402b806d0cda0c0c207857b0bea07dc056802902ad116e33692fc8827001c610400d8106002c91a86250c320bcc0064337809e0144642400d82664abc91a806d000e19b460c8c2d1826303c13e8187058a0b1c61c85c518360a0c11c80292426066c00642c780d20144003866d051230bc112843501261b043d886ef058e07bc0d981b90472306a163c289000e15ec2fa8451186e1604615400b866e32cc0059319058e0c0c6588373087a0a4c6568ca704f2499465a8cbb07b632840298187018a024c35e86c10f821ec43a58739077215ec2fa8453132e32da206c099013a149a19bd291243a001c612800b066e0c0c98c9265031a104c68d8d63081a35646b4827900a610dc1ed936e882706340058285066e114c2fa857b06064c64932840f800e) (q (ReplayFast.packedGroup 6 0x1bc0838fc08d4b211c38f88471a3a1a94682821f119d1a961968871115e1a92682c0a1013e01bc1a990d2917b140c0778d2a848b09144344247848e3b82455c1d10ad521d66a188751ab620c445e88ab1a0a12dc6af8461116d357e27d863300d601b4365870902ea3576076846e9ab70c9c48ac06b00da245243acd430fea356c6a188470146027c03688b70a3e21d26adcd431ab322dc28988bc9a8721dc6a14d5584ee0a826a1c83d108e347405180a1013e0d4c2928d429a8b19443324d4380de01b480c90f5060a041c7e148778a2e145446646a58046004c07a86a490eb04dc80c487181421fde01281f48fd332bc29b4245908e20ac4388875048a1fa443b871f826e01ac03680791d79091668e8847105621c443a87f710a218bc050806b00de009403684f9026e0acc8098ebd1f360914338871f06160b140fa90108fef1fdc423807100de1ff410f840b21a9183e3078d0f8e1211b2456c50117f921d6457885490e320ac6a28875107a22b443848b38816459a456c62f115a1fdc27991910f6a1b242eb87fc915b18bc42884f31a86142c19385d1241921c641e887109f613cc45648718a5221c425a8d0e90e321c42eb88b29a1f18bc8b787b51a0a1b2243ac82b0c5e13fc6aa8d0f0f8a1d9443b8137261621d26aac82b09fe18bc6828d429a373cc478d815d1d351a9668a86a5060a346a6a8c06b00de099c13085e31a21353e26384849a330c94035806f05523462457c32700d601b44574d4da2de12a44414d4b8bae223a373c6e725893526794815d1d25346e035806d1a361a9242cc80503a221626a3c54b0acd211e42382fa9a2b01bc68a8d4702ba05847964d479a2a01ac0378e9702b63b2a6a2c0a1013e01c41a9800a915f14240bd48718c5e21c44578d43a5a24642423c847064e249269ec40b09d134be230846e908f028401281f51a3a34bc3f3883d107e20144288137108e041c427484780da3e646d881e700ba217c35f88469a5f34e4697883c9a731f9c077884a9a5f1f9c41f8023002603d468e8d2e9a673bf4746815d1dfd34be0368851109e04dc0838efc9a5b193c8f84d2b88be12942374d259e5636541048f3e9a4713f43614d2188161732492c06b0046004c036892502e9347e009802503b1346e68d82c51dfa3e5c0b28eae9a3b027c01181149a3701ac0368fff1e2e059475c4d198bc2099a68bc6c50de6159268ac06b00de01b475d900102ca3c62688c013004a077a607cc0f0b9534162eb886499f733ec80a46a580d601b468286a48597190c1654d059a0a3ccc0b08ed09a0f479c3ec46a59a0e401a165c2cb23e61a943df4d0f8bae21fa686c51309d5342e39987d89a13311c2364d079e3a059475f4d0582b6057474e4cfd82c23b5a67dcee502ba40da67cc69f076d33d614581c303ed33ae1428cea99df274c1c789bc839307240e5862c99d706ec0fb4111887a0dcc1de81110821339e05c80c31b0514ce29785331d01339601f80c904a64a4a671c6450d1d337e88083e9222d336e22883ca99ab0a0c11947d38fa61eca668c54b230d333e8c2865a999b152c2b44ccb8836106474f4cc7a5a245ba662d2c909d532ee11f8cba99870fcc1f48fde9983011407d4cbb80f64be49814cb78316034c09f4cb5850e0aba657c7210d9532b6037828d016132ae14881f49953039c9084ca3809200ba650c1b704864c0a64fc555193b19543164c99832e038408a4c5b8892316a64ac5cb19270cb410c831499231814346425f84be323e064929299130cec15a8314990f0cd48b791770d2132161438352990745d43464c7f8a92159a63ec45f093e11ba63ac6ef0efd31ce28a92b70a6e31c639087dc98df16dc32c4c698a0e1a1207fc6530cc903e607f801501f13196313857098bf0a341a84c5b87020f1a62cc7250f35315e2ef860098a7177c3424c518c6a0ebe19485e10d090e961d28019075d313e3108684989b0dec1d34c4ba3d2186c2b94c478e121b2a622c513188713cc29b4c418ea61e042b2860908d930e636287010b9930de31385730ae201241be83a698670cb418b4c318eea14d2617c39d239130b628984ec98571c243de91f2985318f48f94c25835e14e2610c0f3091530762a98551005d306e1518c4e98330c8434244ef89ea13ba60bd2f106b5304e24e91f29823128c5fe4c0f8e021b12606d2d10cb1302637e876a980b0aa42fe4c03837a08ca600c7b70f352ff696891f297f71da45f7c7b723e52dde2a585cc89df11842774b53851a0c4c9594b51802a07625a3c37907f646b234cc58b0dfe1a6259ac04324b52cb659a818b16592cd659a8f9d0326407259ac191031a06547cf4b2d831e06347eb4b1b809e125421f91ab02112bee284817e95e72bcc6f980b51da92bce05e80b71b15053e0cb80e1029d2bae021929295c717dc3424a4d833a043a2cac58f0b2a18b251dc6810bf128ae2858684944f133417f4a1b870a0e0c316499786fe0e9a492c0fb122b142c0bd491380aa067405848e58e7222ee01480f491170d8c342486d807e4a4a419c19d050e0d8416a83488f9f0d3c1a883230f9d1f5614482ae8f93032402087c88fa30d443e7c2b523691f3619485e104d11f2e19f80b08f93097494947b183421ec23e3c371076d1f0e02483a68f83043c01591ac85cb0b9416f862c8f73) (ReplayFast.packedGroup 6 0x2072449c4fb0a6d2036469851f0232047440b8879093a016444e88b909960ffc454838b09f614dc8fb84728a3f234c40b80a50a3e21e40548055101a14947d6480d80ae015400e80111126048c26580fb1e263c0c104880c91a7029405488d3102e147c43c889309963c4240bc0a5102e02a429290469eb3016402a8dcd07b6370a7abc0591bf60f6c6f84ebb8bbe15c2455c5db1155230619282a906d922c6279928e90f70414081925090e70f741f490fa8a3f21e400e80111d6621cc26580fb1006147c43d805700aa22c478181231f4522c608e81191a4921ee02b801d002203ec02a8d991b6e201e08b8de88a3f3acc43c8873099601641ff838b1162200c33088c1100e081c4018203003a004407d8059003e147c75d8d9d1b4a365c1b0858103be36846bb82c510f53aee28f811701520294469c5251bf1147e05480a500aa147c6e5480780aa201c6e648c1803a004407d80550412201c78981231f5d201e00e801101f6201c02b8f5902323892403c807003a004407d801f118235dc0ef906d023208047a648c1a026201a458c879093a199431d8651200e3e6c7ab88b10b02447a458c87b1162234c46084fb08be041c75d4eb38ca60bd4332487390f2205c02a8845205a3acc1ee83db1b9a201c02a8eb307ba0f6c6e683d11cd61984010801110e635dc1d5848120db36bc76ac1171bf521ce75983db00ae0f74712845910e53ace02c80571daa386c73a906d0406081c7038eb31c7541b602c8055100e370a76ac05900aa0fd402e8ed51fd5411e02c901d229e0fd4739502d902e401c7cd901d87ba0f6c74450018bc61a1243cc05900aa21e480e9001240a10044379007113a041c7fa5001a04e21e417b9000a04f194c8f4501d90f2205c80380591d0a0f748a5501588be11b243cc059080221e2809c83b03ce216a7dac1ff040238fa14ed2f505393ec619682f29d973ed4706811d204d22867dd811d2059205e8038816912b04847d8487990f222e4260889c90f312ac25788a090e721e40f388d2902f3b2c43980551fea205c248811d20bd21ce765881710e6124402a81291f5921ce40b8ecb0242124602c80551d0a372c2488e72902f3b2c40b8e8500aa372c08f8df8902f3b2c8099015112a0bd440b887303ce1a6c46048959172225480e8055035e3eb280ececb112a22e40d7812120bd405602a80572192388c0908fbca0273b2c803805500b2015c88d910b1f9e42cc24891e90ca2194c460887303ce205a803c0a9014a1492800c0a9014a149488d4ffb9c9e047c6de4ecb815202942928eca9faf045c6de4fd39fa604740918f069fa73cc408c8fa49f83371c08b8da89e7b007400880fa9d973cf4740805700aa3b2c7e08fbc9d9701647654fc3823a4102765c11d1d96418c82a83e310213f0602c80551ff63fa41f1820910213cf605480a5099614947e08f11814a02a4292801d002203ec02a8f111b96045c6d64f1180aa3cf40918f109f8301546fc8f3d1f59203640e81af10193dc67288fcf02323dc279ec01d0022046408e80fb1e793d5e02b8055003a00447118fbd023203ec7ab4f9f9f3e4334860857d219d3e7e7cf914f0afe45427cfc5810b0a45927cecc830ee53e6e02c910a9f330d647cbc7230fbd390e0ff8e42912722840d788929e370b148234f19823a048c7864ee187c63fca76bc5811b313b5617a88069da31a1428583a69d97015c75fd02f1bf208248314857863e0da2414c8571051349602b8d249d7712648f0846c9d67004400f92e105ed3abe83682091c15201e40b8107100d36c6102820120f135e61008e829aef016402b8d718a9e168a6b7c75d0ee535b613885e89ad3189c31581cc9acf08e41198d63856a358619083169abf065c0874d2984fe07aa689c50b090932ee22883c68db70a4469446b9813a026c2fa400986f6105a002d20f03e9000e182823f000a04fc00180091975001636d86d91a261ae43a6800500f505162728144997709bc65d4d4d8316034c08441ef84ee07ba373c04707520eb424084008bdf1b9c2f74d4b982e197a6a1c7550e5934ce1c484169a0b1b1438085c899131c043b54c4d821e0bca467c31f1911224648580ef15591f963f280ef1091215e42b81d11005221e336831f0d09221631f865890eb176443a48838a961592440c5090a8121d61c785b50ac921c6340867f02f621b6436817890d7153c2b8483d8b5615242ec8565085a20e63828786906f15cc2b88049189910c62ee80790d8a1bf4218483189e6144c274482f87320e84017403d802a00f23fec5db03a20a6412747eb86660d6a3f1c04301151c7e70b90a907ae42aa352c1e72169199e68c8245848a199c448862f10d620b46a5871f110e353435292d08e3f091443580a1004a07d4423882d1a3a027c03588af0fd601e47598edf058a0d4c77246a589e62212333c245108e199c33280a30142194428e8883111a21dc44785f50bce4482333c86b1a3a01ac011801300da22bc3f588830cce132444080f70ff9199e423888310d6347405180a10cce194444685f5111e179c0838fd2848b211c68e883d10ea22bc12286a510621f8c333871f10711f8e3f1806b0046004c03684c901ee20bc3fec0ef020e34ca38fc0a30142027c32888370bea0d4c2f3833521f11a9642388af1a3a1a943fa87fd043e))))) (q (q (q (ReplayFast.packedGroup 6 0x321a352c5b10d4920f61c7883c9637064c58d4ccd8ba63b1245ac3e31169235646a8e56828b063c0a24c2d89e630b23a6c2790e991d2606287488e8f030c3a3443f80a610fa65ec5071a9d07160e291d29967174c66646db833a1b6a658c0e11abd329e05f8ce6994b0ccc8fe4c7d89f631f242ec06500d232cc8de8cb100ce329c98c8ca519e232f4310861910b948ce3368155005631ec05684170332002a40bc0a500b2138405488170a4e1a1a8c8c62f232146660cd9198a4630dec245522d805a105a42ec5850b4e2172915c44f168d1a8e3519172a453131c29e5227837607d2911c2b505d548865fd9166a43f132434d5213898e1512906c61d23d147d62d681d10bb631fa8f8c28503f5084e2d681d10bb6084c63f86f78f021bda8f3c029002a077a8e9c2cf03f147260dd81f8a38330048f951bf8c52168a8ddc62b05dd46e60d0852283df06e40f751b7808a03f2806d1152246171486c4ec58726333267ecec519fa40328d7cfd31c9d46862838486a33b0f747c150478caa153c2ce43dfa08e0f7a836d1b504a21d0239ad0471d061cd47435047a0da411a8ccc0e924214656316837f2317155c01751898c7a487c346517b86a60d448b8c31f23691af60e186bca2d7112c2914f9b91c223e40e8890a9eb3178415743af8a120eba770c4a5095612c45e245658bb21592694c5851a5112462488ee100aa3d646e34ee19f36124402a83dd1dc13d5e27a846108d912467ab849122d604646fa516b822e12428b4c4f508c244828b2c68d22ee47ca7abc491022e3d5a6b6c1b51ad93d5e7cd83dd1ead32be6578538a2a307642bb51218ea611b2762c16502b63b1287cc35d0a72435e390872ea0ab104c3425039a242444c2e290d69f073e0c1f483ef22911e5612d8794a027025c00892929f37124481c80ed1f36404a824d21102e940e6809812309211e560088794a027016424880551fbb370c08b8df0901b189c24544918922203402c90131fba3982809c8b51cd60f447414fdd9cde0f9c73a4f8d87ce39ba45ac3db2071205e28780a9014a0154010801d06ee105c90984950a4222d2406c81707de0fa4406805922913e0e89483f52259205e02c8491101a015440b48c98bbe21aa406c3e307ae124402a8fe1023a413a248c491079e0154010801111920e9c240880d07c63c4c08e8f3e901b0f3c0108011074e12044064f3d8e460d62464c0591f063cf424848b9843e45aa3acc32302a114ce6cf8f6907ba3db2296c64123e51246296849100b21d6445c88c90a6522e600e80110a12141c07b452d89223e3446480590a1e01547378e711b8614b4247853d11713e3683690128eb301643ac8f8d1f020fcc7bf4f8d87c20f747c6475980b21d646d248c980b241b41ef88c907b23a0a72bce5722560fdc8964e5787da412246ac3d707c60f8489d4533a08e143c02c80551be239c42998dc3091e22e2464c05907be3a1a248c3cf1192235472b905507ba0f5c1f084911fba44ca248c49111aa1512869c1b90bd1433e00e8011065203d2860c277194141b61f083e307ba457282ac8d51cae404e02c9046a00f09dc9434e5791aa124446483cf00b2401c7388e6f07ca395c7305007879e401c73f83d11cae399a803c3cf07b20f4c7328e579fba15121a4c3491cad35b60ff8d6c9fbb00840088483074d235646488d51fba401c80983d1003a00449108e6aa09700342735013919223547ee8e83200f0f6c1ea8f3d1cc93f7646a88c900b239bc7ee83e71e7a39827f2c4f51a5d3f7646a80591ce9235602c805511aa0fa41eb8fe5023a414a7edc11d20a9235646a88c89e7b120479e48d5803a0044910805900aa16941ee8817a0263f6a2d2cfdd023a412a248c81711aa12441f190068923169405480a51172149424848d5902e016446a906d1ce1235646a805920da44ac824c3e9228923562d2847111aa4124464506d8b4a11c483688d4a0934124836c4ad117141261e7802100220e9c24080591ce2411e82383f307ea4532823d14507ee4522464c05911923e0e6d28f7f07ea3e12464c80d07ba3e0a406c80d1b511d666d583d91b51169629487590b4a36a429485a50eb201644648e6ea0730f54732502d8a96174c2b34e438a9e15ca6b5ce431c4923262d2875908e235ac4648e7e9ad71d641e784711ad639941ea8e82a00f0f8480391628b4b16943ac83cf00b240e481683f707de451423880591ad644a2816c3cf08e223248165039879e11c41eb83e307c240e426b913aa0730f841f185a50eb20f3c2388d6b22b916963ac85a51f070f8c7c845a58152029402c85251f0516862d2861b0b4140267e4811d20713b061eb90fe9ba3374480481611da537460b2815b1d811d666e883f507e61d641e7902d88e2016426b914ca02704748244fad8c6e314a7cdc05900aa3e9c08c8f349e2318f43464dd188e23744464c4bf094e23226e8c0590eb2205c738475988e20f6c1ee83d90eb23a1a469c331241122a60548021082d21e640e8d951afa05746c9481d903a360c0b08dd0903b05940ad8d80902f0f3c23884d6902b21cc724480d80b2147e6d783db1b4911c643c881708e2132c42244718a3e20344698119023a21e424e8059003a004426883ff0716207423880fb1a4a2052238c45f08e21d4c3ba8892903b007400880fb1a4a) (ReplayFast.packedGroup 6 0x46f487385cf080a17545548aaf154e145c9aa4d058c6a19b415a86530c5910be6828c05085d49ae9358232a7232aa45028aab155e175c9104c058bbe4a5420a844d180a4542217cd050b9e46f42029295089a10ba910c51326a910be9c58aa915662ab42ea863d085e240c4408aab24422a9a9c5c5e118091a86350865aa6f317549aa53078bf23d642ff5303856a0c72667c5d3199e220a910c4a92441474e2318bb69a0b474c2e78d05155a177c9c58838910b174c9a785a9110934162e79261155246f42029295082a02bc056844d071213dc6828aaf26064de428b8aa6a60719542ce51d38b9e2aa4555851323a6177c8de8405252a11342ea935726aa2aba8e9c5cf15562aa42898ab30c7a13cc9308405155a174c94791d326061b2c1968219056a1c3c983831ca6f32a1c531835106660be487a5355a69e49049c452818bb61b22687c8831a1e1e1a41cc5df107145862f085f897f7468c44145cfa6f219fc2a09379252a10542ef837b071211348de840517f6439c2e7850107fe4e42637c49d1a11173e9bc841507124a5422691bd17f6439c2f080af005a08cc2ef837b0d021744202850107fe4584637883d0b9e4d54550483d95822b1441e8a9a97f74de42ef840517f6140456a839325012fee20293790d0217842ef8bfaa72b4c541a883150c3e4e0e0fa85a697f714045fd93830e0a284a9c1c5010e0a282c9c18a0897f72fec56b539388b244d29c8cad5159e2b6441e8aa2a4d7154c935538fa6721a329c6c5d926fb0e4c68445cf88c218cc2a685e70c8a4d3c2e7879b0fae1ccc9be868e98df17548b08c6f0efe0e4c4414c6f8eca1bc4637516195962b0c54f8ad30a2611642f39160a71718dc1908c190a124a5420a80af015a1134938802b07120dec60287d104a215da9bdc5d70d95173e2a684610c661d9c3cc924709de4dec2e753898bce1914346538788c23422620c39318814e1628b8bd6a70711842a5863d0c664a0c28987690ed61c3c39987010fba0ac45bb8c9324114e060e8918697f72b0c5fd8acaa6ff49c494a49e38b6e278a9bec32d05620c529bdc21902660ac48da5379a68a4a523e8c1510fa131be9a78ac525062b323e8c7d1063110be2a58631140a01e4282863d0d921b0c36287b50e4a1bf443a842f152e0e2c1fe849d18de25fa9bbc21916ed4cde99b8786a6eb0ad4467833b0ca60bd435e82eaa6e71454346534d83a2262a936c54d0bce49b2996c1d112fd2f069a6835c97632ec45e0531ba636180291dd32d0c011c2e390870b0e12191c22f851524754dc63148740a6df1954177536d8e464b6a9b5c65326d313448f45367894612e45c84d098c6634228e0c21923822dda9b2c6bd24454d8e31a8886a6bf041c095c75b0da204aa9aac5b9131120e68a893548ad310bc41c8568a6bb13348f4535b8bca0a5c2ff47058726175431986cb0d86474c3828725085e090c66653598d8a1c049a753579c8616842ff904726114d569a88416a6a7128c25a8bd6a2a300b400c9150a6a302bc04e9346a69f15342f385c8a69b0a5c300534b863e0ad419d831694ab17642ee8a54a69308cc1419236a68f0abc9385345889a17e28a8c38906f645424a1c5010a0a13f44a153438bca4d0614b85fca67b06ac3b8533b8bce2a4299cc5e50bf14cde3848472a66b310492e4d058bce3412999c54f0ae615c40eb91a786f6469c20b52a7a54e105a41ec45910794cc61548600a50f2b5456985d5250d4c9e6238472a6430e4c80a53178a2a17643f453158cda0ad464f531195aa16dc4c5530d8a2a1fa23e8c1510fa14c1e09984eca6072aa45568a8714c62aac5598ab10a26174c199928ca5fb18dc60c52fb8a96174c97bd1a30acd4bd62e98e569a0b152c2e98d04a5df16ec2d789f0a5db01c48b68485090e0dec078802e983319b460c52e78a2e13a2972c6470a2e4a3a971cc710a694b7e638920aa46301c401780f524614b2e0568350a58714545e74bef8c7a2fba960c3250f494afe317863115ad499e1979266914b124445252bb8666499a462c5151189339e3208ce6a57300a40158239015e105a916c0ab015a48b286bd0d706b94ad63b38c30a56700ac00c80faa5634c5c8f94bb189522ec25bbc5d316ed4ab617f8ce8a5571924199868ea5531c243c352a787120dec2b841cb839606f42b9522da45a08e25fdc63d096a2fec9415265a4ca1f6294ec19701c2054294cc54f21cf19442ce5033a1ca40cc29890e6a3df041c8f752878a9a30e2941c461106148ee236849707a214d239ad23b09422ada1efc3df0e6949f6230927d09dd24a649485b711cd4a065638acf15ba118425a883124fb47ac23652778a2e43d266fccdf1c9d49d63b287728cbb03bc32e52738032077a308c6110d0949c622685fca4df12d423942a7854e09aa3e9c7d323e549b61da85888b9f15342f385cea4d706f42bb43918722471a934c7010fb61a3a933cc1722dd49963db92cca4c318bc3198ab2a4bf1b243da92cca31316048c4525d8f6a197a929c491108922166008884a49f12cc25a8ba6a48b18f48c3523f8a2a2af23f7c4910fdd48ee259849f153148de14785faa46b070c1458238a3a7174c2a58c389d8b18f45fe4e57a5a2197a6afcad70ba62b726a7c4b3096a2a92673c4a917f9000e1398002886314142184c878c92)) (q (ReplayFast.packedGroup 6 0xa401684688f3b4fc42ef934f0ae601243ce5409871a471a9eccc53177249849fc93d91592314c5548c1115694f66629940915662b44930846115ba4f648c6540998a64984a0493f917720c8c6168ab1096a3b12a04cc5317722aac9fc8c11156d4f3e429885527f21b2c38793cf02661d062ef8741269e0aec15e882ea80f0a4c0fa5405837a3352a01c54f0ae950063b38d0c9823190460853ff8bbe390a618c1af06b92ee62808bb88dfb11841c684590dfa3d5c2058753247e30c237ec38d08b211b421686fd0ead4ff62ef8578a7f70e2c46451cda39a47ca51cc5dd0baa28e29fcc5d50bba28429fbc017005a0e9a5dcc4fd09ee2ee28b4d16927254fd63038d088e834fc43a08572993b18dc2a78c9c971313f45c453938baa4e4a686c4611a1929462ea85dd14a12e365c685af0b6226f29b3c4b526cd2e365c685bb13a94fce321863f16254fc63148553277d4f3607d93cca7df0a641ac53ed954a2b442598ab2a7d7117c68453e780da006c9e4526f89f649ba93ec4f524f9353e9dd8314978b2f146a784c31dc22eda5e2cbc526ce4f9a5e2cbaf178a12b45c453e980da00949df52b589e64ad29f3cba309422f6a9f2c10f05d14f6e20593daa7c712a454c53e1959212a455a52b5a616144495a53df957a29b491f846323b14f769e88ad109562afa9edc4f30a6a49d427653d98a222afa9ebc4d709094f5626084ab15314f4e28a851315694f4626184b1156d4f3e560917f159d4f3619181789caf18bc72b53cba52605fa9e4c317063201bc9dd53c580da01bc18c4fed820e3fb29e1c323277600bc9e0c14b277d2e4625884c517214eee15d82bd005d05f6036806b02f94ece288918c985b102c61653af8c6e19b415d85530c594e6628892b522cd32562a685e7192a338a9cac5d50bba296a629c50b064618dc3368c52a7271774525538388164d529b8c5df0f494d960998316a6a3187423b91e89f333e643474c4d86760ad4626534f8ae24dc42bc53478a2e3c429a2c5a30b3e4cce22891aca5eb4aac1998f98985b13cc3e287650d8a1c042898c2d106204cc30486070b9a4a3c10c93aea5cf118c973528d8ca60ad4191928ca5db1b24395835ca51b0c5c18a814902961af4626528789f613cc5de51958cda00bc15d9194a417233c19d9364a3bf14549054be983521fa25e6c37b08292e6e3938768885f10bc9db9295089a45841c384150b9e2954567840515aa18c456384f30f8a1d948b38abc87fb178460c4387885e0ff41c3883d8a0e1e6e264853c870f4a541c3867f26890e1e21783fd252a10541c3837b090a132c22693970c724a1c2e88389237a439c20291df251a1e6c41e851326aa2a841c793928f3713f427b8be9179a1e6c5cd52c38a264b0a946ca9d159a1e6c55b5287910e30649a851df95962b4c8ef8ab8a4830ccc95b5231850a17ea8efc51526a90ff621793b7082a0dec1fe840515922b442ea851326aa2b6c46492bf027a2afa8e5c4f709fa2fb2600c649278122a632a85570c59221628b851317b51f4627e84f715810ff620a8389070e0064015802d252a113405788a9237a10bc20283fd063e30149c592310baa08cc46787d10a164bb424e8c01110a472c31793c725ea47062db898898032b2c5618a6b0a2646449aa87b727322b4a3e8d295015e1054016844d271608cc46785d5063e0e2401580ad237a01c4202939f02a2477c9c1832d24822b34562851325190ff621793b7082a0dec1c48387003200b494a844d015a02bc45491bd085e18e4202934707fa1f4428592ed093a18f44428c0123824c548e5d3c50bfd470631e8a91159a2b1428981af275930068e093948fa3152c2e98321082a00ac94a80ad015e18bc202939f27650ff69a3841506f60e241c38019005a4a5422688a9237a10bc60087d10a164bb424e8c1315862a3c5658513035e14dc8e583fc982717842b847d1885e46f494a844d082a00ac1c3837b268e300419080ad015e1f442ea85e1082a0dec1c4802b005a4a54226840518264ccc9dd4c13843218bc20292870bc215dc12885fc98031784202866f09e24ef4242863d26ae4f1c9a78c0118254d1e20a837b07120e1c00c802b005a4a5422680ad015e22a48de842f0c7210142ea85cf04664f0c9ca93470a164bb424e93a8a68f02b404e80af268d4e56016863909e24e7c2428323093a22149ca93c6a78719b49de8ac315964f0c28982b5193e4d5456953c7959a13cc56253c58d8216829e1c62f15862a3c5658a6b0a2618f49e0c333251d4e0e9df861f0b4e4e0c35e829106314efe8da8317051a08ca9decac309e62b2a9ddc62f273e1f143b28ac31596459c55c52318a0e22049185399a706187c9cc53b98c5e2ff29dbc5070a812dce27e84f716e54ed62da89aca7671f4410c8c38981b18bc60653b182664ebe1968318a68f1f44340934687fb18f48f9849d095212fc1fe8b92a75b4b4c8f9479b8c8e152c2f3934f076a16ac3cd87310b114eae8c28658a75318bc76253a783a226129d2c50509fa257a4acc4fd12b14e8e27e8505124d4e8628288ee92b314144ac539f89fa1414484539d8a0a242a9cdc049008a122a9ccc5130ed21f646169151a41230ce0998c328b9f177c8a8442f8b9e10bc55852418bce4d3c9208ce2a72f177c2fc442fa52a10bc20a8389089a) (q (ReplayFast.packedGroup 6 0x343c27585010b8e1184440854b0a1e508c8f245c7957a29b45638517106112ce52a85cb064612cc8ec8a3d0b8e49f47d844b38c620c8c5db91d909662efa2e5ca55021a14242e59375276204cc3f48d0f09d613d423083931eae1d443b28cc689d72c54553851709ee118c94684eb0ed21c94659932d14094a361c78a969a1f2aa45638ab50726117c2808d0f153616e44c147e9899a15122e5ca550c620c8c2e587e9251a13d4a00528d976a2f4e27b84b28fd32f4c5de83930fd12c5627b8b148fd314049f545cb864629542e587e924fa2a9a3f4d3b1026618c419193810fd1285e329935c8fd3285c946832d09ee1fa250bc51708c618c454384f709d61c3c3ee8ca526f6285a2e5ca55155214042e553b1821a0c8c28493cc8e6b1cd43e24d5d8c8e4cdc346483189ea117c327810710621264099875f02f21d4c6ae538189ea12ca9bed41f049d4d967cb868ea48f19449ae4b15976a2c5428b84631061476627b8501177d474e27b85011551459e1c785b911553ec69be8bca998f13ac616c50f110128f6a098bd48b97506455445c788c2474a2e1c50b090d12ce28b8fb0821b04342598acb0966043456a84b3147a17541588cc7021a130c3178ac3157218f496191f308c61ed43d987670f32491c8ba91670b8e170c2e54a3d89fa331c08684b3064630b42eb8a3d148e024c31e84a923b130b6663862f021a12cc1918ce7185a2f3a673c62f19cd331e259810d198d462e8ee836ca2a32dd44c145558aaa462a7d8c4630d964b94387832d26ca13aa604c75d22ea118c28b84990d2204047d84c018a2e4542086c10d27a23002086c10d159e30040868a0b156e19046044c01821a30029aac647020e329499bd2bd0931183630684eaa3b3118c8f991518f6a1ecc3b3917522a213aa5bac5d303a22dd2873c54b0ba6439a8c2c753107104368c2810d27b946168ec91850c624d5450885db266d1f4e31e87d2a6ab47648c285d30c624cde2798ec4a64321d454d4befa56e2fbc3ec52c9993e22a49e151d9a30a18c40868a0927c213f42ed8ec4a30b4614086863115ba4ecc55f5185821a2b22889c5d1110d13b6659840b0efe1d9427650e78b6e4e026b2c7030e5533361c993371999296e2ed85d314b5351e27d85131a1a4b248fe4cc7821a2b5a662c5db0c62331c5334c918b5216dc4f64c098ba626149d38b758b6e2dd2600c10d15a12f7e6638a6c9707284c564870515b92dd632c91851a8d20c63278830964f102c8894831820e20c258cd2a9199920c6a0d84ea885b3024216410d906204342598aca90630434567810d15822adc31884630a2e46323f4c64708c6145c66286908eab0c8c01493c0821b04349ba84b30eaa4b0c4188ac28eab18c408693750c6a12cc191851d27a61d5428588870ba213f4364875f164e18c427e86c90fae2dd49c48b1915891d563189375064613f452a86c90d861d7c3aa87e927be2dd63188c2c964f4f7c563483195722b54535846323b21d7c3b3840b10612c6650486bf1536076c4c181d10b72426a3f4cab51552127c99045cb9922172a086c4b3021a13f452a83230a3a1fa456192c316322b5420583871ac92c6619186c9185a1f5c5ef8ca5284a4ada3f4cb8316ea102c9618c2d1aca4d5494a91bd082a11341c490e71701043625987e909e618c452a83231802144c61686c90fae329455e84f30c621f143b286c90fae144c1918647256e4ec48b3930b0d1a0cb435e810d0266179494685470a920c5c593861f0b3d043627987c50eca1b243eb8647256e4c2c58c810c980318c41918c2d15252c66196813305620c5a3f4c4b3151613f43188a550d921caca138c010fd24a3419691fa8e0b102c38247e98fd22c62a13c51501264db44ec517d8c0e45f29d8d30b27624adaa12c32d251a2c927cecf9d0a6d1fa60d784ab0fd1024e2898092a847191c3248a64a4d349a4a10c54b0b95507e38387888427079c109541d83ce162a9e6d3cd277d506e5cd8498a6ef32242e4472d8d9a1cb293ec40b07263d5c93e875702661c049bb91b4a8332b0c55a941387264faa9d9c4632765502e56a940187264e1a52ac5d514a94f6650d8156a5f718c497d53cf8c66468c666538f82f205ec943c03f01f545e61498004a0b315c4629c04903b123168bc91f28f3b03949954741822e14da259c79d159e1e749ec8ac70966314c94383230bbe23145588865157a1d04099940110711e763ce8ac10f3a4e4c6298bb9155218cc2ef8ab51fdf1b2441cc7d7271d1e763ce8c53177212cc1918aab0c6611849e7479da7b220e428e93d326ea0c8c3368c0526e21e740b88c99081641647c481171fdd4db60d7936d0ce120e628983230baa30b420588390a3a35929c8c44b252912ce25993d88e6b1d9427546fd835e1fa2259cc53064612cc54e8aab15820e3439a8acf0816504c93e44b3a7f22ee4a0c941b09662ac4205940b272112ce25986fca8374fe4551851308164d54a058aa0a8332ee45548a9b071a11642598ab527a647e48e3541789a2465aa0ac38d08b212cc8fc8f56a82704cc3ce54118ed21d547ab538f8c8e14549c7540b8bbe1944464940b1c85503e231851123b150364178570a817012461b93af03b1485e0249217074d4fc635e82d306292316462847098bf46d462f8316a79b005c01493cca69f) (ReplayFast.packedGroup 6 0x472e2808a0497fb09040868bfd0c074e5454a8ac923962a0c56883312762144c39587290d9245d4301869097fb04343178c290c7a1efc39192c926324cb419893ef27f226144c184f317f94cb631785dd17fa2d3627e84f716994c6661487b322ea27fc198932d24114b2661487b50c5e2dcc50091398bba1b22892c06d00de46d2868c33127dd41de89c9124848f43441239076a5731ae42ff52a383420c5a94dc331061544f604a80a1055d44e689c868b227949e614182348b9f173c20b429f815e0a7a938c62f2835485e2ef88c9242e390a344c68918ad495626c8055178a50ba925cf5708da48b622f8ab4842f0a6410b50598156492a344d05916a2142c3448241191e48b404c92c8a45b142c5a882af01564b2265ad3e11969416612085df1c8633c69cb885d8d721f52344c5090219148e2ef8572853f02741574241991e177c31b8327048214245b8817b02fe416494d933e84830c9c1aa8c8f0bbe18dca12850b110e1a14a18823b055250b492a826703aa002c98c823919e24ae420291bd245a49c493c826d0d12484426e80830d66148c222885d2546090414f54318bbe142c82cc637064e1a143108887168241642bb5419837a08da82cc32702f605fca0c8738837f18a40df9058a84b50c41938c8f0bbe50cca1a82a903aa50941335435978a50c45a88cc128622d44a198c8f02ea48440cb84d9285d2d460148b50a8670c9c08682a911820da419d82faa6cf01242b84b41902e05ec0bf806d2832036c94d804700160dec0174b3ba6ce2e3259ccb39167612e45a04b39896a2ce2a18cc8f28624e5c2ef8e430ae615e43008551238a0a941d385f5015a011c82454318bbe323c193942d021950be7d58f3b1b560474787542d855209aa7d5cdf71b92048c7d54df7822e04646fb542b85f62302a14c36118ad509e1d385510ae550961b4941f851a08e2a0dd3f91d895066016802924224924056940b882e002a526c2ef149a0baa9ebc50b27ad2fb68b693d697ab22145ea851517d933163238cc4a7630cc4a054e37852207da647ce37191e177c9d8804103b2154c2b85415852a17d2a09c33106b5502e50993ef131938de64785df1c6e15e2a00c3d51ce14ec664793fc9aef187c6bb93ba9c6f09743004aed8caa4f0c316499f95da4ec24c8c33115bd263e4cf898f132136c671b8e031b6241a25c8c4c317212ce625f8b38a7d70bbc9f4c0e50c594f8604d8099069d3b46541821f15b9323e0218ed1191e315a9efd14f203a457a9eec3db07ea3922350c3310d414f360498c86a7870adc9e14d0f80ae029c687532d8126282a71bd32d1c6d4f0e15c802e9da33b4412e8c56a1474f0c85182111c454f0e10382091c81267e1998335133d4f0614981f6918b18f446253b3a7a62a728b2c63d22c94ec659b833515f94e0622c85389da3010c768537b833a0d3a99dd33b15254cb610581ff1c2d3b4619485df0c6e15cc31085511da14c868f48b8fa32e194c17b4b6b971e2daa988ce5321d2081485a52c9a42233040ba528d88c6145c325527d8a1645b401780f1090d49962d7897c95c312d45704e37a13e36c471b51e5857e0dfa8ebc04701f52cae595833515e12bb6199833115d9454628487a481bf037406f862ca2270ae41754c4d989a427c1048e36a2170ed48854fb1951a2a145458a870a265052687c055014a0d3c1744cc785fe4f92626c2070422385a456c62f094622b25e9c3331a8d2dc628486848f974994788433d867a1f2a5b5cb7116d52e3e25e8b8e9737113c2004b8f89622d9a3aac755097612945cc4b71894a2dc251ecaa3095a2af2422c4b1098a28b23aacbb7095e2e3a259ca3d096618e4086850922262e6c1918bd3119e0cec1b482a50466005c15a8b15098e00b41d487552696052435e8c4d0c7618748f987b50f661e043cc9175108a2a8c988898b071e01747354bd3821a2c54263863d23e61ed43d987810eba2f4c2a58a6d198e2b1a5e9c63d26422f4c43a8a6097a721d45e94cc789d62af25e9c4eb15312e6e08684b3147a2c5426384c917362b745098abf154a4d2c1c78133159213dc28b898d03a213b25cdc10d0966132456e8abf14de2b243278463081613dc28b84eb173613a251ecb1517a612cc08684c714aa28f2604d391070d28f66048a3c9967152c43a4a3d8c7a18c46598a3d158d32ce31e86590f6a1e04318854b17fa13dc9904c098b6a2e0e2db897c908b0c8c2a58c9518122e0c43a8844981321d45504bd3962a302415a8323096604342648a5b0c6232cc5e94cc58c8a2f8a659cabf1592145c55f813d15913026259810d09922a5455f8a6f1592145c231935497e30bfc1744be5813602641a84bd397e22f4c5f24b8386464fa433692c8962b0434418c5090a8917262a585c88c1f191c60444eb8a2e13aa259c60f17060ad42598ac710622ac2307cb1517060ad415884b30a9618c42808393196628244fe84610c86183a659c70519892f7e0838fcc97072e0c558850114aa502c5634b8386462c545c1927d14112e0e58a832324fa12cc31e9150962b12cc55485d30c6213dc7624a3d89ee2ff2418c4f5142218c42ed8bde8ed319542cf45cb86660d62275c46323ad12ce25984eb23b22e0c55945c785ee1992275c10d0c3e0c8c284866d0f4a4d742e882b5057a0ac4318938f0266)))) (q (q (ReplayFast.packedGroup 6 0x10dc16a82d91bb2374c0c3827d245d0ece6e3841b06f6371210dc5070992481429f9477024a37220c2c123027f05a42838545098e13243f6851f0a821514915807315f600c40c280b706aa14a40d886e10d6a01ec02e813f08ae3dfc1d988ea830b060c0c285fd196251ec786413f847601342a08545245602dc03183550a5206c437086df24ae0a84136947d196251dc99485fd269600a4066813f0462086c1bd8f5e8a3f141c0b48545098e13243f685411b5248ac28f47ed8a82151424e850f00e62bec1aa8933127a1fb46d4841b06f6369a3f6c7ed016e018c294811d290206c436f86410fa6459461482810f660a843ae8445093552060c387d2a8ff04747895479875200ac07a4a3386e610f41dc41698a0e18e42a284c7099212040b4947928fe178403c8a32a8ff141c2a28541245612040ae81650bfa32c4a3e8da51b520f6c6d7547982ca15142a0922b02ba05644438aa528f217f2a3ec11d1e3251ee1ee8f0aa8f3066c63d5475802a51d22fecf1f1e460f746c9453385660c2a0b4c5070a8a12740b4863d0a6617449dc4533a8f205942838545090212742a0922b0a1e18e41ba91650bca17f44458532a8f30594283854509020dd4263849d02d218e49d485d1236201e45015477833e4a7aa34c07912e13d86024802f073651a27afcf6108363d7aa3ac02b07514796016802b23c90a2e4ad81af1255070e0e1828b03e951ce0fd80ab253d51c6224838102ad51be28a946d835e06a4491437b86f6467a0bbc5e102ed51ae14981fa853b02fc14e805e98871444621546980920782a33c049268a48a60f881d897df12a45f74d0b8a0e48a25e0cd0b0d211dbe3ad87231781146e28d814124ae1dbaa32d16d0909146628c80d6a8c71a0c24347db8dfe1f6aa30c6830a81517e317850524bd511e2a586f30e02511c2b3533f864a4cfaa2ec5e1110d511625194451851516e02a93c901c200ba8fec5850afe4432683c6491a0e47f2a2cc22d02191026026840899db10bc676545780de01ac1308800876f10f41b983b681a303440c181408f3f064c3cf5443865a510aa2ac6471a0e4adaa29cf972825462688e91090b0242c2817c4fd0d913f0e7e78fc31ca13fa61968cc69fb70c8c18b4fbd85660b2242dc45f092d11c6429884d0152029402c80550a4a14542388fe91fb639ca238c853109a145423884a910b6214c426851500ae015405480a50a4a3ef4711811d205d216e02c80572312216c2d085e522c946262c2918888e3214c433884d0a2a11c2a28c3d7226d513e28591d4a89b0e7475d53ad89f612d49d64ed582323b52a25c05700aa18a430d82eea8930acc19782c8a88f3ec40e7821904c551163da87532029510e02c805700aa1954647862905e551062f1880d901a15daa1fc5df287b0e744355421851e07246b345c98ba617227d8c5d32841220e2e9888290f7178c7d8404f809e21eaa1dd32d02194a06318928098e314d46388690a87318cc993543789ee1b0aa18c047238a03daa13c53f0a0e142407c54098a0250228c5d1dd23161a042fe5411808e0e9aa00c1ab09fe14da91dd23b0bf10a9e03f82a6a7db010c0238174a7cf01b4035817a91ab235473394011d0d452e8b1914b07c63a129f2c2d70c594bf6191806d00de027c05087cf27cd4a0e2a8839b0ae14956198928ea46f509c2bc518f89ea4e1a5b1c33114e52d865b085e716c5331631e8cc4a2d3165c3164afb864e2bea824c7b522d228e2776c1a1069d2e262808b88991f19542d14bed865205fa301c4fd19cd136623392108483180c19482410bbe18dc17f84d908262dc226cd2530c06323c1948eed20924a0c0ea84d9124a075c2858beca0ab105400550499dda0904824905505fe343a82ac6030652136449285df191e142c1cd8fb1074600bc078817ea093090426c82f90826142c31b85df231e180a7d8c55303aa15ca776c4d90a164bf2350d2350d42167a5a0c1cb04711a862f9823889b3180c2ef86a10a9e09046478637106e0ca417f841316e213645e28b3ba2223bb420d91168d43090417f86030652177c31b86a120a92ce60bf817b01b63302350c24105fe180c1948c8f0bbe13c428484d924aa2d040ea93e5246e0a5c824941127da18f47d88b3b0d422ce2a08d1111dda10848805049882a4a540158cc120914f965a081d50652177c8e291d7209248dc151941096830ca45a05049815a412292ac5df0c02180ca1b81d703aa4f9419489250a12177c2b886290aa241b4a18817124a950de9fe93e58c06142426c824105fe323c2ef93e503ae0e9c300837919d62f148588e4f223a442410483e30b02271a9f2d1c523ae0bfc194826919ea47140ba814906264f9464c8bfca86b0ae49084b418bbe2d0297ec6030bbe4bf25a0cb412867154c2915431a77600bc0a5906ca84b00bc0a593c8a82317d42fc523784ce48dc11c52838bbe09a413585770546154c11c4b4184d209ac15182388d13504494146039682127434482410a8a04345c88602a837102c4c153b1843e0922964c5b116c13f5e25e8b8c9fa74234778824321b12ff67e98ded1fae367a5a0c241276223242ef8637191e1a245fe8b41147617c49644b41a65a2d045b853b18482177c2fc885d0c014cb6336832316e14b262ef860120b24b2298cc97f071a25f2964c5270a81) (ReplayFast.packedGroup 6 0xc74088887f11b6223c2c083351c31044668e80a1004a07f4051806f0bea04440b182230b0221f419a888c8447384c2e28e2682c738ac2e28e5e8223028401281fd00e239646e28e1d0daa0b1443e40778142027c037806d00ee044430f865522f50446703811100ee0cb42bd83490142027c04a801300de009403681630c5245ec1118eb30cca077c1a787cf1b120c6c15780b90586125446388bf112e1fd445b86310ba6069c27c8770858701c4030806d1cf6378c7078e231c8210f40c58d6c844701c446888df119612542058e7a82c701dc05080250b46420c2d180771b12199470388d911a2209c2dc88a72922235c2898e508223058c0884221804e004c1d44163813e008c087411180e237140358d7f0836371a03bc57b069201c4035806100de01b443481631a3a01dc7038b2d022235fc6dc8dcb1b8a09e422183731b8e02ee02980bb078904460b18d1d00ee15ec035802300de01b40888d8f1bc638cc182827904421cdc9449257194232dc707815902c24d846d6422180e239ec1b9843d004e004c1dc83cf07aa0ea473441118ca215ec0388027002601bc0368443092a04446ef8e2f060a09e411083bd07760dc41e78e6307561b846ac422180da01c46ef806f1c5e01ac6c587372512495c6508cb71c1205643a182c2822315ec035806d087e1cdc92b82210222360418280d30289088621f873b23521254037806d1baa034c6a68335102504462bd843f24f6110c0c8805300c201b413c804f24fe02ec6f040778af601c4035806100de01b46c38e591bb238ac03b8dbf009e397203bc0711cb201ac6c38651004e004c03a92470dc20eac2108e5480eb028c04f8524809f062c0698373087a12542728b1b087e044439b9257028a0504110822300ea01dc02741638ca21994036806f26063acc0b1883f0ac30cc44214163802600940ef806d00de01ac6c38dd91c56308c702824302c601bc0358e050142025401180130406083470c8e3905b20abc7ac8dbf04d237bc08b832901ea36820b1c0a1012a01ac0378821101e2004a2b8561052e3d648c9826902c60ca43f04deb8cce3616037806d103d329e037806d06420c6240fc31f0631000e0c6815d0005204e037806d1baa36e47198135887e04d40a240b980d602e46538d84817302e405b8dea8693204c1a4881f11bd381e051809f0a4d3626050809f00de01b4169917a903f01c4a498e6c86931944332806d1bba01ac6c480a1012a004c037802506923acc0ef8e07103e09847ac82691be20ca40ae87e6903f01ac6c4806f1c5a090c89e8801041a38ea1a4c6510af60284037802500da07d42d18629069245c44234349814200940fa8e1b002652240378e2d04060d249459006869301bc71681b900da37740358d890142027c12190c10e9a0c041a44813a91a5254a4585ad0b56027c01188132922206440f81151012041c6e1481f903e3acc40781af1be1522e0508013004a522c410549591b216b4413549388162342a48c0270026100479283fea91f39dc2bf8e1aa91b208c0508013004a522e0fb8e1b040652260ef8e06a90f01bc71680711cda39dc2e288df2532236aa42c02d00560afaa41c5e10f4952062ea85050d9124865b484ff12412fae27e84f717d551f6064925aa6cb0cc49b29412a8f713fc36454658cfe17e2a24c393110550761c98ab2a7d72a9c25b8ab6a66f261456581d114154cd60e88a04a65304dc54d52a38a92345a5fdc5d317f5493e5cf924f171548be2f28f1082fb03b433d867d0c7205f469c51e38be617ea8e7c65505e51936326941ca2fb51ac8f885faa2b342d47e882c521ed450e03f826aa18b18e41948a2aa187074481650bf8c72429617582ef033a4fac08747a7802e1e9a841c2dd03e9401601f802f01e2022a7fdc1cf230d3f162f185729f7b0e3428085d90b6a4cd27afc19b25453cee0f38fbc9ad73cec6b58e109e773cec102820121053cee839820b21493c961d684c707513c365078a7f043e2b62767c2d925ad3af633f868102f53ae60168025003e005c1918d4e9cb7144c7884e4b8c8214448e74e3f8c8e4cdc3484dd78a1651926ddc047090934f680a845f23c50c2619a82b30611115e2318d3c880f36ec20384569ba7142c2454dbb82ca115a599c16502b63ae257cd0ed0b02429a3ffcb33066a2be23fcc0b500bd1fde14782388fdb19340f394488fd7144c8ba876522fa1a32386c38f0ac91b967cb87ea8dc313248f446df8daa430c8a0858522b11b5636a90bf0afa431236ac5810afe450a28fc51f1d411ad62768e948bfb3a9c792815d1e75147e79a815d1e3d13b678b815d1e55115e767815b1d79101e0b090048767074456b437b94d607444fe43398ff220d41218d1485b71fdc05841b183621b54386421b9ff604a408e8fcc830b0614094811d1f8906166dd811f1c7d05a60fd81f705b6483a09fc4f709d900e601c84810227141c2a240d1864e05ea01cc5070a8a04fc09280b702d201cc57d80390a520d5408b81850436018c9db922b076632c4a3b9329269600a422b818303621b8437286df24ae1ad408980d100f608ec2ee837b0672393420d8e4a867313dc160806305aa0b6428f8e791cb6101c19c451f80c6106c7368e59086e0ce619c851f05424ea43ff451f84da09f41188e1288af37746eb8de100a6)) (q (ReplayFast.packedGroup 6 0x1fc410482031c051fc6834820f1c2d1f9e18d819906291f8662693108f9f06fc0ed47cd8d621ba681282091bcd1b967d78f1b20611ac610782031bd1199e198833315c917f62fe81af0352239a2fec9b5034e23ba111cd6b0cce088c2fe8d6b0cce088c700469f86662642333cd6b041a083c1018e148bfb081c6fe446f89fa2a7221fc1af21ae14da1e2c3dd07a239aa1dec83707490eae02380d901f50d2674083e3228d0ce632088ac85b721dc45b422788be128c2374003844e000c32b807100de214421f892510560c8c193883f10ca087c20582ff21a9089e011801301ea21443f388650816089a122ccfd0bf9089e038806b00da089c122900b02ca3b0a122c07100d601b41138f2083c30e746328cbc832313dc27e88cc822318bc976406180d601bc3e640258dca3292001c00310d1006e20585d526ee13a2001c0030146009c0ab80a3004e000c8d680030146006c03580270046004c037802500da06447598d4500c21d1435f8847236a4f245a380fb0c520d840ba811103c106463288663032201ac011801300da03ec0ba82450a0a14043f9424590860914035806d0026008c07d81751a7201ac036817500e221543f38865035634542e08f36848b01ac0368013004603ec0ba8d39109e21544258c7d0c66311a0f0cd391d7607841d583388323000c051802710d246b492381568317087c1a441618c3e18a42ce40d3806216fc3fc80bb8dd21ac2050c4ff26790186192831f0489013e08c8f64800f0f8c7c140038006001c050809500d6008c009806f004a21a41de804f0ca6201410480d30daa05846a88f590f4a09a433291e903be249407a8061107e02ec0c58d391e9e3cac1828f53023a0b54781418b900a08240278653077a025405080d302c235443328007124a004c01180f51eb21e948f4802500de01ac13481df00c202ec36a8d71107e01b426583c50a3e04dc1f1889e817701b47ff81231e2d01860098023124a03d405086d500e201ac030802500da07dc16c82d30af6232423e8d39107e0b6c0c58e8f1e423c747918f1f1dfa10f41b9819104f202ea0c5c2db060a062a16dc06f1e5a0474782418b9e6604747844161900a013c1de809501420abc1078211009a01c40358061002601bc012806d03b20b6c83c907f201e41f476c907503ee0b64169843d06e60f8c05a857b1f6641ec1dc818b04f21a7a069c805041e08440278653077a028404a801300de0094036866501a6058415781d905b6403c83a82d3060a41ea0b0c21100d6008c009806d065203d4333825b10861f9c0d38f2f1d9a058480146678cce210a39dcd491e29199e009802301ea083c035806d0fce069c10ecec71ffa058479440d381a60d3c41f40d3841e084402680a1012a01c40358061002601bc012806d055e076416d900f20fa3b6483a907f05b20b4c21e8373016a00c47d9930320f6223c0c580d3105a09e410e9250809f013c1de82f685b7028404a8013004a0abc0ec8222809f006c04f80a3012a028416d83bd00e201ac030802300de01b41a88d450cca187c18e81150a4e17d43338209213a42cc7db90ad1dbe404485590b70afa013a333c09f0146149c0508351101e2024405881b10320cbc93b43bd9d66199c00d809f014602540508eb305b6004c037802500da36148bd861f0cca0d8408881d9100a088e1048211041e419a088c06b002601bc0128261077a077a03bc4ff03564bb2001c0770222000c43485df0ca647a4111806b0046004c012806d02ea10fc39c80fb090215e236ac2b5224915862c08e768447217c009802301ea009405081f704461f9a21fc32912490d3e037806d056a0c6a111c06b00da207476b851e81730584764400380ee004c01293ff03b201dc088854f191e000c43493ff04b623242a78c8f0caa15ec051807100d601840138023002601bc036866505a60b3ca058c9d26a2249407d8d391b4235f46cd8da51b4e364c6d4818d04f210f41b980ba80071954050809f00d6008c037806d0bbe23249ff8d1f077a3464133834f0cee0ca4434866526c20b3c05c8c9d26a234e46d08d9d1afa366c6ca80031b25044603b81110146028404f801b012a0b6c6b8865110d1044621f80770222028404a801300de009403682af0bbe37ac333835f236a07643148572822310fc037806d0222199c653831b06c2088c30f866511b9044603b80a3014221a42e381110bea088ca43451f9ba2147a1dec06b00de178c1de443f98ae01da111c0a1014617d401281fd291e160411143c58fc21fec2d987f0877b0c8413343bb8c3e46fa19cc06b00da05d40388f471ef6158c19c8ea2875701ac665806b1d4a10847be43498bce43720b1cf590bf101de0b180770142027c1d5834911ba2234759834f11360cc40508013004a07dc41181df1c32080c70243498756058c03b83490b020eec2d688270142027c0128eb3069e07dc40585611c310eee050809f004a23644448eb3069e226419881f71c310eae0b1807706920284009806f004a01b415a831b03c2217c2c083ab106a21640fb8dfc875716b4402416380ee0d2404f802300260094111858110fa045441181df02c6041c1018db485870cd494742238142028c2fa80a1004a07f40388e1d00de088c713857d11b5058e2c088c28223187c050802503fa027c037806d22f6) (q (ReplayFast.packedGroup 6 0x3a84227844908a23aa47518ead09ca17144f340879d4a023c74a8409044a3a5c0dc843300a203847478065001e033461d82291d5a114c2268ea91d46063c272811506e6035c93f86c70bd21b6493d80870b06161c0a28141076e104418384930b8207b2114c1b908660384747800f1a52161437a884b0e7a063c1368ea906e6112c751422585ce3a741148e9b05aa0892114c229089600a4217823884db138c6be422981c23a3c032800f0866023c74a805101ae1b641368ead24fe49ec06680291d4608e418081451d52113c7508ea50b0a08a46be426d819a00a4229844d1d5209b475142e781c23a3c07180cd00520cb417384350db21114229844d0b323aa2222c2e708120384747832d011e3a5407280e3005230fc61e859b0af616547508eab0dae111439bc18d001e00ac42586eb887a1b6e20b8ea28daf08246be459b8bea0b9a2cccea3028a0c14222459790263a8221ac2e708120384747818d011e3a54028806501ca038c0078c3f187a035c7528437086a3a84751859528e10b9e173840988123a92222c2d31d2d0c362228441111d0b9e75680e11d1e0634196808f1d2a0144071800f005600a41698e9703720c14173822b0b8a3a8c8cf868b1d510b9e032800f2512222498e42d384723584119408f90a2023a13dc5930b3618b2136c145060208e2084c069253d023e01481f4801f003c136802903ea003c0478ead05020b4a048c2e70211023e007826d019a00a4047845108a611347528ea11d523a8c04881fd0582045413d8e8d092a1e7c173d1ab076d09ee014800f04da02440fe8c3f187a038407282e705c63a74a10827a822b0f746be4091811e1144750844d1d460dcc2298ea91d4a003c04880cd0056005400e8023187e30f42bd8eab07b60ee439b9257022a0c049dd8145026a03a47474115811e15ec2268ea308a63aa42288ea1001e09b4066802900d208e474b82791d3a0d4c36d82c116363a32047c00f04da0074011802900d202c404782391d2e09e474e81f7022a21fa047c02304da0074007802b002a00a461f8c3d2776023c0fb81358b2245a2047c02b0602003c13680cd00d203940748e8d082e3a3c75185f50af616647508135030502366b086bd0639003e136801d004600a40348e9504e209dc74c8e97001e306c119400f9d2a09dc74b826d005208e413f8ead089a3a8c2288ea106e6114c754801d04ee3a5c1388e9904fa3a74047808d019a00ac00a802306024eec189830d1d1e051436b906d1d2606d400780351af910ee0c4888c84f709e474b4265821e01a66be80691d4a165c75080ad07e60fa441f8ea680d33a9403485971d4210d441a40699afa3a4403480651d1e065c44c40699d4a1024034827b1d2a0604755820904ca3382204c0c51d2101a66be857b0b2e3a8475280ad081201a41e38c5b06f2332c751440984f63a54132c27d04ca3a72034c57b0876165c750827b1d2a06041fd8eab1d3e082401b840900d21baa2cbcea504f63a5402881810b2e3a340ce8197033e3a747478ea91d2209f403280c51afa0f744464265833a099241fcb471d3d1ee60e4823884cb099474646eba8e23a8a13dc6a9015609ec74d42d385a63a72354ce91112e3a322cbc2651af910ee75381291d2109ee16c827a84cb047474841eb80b2000c0588cad04da0a441438e971d2a3a640dc826503d61bd4375883f0f7109ee0fa80292655099600185810afe3a841328eac8307149c75441159afa16647508eab016600d41f1820f00be1aa47528115086e10ec75085991d59045674880b30132019c61f8c3d030609e413d8e9d1d5a16442cb811511330474746411585c604540c3c0e327d1060e026811d05423a340c181871d1e3a741718c98912f04746be488f9d4651c4750488d88722ffa444c43b1d4921fe74d92631d2521f630088778cfe1512432c06704f249fa42fc37f19452166060805e90a30b6474d42d385a63a6a425c06721a5211e1038eaa8e8f3a743a38e909087030c748483f8b8a20d68de8ea2905b060c748482b80d210d4670422583024a7a0d8c22506ae061c0d848199032399c1ee913290330f441eb8e7e880f101c68d480990122bdc19a8b3090130ccc1988ae68fff1ffc199833115d1201681f8ded02423e92333c8050662199c1998ae0900b2cac25a8af5066a2cba400c121024e04a477f47e786421f9a3fdc8f901de28123facccb1ef91ade35b8f8708423a9235bc42908323a8a0e3c02d038e148c1d646ad901218d415482ff0c721fd435692870552332409188188d5b20b40608801100a00d431a82a904760bfc41587fb00f61adc356805f041e34fa3fdc63502b21fea416c63505520bfc69b482b8c6a0bfc624482797062a7a411c049075903f602380fc904318d49564805855220143fa82a90c6a4ab431c812319822062402c63510091fd631a82a905fe1fd240ec9bd096a270a3fac8090fea0364645811d19911fd640482a90c6a1fd240dc4510bf1206631a82ff18d5204e2288156901f2f8c2db89de9017128c5c94801901620041e786370c720e946a9480b8c6a0aa417f880907de34fa404c2a90c6a0bfc60f480585fe3322400c80107ce0fa461a4801879e18dc31c83a51aae0fd461347fb8c7203e43fac2ff1992048c63547f389fe43e23f8c7f1211a42d41008e528fe3) (ReplayFast.packedGroup 6 0x197c27787b504821e0456a854910e9069632e8aa3034a243c0d3827515ba17be26284ee84eb197455186510dc22af455894091a86504a0d2c57b0662197455181a515ba19443708abd1562191ca04875122ea1a440d6c517158d06961988aa310c2218c32b863d098a1f4c462824123e6111c56a87bf0b6a1c8c6a592ff035a069413a85ee89df243c31e8505108e1a8c54984ef1502243c4288abc8d47197455186a309e2141c5588ac709720e342308d090ad64fe2351c65d154621dc35185bb131521de32e8a3c8d471a8c43b890f030618bc32f87b70a0a1b0c9fc85d9236218dc56a46a38722220232ec3910cba2af42638ab111122b74440890f0a0603bc35182268cbb22241c8853d158e1424487850715622b7431e865c91130e44266854290ff12a455e44ef8cda178419084ef1562192e31c8c6889df0c842f0866d0c7a18bc21e86ad0d0a2dc48f984f1121e1ed47628ac70c961d4c3b38f571a5e056c20f84ee8c970a5c154864a90ef243c336923318c22a0409b8ac690a3069c8b992f128250e463ab85f907222b7428785e510a2151442cc49d22c921462f2839115ba141c5588abd09462b742879164908f4fe49dc464ba5622a4a1c8c7570a1e2af442384c9099a2ac4551864b0bf2179442888590ea20e448e393fb15a921663238c8290a3211c26485011561192e55e884709922ac422f84cd154612742878ad90c961d7c3a99408908f1a6c3ab8846909716cc4c5484390864e5a423c5f91087114c91d47578cfe177c2f08ad514222af40c18add0fd22a8c2a284c9156214041c887570de6459c4c54183957a178450885df15aa174443b81831546131c55883930a0251120c1c49d157a191c1c7934d030520fe91785fe861b0c348a247598eb21a4c18a424f80f214148c0824e906b1774a3d4833898a12c425e8b86905b2d448db4805a90a286a166c1e7020e0b323f5c0470902471407d479f85da0bbc14880868edb40ac7db811d1c2d1d6614881fc8e8f13248cb473d8c5e4b72295c331275230a43e987bf0a561cf2261c4c318511cf639194128e6f04ec2cf46f5893e06d2376c331256d1bae8ee80e68dd3076c0ef85e126491836258889c861718a415c82b7105e3aea11fd2090fae1c643b3860d061501ce039823f048d1b8e50d91ac8db72a7c36bc393152d1b1e67786c7071a2712363c39319dd1ac648680ef155d072e2ef81ca8d5f106420f876c8d5305ec01f81788d3b057ca0a83148bdb286c1e445e98a263e722e0c4f30a261fac3b985368b3711340044183830616d49d545998bc221c22c3d37d0acd0e261c484148b07160c2c386e90b2e14c47574597a0e2082470745878d62083c1018e230a62387a2c1c5832052426c29890968b07160c2c38201206214c486645879bf614c474445839af2431a2b5c5e12661138e1c985648897190455a4449865205e2222ccb10d7a473a220c759062910f62f08600886b00ac00c80f4886703bc484442d955203bc48344119dc2104425e84c3175d0d96340836488233b845ed8ee1096e2eda204c2b528690ede8d783b71e0e049c6de43b78242046c6cf4373864e0d9a186c81907d239c2183ccb105d90bc627b85d5081610b422b40cd80ae033213bc27710950b9e10d8804851f0e7424486271d750a1e2f1857684db186c30e8c2e84cb118c600422b866a0acc08384b1059508a610f8308844b16dc4ed41ed894606d20f5c32d1189074e59085b7133106e69498174836b117c1c9850108d9063e7af916a830716d42b54145864619b431c8a2a82832f54346413b8c52186c175411581f22ff2084c0c905e1039e193836881af06ec67581db18a62322007c00f0d5103360dd885e816712a425a8b66811f08040da803510b2074c37186ae810f483c0fb4069a8ca1502007c00f04c9016e07380e904f5003e354802b00b63ab40348597010e016c75682931d2a003c1478e9705123a64423813b05820422007c08700b63ab41498e9500a2038474782891d32210c04780af00ca003c01592a50dd649fa034c08700b63ab41498e95051e3a5c1448e9910860a5474e80af01c23a3c07280e3187e30f42bd85951d423aac103873680b7021c0348e9905060a1474b8e9501661bb402d857b022a401a02dc0b30dda021c0348e99050a3a5402880e11d1e0a0c74b81b9011e0194007830d263a03347508d2900b635f2066c087015e00ac0ab40b381c23a3c04380691d320a1c74e82831d2e0c141428e95037202bc007802b251208ac2e286da80d301a474a8e9b05b20422034c84711120144421808f010e03847478065001e4b1434e92430e8e02bc04d828d1d2e06e469480691d41023e070882d1d1d01a603481eb1d55021e0478ea3010e00ac20b408f828a3a840c78ead08820504011801d00d2021c05880b305ce3a740478e9501c23a3c00780cd0056055c2bd80d7030505160c78ead011e3a542c28144831f021c1738e9d01ca038c0158c3f187a50542bd85951d421b6c0a2c141004600740348087016202cc1738e9d011e3a540708e8f001e10f441680650bda0b043c140d780a201940c785ed01ae0b0436c8353060205120a0c08f1d2a045636b8eaa810f0b9c74e808f1d2a0384071809d0812089404388471d323a6c419836106360aba043c409044a3a5c0708e8f010e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4104777815d20312b764ab8517129d2b662ec92e495ab0c8418a4091892a0242567d16d0915239e1e0805b005d1fe631388e68b0b419482b85852061010602081de888313f49d0404f809e3912019c05f0ff200cc00740bf88820c72000c271017e000414e482b84120fd44154ac78a2e2ada55ec31f06292ac68b791772555258e4b188f70b5223ca4b1c5ad0b6e258a498c5050a0224c2551d12323fa42d2549ca93094a12f458f4a93961612c458b4a81a7864f92536c19d06ce416244cc89902e9296e5c884ab174502d605e80b51da5295e0d39364847f178c11f887b105d161e2ed829903a2161a51ecb91173213045ed4a2b8c3e18a42cf4a1b94b6295c2eb8bf894231a049ff89e784b618022d3c6e30b4d26d63188bfa9323264455085bb1311130e2da85d909850d6e198835a9333153432641378a2604da4c8c5b124c9262e08f8d9086b70d6c97892cc847f08fc2b84927924e16dc2dd8b5e924f4ed44db49218baa517a11fcc1d03ae15e209bc13709f208fa487c0ef14e923be48880ef1565239e075855491bb06aca0948dba2ea338a46ccf3f11af3b547d748d19242140c27d8926919b18a415c940c919706ac9b248c79596242c0d58a8e917f09f413c909c8f3f0bfc3cf48b7923e06bc49b46a18c52187c312862b03921a82456c4630a2e125a454c335256d0bc6288845905e109d62ec82748de71284379441f835e107a453c64726e50f161ed83c4913f175c9d8445789ee115a153c327054d12ce2ad84b28bdb18542f6489b80d6349a0bbc2a902ed1fe601887f890eb009c43a48338bc220ca44cc1972471225e19194249127174c934470589ea1c12447c5d9279d15a62ec856889d7191c275487f8a02333243bc11b1bed21d600992fc90670c94a16475590661d52428c4f51a19212e15b88a89033177c9ab48158b6a4bba3f9c3790706122a3b7c31f27911c363178ac887c301148ff41718336036c0b8815087b318748dd43d38bbe17c41e19356861b0c3440c83e107b20f4c732430d861a1c341f683e51cdd1c3689483f31cc10c36186912a8d5f205488345ed8c3618a431085ec8a5b03cc078855489d30a440fd44c38c5e1b0c60687250c0a21d2213c9d70b6e2f22202c6cb231e1c3c35784e882d705ac567923f0809107ea0992f1098510162028add02d62b3c43f8abd10a2101456e841f02d614b4567441f8e1a2a4c0b581af159d101643b84051562107c2138ad50726463c563442782d62b3c55e84fd10ee1c345498c57052e145421f441f82d62b3c3868a93083e06bc55e8405156213f443b85d1084e1dba2f7c51518e1107e2028ab10bde17440b58acf09fa21dc3868a93157a06bc20f876f8ede40522f7c405156218cc0b58acf09fa21dc3868a93035e32ba20fc16b159e13f443b841f27322b1a202cabd0e1a2a4c0b58acf080a243c0d584fd10ee212c3318aa308b24e043b9877d22ea1c8c4c587f325b60a5c50885e10c8e4b1c9b94405957a21dc2f78aa302d62b3c27e870d152606bc9c0877d0e4611645639399080a262c1ad92db065a284400588638bc243122f7cac710ee1c34549816b159e198c55e865327a6118c9aa8a6c865f0cbc2f7484b8e1a2a4c0b58acf0ca629b441ac51500491c3641a8a6d0c92218c2f2816b159e212c4878abd0e1a145496f9372906b15ac7598add0c7a18bc43185e502d62b3c425890f142220d43eb9373157922360fb8ceb0aa615ca431c863272e2b52444c2ad18ad218e43188778e1a2af2431c6311096243c428816b159e06a498b8abc85871454161484b82d62b3c91f8abd0e1a212c19688630fa62b72431c56b131605ac0868a811422212c1968851159e191c95b87d70fb24a043898eb315aa29b462b8f3b06c2351456c484b864e05ac567933f06ce0434540884b05ea29b4430c1070e15212e386933f10a22b7432088468a5b4b4c296479b8a2631c2374c5e105521ba4a1647658ca24a646b88e430526489a10ac5b103ce08523abc45f0c8212d427d91f3275a1ed43d987530eba089c08b84988e6b100c3cb84008e1b05ac2558ace8e170cd415994548de713ec38540258356009236ed3b90ba217e2351c1af096e224a32ec1f1039917be1598d2c89df191c19892ff1f2e1a42239c4f9026e1cd21c8c1a7282509d62808c40835b18bc92f41a58c6e40020c1c4b117bd05ae1c8816b1562141c0c1879b15b9060e0d2818302d62ac40a2865d0bde2a8a0b5c65d154612ec0b58add1f7a13bc1208ad482d7197455184bb0a020e3431981a5035a2a4c0c18635265a243c0d380ef08e64c9c3a8875b157a1d9436e816b084a4b9c56341838cba2a8c2e885df0bc2060c56a8add071e09d45588501097650e425992e884eb197455184c90d362b1c56c84f70de506b63ab86a315ba18d418f866d0cba2a8c6348ab1158e0e3425d8f570ea21d7455e86470ad613ac9ba8a6c834b2a040d28a930d462b747598a6d066a069454986a315ba3acc55e8a6d020e0acc0d68d06834b069413a46f38c6216ac2a485d923461c3213ac65d154609d42578abc84eb2b6413a8add0cba2a8c4258ad90c8a197455186f30bbe2af41da886115620e3428081ad1a792186264928307924532379c65d15462b5431885490bb21c3437986c510a313dc56342758cba2a8c32b85af098a) (ReplayFast.packedGroup 6 0xbfc88086c70b6e16ec54f4c499b76121a40ec6571882493c2db881c90fb0d6414b887c988316ec2da84b913a530fe1f0848a987b29cc2da8a7c98772cac617c4bd09622a9a613c5f1078616825f7cc290f661d748ba863d17de229c28a832d0bca28ac2d083b1239e040424d4c1d81b6055224bc4630caa307428b8629092d157e32093b90abe51123abc5150ead3086285862b105e0e7c61044978c7a1954647859f0762179424b92bd1e21308e07883e0915b145c32091750eba3c442be88ac983f17741274c1d8a2e118c17582ef065a040471f4c1b99620bca5d7c1f1191d2e2e078801096b702845af4b2981b2091257fc3430161296e28a84a922c9247e282891e9153141427b89348a670bec081401d803a29845728c290f6a1c644548a73066a4ca429948a9923608ac499480b90162e2a28dc5e50cfe17ea081c05706e632140d08880803b00740818a5b18521ecc8ba88a90a3629ca454cb05160630a43d991750f6a2c045d78e5b250217949c58a148a372a744548a98888f174ca234103820629cc1158a98859716645fc4103803a2c14583863d02060cb457f805882074cfc50a90e71325016661687d2803b1a7c539801d1652107c54e401d94c229cc34f801d04562d6a00ec15918362b9429482b30c5e45bc6438ab105961ed43db801d088e08ac08187192536016428d4c1b84562e4a594cb5d17de2d6a458c513116109de19a82b30c7a2ac48b792670f6a1ecc3df8c8703121c643888723088e0c2416492ff018609da34fc69f15de1a7c19a8b288393072411b4c17856a067c0cd808d05e5300694e82f297ff18c468b4bfb8bb64db25fcc639289d2fde431810c97c7113c3714bdf938613cc4e04bc9953a339c54c4ba58b622e925d7cb0309e62c025d5c4d7207d2e9e0d792669733176454f4aff961212c457f4b87893a20c2378c77f0de23ec227fc91709fe2c0a5bbc21f16ed24de28284fd126d2e0e7789119085244125b3c17f0086097a598c1d1153d2cbe597841b08323b9a597d0fd08523baa576c38b162d2b9655284b115312b3e8f283a8830b061481a4a8189e6392a52dd3e3153928f602183a8944f32c40bc48e7974212a45ca45a7993205e20c9d4850dc5033e313862b0b4d02460c980cf0121235e06480888023004456748cd8022239a3fcc0110ff10f8600883e0847f004411f476f80221dba452c0111501228e00888cc8a5b0044296430b80220c2a2aac0110aa91bae00886ea90bf004442f489d80222bb244bc0111839224e008900490df00447b048678022375a429c0111a9d2136008918a9093004444b433d80220cf2420c01124f920be00893c2905300449dd482580224f2240bc01123292046008882e9007004460d47b180221ec23f7c01123b91f96008919a81630044058402f802200ba3e6c01122d91e561d784b28f13069c1ae4769839e4bea3a6c4d10d3514e6684860727710d8e25e83628a6340b4572878888e331bc34d43d98b6e16a44e3436384ea49720eed13f2262139481041b789c64aa40da419594b628f20c3d2030a7100ee01d8243036e01ec97c874c820b07c43b440a9830e043a052c50709a90046008880280b31764a1b4057864e0db2008c01124a5015684c8e8504024322010cded1ca214c4726401f89fe473200ec105032a0b2a008c47100aa15ac008801f00ae19fc00e81d901524ffc91d401d80ae141c2849013002200841d6801f03ba007407b87e510523d0c7a48429001d015e02a881700b2015c0108011003e076405283d90fe20ffc1b18fad1e49029e2529014814b01641ff83d90042004462b8f24812f179c4494055803e004402a80a500ae025c05382af03b2088a306c6e1099218748d0405580aa11c210dc7cd205237ec100903080ab015421e86ad0bc2205c5b8881700aa1784325821b014a007400880f70fca349202ac21b087a029402b8055219e1e5469287cd11ad086e10d8841034e06bc429860d0d060ca43f787e905fd183642081af10a6069c21e86ad0bc2086c40b8b710fde289c1ec44918bc64312052c491102211c442480a5099a2092052c0a5109a029424883d9114a228c306805700b216842f2849110822ac4462944310dd2136248869b07b2228a052c0a7014a21348f4865306a21244420805900ae01541ec886f113a0ccc0838fb91faa16047ec484d904a2126987821a90770ca42f1915087b30164200421b80aa0074008821b08d603ec5fe421b90920f64929884100aa219c10d81831099086e02a821b00ae015441d884d05d245cc1968c1690cf131c23843d987b2219a57cc48123ad0f6602b805515f20f64a258d051a1d2be659880a7014a0d44420805900ae12444378333165e19943288af911452cc633584708a7b141c29e4b2f80ae01548ac4b2d84163882595c507242527d64fa8b2b17ee16e45d54b2b8b6616b45d349f5939627d42d589f8878b0f14741945122912c86314861f0c4a18ac2d1917902c10f168ce83c51ce92c6e1598a68962f142c2464af78c3618742658c2e95eb140c077822695d3154c0dd85728b9331642e4473ba0863f4408e8e5282cb059439d495192a2145c4a646db8cf217e210ec6db071a2ab20b2c21d02ca056c75b4ac7a7a62b1c5604ae78a0e11a2572c707113d102611e8eda817f102405f921095c3)) (q (ReplayFast.packedGroup 6 0x440258bb90ad6295432b801108224ea2008c1610caa012c0a3863d000615ac52a89a30a0e122c31384650a7a12349a2850f093a07c435e91650022233c2f2860f233228ec354453d809615ac52a863d1102197429e49a382c229540a3863d13462c5c5c8860e8dd30c943744b4d895a27724f1c33b267d268e0a3858e82c30584025856b028e1474283840d15d62bec3fcc5450e6f012c2b58a550c7a197624e860e82c3197429e81471722012c2b58a55028e058436ec4f1275119760a3849d08fa0586025856b0c7a29540b088810c1f4ee445485938b7616d44c34161a8ea1e9c0258c290f6645d42b5863d0b2617942f9868f04660584193817f065a05e45758099017d058652a81608b27012c2b58a55147617fc1568aeb02fe05860b093a88b1f195c26b414782c6051a220c9590b6e11020a3c04b0caa000c2b581db028e163c19d83430b262d240f187ef0c0219fc2438c710c5619743e645938096163c24e8343065a19540018b490fde17fc2f288c48b1f051c025856b03b619542c78b49252a002c20185918caa000c1cb839f105e320c0f88105039a0bcc0f48cb12695163e685849d009615ac52a87d12751051e02586550006189c0a383430b1e2d24243867f0b25163e24e804b028e0d0c31486271a1619540018b490fde17fc5ef85e50c52163a0a3c6290c4e342c0a384890916127433f85f90bca16442c741478c52189c025865500060e7c2aa8b49028e321424382f30cfe042c2c9c7ef0c01051e1cf86551692342c24e847d0096000c2aa856b028e32c408587ef0f4605e42c941478096000c2aa86290c4e15ac8e787f9179e1fbc0a385928b1f30a48b287b30b1e276428984688b2718f452a8c208b1f195452d808d8c1e0232234c9db0b6e2f5a080d04b252102364f18be6809711a4046804b02020cb42f28be3080111a60018655011a11a432b804b0be217cc080832d0bca0bfc1e083030b1e164c9f0891305de20bc5f18c708b2719b415a90be82030234234804b1656040418185e50802126e24e8bb0860f000c401843c8203195c0468469009618f42f282ff0caa000c17582e924460eec08083b1078220bc5958c71093a47cc4d187b30eba2b1c24d416396561472025cc6f0cae023423482ff0caa0c1c19686dd1656012c2ce8c85093a2b1c3e9404b8cae000c2ff808d08d20bfc36e82dd03e207cc90e86390782164c13d8c8302c60e7c00188031136100c0ed847900951b7632a80030b3e28ac2ab82ef1962067451d85ff260a200c9df43078cae0234234863d05fe195439b85ff052e2cac5f8859d190a0c1c24e91f30f7e1c8c36e8b4d25fe2dca5f8c65705fe1cdc0f985ff02c62fc2641c6390f9a2272638c39f08052fc60018655011a11a432b82ff243a1cdc0f88a3b0782164c5f88b2b0bfe18f431c880301520bb4417839f0806295424e8c21a73e4ee25f8c6390a16308431682ed0f9a32c435447378caa1cda0b1c09902c52f3e5ef85fe97632b1c8b24b498be20f0c5a483890b3927664ec8bce969317c41e1845493b316dc4ec482b8ea61bd213ec27d105508961128b490b6e2ec25a4c9cd09522742112d353094612d41124469811a195432b8469169217c41e18c270b3a134c6424b4988d2195c5a484d317e20b3c17082e697e311a432b8c83237219546384b49990611a432b91b90a4a067c5f846e78dce0ffa4d1cb6f118a0cc45a485b7134532162c98400990711a432b84d305fe1044632cac7223530f61a28c3c989b29549d44c3d868e02c25efd291026a2cbe33c8600934b19d41e0859501ca2b9a24bc303239d11a60468bdf0bca125c18184690a1e21642004469892e195c17f888108d203e41708bfc884f109c614446997be023424b85910606195c17f85e50caa150433a867b0c5a11a461e82ec88d30394234837d07fd0c1e15a8306892f195c17f8bdf0be6313415a82b9092e3bb4174819f198d125e2a18bdf0be202342f9865705fe313415a8541252a19fc30088810776179424e83fb134a125c59f49a581f2195c17f85b70fe222449798b2f1ed9125e4c08497118a0cc44d24c4d8cae0bfc5ef85f30be2179432a800305d60bbc489840d187b0cb42a18be3893a23125b7c9b10b6e2dba5efc5f90cfe17842ff89ab0a812cfe4bd85b7151d26ae14f90590a4d05864ac85b5126d02360b085e5011a18bc6208f1122ca1f5c2628b99153e1b242db8bde8c2b13c45cc87c482c302346268639124e185415a8a2b02c20b7416786950d42147462090f520720cc459f85bb135518560468c4d0caa195c30a84d70c72195c00182ff1722319469d8c3d17c6167261ec50b0c4e14b42434615811a310432b82ff09ae2e4488d408d924e195c641849d05fe18542f288c50662023415a8c3c811b12742f288c506620cb432a82eb05da32c40468c3c8c2b32142ff86550c2a07cc2fc840d1eb1321e7e5811d1c9932169db8c4c9907044c6264c7185fe0bb40cf852698834ecc2dd85b5258627aa183c30701190106131804104cd202e6208c710b6e202a638c9bf094626f230ac5a11456167c31086150dc631be057809d260d313632b875509aa3132634c5b5134d319681f89270bfa16dc2dd81af173d31663569058884f295431787b50f6e31642138c61a90250dc4a04c598a021b22626c3a50cae) (q (ReplayFast.packedGroup 6 0x2442c788150bbe15c49fe86290c36154c05f834311821c0a40ac0f9076d1b9e22c83bc8c1f000c3078ebb009220bc37382f28c1f177c314860e837f0cb41b092c7118904de00885df2506000c3ca88c1037e18dc31785710c42154c1f080bf09160cb419d84f10ff2203c2d88ba1173a24ec09b8b3c8c0718a4301480f938e272414189c085e316ec2d783bd13ee277c17889e48ff316ec2d783bd135223cc09b89e48f2b000c2bc85730f170e8c44b45918c52164239bce4f1ede048c81f40bf85d607dc9e082a5017d1c0e5a8810e8dcf177c57493c127160762354c2f302d24f0415285fa8c1f154c17993c119d617ea301c61b01ed16a617f80f91ede40fc35885b10bf916460df857281ef0bbc07b82ec88571454a004427850a05a21dec5bb0b5e27b207bcae91c6d024632b80110bbe000c32a88c927fe153c02484d717220244941934503e2184c64140918cae00442ef824111924ffc5c884d70092153c32a82c1077a0e9c61b91c506f203dc3098d71208e32742f282cf05c244248888e4f1ede3f348b283e301210f66336879485071754205935883170e5c42040698bb240ba008c0110b5210ac2d485910b6200441ec863d00d2109c301896103160c8c28482b50a82143c3e99165065a179418a85ff0bf210341418f588c07051c2d88603034e4ac425e8b2b178d180e14b8299087a294a2c8c01100d216a40a383d9031627c43018591265a17444f985e7085618f49dc91650a02143c68589d28c07109c47881a70856141431e92b127520a5c2e886008b53004435445918db62cbc356885c822318bc36481110fae0a5c41f442b8962183a0c5c18b002201a42f283d9028e18f421585910b622e045ac833114ae23145c389608b2318f44d389b706621a3c46287df093a092a215c5a90b6e26a44dc8331118a12f459589d484971c8c43e418b802201a42fc85ff0ba2178493c82970c5e32d4215818b0b622e045ac8bf50496294a0c5c9a7136e27c44f9896f0662062a215c62f0b5216dc4d489b913ee25c4125c33125fe464c10f872b21b61c0c215824a80ef18bc22080770b2216c48c98b808b23464c4db40778cae18bc2d485b71922258c03b89b8884f2e042d889b680d30f64008814716560f6400880690bca15ac21388811062143c42c44278d52242c21384bd178e16c44e944278a0a18f49dc85dd141901a61ec8011028e15ac00185f90bfe0ab4034859110e2066c3f7844f084e2bec57583fe8b2300442ff85f9055a17442b580f901121aa430788910672003c4858079146d0f6600885910bca1b9a1b2c3d90c1e0d944ac8ce687b3324430183d88dcf1b9c6488a5b07b11b9e3078a5b06cb0d944f546dd8d522b4c2d889868d5316a48e0460f93ba16c45ee459da70a2f9a2c8c0110bf21744234c469277a13f464844698c7a4f449dc43d98cae16a440743658b622fca165c417005a08c20a3c81507b220545d289c4817f0d942fd408d945a2e5c4df8b751725012e63489a08023012c0a380bf00960234008856b01f20c9c4408509059602640cd80d190da0342165c04b011a004405f80f910621274440850f0cae4acc165832d0fa5109e001809d089e1f944d180db0b310b2e418888100061bac22786e709a902fe0468507009615ac05f8099068615145958541093a066c9c8863d14aa183c00582ca817f023405f832d1656044c24e80590e6d02fe025808d0ad6141c0088427064e03c407380f3055a49e494980bf02f5109e046850716561fe2046c04b028e004402580ed0c5e15ac52a808d0c7a109c40e91f30f6a1edc3a98a3b0b7616d436389eb24de274a213c6390096023431e856b0022109c1a180ad0caa195c00184d71722184c23483270a1614b40738ae306ce167c2ce82cf0dc511a652a860e811b004432b808d09a61e2c01e8402811b012c2b58427068602b404c86550022000c31c808d064e142c29680f301ce4a4c0bd929500162b8c2cf859d020a2332046c04b0ad6076c213801108d212740464469868602b421a940b0ad6000c20180470b2203d44178c8501b2473a046c08d0bca2ec2046c011084e012c60e856b03b630a43de87210f66012c28e8011068602b432a86a903463b3c168846917de0232234c46913b2160c62281a911d5109e02586dd002215ac52a86570c5e000c26b8b9118521edc4f191c301f2109c2ff87ef147616ec1868cdf0d8e113c1b0907694772e2436144278bca17c421388c493c71b745c8804b0caa15ac008865709ae184c61487bd0e42076c31e8a55000618e4307852d01521474620915b1fea3a1484c83f5041e4cdc08e8c451381268e8eb83fe909b0ab4300478ba3ae100a36ec51d009619540018b490fde17fc3d185e500960da419693d1118914f600187ef23c602c20a3c9e3028d11169c585e5118a0586196933e828f0ad419d934b088a233a008c0110096051c0b08831091a15ac52a853d10164ea229ec1610a7a100a213c32d0dd5058632b801109aa12740a3853d009615ac0b0853b07fe0f0c293819b0f16109a354c003147621341a183668cbb195c2088c4c8a7b012c2b58a5500220e940a3853d0a8610345758afb091a30ec9d4453d809600440a3856b14aa12740b0840d15d62bec9d4848d8a02141427b894082c3012c0a3849d0ad6295436e8540828f) (ReplayFast.packedGroup 6 0x1efc3918794902b157c2dd89868abf16dc2da89bd011a205400885b50b6e264c32b801d0cda178431e91f30f6645d42af8927156232942f293b3075e1ab42fd455f8b6a2a64498855e902b0234281c8c100224c4a046c08d0b262a7a19ccb1d14322c4459285d70671023600886570b6a16dc2ec801d096618f431789bd011a23a42818c108f2b2ac42f293410b951e46008899b0b762c1235cc5550b3d1a9e2a78003250615c49a281f1003d024631b856d01210d0e06d8ebc82ab02ac05441378a9e35c41bc9344803f0e6c00f40d789fa1a9c453401f8a9e0e8c64140118022177c0aa923b003e00442ef813703c2035c31b8003047e005430082ab0cae15ac17f8413075e03e492d85f90056055440983ff07161e7c24e931b111a1794229854109e22314614832d0f6a0ba43a980e1080e492c48141558022177c00f813701ae15ac001823f03c218dc32b83d3060e042c17f8413075e045206bc0110bbe007c09b85f926361804001830b01ae0abc14f86b90bbe21ac32a93ff07420e645a881d90b9e2ba43c88d71193a0fec573854481af00442ef801f026e17e406b83b708a605542a141a3893a49c20aac49d0a8213c493840d79112177c2fc860100060c2c31b886b0caa4ffc1e9853d07320d0ca0580d71ae2473c17589a5111504de00f80110bbe195c00181370a0e4a0c0df882f02aa21ec3e6856b0c0217e417f87030826192c64e93c10bbe000c401825b034615ca381c5070b5d055600f8011026e177c2fc850702aa0edc2d7c4530a810ede2ef923a837f00541d18795250618dc00185710c4e188430d8c3e82ab177c941865511924ffc2a7946682770b444cb41378cae0044120801f102a04dc5c685af0c7a04ec1c587028277205400885df003e180441b81d70bf20a5c32b8241026e2e340aa887b03ee0edc22882ff1fae00442b8865702760cb426a81be906f007c00885df0bf2179440a8657048204dc5c6815510f607dc2bc91c5247602b47eb8fe911891c0e7eb8702876f177c00185710c36225ca0a82ff222506fe4628c2911aa1efc79e8b60834704ec0ce860282ab00442ef88c1097a06fc99f41378022177c61b88c90a9e4714a188137106e315c00888c906f2411c2f893ff0caa35c431b931500060aac12d880302aa0b743d892d5193d055632a8d71001632740d282cf05c205541db853b0345205600886570482485c2d78fd724e116be49885bb0b5e141447943bd81e2374a084ccb1165102fe0018811112e15c200fc01f0022177c31b8003017e0ef4084839d289a4a0c31386210c36308c6e941098212205440788478cae134c17f851d18c920562b581090b5318f42d4880f108d1e7e35484008b5313f42808814877b042432b8011003e177c2bc839d09a603de91d85f908a2100205fc109003e00442ef86570b520e74a26928327fa189c310861b0aa603dc1de8489093a07dc05f82ff02760cb499c88c4817f16a400f8011073a513431385df0cae042494193fd0c42186c07b83bd0912122c278849d017e06fc99f927081ef000c185863701ee1e7a2d4c1090cae134c2d4856b0212203c4a192708b53203c32b85a883ef07dc9e092308c1f20441ff40f780060c2c2ef860f285203da407c85f101e12a440a485f896a128c5ec85b113b5216640983fe907f47cc3df87230f6a1d4c80a8ab7120a2a2446e8a76903b1b9c9d44815978616c44e8480f976616c44e647f9801a34d2381c70308c248b2381cc2b08d902fe44480030616177c2b8861b0aa6180c05f8341122617e422883fe8213004400f85df10d619549ff854f287e000c18586370cae1c0c08482ff0826327485284d3019a1f0e06f80e5076d04262ef886b07420f4c9ff943f00060c2c444853d0686039c99f810903b22d4498f8cc115d2233c44c91ce8e07004400f943f0cae03e438182ff09a6104439b47038022007c2ef83d3287e195c001830b111214f41a1933f08220f4c2ef886b0732502c64e845d287e250c2ef886b07161c0a3c8d04b18ad02ce0598b6d09462da23b0ca51096a28e2381cc2927521ed48908a388dcf17540b546a9902617e2178c1a70515053e27e850512b504de2ef8ebb0f8615ca048c4770c59007e04886570022090409b82f10c7a47cc00f87bd029e1c8435485b117422e54215893a8d5323a44df842b13850ef606c80f5008a1e52178c2f1077a16c447343bd937e12a44e142f1897e0ef200fc63d0b7616bc1de86e713be23cc28a801e848b1e44133414fa59226b209bc0910cae004412085df0b1e1c0c09b86a905aa4cfc40a86270aa64d24467814f048a1d842b68488848b18f400885790f2a0e2c3f180d9172247cc12282f10f6624cc49d88ad12691aa600885df0c6e335c3fc86270c52186c2a98b91037e1aa23fcc0110bbe3aec2b983a3172206fca17933f11c904de0088657048202442c7870305ce230431788150c4e18a430d8553017e0cb4171833b026e2d4406c87f1090e1fe4278880e826f00442a9861b0c52188431385df0c6e000c3ca885f026d20562ef857316a2205408747038b1e00442ef80910cae09045e28703037e03e4a17933f102a043c00a8b51246d2056056923a8e07230438193f718a61c0c8e293f70022195c12080910b1e20542ef85730c52186c05f8343021d1c0e00886570482)))) (q (q (ReplayFast.packedGroup 6 0x27418340b38096004405980ad0ad64a7c32b801105f20452028c65700220be412688c50fa640dc77290a721e20314031805104fe10ea059c04b0bc200040018245047e02cc15e843d24760d949ff40b380960914008800102be000c11f801500560d2ca05828f24b6105c0598a111f5a13c461d881c848b012c2f080110cae0c7421e85f9052e17941228b6b25ea2a4a122cc29118a1ed43d99175077a0ccc12243bd8c5e24a45b7934729022de21b2c80304a21f9a125c24b0fbd0c76008831d00950536190802b002a214c412822d029a02c2147c04b0bc248ea126c0110ffe16c44c740b391920e2c12682970165093612685f30bfd09362f08b411422099a059c34b1286195c17c862f049a02cc33391931dca1094877424d8c7a30a441f87bd0f7e1c84391842b0b962a1a0afc003047e00ac00a887b0bc20c94154938b24b6099c0af87f70a7a0cf40a6876e83a7185c590410382d62a2453b8a071172299205cc6b5166602e47ff404b8002012c0e98103037f177c001850b289a0e740df8627077a225a081c1d30096177c081824d0bf248ec2298880849b040c2d441d382061b72025c103009609340088c570bbe17e491d84530bca195c17d885d0a8612742a0868303d60d9a025c1d302060004025849d06ca51341ce828f0aa61ce49fe436594aa0d92025c4410002074c1ce93fd289a154c081863d096a13c402544b58bbe06fc0ec44418206110431e804a849f179c0b541d383a6093a19ccb23096a2c4a127c1030c7a250c025d3a9022216c4127804b0bba25ca127c5d511e9074e40781038002040c59593d1049e04340008103287e29549d4833903a6190c8f987b50e320c245f5821f0a050ce625e85b712f1074e00884fd03a5040e12781030bbe157c2fc8831093a0ce20d1c5df0c6e4752081c1a309e2040c24e85450abd0ce62f28c2d22c9040e0088001049e157c0ed865705f6040c34685b509660ce430a8b3e8d1b0164127465d89fa1404587455f9772068e127855f034620c20e3c207113d040e001805702060f0c61386c1002e071a081c37302060ab419e455f8cba177c2fc85e524e218bc3b087c522ea18f4563868c8a07157c9e68502838f071c1ff43538136026404e83530dd51a3e2808505128918568b787bf0e462ac49ad85ca8b6b00444c785b71011157e4b685b7149d140e4b485b7144513fe27e895c849f0004126943f11924ffc1c581cf091a093a13bc5010a0a2462127c24f140a5114503424f8bbe4fe41278905288a240a127c62f0c020a5c127424d849a09dc2db939c84ef1414470424d94aa4ea412685b709622ae2126c4b11301091600889770b6e29aa088c5dd0baa2962000c0011321023614d824c809718bc8f994810f6900761228262800309dc025808d0c720004088801d0cda0eba00ec0110cae090400e411182220234000850b04ee18e41fe41118096195c008808d0002142c13b8003003a178c43d81bf2506210424e846f14c2190c37393b88003012c45482770222195c00884ff05f202342f1850308260004190864a800309dc088854f1f8a02342f1887b0a06195c00884ff05f2012c34f834b1c8a104c11d857b0c96157c12d90a70fc200048704503809605ac2ea8bc889ff140c13b431d8cae50aa088c011011a012c13b81110cae178400e83210cda192c27f8b99063913fe321804b04ee004432b808d003a18e4317938b28ba179430a933f22ea0cb434741118cae178400e83210cda192c3178b05160e245c27f8b030ba61f148ba85b515de06ac0888513160116d69c58b010bca396a13bc04b04ee16ec2ef8657048216d438b85f90bca22a431787c522ea4aac5424717802229822dac65704ee0904025808d0b764ffc0e785df0c72004431787910a0e221c2da88a90f8a1c5c0b58a03045229ca2dac657048218bc2da47918cae09dc120804b0b7624dc5e445bb8bba175451845b5960e285448b85d7049e0a5c62b44ad89ee2a6a218c5f10bfd0c76317892706660c742db89c3014223a218ec93916b62e7a13bc827009716ec04686390022195c001831d0bc210c428383fd0096232443d81bf0f9a0bec46085f90826179432584ad090213141a5898f21e5012e046831d086215ec2b585b50c72141c1fe85bb0f22012c4938b4d04ed164e19085e110a6099c15183508863164c32b801108620be412085bb0bfa135c5c8903e895b1a0c243849d101510c6281831c800f001c45a8f8d1cc10cae9ee8e4d07c6441a18ec08d0b26177c9ff8795102a17e42f98c030bbe4a0c00888c90bf217c42f283a30716195c00182410b7618bc1958d77063a12b41f88430863b141c008865705f24594462850f065a0c7464c853f09022ff2195c34b0656502c32548158f2a164c2dd8814886325ac21888ea902b023431c85df0a0e221c0088977130208ac4bc47958f2a12fc2568ab68f2b164c31e865704824fe4610453995d2076225ec4fd16a9111607c800e811b02344bf85bb152d023625e8795011a1114464838b0cae09042ef86370bf2179440a85bb126205ac2ea8538902b004431e91f30f6645d43da8753102a0ff4278924a88572bc4587891908562c2a40ac98f0d1d202e4c788c48f2b140c222455fa612478c0fa4445a42e023640580110c7a02342f0855f102a2c142228b5f23e6) (ReplayFast.packedGroup 6 0x16c410f8a8500ba38a2047c657018e000417e81ed0c6e177c9968225011e4ffc32186590f661c443dd86ff0df61ed438c8103097a0cbc14c88b914e629fc02e8214865f14f4512832f147d14f62a681e70fda163450e83b5143d12f60f680c70c6e177c996865700020bf411293ff0206190c32c87b50e320b364b288b912f1040e00086430cb21ecc38887b50e3225ec538810315220acc166408fa7fe177c2fc860122fa1f540f4808f01923f4a112c6371a820eba0f6c0c70bbe18dc32b82fd0a7a50ec2d481ed0b4e08942ef86372876000432186590f6a1c6432b82fd0b62040c26b84bc8b635064000943f21b247243528f0c83db195c17e81ed0449163e07980f1112d07b6063865727fe16a42ef86370a7a50ec17e858f2112169c0f6917d2161163e06381630b1d089600082248b5300042ea8b731cad089632b82248b4f25e45d389848a7b195c0638329124a08ac000865705fa089227fd3ff0476023c43d81f88457142c1208163047e0e7443d81d7171507b61008e4e811f156c1e7908d216a394c0479118818f190c000862f0cb21ed4115853d0456031c55680010c8619643d9875d1572117c08384990a1e2b0ca0788811595031e11581ed0002190c32c87bf0e461ecc3888987157213fc0638a0d0a070ccc9f744f984160a72115c00103da08ac27c80010ba6123472b44f98c8619643da8781205a174c31c85030a0e169c1fe8f9b1cae13e42d886430cb21efc39181a70b520d722d8ca0716ea26022d4c6430cb21ef43678107025e082c4c145a78c8619643da87b30e2218bc25ad4810969140e32b82fd072e410a115c1ed0002190c32c87b30e221ed411585030b4e16c425985a88b6319643dd865705fa0ca42f08d41075e1ab4223d2c7088d169e32180010cb21ed4281865709a612f2281c503154d12f632b82fd030508ae00086430cb21ed40f687b30e221c6432b82fd0456169c25984bd0b530cbc4ff8b7512f1169e19485e10b3908ae00081ed0c8619643da8781205a1efc39187b30e221c6411584b3097a4cdc19781af13fe4b6c4bc422b8c861964285865705fa0ca41cf822b0f6645d455b93d3194908ae0838c8d10c507b654780010c8619643da81ed15121d4c11588ff15ea2a1a115c0010c8619643da87810b4e18e42d4850707fa2a241158a708b5307b49d180010ba6395a0f6c0010c8619643da878103da169e547902d0b2725ec0e88a0083db190c32b82fd0b262a3c2f08329000219643da87530b3a2a240f68a868b3b104c3254593951e000432185d316e61cf22afc64311a2303229ed4811215140e000827483734a7c64c92d7013206e20c1c18325ae1cda1cbc1a7072d13fe1978a7c897b12cc08144b5920a23fc19788fc829b008c0a644a9868e305a24dc66d17ed051e0a389f488e7185c350446989522a02082c5570209110631886c2850b13cc2f441b1850a2232039c29700e5030e06181b0803713dc00d442b80d6224a212d3c528b50ef6280888e875b4f14429439fa5ae169a1cbc1af12110c76668816a851f1784325427f80022ee472b427186fe011e02383ac849b04647fb4245893a1514208422589a644720dfc50509ee25520ddc50509fd057e26388308167086418d40778a022aba028d32b25ae119c8d0404b88c6145c23940418a0a14044a34001800202cc02881bf008218e402580110cae15ac17c822500ee0d2c2da8d31075e11a203bc1bf0c721784996846880a30044020804b0ad602cc2f08001079e000c03b823f25060e7443d816303f206ec15192f30806057c24e834b00a1057e128801502be02b42c941bb873a4a0c42c85fe80ef012c2b58041016617840dd843d052e01dc2fc8703247506ee020804b044a02cc2f0866d0642192c2344077844a16d403b4163873a4ff2020c04b0ad602cc2f08001287a15ec31c80110cae0be40b183290a1609142f981bb0b6a0d2c6988040837702cc02585e1028a058a020cae30081031e31c85e10cda4cb45fb4041a1e2178411d87a321c206ec02080c7214e06cc138824c82c70044025856b04fe0d2c05985e1000250f42da865705f2058c6858ac721e909fe059804b0bc20004a1e8011000609fc1479309184e0d9415d8a2b063a077a147c04b04fe0aac190866d016618e42f08001000609141cf925b04d208bc3e6828f080610041cb88290b290e7e000824501660c761cf8403051f012c190866d016617842f2864b093509f6315861f000a28aa126c2070f4108962ec85d513e616c45fa4181a5861672059c0b3009608ec00080110cae000c2b582f9030209f411f887b002a00ac0fc8415044a02bc0568351109209fc14792f3049a43c4877841b1dc90a3e00880af015a0d442ad824d079e43c48539085011e391213ec1810db908960c0828e83d70ccc4bb41818cae0044025856b05f202cc00080030af607ac31b823f07a621ec9ff802b082e09fc40186c102be06043fc834b075e10442698e4f222242c488b90f3018209f20f5c0b303d61274418822483d7012c12285e50ad607ac2da88c4860f01140ba41eb809615ac32b80b30bc209fc356932d002209142f8800310064a540a485e505f207ac19486570632094c2698b3a84ff10f402541bb838607d40dd8262848b4584025415f857a0d92020c7f7008102ce02580b30132)) (q (ReplayFast.packedGroup 6 0x23c2b5800127fe00e4047832701ee2ee49fc828c81ef177c31b8b710c42148a01cc08f0072060c4194039807203dc24693ff27e6000450285dd0e79060e4448b3527f903de0c181a5093a12e407b8a60834b060c0b585d5007209dc9d44183800200e424681830c8619643da87530f761bfc0b593ff0bbe4ff42fc838b0bca405455d89991301060e24e84b909462a6407bd3ff0bbe03da01cc1630306023c32b803902ee0aa40e182fb1b6100e601c8001130a25f422c898308d226020c1c03903064fe49ff8001097e18fc9cf873c830718bc01c93f90002197c3da939f0d9100e60b18507011e00e419285e3034a18842b94039a7fe00e40c1865723e20bec3f841838072141c04780010c6e177c46b896511c201e419b888b1de100e69ff808f0002195c17d81830fc600e477841838a0e195c17d84131f5a172c0c1857503f21de42f68db112fa25944c488e1130201e41da8ee8897f2a8425f8acc8fdb24dc72b42d585aa002a3f0cc011ac1089611285dd14723d5c2ea8a4a8fbf18f49ce8a550e791f5631e873d0f9b17643e647d38956477a3e6c5dd12dd165e2cb820f0406388a3e2c49d0f3d1efe47b807912e909261248d6527dd1bc6378902c8f472e142058b7a8f432d5c5a1849f16951e568f880e680c317840304569939a275c22b89ce851b0a3472b4339881615a2146c3390e79026e2f0809b05460a3400e47918a0a13dc4ab47378e6e24fc23189408f13074434647858f064cfa39bc46108be252a350c17f0d4205e238ccb9b0e691c5e31887848e073c647e046fb801e360c08c8eb0844b18bc60686590083010428087b50f6e089235ac11d1e010ba617483168b1715242c543398c7e190c19c46a180861ad2338c5d90ce1061e0d781868b9f1a842e781af12bd1bae31892a28b9f1a844974233815608cc2e741719ebe05c462f46dd8a024e32367c31506a2173e18a819923690fc61f885cf1b5d1ade66d85f88d6b05fc949809924211abe05792ca8d4b15242c48c750acd0d261a483f5203a39ca350c1a9034e2dfa346c63125ed199e28e8bd5223519763dc8260809f013c7e3424d9f260934743416582ca21e2326c15d007517267658201114116d62728e7c87ef41741ee905687e32364091947e87d70f7c3d483e587ca16d41fb83eb07e239921f9c5c91b990fb635b87f51ef50f962da83f307da0f9474143f39cd60fcc89b4615a09e39ac08e8fe082d30a440b445e99fe2330c6e445b58b6a17a41f383e91d0d17a673f83ef22b9173e76a8dcc8b97177c2a9857682cb059410080b88b933fcc1f48fe08983141494042e999620ba20cac195172213022e2c5c50afe160488745c5a15615f485b45618ac2386c2be8e268b6f4184743811d1fed16d689d913307ea399a2d8c6c119560da2102c5b11f6a383410290808b634284596906e8b531a5482545618afe1582162d0f51f9e0b1485945a784a250122cec5c920590f161218e30800f001c1e2458d9cfa38d42e28e8a8abf454c8a085c521bd15562f584df07a2138201cc039208512d625a855507ea0f9c72345559ca60fa4882432b8656155229ec6af0a7a3b0472644c1898212bc5ed45559ca644641ee910c825b0174096453183a214c229ec87307a2391a281c0af252d13fe6b7940e897b443c85b858122450bbe71b82ee896b446472683ef21fd1106454844109ee14144a5926d12a5112e48f8505124649b449541678a0a059a220c4f708950bf664f855511390abe32d87b7088108ae2a685e70c9908962ea8c6083db13f439e406180c2200c8a180b083071a0c340880c82cf13dc483410389fa2532047c08f020612c45324103820630bc0474103811e131432b8ae50002040c0b386430cb61ecc8ba8d0b0a1e32920b3c08f09622a22081d3d1011d031e2ea81ac811f05ac00080c7011e040c0b381830cbe1efc39189fd05321e2447d41838002197c3da862f2902238a0b3c103011e00040b386370bbe50ec52f865f0f7e1c8c4bb89fd21a229720b3c65f0f6a1e044bb837b205a29aa081c08f0206000432f87b50c5e520447d41038baa195c047810300020bf41128329124a08ac32e8e568207023c000810314d6197c3da827514c5040e000865705fa023c06385e10cbe1ef439083290b3a29a40d78c4514cd031e52f808f811e031c00081030306059c00086430cb21ed40f687bf0e4618bca40850311f107b647081a72575059e0c1897b14022a142eb805d11fe190c32c87bd0d9e2a24083812d025e059c72b418383da195c17e82af0c8619643da862f2902195c26a818312090abe2ef86370c8619643d987110f6a18bc2838c19096907b632b82fd03da0e5c5d541ed8cae0bf432b84d703062a22081c08f018e177c32b82fd0002040c0f0860122324c6c07c8f731a7207b414f82af0b9e0324197d115059b106c77841eda232177c30084ff04ba08fc778802b0836105488a4103811e000432b82fd20860e5c0478001018e07b432b82fd208617f41668103287e4fe42af42cd82c617542af41ed8cae0bf482185fd223a13fc0f68397020507b6a1f84d28207195c17e91c90d4a2a42047c0c70c86195c17e80010cb21ed438c81ed044a023c5a88103198208569958bfc820718dc2ef932d0cae0bf408182cd0b620902081d4190cae0bf44bd8a711402) (q (ReplayFast.packedGroup 6 0x142c9f380f101e618e4296882f005e22740f8940b26f64dba03fc0411a22076c25f84b10dd2502c03f8afe906f14b46e948278206023a347c68f12f91aa635483fe835b00040d64741997617e2141c4f70505127e24f851509f6117c4538d5d0fae1f743a987210e8234aa0c9c19323592076343849506ed0c461888ca89003019c6aa4597a69e0702126d42f1002093443b81251b650936400898b1b29092625284ab13a1080614c8248824f165c84d8e890402433208dc24d0236049c6e64815a17639741049126846708cc0a893be901f3ce46fa81191f51203645b81a9034e2d72405c6410791202683693048c9b423477890d9203600ec87b4611817a1932221c61d0c210b6e8558443216501c6051809f0a4e01c403686870a420b6a3fcc06f201a237a3e2c9f913f615343e247f5876a01e477941c9873a07242b847ed99ea38dc18a47df80222f52243c513090d1f5628991f91fc91f164f089e9003627ea3ddc39d17711e2e32a88c927fe04dc02492288f1347847f2434986924f7a3bcc5ed243615c23b0c78b03911d760d78a8e8eaf069c4a647158c662ab2302c6550c091c461d290908dff102c84a40698c6201a2353d30b24ea310a347c1d11405197e63e91f70fa51826684860917fd196e4c181d1141119663b188988c8310d43f940a98152476c087463f8d020db230bccc50d211846313862b2149182e22f86dc8c0b4dbc06c8a4c8c070ad417e45ef845e3ae22e5d41f246a0baa2c7c6250c2e2dc2273c0ab015a17d20c5c18b10cd13069268366897f12c41f044b98c321842258c02d24e5040e32b84b10552040c18e44b18ab6076c02044a38bb61e22243c515129511a663f88db0efd10ee9c581da863b18f42ec842d039e000418e442d887600e49ce842d0897004437381ac8037145c00d44478ba605aa220c0790ff910ee0b3842d002217640d6442d8082023a157c62f055e181468b43ab890e3124a3c8484869b2bdc3314337a87a1a9a161c64705850bc6062843a85d30d5417842a78c8e17ba13fc1590859089e15b88a2822712740898c2e844b33541d6401b88c6006a0f6c49d15d906965a98ebc82bf3d7c292404180020102081c2fb00ad01060208103259a1eec19285e10552111c0b541038002010401c810302be05ac2f082a910c62b0c9bf840b09cd057e01c890b124205aa081c039155a040c56587571571040e0818039155a140496687b50ea622441138ab88207142445785e1267e150415387b1271501060af8041020609fc0d285db00224b343da862f03da08920d2c1030082057c00892cd0f6a1e041748b2b034a25f2174c27f03db00440f6427f80224b343db862f0bb209fc6918a0a84ff004496687b50f022cac50181a5996605aa0afc041020600e40d2801102be07b696687b50f02430c0b541a580220ba2081c041007228342ee805909ee2b0a02cc011035901060008041007218bc02c87cd04fd016601c804100b218f40df8039008201642ec863d03da282a02cc63d00b217740f68aca80b3293c27e8a550359010602080390cae0bec02c810282bf4b343da878102be25fca24816a82bf274c28087d48083010432b815f05f601664188373093a01620afc15f0c7a00e40df87de82bf195c0d2815f108a0bec1b98059865a01620d2c039141a17640d2404180724b343da87810c7a010419b834d0bb2074445591870c160e4c19392cd0f661c4432b8a6305f60d9c1968d2d154d0d362ee81ad0a022ab219bca0d05d317648e581ac80830ba450685d900810ba696687b505d2123494042e98d1e17740d6427fa59a1ed4112d02f130906fe873816a82071f3496687b50206259426088e0834b06b428288f882074e740d640f78a0212e41c683aa80734ffc0818225037e0ca401c839d124a03da01cc1a50cae10440d28039108d06fe112816327fa06941c5800117720ba40df4225834a2e4432b803905fe06940008224837f197c824827e83770ad460d8316834b040c28485df0bf216bc91d414f82323e9a088c6410c7e230a081c001066e058c08186e7034a06b2081c111000218f432c87bb0dfe0cdc0b186e7035a1fb40dd814f0a0a49b40814111866e044401c800102c618dc28383fd0dce06b431e86590f761bfc282863d037e05ac482890d0bce49b41a68331123506fe225892c8223000419b81630c7a19643d9875d0f761bfc08881bf035904462dd81110baa1774520928d149506fe22081be875718bc36487b527ea196219bc0010dce010631e862f0cb6010439e42e98c7a1d8439e42778b761cf20f4c0af0e2900e69ff81e902c600e20e4c6270b1e374a01cc56b03920c9c0f4803905d20cec62b8361124a177c44493fd286609dc575881101b22262174c1c9007218dc2ef852311124ff4a19943b03ee18a430d8aeb05e60eac44c41c9a7fe07240f485df0a4615443e241c983d2058c0e441e983d2195c12040d18a120c9c06841e998ae0aa40f44287856a0c7c19d88cf0d7a0ba2112c4d7223907a600082868393315c15493fd0716000411240cf8caa1af411a81e9039202bc067428d8c6e313c2b94287a7f218f40b3873c84ef180c2b942258c7a197c3da87530449069628284c5096224ca065c0cb0161060e1d08399109103de28582870b1e510201cc0390cae03dc0b1824081ef) (ReplayFast.packedGroup 6 0x143c3e544f3881a1f92263c5df1356180225ec5e5272d124e10f820088d7102c7aa42cb85962b22052c543014a1502222c5050bba1b0a221c43b0eaa110a1f0cef92296034a1dcc33f10ad019617c8064874f1714551439595b627841da89ca8187030c4dd438186f625da1b8c15319d10196018806515b50dbe3198a6286af23bc22243059e26160478142e981de298a16fd37107490b6e0b58001199d0b2e141816a82db00fc06d816d01e90ade0f380308503153c2b88b470ec909ce2ef8ebb07fe0e1435441bd8dce194c11c8a170cca47a417a849d037a09cc555860b156d09ce5dc8273035e2a1c5448c470de909ce5dc8231150e2a2437a8515240108c61988770837b2ae45658a8f0eba0b820d9c0490752132c411418d90d6390c3b280490f5105ce32885c682bb186c2e341558bca303a0a1ceb301b319449ff82e923d2177c9ff88c90a9e0e841fd85390b4503564c081d1140d030e4f7810d014223da05ec18d10c901ee44e800480cb47f425e405f8626507a01bc04908020e9a018d02b1c2e048c3b68f5101b200c401b932b021e1814056879728e242a48568419215d00de0188129216213e40918f510eda036403d84f3006e03e424090a901ea00fc2e14037833a3f6c05680d915f242a438f932b05d618ec01b92b3250e3b7c2108417215900de8558159033a429c05680ab20220b6c8598189017a013423f80371dbe05ec1ab84210652050c16590ac806f11ac0ac819d214e02ac8558189017a01340b981550926050c0618371006e06748538065031202f402681bd02ba0ee406a86ab00be36c41298a6c81ab06f483481b306e2429c0328cff0da61a5c1ca80d50aba158c345869882bb49ec93f827319ca427a0aaca99098e2b1a03dccb10ed900c609490b109f2048c7a8876d01b202f46808d030c56187c31483051dbe146416f82b5056e429c57c90a90b760e0485582db02aa16a48598189017a05748538031216601341b7807b0287427445f814280f7018c11887f7047642dc03d828125090e0606c8d011a06043c658809f2022057421090ad070251c41f0859f20d21fdc01d909c8b77036457c90a907d242ba28cc1231ea24b5c3b6436f8b760d5e8538063009a10843e390ad24f6219493f909d050233b485b4305825242c427c81231ea21db405e804d0b964b5c0cb901100ca067485380ab007e01ac859818901b20ad415b882f01ea03ec1b781590902030c84e88bf060a050c5a284e5215a0e0485582db0e3e33e20a1c517060a01940a186d90a31030e85382310476094c12b909f06d636c41ab80c3136614444d845cb8eda038c08745c38b863b7a27cd02b09f2385a2e1c429215d16ee57c90a88b5332c4808455581b6054227cc76d02464cbc7a844f38eda048c3b18f5089df2ba4a0344dd98f231dc34244db8ca21352080c00b0202498c2094267845a099a26bc4f30f3512fe1598229066a1c6c3898d2c84030cc4100447b89561a9a22dc5bb25a1110e17f8f6e887724040778a96865f0cbc88c43f78a2a4b8c45343b38582041c1d943f3879e486c1e4802b265617a21d9c3cf0766486c1e4802b26560fca1d9cfeb25ae0bb682b8f85024639d211cc6310e29005e00b88ba83cb08e40f283e307b637d20f2d05307ea37c20a9c98d0766284a041c4d7289a134a006c02d001a0fdc0808019005600b48de91a70aa9003620982c70cda00b41fb84db001a26840f282ec801b00b416383f709b6188430c866d25224b3c22d904b001a020c0a991bd0d661a7c18285a30b020aa4957821f145d0fde33986c125b207d20f2c6210c32079410385a30b521372176cadf1342079c59e422f845e0432174d2190527153c3289345244e02bc14991ad25310b86a2986ec855f177c190887b0ca607dc0dd429d856a2b5200fc6550c6e19b400f82b5132d0a2e000924484df18c454f4195832a513420841d596c62a12017c1d703aa00ba11ec2f70ca60bfa11cc3f71bf507c648e894f09de24ba0f6c1e714c103c699b81af016f164c547407f85160ba40d48b7c804f00044138655004d00d628585c3162e119c3504027804e0b1c43140278ab62954013803500fe13dc32d407f855e07b472b40358ab6076c020865705fe4232013c82702b2195c013867706520c8c193816f02e60bfc2ad81db0c72423477890430b2602dc0d7933716561cec0678763033a1932013c0f101e6209c31c855b0cae009c23d823900fe0bfc01a921d1096469c41381f108e6172a0f8d00d02d500d632b855b104e009c23d807f05fe18e407980f10472120428585f31a82212c57187b903be423486c90e9223a394c11e826f041600d4262829c80ff03c4079863905da17cc2f8807e804f209c285855b0cae009c242862303e2010443181da83e3142c24284650c4603cc31c82ff088607c49f38840804f24542ad8479104e009c32b82ed05fe03cc90e80f10c720bf435c82e10e750bb621d8040804f18e441380f301e211e411c855b0cae17cc2f8807f004d08e633686d50c05009e17f85f10be611e428586390ab612fc01684b10472009c04c93e100c21d8c176862515c6436484690e921ee164c11e833113fd009e01385f10be6142c31c841315c61ba49eb83cf1ca6441486c908d21d200dc137823d09f11ba60588b710b32066c44044bf88f2))))) (q (q (q (ReplayFast.packedGroup 6 0x6fc566862f02d60a0c56041c98bbe072412041bf83c226145058acb0c7a06fa0f0c1e1119107c6086939e83c3282c32b81e103e21eec12041f181a205aa0f0ca0b02d6175c0ddd39f035906369cf87690859062619082a304cd053e9f881ba8287194c331413b8d36177c464876507f60de41498e42826b41cc8468cf728d6109c2ff40f585fe0bba069c8ef063a2242052cac9014a2afa05cc54b0e2d00d61938b15006902d69ae823d0cd5029622b816a80cf1e0c1b4404d867a30f4047403b95b6498416540378bce08ac3ed92aa8067013401b85df00ce02945e680330a46018c01d83b1017220f405a40b99a8a194405c8d7124c6002a05ac5df00ce00cc052804d27ee07dc07a8637179a018c0698135007600dc05a813b0286053c1f189c717522e74104846a829f36b424a8d90828716041828f2b023a366209dca9907c6369c6cc858103c103d631b804d00ce02945e685df0066018c06993f7238a00dc0a1814f017207dc0268067014a177c0198063006e2f348e2863701a6050c0a780b9026a00ec54c83e327ee04ec2c0857d100e03d20a7c0ed0cea19dc00592490a4205e413f894a81a7471408780d3033a002a0a1c03b006e207401d8143076a04ee0268067014a177c019806301724fdc291813b0d61050e0268067014a177c019806327ee148c21d813b8a1231440ec41358bbe00cc03180a500ce013431b82c7016a18341f880d3a38a4cac07f865302750316168932a81774cac126403b8bbe00cc03180a500ce013401d82c701721adc05a82ec8173177c31b8d450d3619442648137132e0b3c0c6403b8bbe00cc03180670a4602945e6804d0c6e000c01d8d450d3619442648137186e06348e29263059e002c17e403b806e150c033804d0bbe1adc27080b50076183405c8c37006618dc330862d01764dc42c7946508761ac497585e50a9a16cc4bf80ef018902ee01b9460817340ec0918e48816b029402680370fd6509a01dc0670bbe013435b84e1006602943068da51e6a3da461b91c500764cac09a403b9e6a18dc329862d05a204d2019c0a5179a019c32b804d0c6e151c31086290c3615442a9854f0ada47442f689970cca50448e280430066043c658923d265602ac9f68d6705b2139c05c851f0176034c0078da51e8a3c7c7ba8f5d016a00ea069c43b0d624bac2d985e7018902ee2af92eb017502e605c80bb0d624bac2c281230b1902ee0078daf1e7e3d347938f790c223d8a05cc5df01721604358800f01a6365c43c818911e502e605c80bb0d6224ec1f18d98817715f42b08f5b07c610ea019c033014a019c8e886370c4218a4026861b132e010c2a894110a9e17b42b685530cae00dc2ef83f10176003c0a180d31b5a364424a81e10b02053a0f0cbe108162f420c4c203029f07dc6cc40d38bbe156c1f180d3041e08240fb8f408287369479a8135823a3c2a05dc54f009a17b405d81351fb904e608b8dc2826b048c0a740bb8ab601340338657014a15b48e88551282218dc31086290c36265c02183f10176048c08c83e30df63e8410780d28177177c02680670aa6153c05291d10aa250441f880bb0b0215f407a811703ee37a207acdcf278236da05dc06723a2153c01b88810d6100ce033804d0c36199405291d10c6e18843148997008647142a894110a9e17b42b68553179a195c01b85df0ab602ec01983f08177043c658923d26564fb416c84e70dbe1ac47c48f770d163e2a019caf301ea00cc104820f03ee41aa019c13507c600cc05d85be826b414408e8fe281eb37cc6d381171b890316475801b11d90296033804d0bbe15c48e8838911921adc2bc80370c02220400387c901f210ec1f64067806e01340524063a6ce15ca026c037079e315c2ef85f90512018c4408b2b0a86133407a88d7009a150434186750c6e019c0628e511dde1efc10782091f86422c0188a6d021e038c072813519d5031601b83cf18ae177c2fc828900c622045958543099a03d446b804d06ae00dc1e78c570bbe17e4144806311022cac2a184cd01ea01340a140679ca6410c09180f91ee5013601c80010b4e446472990d92086447c0628749009a019c21c81890e960a844008279006243dc39d82e3244d03d615580f5007200043e4832f179a2e0a07ac0f911de3db47b98003047e0054015925b082a0d5c20d8f6a80c700dc2a184cd00c615ac17f4063806e15042788543099a220462b8b2b079e235c07c82ff180a0d8407a800f00c604e40a18f8f08363e220a1cadd00f2290a09cc0390002169c79f8daf1f2a3e447b18f79009a09e417840f58ff64bac47780d18bae06b2024c2b50fc100de70385df09e6012401b8e072722143c2ef8637015a066c0d0819f267e002c1d78c57052e17e491d93ff119228440eb87c904a20c6407a86850c9614ec0688227092e100207ac08f05f2267c67d81f081a350c41f58442809300dc70393910bbe13cc05681a10016012427393968093177c31b93ff11921a6c32892471a8a0a040eb813709920b3c4cb4037898e4e5c25e84530272066c27393911c0e10343d8800b01a2022402485df0c024ffc464819f0c6e03d429d87cf16a248645738595006d03d69ff85df0c6e222c4168bfc8093177c30093ff1192012431b850703c24a0c44591ad02862d4407a832b080e24f225ec001097a) (ReplayFast.packedGroup 6 0xfe902812923d2186c1268045007e011a0c5c1b9240a04a40f1818b23ae09320c5c121240a465c06a8129192e1a6c1358327124a0d54285886303b647a430f861b050225f40c581e1023607320f1c1b9240a04a40f1920d1a25078e07d824c837348140948121064e249401480150056210401e8fdf08061b1a094d32b0f0a04a20bbd20512ed04a600a81b88243481406a810712ed046e0f1927901cd03564c0869b02ee481408d80d50e86479c05d40d581aa2aea08fc1211c42047c6db40d5a40a05dc1a4801703f20cdc08d833d14ca079c41980d48243172409081291f45035655c80d5042622548374349a40a05dc19b824d067b326496b932b005207e40b28904823747a430d8523240a0cf45a8932b023605dc1a6834381f2093219ec2a918ad084e5328abb140e084c55c433782ee0cdc0218b3528fa4ae219bc40302350cbe9958067002a51f2174cd971e9604a4794400f801e076c1748f4908523d0a174cf9b06f6079c27641c58d2607142748abc824b0ba447d411b95322aec2d9920500ba0cbc53281e701da481409281f900524cac08d41259c4204946f4432f9532017455d85b302ee4814197801703f238940f38a64865f01742d98dae82ef05dc34d8aba865715bc0ed426d87be486c1f2426b89d21e52023d2b30806011c8eb83430ae509860ed8b5104da33020d2c26b034a09820f0c7e90219072e8f4861918a20c9c25c9205012a072c1df873483970c9c0ab80ad0b32484400a80db279505de2bd920514ca072c8be81770bbe281c55c81e102d5072e8cb920514ca079c0e5836125420cac8658fbf023e40c2195c5ad157200cc07b93d30a3a428a0e5d1e9240a29940f381cb14ee0cd485e90b90b6616b454c8ab9006609b49f541cba3d2186c30f920514ca079c4278abd1fb632640a5832b0b6616b454c8ab91d76072c408432ba1963efc08f86e48623041c1da84af07e63f9c96b8f808613479c6604305864a520a181c4ab054d0bf632091ac85e3506c0b542ef8c62261a006c00d2815044e08993d085db00cc20842e3820e370216cc16b000240b2168c5d7092506f62a781bc835b174c0d642a392fe03bc470428192f6261c4c482f50b560ed41d9897684e7177c28a827311921944140943f12fa04dc16883030bf10a0613988c9071614542ef849d177220e43a98767202a15a2139c5150502177c24e82a305b22ee49b588390ea609cc1c590150c0226bc14b843e85b3177c265877912fa1454168c51d06910a8e14085df0546132c17b897d0ef20caa151c5df050212745dc88390ea60a8c1689015071605760ae857085a3265419989ae854712742ef88390ea6191c28a86910fb21f7439385f90c02179414b82a3202a1bcc42d838b12fa0b2e1d883fe85473e644d7428185020d342ef897f2672127a140ceb30502262426885df1d660a043bc897d0c6a0ed42708601000e11f4445832a854312442f18cc123ae15da071c1af05c1031607180c4853b155c5d7429383320c420b8c68302e10a2e32a833680c30ca40304095812a0d4a144c34b0507003482a42818bbe099a13cc011259907be0f7918284cf23249ff876506f20a4a0ddcad5036b09443004177a3921a4c0bb418d89d237a47108125023e36649918db6827b11f41d240f781b215ac00dc16b036a2a7409e8ad10002175400d80f71555006e0b585d5027a2b4442a801b159607240dd401b827a2b44000816b00362b34013818c827b2a3409e816b072e2adc5608ac70a3a118c66c918c827b03642f0816b1582099c55590c5156e2b1c28e8c070279099e0b58ac10fa2175400d8acd0d3612740da8a9d071a4e1a0dac16b00362b341338acb156e09e434d86bf093a2aac5608ac708ae47ac0da427980362b340b582671596174c2a58ad100024b3414587b5039e1e04271842d004e2aaa133c5d5156e006c56680d90bc250f455588c90f760e2ca22845f08e22b4200dcab702d615342f3816b00362b0211bc32d053908068c6816a83e3175436441bf8baa34820dec651026e15d206cc16b037e2b440f88acd046e29ec0de82670c62036456541bd930a282c10f81bf15a2194433285d705ea2a340de8acb27fe073c10041bd941626140df8ad10ca2199417a8a8d0532156c29885b9153a1afc0de426783e22b344c281bf15a2099c55586bf01b22a74565933703b601742dc8e1084cf08dc53d8b1b14d205ac0f88acd1416087c0df8ad1156e117c32780d91596152c399871b061108de0f88acd046e2b2c464838b037e2b442ef854f00c621549ff866d0d3612743288a0b02d6175c31a8b510f9e486440b809108ba2ee46848aaa846f04340f88acd02d6282c48480790ab606fc568869b093a26149d381db046e2a7435f8aab086621fa11bc38f0b723b743f1909083e315ec0b58a0b130a0a0454e85b303e2177c1338a7b043e09e49418741156e0ed486f81cb046d09e60b5854d1416175c5dc8aab0c66179c60742678bbe261454e85b3021a09e20f8c98505022a742d9816b15964cdc13381f0850326140b5828115964cdc13385ad03e34bec0f88a7a850306fc568816b1416175c1a68bb9155618cc36487d7158e4e2213cca9d1416242403c857b156e1de41da8ef50fc6001a133ca0b043e156c4c293370b5a179c37841e18b5a47d463a822a837f)) (q (ReplayFast.packedGroup 6 0x2f2c9309481129105a6190866d02d2520a0e5c139056a0c840e540b382720ad419080b3039709e43d991750c5e072c0f285d5039507963cc86c9192a01da0e5cbb5177a13dc13240b38166194c5e592610baa476436440b382721e643b382b50c6e19b4316845d155e05ac2a68aa922fe06fc09980b282731d9c15a866d0bc632740488ab3186e2a9c9238aa902d622cc5554113979606fc5df410580661342072c2f9039503361398980819300cc55582731399030e82c860081831f240648aeb0af102fe08f83f103ca0fd41ed81391b4902f631786c28123153c05e944d017e02f401c8655002200cc464801b172204dc9e9851d058e458c88f82cf012102fe2b5878a817b00cc5dc844a80f70bfc029406d866a29ca029c54f1d760e640298003074220bc32a86370a9e01b414e93ff082632742b780bf01ca037c5fe406d8786014c00186550c6e153c00883fb0cd24ffc2098399074220bc64e87c31022041406682eb052a4dbc0ce80b1065a00c41ce9261005e073c1e7855b0af60b049ca8033111216f45dc93e10f26030c92c8a13040e07ba029c54f0a46153c03d8c8f221a0a74036805307fd01ee2a7807b07f63aea03dc8c9073a447433482ec80db01b42a786550b3e411c08281f322320f048de80bd07f601ea05ed1150832441203dc54f0b3e350431b866908060e843fc807b0f862042036c2490226153c01c829d191e443475d80539ca615bc88c8053222a11349534053818210dc02983cf0af628cc93d8255056a089c23982dd00da436487b80bd203509566a0854f0c6e195464e8255102201ac16642559a82039406f8fd102323dca124d04702270f0c1e09119022644741fd9105082e106488a4185830a092431e82db085a009c109424980224b343d9917502d62a849c48a990a2e2a6a0c2c1cf030a1ed413c424387b20432117c7ab015a043a0e5c1cb15b5084e1c786d684231324007420596321bd20f6c6370b2e183a0f1c03315850786370823d0e8d01ce1238073048641e20e6d38f01f1072e58f82b713c10526193833f02920ee40bc817b19ca207a0dcc0331abd012e2ec804a817703e42e780ba834b32240df41a3922201e4509419197aa3e7c56d418d854248620c5c2cf27e106163c082d882d300cc28641658c6219c209ac03301ed04a61a0836a804b24f45848b65004a2e8a08fc703101d046e8ab8efb08364572088d39b03bd04265c287a326f1035607b8397035223fa05dc8ef1e61022e0c8800302221cf2033c5ef0219011e2a485ad094500d644887fb03a20a8a00bcc6b18da1a12007c69b002e003c2ef91e91896186c0318ebb006a4fdc2b581d8806b48148cb80d5006a011c00785df189647a40d1803f049a0984154933f0b6e06141038211031900fe995878516a1003e00b800f007a475c90280ba801f005c01a80d5240a100c01f8c9925ae4cac094878507ca00a400a818b011610ec0fc800e807f100c01a80d5240a18d48f483e50ad6187454f8a611542076c08485ad03ce04d200bc69b007e005c0338d13162e03cc193892510ce48141358d69008e08bc01f801700ce344c58b80f3064e2494433920504d635a43118bf90236095412c81a506d1019e8f48651023e09b4033411f802e142c8f48651008e100424d81ca80cf481401a8017007e47a430d86510a460c9c285839f0f4e07e410d811f03da2a8201fc0170a160c9c01f920d090a15bc25c91e8807f005c0ed91e90c32218a00bc067007e47a430c8017240a15ac5a880ba802f005c3a184830e7215bc960403f807e019e0b2920502d212243ce806682d3481496b816500cf011c06a920501ee2b1c2558ff5020e23ec0d4905e807f011c0b2803501aa481401f806701ee2b1c255805480cf1a6c8f8403f82ca035403381b9007e465c902863523d24d44328816903f2005ca31836880cf48143ce92d728c6019a0dcc035040a011c06a81a3895603da0bbd33703523e6a0b2c51d008f20c4023850702ee00cc90683aa808f20c40bb8035232e481407c834325423264995929f008e00a400a802b238a02ac04c80ad0d0607d492d91ad06d200cc3c292e102ca0c347cd843b05d1062e07c86b1154201742578daa82ef150c9238718824336641018d9682130dec8f78b3114050216083870b14f9011ea3b853e808b1e74062862c807f1a1c309848f06ed00d602280d5006a12ac07b84af165625f201ac03501aa481401f92d7086a10544bb82f11fd900fe01f8325008e00d4042824c807f481401a8045008e00fc126879d265604243f18488807f0d54902919701aa011402392d7006a005c21a812102ee00fc4be869b050100fe35f898925ae041c00b86bf03f23eec21a80ed007e16042bf8fe710263fe2090c0ed0d360d344be83c9085604844b387f513390486083831128d23ad2023c03511c1011601a82a301f20354902804512ee23840838f0f2656011c94f4085a40a4cac1978108808f042400a8084808b0354252897e806b035401a804510620922022c0d5006a12ac07b850b0a8900d601a80450a16184c0d140458d36035490289771312041c13580451fee3eac7dd8f0f0b0215fc9598fe71ff211443a24045a40a04a201fcff725ae3e4a01ac121240a04a464b818b007e218c0798034807f062c9028129024200fc36383a51fbd) (q (ReplayFast.packedGroup 6 0x2d44024405380a6010c00785df18ae3acc02a813b0d6e18dc445847d000d015620992cf0505014e0218105001d013605f897c8087014c62b801f0bbe010c0d88ae90f1621ac9ff83a103b1010e029801f0bbe01343c5886b0a9e010a029c173009b315c00f8cf080932be410a402f890e2542010c00f2641007e010861b003e178c017887b0a9e07dc8f481350077160c066402f8042153c2a8856d005e00ec1ff402f8042188401784910ada15ac019936b00c100be010856d0c42315c12d8fad003e21ec2f1854f03ee15ac01981e50bda0642010c5e30ae6279c0178021006614342f1856b00420124026801d05121e92026c5c703ca12e2024c02f0042178c609857300664dac0f293970f4a166c080402f8042178c2b98c130ad600cc9419351009212e43d291e90cca18940389233082a120417b802f05aa03aa024cc1308fa47a42b58b8e804300742f18063182621ec492802125060d3442084910a161fac1ba8a2706ee045c1e640218bc615cc019856b124a04d443d804905ee35148cb851d03ee00c49cb8c5704ba139c32c873b0042082406640498066178c2b98c130c6e194c9b58399047e0c2c62b841504ba040431680df01d205d201dc813272d00e600e856b006604e4012801f0ad6178c17f80910066014c120803b08260a2c05d40258ad6007417c808f003e00cc1a5899f17aa43d200fc0330a390076019801d00ea009401c8629057a08fc00f4039864221ec019815f089e114c40c87ec804b00cc190801d004a01242f1923b014600e2024c3bb0b42114c0af4039803a00cc8d985e3247602b43f24025864200cc2f1844f0a4a057c04f861f0c520af411f8c13026e1de200ec3210ad600cc2f180250ae6304c00e801f007204dc30f86510caa01241bc91ad266602bc2ff82510d9d012617c8031011e0c8489285a10be20d9401d898d040e4394871903307b62e8a01dcbd5223d00e6012801d003e178c2b983210ad600cc3bc8039011e012401d9283009a06d418a861f0b8d013617c84cf178a462456d40498ad600e43579415272d00e600e80251826178c33680330c6e0ad401c804925060df41bf8d0505ca0b5c26782e680930ad41a785e300c615cc3368637005e012418d80e901c2036c4528bfc8093178c0da857280730ad42f18025037615ca00fc32110f6007c0fc82b50fd9007e2f1806318260c8443d801f1956070c18a83ad06f2074a00fc5e300c6304c43d834f003d00762f1802500c6304c2b983210cda21ec1cc801d00724f1441283ad047e20a40748cf5193a070a01cce37244a498c029401d803a0094019944d016500760128c13003a00e4021c3d30ca21a6c5a385a28073178c1908c130732018c2b58875105208fc0a591b5045a21ec0c183d3006600e404c8347009a0be40ca80830ccd00e62b5807b06a100760128c130732178c0318573064215ac00e8875047e20a40a581b5236900760128c13073251342f18063064221ec2b58033008600743578be502ae2cd40c48351013e20a40b4815c803b0094a268169069e00940218347047e0ad42f18573064219b42b58637003a18b4074880918ad00762f180250ae65134019856b00720bb4286834f056a0cb4609838b00c610bc190866d10f618dc024801d052e0d94a3e8ae30212115400083fb0235007695c801c80930b5c31d805f04a2095c2ff85e502262b1c570404398260e6401dc5e300c615cc19083ad04a2315a012c5e30c52019456a81b50c360194064866d0c6e153c313862915aa08b401280870086058c0b4803a804b18a42a78065019204d42b5861b0aa219b431b862715aa08b40438043004a0abc2e340438ad6012404740258ad60f2443d80330bc6156c01281d70af20e8c02184cf178a01541ef8515153101568b18e8500aa0f82012cadb07920c8421282f317aa0be4072910b0049032631480651ac20c84892861b0066052c11f876126d20902032c3210c5244942b5803300ca1abc07a849b0396005406441cb806603d424d854f064218a489285510bc6225c0a591b5036a48dc30081b10f3e134c066858301ed03d62b580650d5e00cc31b83fd015e153c30d86290c4e0c84336887b0bc6021c0e582ff01ea4a748da81b50fe217f482087df2085072e0e581e580660d3428641cb8c3647a431b854f0c4e02bc04380330ad615442f1936b0e8211f40c8c00712fa4ecc4068ebe82132b6c5ea810906b21ca48ba861680cb18a42a7861b0cda18dc9ec806482bb1a748928099068e01343ac819080cb153c19086290d3a449430d856b0bc617ec15581b1187a01342e38064819b00cc06680f6827304e456d414183e205aa09cc64501ee244454a8a83049e232a089cbb90e6e11b43a8870922ea1ef413c8140816718dc28683fc80c3177c0ae403980c200e4395834f006602cc0a580c9847e4dac12040b380662aac543890303560d7414b80b280c3358c1968039150e00cc0308aaa8167178c30040618e5647ea01cc321056a178c030801503ae00e43f3831b04d202040a840398072151c0594039843201840eb8039002a1e641a7866d0226194c0f2883b047e4da2030c1cb069e02cc44b85510aa6186c2a382b502721e640f2884902960d1c1a2831b0432044c336883b15560c842f187ed23d206d4030809d0fca160c06441e582d2) (ReplayFast.packedGroup 6 0x2b2413c87b322ea1ed43cc802f065205ac64a85e1265a01d49e3805880eb004c01785e1265a2b2403a8be709fa016203ac16b159200bc0138bb9035901ce009816b159209e43d991750f6a1e643c08011005e01cc5108323056a50ec2e885df192a291ca248a49004e28d2039c04114522b2413c87b322ea234c0498ac9148a00cc03a8a46808301cc03c85491592040c008863d008217647fd4079959201cc0818011005e2b140138363155101d613c87b50f02196c16c407395862b2400092cd0f6a15ac317803300e6292c5f5913880e715ac564803314121f440684051871e2cac012402f805e078c039402f863a01440128073159200bc05a405380260ff2028c051159213140298ac302ce130a029c03300e50146039802f120e2a2c0d38ab500a2132455488bd0eb61b44029807480a3409c55a84af005e2a2c48381a700e6299c083807909920144019869b15862b142d58ff680f32aa413f812b117901d6554827f097604c2039c07314ce01d407b8907106a2ad2039c0730ca603dc4838079004a198c55a8047155101e60398983120e01d407b81ab003e2b0c2dc805d1bf501d60178a8a80e700bc54580f7159201cc386802f273e29e4047816b04f21ed436493930ba600745614073920e2b240d5800106b5017e0198b4e805f15ac017805f159209e43db870d120e1114504405f9d6600be0178ac9063a2b0c3868a67006603dc2b58a09120e11143db9190805f003c24e802f004a017c264890714ce2aa455a827f117a041c3ad89830da204b2038c01f1775017e02f8ab480c7007c561405f805e0094007849d01ee241c53381a90fa6041c3bb86cd025e014e02e8982805f00bc483403b83a2085a017c00f0996133455480f7008e2ad2011c001018d005e1c9813e80272cbc00b809f0046004c31c817d021e03ec6318c0b023a317200bc053002e000469f4017802e014c31a82fb0022337402f867b0cfa19e43b184dd024630d200bc63900a618d433d867d0cf2316400b82fb0022337401d80f909ba017c0cb819f197235d40ad8541005d00ee31a82fb0022337433d867d0c7200ec9c7819700bf017c64d403b98b218dc01d40178c7219ec31b867d06ce066400b803b271d014e03886350c6e1ab40ed805302a6305465f863505f619ec33e86390246018c633819702160732038c6350c6e01c4356815280e31ab431a867b0c6e18e40ed88210fde091436d85af09a633ca031c6370c72048c08e8c5d0612320202fc11d1869014e31b863503b60dc200bc67b0c6e19f431a86390cf203e4069801680930694428404781de197a012c047152e009454c845f094a007c36e8a9e808f011c5508025243e03dc02f8a85153206bc1708a730092014c0a2890100be24dc07b802527aa25f454c8a850c6a14543e9843f0ee60a5c14c91751406229c28d8c1880bf017c031406d8ba61bf2032c40b0d110126024874d0049018e012804900a6018c1338a9e80c7014c07b8a6100c62a644308a73028a240454d84ff0fa5018e03180f7152e0094007849d1536084c344840b02d50186319851300c1018e012817300932a84023c025003e05ac02485d50bce011c32284ad04de058490a404982d6009400f8a9f009225f42d6878d00c608ac5304049804a007c54f8631095a0122031c645008e12b4012801f153e09bc2a4824f02d6174c6078063242a086411b406383aa4852030c4611781011e012801f095a2a7c4be8047140501563378ce308d23e643ec81ff0e62162a029c025003e05ac0298aa10bce15340308a850bc2280c54f897d0d1e011c02a859d0846161a029c0250d3618d400f8a9f0bc2018c24e824300a601845428a031202059403c87070ffa25f2031c681004a19cc33f948300c22a14501816b12fa018c54f81d105a229ca031c67f0d020094339937080c305ac02f867f0ce6174401280610602007c1828a9f0d1e25f42a58a0314c201b4324822905661c6c38e87250e260a6c2b381c705910156340867f0ce600942d6805480c30094007849d0cfe19cc31a801f060a2a7c0ed868f14e6090c0308a9f004a13241d2843b01f2084c7a14061804a19fc33983050ba22a64012800f00a6009400f826f001e127406c890103524c3202fceb3004901569b88a9e80a7009449884c9126d00965528025153e06144134025806611bc55280250c5e014c22d827880a72a940008a610c8609da012caa500a62a7c317802504f205043da4053954a209c13c87b50ab618bc5cc846f0d91012622386c8808715242d681b6807f091c03984091dc500ee8f38040803f007c7598042803f007c2ef813b1085007e0218eb3003e00fc01d401f98ae177c0218049069a007c060805300aa03e40198637158e1a1c4458f7080ab0c9c59c828c80a7014c0218eb302760eda029c0530077007c2ef8043001e3acc09d917d006600ec06c40538092010c1a6801f16a23304051939708a219d4019800f03da19845638f708093010c62b805f0bbe00cc029804912fa3acc00f8a610b22003c1528637027613448be80552766222c40a847d24d60cd455e8a7280bf177c0198c570086014c759804914c225f41528d4503f61fc415b803f15762e8428a82c480a7003c1af83610cca505c30d84b908fa15c2024c0530bbe010c759800f003e199430d85230ae2)))) (q (q (ReplayFast.packedGroup 6 0x5e2b592bf0002174c0be86c30a9604fc00b8321062a0ac415a81390c920ccc3998011064219b4458846101ee0a3c09b401b8ad604fc2f08017064219b404380f7003604dc008804906320c5409982b517a604e2024c017002215ac09f83210cda1784043801b026e019c07b816b003a00042a5821928b2012409c8649066601846a382b102660b4a024c01700220c8433685e1010e006c09b80f702d60074000854b1ac604cc02440c1800215240a987d10d1902c600f8a8e8143007c4c3409b871e009204bca87140a01644bf408b84360fc40458123022e36d41018db68117048410786b481030afc2ac805e80df01c4088403d8816004200bc017007a006a00bc01d020a15ac19085e100de005c1318297007a025a01cc4590049005e01c8293002d00e62b5832d007a073c0b5801d020a022c037831b00720204183408b800249841de808a8073007415d81de802f05ac00e80010a96041401e81cf00de0c848da813302e600e40088173002e053a04bd26117720282045c09b155501be00e800102d60864196806f0322191404b406f8116178403782ab0162050461e40b18116094c18980b102ea0074336832102f6142c187856b065a00f410c816b0002302407580c100220be40b8818501b503ae008863b012e195417c817102e62c9a04bc097032102c600e8105007a05742b5801d257e022c14b80a1865a464c09f409b950e0284084408b82d60074000854b0ba64afc10c803d01360574045816a813705ac00e80010a96174c95f8219007a03ac5dc808b82aa17fa01ec43d0bc20c84008866d051e022c019856b013602b41a3819d0332068417c92950162036c01e80fd17f902c60c2800081370aac2f083210116026c2b58351069e04d405841418be217e209ac5e10642022c0be8033000219b4147816b032e152c09a818517fd04d601980010bf217942f881910b5a0622025c631022604ec025814a803705ac00d92bf0002174c07580a582ba1b2c3878173014903ae075816b003600042e992bf033e126c0d181350282051454484fd0585068e0d1814a834b06940a5419f80364afc0b580010ba603ac0a5819f034b04fc0d1c0f70276191c27e851524a9067e00d816b0002174c2a5814b06520ad40b98039802205ac052876b0e1e191c20587010fba1a4464985cc803700e4194801a8003000456b4039800200e20cbc0010371065600081a2814b0004052419380020e520c8c00115b5054e0008152831300043e24185800250720c1c0010f4105f6000879082e700045ea41698002286a0b3c00111dd058e0008ed082c300049ca415f800222120aec0012749056e0008868829f00045db414b80022afa0a2c001166d05060008b7e827f000454a413b80022a0a09cc00114dd04de0008ab2826b000457e412f800227ba096c001168504ae000891c823b00044f0411b8002284a089c0011221042e000898c821300044a441078b560092082c0011abd040e0e181f909d23ae200dc92503910006000801a82030a5c61840fb906e017a075c0eb10c5001e003802481eb0e3401240eb85524a42074c4cd001d0396250802481c303bc45e84a526bd037e23084fb0809036e88190fd09ca405a06cc4510191034e00f83a481a3376c2728e62819f133401280190f5a001a009c013159d01160098044819b004c40240c98026064a054c0130151031e00980ce8183004c13840bf8026197205ec01304f902ee00983d8816b004c1d740b380261b8a02dc01300b5024e009827a8123004c8f2408f802650ea045c0132659021e0098b708107004c98a407b8026212a03cc013241d0016009800480eb004c64f407380260dfa038c0130381018e009868480bf004c31640598c622fea01bc90f11f900be15a814e804712d4012401ba59a1edc008862f0dce50da008c023151600bc01b801b0022003c02c84d114ce03dc55a8861093629e202cc01b002200bc2848327006e003c1cf84c9004a016458689cf175a01740838dcd0b7201c202cc01b004a0e3400d8011005e14241938037001e0e7c264802514ce260c55a805d020e0ddc16f8dc0808314f4012401b8036004402084cd232e010400884cd001e285c17b40419586004401b8041001e12742658ab501ee2b1c554942314ce041c22f849910561d7a020c023151500de0118a8b1d660042011c02300c60042011c013004600440178a67130600dc50b80250b7201740208a7900b2282416383ae80b300ec37c90d08083004c012802f07b212bc55a4037930600bc0b580371412196c08682d114f100de01b8a7901ee01a43eb86ed156900de2f080f7005e126c5548ab5004f461437a40239306009c011816a804f2b14008878f1a89008e2d680368037007c008c0411592023c564802f04f21ed43d987b70f3245d40b5801b0bae008c0088a79017a0c8c15a8c9523a6009c56240119592006c011816b04f21ed43c0801111061e64068841d16ed008e0b5801b0bae2b2401780d1158600cc1208bb9039250fc045401b82d62b2402c80730036017c53d84fd0045006e039816b159209e43d99175002201045618a8b00660d6c469801b0a5e1754295407382d62b2413c87b50f0200440208073151632cca24841f004a2aa4595801a80e729e402cc07302d62b2400e80590cde008a02cc013056a) (q (ReplayFast.packedGroup 6 0x122a01fd0971c1603f4847401d8002003c26583270a1600fc759839f0092198400e80ad0292029604780c90143012c05080b9226d0286050809b81fa0424737404b8096050408b815d1cc1012e0258e6b02e239d200ec001001e132c02486611d6600fc1088d5b0136029400e80b902e2051473a40b9a2920554741401d8002084400784cb007e3acc02486611ab60072052ce6b226e053c00e912c813700046ad800f0996142c19380490cc23acc1cf803f0422026c050814102ba0074730407980f216c2050c5a51cc9026e000800f099600fc0248d5b0cc23acc10880fd0212045c737801d89361a5404780d9019a03243d683c9015e0044033801d09b203ea047c2c709be045c2f5408d83620b1a033c0670112023404780fd012b04b46f0408fa25e139480f408d8282045c06840898112050408b8e6881133a0407e913480cf070c0ee8145030501460508000809705140a7912c80930004285803f0cca187424580f3064e12e4024836706da066412f817a809300041938eb304221304460810c807f00042858327007e1e949b1800f09963acc16381b10d2a2d1c281800a807f000475986730a160c9c00784810422520c24d809515d605fa00dc1751c9205d400d910c807b35140004033a43643ac0a290f080433914842820b21c1006e0a09106802f008400040098d360002001c01f0003005c004813f00220584000808f0036000c0338049000200cc0af851d032a00f462a87e3119100f6000803302be06449c1816a8037023c0a5851702b6000401980670a3a35cc0244001820a023c01e803f165602ec00d80010c62068a01fc08f007a2cac0008631014900f60cf801702d2004427b80010136059a017c5d901ad006e09f8009802215ac08d80090066000400d817d02d6152c0a98051032a0ce200dc033011e141c01e8327039e2cac0ed8153081e066c0638163021601746ff40098ad600f4004815303b6006c025831f02d605cc017851d0dfe0042017d1bd070e074c0c7401b801215ac0a9808d007a006c0898655007e0a5c017816b02fa4afc60f9183043e04aa017c31f005e482a01fc03d0caa00242b581db011a044c01f804b063e00be19d802e80970024000808d0096004201fc287025208d401f80890c7e2132046c56b0012054c000816b0a96073495f801b022603dc0b184fd18721b1405c84210119002601e85df011e15aca1f824111921f8c2fc85f1001200440af851d0181044e2b5811a81af026c375403d8ad600f2060c19502d6102c77b403d818200cc0c8801102c200f2060c56b02d205ac0ed81530322191400080c1028e384402e81930bce1a92060c08f0ad605a40b5819100024afc59580c1032216b408e812f0bce035a06fc0ab240d023e06f8bb90226023c2b581848227037c2ef80f7177249843738fef0295039e252878909d5023e09f80df01ce023c0ea8017023649843738bb90d921cac0eb813a81cf03dc5dc92610dce044c0d580e681bf037c09b41d7a1a2042a0eac323039f19b47d680ba839b005c08641cb8a2e2aea0bac17502720574726417582ea394a0e4c1c91c8e053c87d41c982e2051472441bb8c52187c2cf845107750616373800102a6061405cc0b902d506e6875815521d9066e05d85328307408c8af84e522a905e66d48f9102723dfa0b3c153234904b673c84e51d0100f60b580f7007a488206fc017023600cc000816b0e0a0042047c6e7027e0044284850b24c2059c096867f011e05e41988a7b0306037a096c50b24c2059c33f808f002204b4543833102f313c494786070401059e2848172811f005c04740e781ee052c208930c8177005c0868001002e2e1c259407d8c8e135c61992b4806b01f40dc80bb0069033e07a8d08806b15ac03e81b9054600cc4488121006a076c44883a50426424205dc0e902cd02767089097029e424a03ec32701da2bec44080bb06da039c457809d00fa1ec48f6409d864e03b457d856b0a1205e44409293013a06ea05dc509064e05e4418849d03360ab4019856b15f62bac9498015242202ec0678000838f06fc1f841c39d1216d46f241c18382414c82e81391be907060e0814f02ba37ea0e0cdf10282415a0dfc14102ba3f720ddc19b0a4d06e65958211006600042b581db02a6042c0dac12100ba38420d8c4e102ba17aa0d6c6511ae24a642a781d309de19cc9a8805e834b00549f6849b2421067e00081210215067604383f68143065c05081071311065e09a8121003e2b4a0c4c21103c105d60a7911882cb135426d866480a300cc00080510309012600b8049023605f408980330002059438384410215012600b811b022603dc0d586e728f61cac024402587f200920b8c3d1004905761ed802482ab0f5c012414f87ba00920a2c3e9004905061fa802482730f8c012405d80ba009209ac5b3004904862dc8024822f0f9c012410987aa009207ec3ef004903ae25d802481b712bc01240bd876a0092043c4a70049019e00f81c880c313d43ea401d8c4a02f200bc0170276018400886e70ad6007495f813f06624b940a5406189ee004200ec0170066007493086e70ad6069200ec0330ad603dc09d815b027e072408981ab0039012696d810a803b0b840a5401b8ad6058200bc16b003a000495f85d30a96006c0be86c50e02005c10c81bf0021) (ReplayFast.packedGroup 6 0x440b5851327b50216045800d0a522ee425b8085000a003404084b7011601842948bb9012a13440478a890c8e145429a87750eee1d4c39380a710b60e2c165408f896e0cc461287750efa1d9c391808f07ee179408085fe811f29dc048808f12090256813800081130014044800081230ad47ed813310a20042047c1a901de3ce2045c32d001a14a45dc8303000a14a45dc8a89154e12dc0c34061801a018425b807d89562a9a030c00501f203b4006852917720204008851300c214d4543877d035e1c8ca098a75056a0c8c03e8aa6811304840584087800a2a22042c005054e41140d78a88804b00140f5897a801b03dc00080810ca64d74000800d12fe006402e801f155a17ac05a933503b6382a006c025000a00040758085003e022400685eb016a076c705808b053e416404381210406283470f889b0d7a0f146c6408b8002007c71e820d074a1b1c732400d81f2003407781a71e710226075805d010f000400f89870c162602012c0870a02000407580250bd63a0c02e801f016a261c4b283930bb61822012c00101d6238400f805d12160e4c012873f0ea6029c482408782b203bc07c8f90810b00144bd8a8701020004002801f142e2a3c075805d0726048401282750e7d020600282f700e1006600c890280e3000472680ff00e101e607f800080e340f40918c8725ae3db2034d1970001015e000804b00ae01949cf801f00d2260455d8ab90b5a00ba034c001003e03dc0438515273e05ac01c819d0a6a179c3ba806915a501960c4800080af0014000804b0d3613249cf80f701aa1b9c01c849d19a632ba025c0010093050c00084cb232e011600282f6806f0ccc1258ca4803300dc5318005150e2a9c19980190c6200442468ad880330064000403792fe001454381a7006e2a9c020c517002100de00080451556285c00f848d154e0124556804b008200da025c005150e29d406d805d02621cb41c840498002007c5568001008a2aac50b801f02420124025853b00a64cd40ed90288097000450b812120c501260008a17003e01241d2821320990126000866d0ca61a6c00f80f9095202a41264045808a00145438aa705320004502801f0bc22ab40348838808b001454381ab154e0d7439787210fa501060028631150e176411840358c8a191c55d400f8386003c0ae8094801f003c739401d878e0102007ce6d09ca3772002c001008a00d407480f7000a007c759801d14d615ac0868084800b00040b585d5008a00d407480f7000a2ee4007849d0c62012428a856b17d23acc4818a63021a218453a404982d60004022800f093a00d4074839308be17540028bb91a110116000803501d203dc002800f093a2a9c00f8ab9072605ac0328010806b000400280d30002012417a8005001e134401a8045130225fc4bb80e700210116000800f000a011407c84d1006a01746d1800100ba003c002804501f2134401a8daf022e36a2024c001000a011407c800f09a200d40248f67009601746cf404b800a4c62024c001000a011407c800f09a200d46cf8d4500ba262490d8981017a3da2022c001000a003c26883270a12011402b837308261e9444081a1009201043f58b668093001422787ad0f824acc5fe40458002001400784d10a120c9c17a839f008a012430a8213003e0872024c001000a003c268850905ea0c9c022839f0ad6127400f816b0092261c4c0896512ee12cc25f897880930014090805d15722ab453580f505c50116000800501a5007600080e901ee001455c8aad121606a40708eb314d5006600f8aac80270484455400d80022384090801f121500162b580010092003c022866105ea0064265800519624cac94f8783005200540158b51015602b400681f50ede06f400940058002012400c800f0996011433082f5090211dc00e8211009601341f8811f168e48ac0a0800303b6001470781771bf100160ed80af00224c04002808a80970004265848108ee01c45a3922b014602bc02583f10242007c0c0404b8d0e012c002812680e300040d681c103b605dc02e83f1023e06fc6cb40498ad6000400784cb0032486c022866105ea120423b801d0422012404f808d0096070400f947502ee4cac04e8197009901260248001001e132c00c804508fa4d8c19582f5063e4a7c90d8661090211dc00e821100e20d840e0804d00f205dc0cb809c80f30e6c1d193af044901c6000800f0032011423e936306560bd40e28001008a0bd4007929f0996006490d848104460132025cb5100e221ba024c001003e000400c800f0996011490d82f50cc20234048847728ea1e9c04040458002006400784cb1a8a006e90d801a8033000400784cb0032198401140198002003c2658019003a1a0c759831f0092029405080ad0d2a113c0088c7b00cd0066000800f009611d42658eb3011e01e400080110cca003c2658eb3011e02ec00c80a1196251dc0228d3300cd006600082110a3a000405d800f099646b401680190cfe4a0c0ef86650422023c05980c508fe004408f808b01123a240a2913e8117144c28b808b13b502ee000800f0cfe3acc26580ad253e206c050404b80023acc00e800f09960124050869505fa113c00880ad0096019c2aa848a80970004007801d015a132c232801108f21aec02587ad000d012e03386950096047a024d2d70f3a))) (q (ReplayFast.packedGroup 6 0x2841c988830f0e1c2400d8009012a0334007401b8002028424e80159eae0042007c001011e024409080a10726220c3bf86ef0a96191401e8588801b023c00b8001014202ec07b80870bc2009a005c50108be03940674007856a006a000c001005600540568007235a002c00780830045001e012802b014e036c00a81c1003e1474008805f00190006012802b014e02c406d8015001619b400180010cfe004409e85f90a3a1d3c2f88067000e02cc15e8150800300c4001801d00560054007800b0916014ca3a87a7044200a400085ff0be217cc06540018d0200ac012800b0bee0004515823280030004360402980560054001800f003a122ca3a810f004a17e42f882fd005100c6012802b014e02c4005803108fa014c3f1403180d60074012800f0916001c33f86010bf2235c2288802803b00ac05380b10902001c00e802b002a009421a91ad015a155200ec02b002a009405380b1086a120400386950f5a0072015c0650096002c24d802b0d6e19fc405402b8382004428e800b0936000c025801f00fe03cc02f80bd020e453a012c00b002e021424d400f801e187406d851d0162029423380c70c56002c33680070d2a02cc030801c801f187406d849b0017012c00580230152036c07b400d801a00948a381411ce500368af8e89029e453a005c057001603b401c803e8017003402280230a161fcc1e491ad015a0404005800f089200aa007ccb12422016c15c91ce801b000c00b8023000e11dc240808d03820114285852900221474054806f001a003c658804d0b0600c40398a3d009d003e28e8123001d013e285800702fe2fb434080c3034a0ea2022c695179a001a014c0450052047a022c1c1038e1c0a021c3cb0d6e17fc2f080d2806700cc0548003009602c40508087093a010c04740338066022a01ec0bd010d00ce16080228003062c0004031859e0002016c0a90045001e1ff80068057034c218400d801a00a6014815d02823692014cdaf029e3e12012c15d02723a02011c0450001008606a8000803f021c06b8756800301e4001803d00422b4c01e80210002072c0084001804201a400f800126564a7c05680990f0651dc05d803d093a43d482080e700fe0534259402180024cac014803d253e02ac0fe80ad0056055c2fa83a6803f000c000932b23ce00f4a3987830fe2009401e805121ed0076033801080373f6c008813308f5000601e8023003603dc00080870116024404a82b710c2040c04040018036000401680f700d202945dc801d12ee01a424e81af0a6e1dcc8ba8ca4803b006c000802d01ee01a40528bb90042007c00e8aae803f01a4052849d06de007c37e40218062008455d40318036000401680f700d202945dc86a30eea1d4c69580ed17f900b600d80f70a2a021c55d89810043299400ec1e70666008401840018046006c001801d05de000401687cd009e00cc5dc86c70d92421c3eb9337070202dc92089808067126c04e80fd006601c2027c0030046006c03483a50936120404e80fd009d00b6001841310c60e9436390091c8d000600e80230006104c03481db0962479c43180010d8e391c7e4811919823d9a00ec01b0046000c209801d03b6218c074401d80061fc40fd81f9015e00b43d3801c804701a403180a517fa120401140638006018a010c4e923e247240104063807a006c07c807b00c63cc403f80f30b5a3dca031c07b0d62049407b81e7006213a40fd8075206e0364031407b81f20a8c0708f30806700cc722401b80d2021400d811480eb0494199809f01de0282038c1b91c89006e0388069010a02ec0b2801a80e301c40348085017607240b287af1101018e06f829121e90186056815080bf144407b403f81720024008807100fa025c022800d0bd603fc05c848108f2026c02f82b500c211fc03d862901ba024c9a281bb05fa01d451585e5093a026c34a85eb0a3a019c099816d242205bc055809900c6030401f4075831a044201fc0710bd603fc01f9403017e4cdc07885c080bf1a5403a80b300be1eb405180ad002214b42aa80668137026c0824093859e024a05cc07101fe02c40308071001a01f405c87af0792316c015838506f20e0c02283cb018a0044056921100cd02e604d8d7b0209026e04d80b8820b399489b813922510186082800d010a0182082c07101fe02c206ac0ff01a9025e030800c800b001404b40f1800a03c2061c005018501fe002807e820300140f440018366000207fc005047903f6002898e81f700143ae40f5800a164a079c005118d03a6a0b800081cf00143ff40e1800a17f205bc005016d036e370800081b30014a3740d7800a51b206ad35d0001034e002829e81a3000400285c6819b001499d40c9a48e0002063d351000103166828000818300147ac40bb899a0002058d1e9000102a63298000814f194400040a589960002050c005150d027e00288fe813b00141a54095800a2a42048c00512f5023e0028a8e8117001452f408589920002040c00514e101f60008081001a025426580608093285c00040158d7e0002006c00d000201247c8807d02f2000c3bd8015045e047a03ecf7d01fa36a200fc001003e1764588400d801a021403e8005001a022c0408085011e2a1c0d7905a811f001454381af003214a45dc849d184a1df4391941314ea0ad419183170266) (q (ReplayFast.packedGroup 4 0x2b4c05380c9177203dc0688ab901f6011c63980e312160cb40038a7c801700040028003155a2ae4373800a802300142bd801101ee005c05d81350006017455c80bd1cea336c0214011800200140018aad00362ae2007c001000a000c55684a51571001600080050242003c006805d0022004c5028aaf003247d2009c011000a0174090800f001a0e4c0758013141e15242b287870e120052009c1210026006637b803a802300040028121001e004403b8001155e0e4c07585d90c1100460028121005e093c322800d000a0484008833100a9004600084f100a629d427a8010800b008c0008019001e00340248bb901ee001402c8a0f140e006e127849e80330084007802d016200d424e8001001a03dc0d78bb90bc200442898285268610fa007c0010c6200240b5849d0ba6003c0648bb901ee00349e986fc801f0004007816b0a96002424e81210036017400c8a05036e281a00cc00102d6152c004849d001a0b1c6fd80b5034e00640db8904803700045dc812102d6084c4da400f8ab608ec0e881db036a000400680c91772016407b400d80020284006800f0006023c05b801b019203dc043820502d5006e048800f00660252007c00f0006023a007c0010122022400680a10ab603d41c981db0e2100360018001011e05ac048800d0242) (ReplayFast.packedGroup 2 0x8003000e00144bf89871302039430540078006000411c8005001a261c4c080071312093c00480bb009225dc020803680130004002898112fe127c07b4007800200340028981019200245dc80f702d6127428a806c800b00040068005001e00440058003155a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36126 : (runProg 6 (evenMask 217) (s36126,get4 s36126 0) p36126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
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
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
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
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 46] [57] 0 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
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
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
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
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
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
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h63 h64 h68 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h127 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36126 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4124 u84 84),(R Z7295 u80 80),(R u1 Z3 1)⟩,⟨Z973,(R (R Z5195 u26 26) u90 90),Z973,Z973⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),Z5926,(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z6795 u68 68),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128)⟩⟩,⟨⟨Z290,Z4384,Z7518,Z290⟩,⟨(R u7 Z1149 7),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2177,Z6178,Z2177,Z2177⟩,⟨(R u126 Z3208 126),(R (R Z6875 u68 68) u104 104),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z493,(R (R Z4940 u26 26) u90 90),(R Z7744 u28 28),Z493⟩,⟨Z1447,(R Z5446 u109 109),Z1447,Z1447⟩,⟨(R u62 (R u38 Z2365 38) 62),(R Z6410 u28 28),(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,⟨Z3524,Z7039,Z3524,Z3524⟩⟩,⟨⟨Z705,(R (R (R (R Z5079 u26 26) u84 84) u90 90) u107 107),Z705,Z705⟩,⟨(R u65 Z1698 65),Z5638,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,(R Z6715 u68 68),Z2623,Z2623⟩,⟨Z3776,Z7154,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4168 u84 84),(R Z7375 u116 116),(R u65 Z27 65)⟩,⟨Z1038,(R Z5227 u109 109),Z1038,Z1038⟩,⟨(R u38 Z1931 38),(R (R Z5992 u28 28) u68 68),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u121 Z2958 121),(R Z6814 u68 68),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4486,Z7584,(R u71 Z325 71)⟩,⟨(R Z1207 u56 56),(R (R Z5358 u26 26) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2244,(R Z6236 u80 80),Z2244,Z2244⟩,⟨Z3333,Z6894,Z3333,Z3333⟩⟩,⟨⟨(R u12 Z555 12),Z4981,(R Z7767 u28 28),(R u12 Z555 12)⟩,⟨(R u126 Z1535 126),Z5488,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),(R Z6488 u116 116),(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3609,Z7062,Z3609,Z3609⟩⟩,⟨⟨(R u71 Z751 71),(R Z5103 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,Z5688,Z1754,Z1754⟩,⟨(R Z2662 u116 116),(R Z6739 u68 68),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3824,(R Z7188 u80 80),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4262 u26 26) u90 90),(R (R Z7450 u28 28) u80 80),(R u65 Z67 65)⟩,⟨Z1080,(R (R Z5281 u107 107) u117 117),Z1080,Z1080⟩,⟨(R u7 Z1993 7),Z6036,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3021 57),(R Z6836 u68 68),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4602 u107 107),Z7615,(R u7 Z341 7)⟩,⟨Z1341,(R (R (R Z5390 u26 26) u90 90) u109 109),Z1341,Z1341⟩,⟨(R u12 Z2260 12),(R Z6296 u80 80),(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3385,Z6925,Z3385,Z3385⟩⟩,⟨⟨Z621,(R Z5013 u109 109),(R Z7821 u116 116),Z621⟩,⟨Z1584,Z5544,Z1584,Z1584⟩,⟨(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R Z6564 u28 28) u116 116),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R Z2504 u80 80) u104 104) u128 128)⟩,⟨Z3663,Z7082,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5130 u84 84) u109 109),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1794,Z5768,Z1794,Z1794⟩,⟨Z2729,(R Z6756 u68 68),Z2729,Z2729⟩,⟨Z3866,(R Z7228 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z4297 u26 26) u90 90) u117 117),(R (R Z7484 u80 80) u116 116),Z194⟩,⟨Z1123,(R (R Z5315 u26 26) u90 90),Z1123,Z1123⟩,⟨(R u57 Z2089 57),Z6108,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3107,(R Z6856 u68 68),Z3107,Z3107⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z7688 u28 28),(R u65 Z424 65)⟩,⟨Z1381,Z5421,Z1381,Z1381⟩,⟨Z2306,(R Z6348 u80 80),Z2306,Z2306⟩,⟨Z3470,(R Z6972 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z657,Z5042,(R Z7847 u104 104),Z657⟩,⟨Z1637,Z5593,Z1637,Z1637⟩,⟨Z2573,Z6652,Z2573,Z2573⟩,⟨Z3719,(R Z7113 u104 104),Z3719,Z3719⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z5163 u84 84) u107 107),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1827,(R (R Z5807 u107 107) u117 117),Z1827,Z1827⟩,⟨(R u126 (R u120 Z2813 120) 126),(R (R Z6774 u68 68) u104 104),(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩,⟨(R Z4052 u84 84),(R Z7270 u116 116),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4132 u84 84),(R Z7300 u80 80),(R u1 Z15 1)⟩,⟨Z980,(R (R (R Z5200 u26 26) u90 90) u109 109),Z980,Z980⟩,⟨(R u38 Z1874 38),(R Z5956 u68 68),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u57 Z2945 57),(R Z6800 u68 68),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4400,(R Z7527 u28 28),(R Z297 u102 102)⟩,⟨(R u71 Z1165 71),(R (R (R Z5343 u26 26) u90 90) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2186,Z6192,Z2186,Z2186⟩,⟨(R u63 Z3230 63),(R (R Z6881 u68 68) u116 116),(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z519,(R (R Z4945 u26 26) u90 90),(R Z7750 u28 28),Z519⟩,⟨(R (R Z1469 u30 30) u61 61),Z5452,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u126 Z2390 126),Z6428,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3545,Z7044,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5083 u26 26) u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u65 Z1704 65),Z5665,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2634,(R Z6724 u68 68),Z2634,Z2634⟩,⟨Z3783,Z7160,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4190 u26 26) u90 90),(R (R Z7409 u80 80) u116 116),(R u65 Z31 65)⟩,⟨Z1047,(R Z5239 u109 109),Z1047,Z1047⟩,⟨(R u38 Z1937 38),(R Z6000 u68 68),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u121 Z2962 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4554 u107 107),(R Z7589 u28 28),(R u71 Z329 71)⟩,⟨(R u120 Z1223 120),(R (R (R Z5374 u26 26) u90 90) u109 109),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2248,Z6252,Z2248,Z2248⟩,⟨Z3351,Z6898,Z3351,Z3351⟩⟩,⟨⟨(R u12 Z564 12),Z4985,(R Z7798 u104 104),(R u12 Z564 12)⟩,⟨(R u126 Z1546 126),Z5509,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2454,Z6512,Z2454,Z2454⟩,⟨Z3614,(R Z7068 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u12 Z771 12),(R Z5110 u84 84),(R u12 Z771 12),(R u12 Z771 12)⟩,⟨(R Z1761 u102 102),(R Z5698 u117 117),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2668,(R (R Z6743 u68 68) u104 104),Z2668,Z2668⟩,⟨Z3835,(R (R Z7197 u80 80) u104 104),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4274 u26 26) u90 90),(R Z7461 u80 80),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),(R Z5287 u109 109),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2016 71),(R Z6062 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R (R Z6841 u28 28) u68 68),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4614 u107 107),Z7627,(R u71 Z363 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5395 u26 26) u90 90) u109 109),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2280,(R (R Z6310 u28 28) u80 80),Z2280,Z2280⟩,⟨Z3425,(R Z6933 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z628,Z5019,(R (R Z7825 u104 104) u116 116),Z628⟩,⟨Z1600,(R Z5553 u107 107),Z1600,Z1600⟩,⟨(R u57 Z2509 57),Z6592,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3677,(R Z7090 u104 104),Z3677,Z3677⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5134 u84 84) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1815 u107 107),(R Z5775 u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R Z2740 u61 61),(R Z6760 u68 68),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨Z3875,(R Z7249 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4308 u26 26) u90 90),(R Z7491 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1127,(R (R Z5320 u26 26) u90 90),Z1127,Z1127⟩,⟨(R (R Z2131 u107 107) u109 109),Z6124,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R Z3121 u116 116),(R Z6860 u68 68),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4909 u84 84),(R (R Z7695 u28 28) u116 116),(R u65 Z431 65)⟩,⟨Z1388,Z5426,Z1388,Z1388⟩,⟨(R Z2316 u61 61),(R Z6362 u28 28),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3495,(R Z6994 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z667,(R Z5059 u84 84),Z667,Z667⟩,⟨(R (R Z1656 u80 80) u128 128),Z5610,(R (R Z1656 u80 80) u128 128),(R (R Z1656 u80 80) u128 128)⟩,⟨Z2585,(R Z6668 u116 116),Z2585,Z2585⟩,⟨Z3737,(R Z7130 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z938,(R (R Z5170 u84 84) u109 109),Z938,Z938⟩,⟨Z1831,(R Z5818 u109 109),Z1831,Z1831⟩,⟨Z2837,(R (R Z6780 u68 68) u80 80),Z2837,Z2837⟩,⟨Z4064,Z7275,Z4064,Z4064⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4142 u84 84),(R Z7322 u28 28),(R u65 Z19 65)⟩,⟨Z989,(R (R (R Z5204 u26 26) u90 90) u117 117),Z989,Z989⟩,⟨Z1897,(R Z5968 u68 68),Z1897,Z1897⟩,⟨(R u121 Z2949 121),(R (R Z6804 u68 68) u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4416,(R Z7544 u116 116),(R u7 Z316 7)⟩,⟨(R u71 Z1172 71),(R (R Z5347 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2198,Z6208,Z2198,Z2198⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z6886 u80 80),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4950 u26 26) u90 90),(R Z7755 u28 28),(R (R Z543 u76 76) u107 107)⟩,⟨Z1485,Z5467,Z1485,Z1485⟩,⟨Z2402,Z6448,Z2402,Z2402⟩,⟨Z3572,Z7050,Z3572,Z3572⟩⟩,⟨⟨(R u7 Z722 7),(R Z5089 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R Z5673 u107 107),Z1726,Z1726⟩,⟨Z2652,(R Z6731 u68 68),Z2652,Z2652⟩,⟨Z3789,(R (R Z7165 u104 104) u116 116),Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4220 u107 107),(R (R Z7421 u80 80) u116 116),(R u1 Z36 1)⟩,⟨Z1070,(R Z5254 u117 117),Z1070,Z1070⟩,⟨(R u38 Z1950 38),(R Z6016 u68 68),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z6824 u68 68) u104 104),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u71 Z333 71),Z4570,(R Z7593 u28 28),(R u71 Z333 71)⟩,⟨Z1235,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1235,Z1235⟩,⟨(R u12 Z2252 12),Z6268,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨Z3359,(R Z6902 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R (R u12 Z572 12) u28 28),Z4992,(R Z7806 u116 116),(R (R u12 Z572 12) u28 28)⟩,⟨(R u63 Z1557 63),Z5515,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2463,(R Z6536 u28 28),Z2463,Z2463⟩,⟨Z3619,(R (R Z7072 u28 28) u80 80),Z3619,Z3619⟩⟩,⟨⟨Z782,(R (R Z5118 u84 84) u107 107),Z782,Z782⟩,⟨Z1765,(R Z5755 u107 107),Z1765,Z1765⟩,⟨Z2675,(R Z6748 u68 68),Z2675,Z2675⟩,⟨Z3854,Z7202,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4284 u26 26) u90 90) u109 109),(R Z7468 u80 80),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1103,(R Z5294 u117 117),Z1103,Z1103⟩,⟨(R u71 Z2022 71),Z6080,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z3046 121),(R (R Z6845 u28 28) u68 68),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4644 u109 109),(R Z7633 u28 28),(R u1 Z392 1)⟩,⟨Z1370,(R (R Z5401 u26 26) u90 90),Z1370,Z1370⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6328 u80 80),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,⟨Z3439,(R Z6937 u80 80),Z3439,Z3439⟩⟩,⟨⟨(R Z647 u109 109),(R Z5029 u109 109),Z7831,(R Z647 u109 109)⟩,⟨(R Z1604 u127 127),(R Z5561 u109 109),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 Z2541 121),Z6608,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3707,(R Z7097 u28 28),Z3707,Z3707⟩⟩,⟨⟨Z877,(R Z5150 u84 84),Z877,Z877⟩,⟨Z1819,(R (R Z5791 u107 107) u109 109),Z1819,Z1819⟩,⟨Z2772,(R (R Z6764 u68 68) u80 80),Z2772,Z2772⟩,⟨Z3879,(R (R Z7255 u28 28) u116 116),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4332,Z7498,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z5327 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2160,Z6144,Z2160,Z2160⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R Z6865 u68 68),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z473,(R Z4915 u84 84),(R (R Z7736 u28 28) u104 104),Z473⟩,⟨Z1392,Z5433,Z1392,Z1392⟩,⟨Z2348,(R Z6384 u104 104),Z2348,Z2348⟩,⟨Z3503,(R (R Z6999 u28 28) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z685,(R Z5068 u84 84),Z685,Z685⟩,⟨(R u1 Z1663 1),(R Z5623 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2607 u116 116),(R Z6688 u104 104),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3756,(R Z7134 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z958,(R Z5178 u84 84),Z958,Z958⟩,⟨Z1835,(R (R Z5833 u109 109) u117 117),Z1835,Z1835⟩,⟨(R u120 Z2857 120),(R (R Z6786 u68 68) u80 80),(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨Z4076,(R Z7283 u104 104),Z4076,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4156 u84 84) u107 107),(R Z7359 u28 28),(R u65 Z23 65)⟩,⟨Z1023,Z5216,Z1023,Z1023⟩,⟨(R u38 Z1925 38),(R Z5980 u68 68),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u121 Z2954 121),(R Z6809 u68 68),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4448,Z7561,(R u71 Z320 71)⟩,⟨Z1193,(R (R (R Z5354 u26 26) u90 90) u107 107),Z1193,Z1193⟩,⟨Z2212,Z6224,Z2212,Z2212⟩,⟨Z3321,Z6890,Z3321,Z3321⟩⟩,⟨⟨(R u12 Z548 12),Z4956,(R (R (R Z7761 u28 28) u104 104) u116 116),(R u12 Z548 12)⟩,⟨Z1497,(R (R Z5473 u107 107) u109 109),Z1497,Z1497⟩,⟨(R u63 Z2418 63),Z6468,(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3591,Z7056,Z3591,Z3591⟩⟩,⟨⟨(R u71 Z745 71),(R Z5095 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1741,(R Z5678 u107 107),Z1741,Z1741⟩,⟨Z2658,(R Z6735 u68 68),Z2658,Z2658⟩,⟨Z3803,Z7175,Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4240 u117 117),(R (R Z7445 u28 28) u80 80),(R u1 Z40 1)⟩,⟨(R Z1075 u117 117),(R Z5273 u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u7 Z1986 7),(R Z6028 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6830 u68 68),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4594 u107 107),Z7601,(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2256,(R Z6286 u116 116),Z2256,Z2256⟩,⟨Z3376,Z6919,Z3376,Z3376⟩⟩,⟨⟨Z612,Z4996,Z7812,Z612⟩,⟨Z1574,Z5522,Z1574,Z1574⟩,⟨(R Z2480 u64 64),(R (R Z6552 u28 28) u104 104),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3645,(R (R Z7077 u80 80) u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u1 Z823 1),(R Z5122 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1788,(R Z5761 u109 109),Z1788,Z1788⟩,⟨Z2682,(R Z6752 u68 68),Z2682,Z2682⟩,⟨Z3861,Z7218,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4292 u26 26) u90 90),(R Z7476 u80 80),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1112,(R Z5303 u117 117),Z1112,Z1112⟩,⟨(R u38 Z2041 38),(R Z6096 u116 116),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨(R Z3092 u64 64),(R Z6850 u68 68),(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),Z4688,(R (R Z7650 u28 28) u116 116),(R u65 Z415 65)⟩,⟨Z1375,(R (R (R Z5408 u26 26) u90 90) u117 117),Z1375,Z1375⟩,⟨(R Z2294 u76 76),(R Z6337 u80 80),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3446,Z6948,Z3446,Z3446⟩⟩,⟨⟨Z652,Z5036,(R Z7842 u116 116),Z652⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5572,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2556 u117 117),Z6632,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3713,(R Z7105 u116 116),Z3713,Z3713⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5157 u84 84) u107 107) u109 109),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1823,(R Z5797 u107 107),Z1823,Z1823⟩,⟨(R u62 (R u38 Z2789 38) 62),(R Z6770 u68 68),(R u62 (R u38 Z2789 38) 62),(R u62 (R u38 Z2789 38) 62)⟩,⟨Z3883,(R Z7263 u116 116),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u38 Z267 38),Z4342,(R Z7512 u28 28),(R u38 Z267 38)⟩,⟨(R u7 Z1143 7),(R (R (R Z5332 u26 26) u90 90) u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2166,(R Z6164 u116 116),Z2166,Z2166⟩,⟨(R u126 Z3204 126),(R (R Z6869 u68 68) u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4921 u26 26) u90 90),(R Z7740 u28 28),(R (R Z489 u76 76) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5438,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u62 Z2358 62),Z6400,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3510,Z7031,Z3510,Z3510⟩⟩,⟨⟨(R Z701 u80 80),(R (R (R Z5074 u26 26) u84 84) u90 90),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨(R u65 Z1689 65),(R (R Z5628 u109 109) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2612 u116 116),Z6708,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3762,(R Z7143 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R Z967 u84 84),(R Z5185 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1844,(R Z5858 u117 117),Z1844,Z1844⟩,⟨(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R Z6790 u68 68) u80 80),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128)⟩,⟨Z4100,Z7289,Z4100,Z4100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4126 u26 26) u84 84) u90 90),(R Z7296 u80 80),(R u1 Z5 1)⟩,⟨Z974,(R (R Z5196 u26 26) u90 90),Z974,Z974⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),Z5930,(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u57 Z2933 57),(R (R Z6796 u28 28) u68 68),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨Z294,(R Z4388 u107 107),(R Z7520 u116 116),Z294⟩,⟨(R u71 Z1158 71),(R (R Z5338 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2180,Z6180,Z2180,Z2180⟩,⟨(R u126 Z3209 126),(R (R (R Z6876 u68 68) u104 104) u116 116),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u12 Z496 12),(R (R Z4942 u26 26) u90 90),(R Z7745 u28 28),(R u12 Z496 12)⟩,⟨Z1458,Z5447,Z1458,Z1458⟩,⟨(R u62 Z2367 62),(R Z6412 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3528,Z7040,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z707 7),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1700 65),(R Z5639 u117 117),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2629,(R (R Z6716 u68 68) u80 80),Z2629,Z2629⟩,⟨Z3778,Z7155,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4172 u84 84),(R (R Z7390 u104 104) u116 116),(R u65 Z28 65)⟩,⟨Z1041,Z5229,Z1041,Z1041⟩,⟨(R u38 Z1933 38),(R Z5993 u68 68),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u121 Z2959 121),(R Z6815 u68 68),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4494,Z7585,(R u71 Z326 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2245,Z6240,Z2245,Z2245⟩,⟨Z3337,Z6895,Z3337,Z3337⟩⟩,⟨⟨(R u12 Z557 12),(R Z4982 u107 107),(R (R Z7768 u28 28) u116 116),(R u12 Z557 12)⟩,⟨(R u126 Z1536 126),Z5489,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6492,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3610,(R Z7063 u104 104),Z3610,Z3610⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5106 u84 84) u107 107),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1758,Z5691,Z1758,Z1758⟩,⟨(R Z2663 u116 116),(R Z6740 u68 68),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3825,(R Z7189 u80 80),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4264 u26 26) u90 90),(R (R (R Z7451 u28 28) u80 80) u116 116),(R u65 Z68 65)⟩,⟨Z1082,(R Z5283 u107 107),Z1082,Z1082⟩,⟨(R u7 Z1995 7),Z6040,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3022 57),(R (R Z6837 u68 68) u116 116),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4604 u107 107),(R Z7621 u116 116),(R u7 Z342 7)⟩,⟨Z1352,(R (R (R Z5391 u26 26) u90 90) u109 109),Z1352,Z1352⟩,⟨(R u12 Z2261 12),(R Z6300 u80 80),(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3386,Z6926,Z3386,Z3386⟩⟩,⟨⟨Z623,Z5014,Z7822,Z623⟩,⟨Z1585,Z5549,Z1585,Z1585⟩,⟨(R (R (R Z2505 u80 80) u104 104) u128 128),Z6576,(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R Z2505 u80 80) u104 104) u128 128)⟩,⟨Z3668,Z7087,Z3668,Z3668⟩⟩,⟨⟨(R u65 Z849 65),(R Z5131 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1797,Z5769,Z1797,Z1797⟩,⟨Z2731,(R Z6757 u68 68),Z2731,Z2731⟩,⟨Z3868,Z7235,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4299 u26 26) u90 90) u117 117),(R (R Z7486 u80 80) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1124,(R (R Z5317 u26 26) u90 90),Z1124,Z1124⟩,⟨(R u57 Z2095 57),(R Z6110 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6857 u68 68),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4906 u84 84),(R Z7690 u28 28),(R u65 Z427 65)⟩,⟨Z1384,(R Z5423 u109 109),Z1384,Z1384⟩,⟨Z2308,Z6352,Z2308,Z2308⟩,⟨Z3472,(R Z6982 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z661,Z5049,(R Z7849 u116 116),Z661⟩,⟨Z1643,(R Z5594 u117 117),Z1643,Z1643⟩,⟨Z2576,(R Z6656 u104 104),Z2576,Z2576⟩,⟨Z3722,(R Z7116 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5165 u84 84) u109 109),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1828,(R Z5809 u107 107),Z1828,Z1828⟩,⟨(R u126 Z2816 126),(R Z6776 u68 68),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4056,Z7272,Z4056,Z4056⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4136 u84 84),(R Z7301 u80 80),(R u1 Z16 1)⟩,⟨Z982,(R (R Z5201 u26 26) u90 90),Z982,Z982⟩,⟨(R u38 Z1879 38),(R Z5958 u68 68),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u57 Z2946 57),(R (R Z6801 u68 68) u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4402,(R Z7528 u28 28),(R Z298 u102 102)⟩,⟨(R u71 Z1167 71),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2187,(R Z6194 u28 28),Z2187,Z2187⟩,⟨(R u63 Z3231 63),(R (R Z6883 u68 68) u116 116),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z531,(R (R Z4946 u26 26) u90 90),(R Z7751 u28 28),Z531⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5464 u107 107),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u126 Z2393 126),(R Z6432 u104 104),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3547,Z7046,Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z5666,Z1712,Z1712⟩,⟨Z2635,(R Z6725 u68 68),Z2635,Z2635⟩,⟨Z3784,Z7162,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4192 u26 26) u90 90),(R (R Z7413 u28 28) u80 80),(R u65 Z32 65)⟩,⟨Z1049,(R Z5243 u117 117),Z1049,Z1049⟩,⟨(R u38 Z1939 38),(R Z6004 u68 68),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u121 Z2963 121),(R Z6820 u68 68),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4556 u107 107),(R Z7590 u28 28),(R u71 Z330 71)⟩,⟨(R u120 Z1224 120),(R (R Z5375 u26 26) u90 90),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u12 Z2249 12),(R Z6256 u28 28),(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨Z3352,(R Z6899 u116 116),Z3352,Z3352⟩⟩,⟨⟨(R (R u12 Z569 12) u28 28),Z4986,Z7799,(R (R u12 Z569 12) u28 28)⟩,⟨(R Z1547 u90 90),Z5511,(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2458,(R Z6516 u104 104),Z2458,Z2458⟩,⟨Z3615,(R Z7069 u80 80),Z3615,Z3615⟩⟩,⟨⟨Z774,(R (R Z5111 u84 84) u117 117),Z774,Z774⟩,⟨Z1762,Z5700,Z1762,Z1762⟩,⟨Z2669,(R Z6744 u68 68),Z2669,Z2669⟩,⟨Z3837,(R Z7198 u80 80),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z4276 u26 26) u90 90),(R (R Z7463 u80 80) u104 104),(R Z87 u68 68)⟩,⟨(R Z1100 u30 30),(R (R Z5288 u109 109) u117 117),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2018 71),(R Z6064 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3032 57),(R (R Z6842 u28 28) u68 68),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R (R Z386 u68 68) u80 80) u104 104),(R Z4616 u107 107),(R Z7628 u116 116),(R (R (R Z386 u68 68) u80 80) u104 104)⟩,⟨(R Z1364 u28 28),(R (R Z5397 u26 26) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2282,(R (R Z6312 u28 28) u80 80),Z2282,Z2282⟩,⟨Z3427,(R Z6934 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z631,(R (R Z5021 u107 107) u109 109),Z7827,Z631⟩,⟨(R Z1601 u127 127),(R Z5557 u107 107),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u57 Z2512 57),(R Z6596 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3689,Z7091,Z3689,Z3689⟩⟩,⟨⟨(R u65 Z856 65),(R Z5136 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1816 u107 107),(R Z5784 u117 117),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2741 u61 61),(R Z6761 u68 68),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3876,(R (R Z7252 u28 28) u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4316,Z7495,(R u71 (R u65 Z221 65) 71)⟩,⟨Z1128,(R (R Z5321 u26 26) u90 90),Z1128,Z1128⟩,⟨Z2136,(R Z6130 u28 28),Z2136,Z2136⟩,⟨(R (R Z3123 u116 116) u128 128),(R (R Z6861 u68 68) u116 116),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z436,(R (R Z4912 u84 84) u107 107),(R Z7733 u28 28),Z436⟩,⟨Z1389,(R Z5427 u117 117),Z1389,Z1389⟩,⟨(R Z2318 u61 61),Z6368,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3498,(R Z6995 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5064 u84 84) u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R (R Z1657 u80 80) u128 128),Z5615,(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,⟨Z2586,Z6672,Z2586,Z2586⟩,⟨Z3738,(R Z7131 u28 28),Z3738,Z3738⟩⟩,⟨⟨Z940,(R Z5172 u84 84),Z940,Z940⟩,⟨Z1832,(R (R Z5819 u109 109) u117 117),Z1832,Z1832⟩,⟨(R u63 Z2839 63),(R (R Z6782 u68 68) u80 80),(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z4068,(R Z7276 u116 116),Z4068,Z4068⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4144 u84 84),(R Z7333 u28 28),(R u65 Z20 65)⟩,⟨(R Z994 u28 28),(R (R Z5206 u26 26) u90 90),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R Z5972 u68 68) u80 80),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2950 121),(R Z6806 u68 68),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4422,(R Z7550 u116 116),(R u7 Z317 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5348 u26 26) u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2200,Z6212,Z2200,Z2200⟩,⟨Z3317,Z6887,Z3317,Z3317⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4952,(R Z7756 u28 28),(R (R Z544 u76 76) u107 107)⟩,⟨Z1487,Z5468,Z1487,Z1487⟩,⟨(R u63 Z2404 63),Z6452,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3575,(R Z7051 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u7 Z723 7),(R Z5090 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u38 Z1729 38),(R Z5674 u107 107),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2655,(R Z6732 u68 68),Z2655,Z2655⟩,⟨Z3793,(R Z7168 u116 116),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4224 u109 109),(R (R Z7434 u28 28) u80 80),(R u1 Z37 1)⟩,⟨(R Z1072 u117 117),Z5256,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1977,(R Z6020 u68 68),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6826 u68 68),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z334,(R Z4576 u117 117),(R Z7594 u28 28),Z334⟩,⟨(R u57 Z1248 57),(R (R Z5380 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2253,Z6272,Z2253,Z2253⟩,⟨Z3372,(R Z6907 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z599,(R Z4993 u107 107),(R Z7808 u104 104),Z599⟩,⟨(R u63 Z1560 63),Z5516,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2472,(R Z6544 u28 28),Z2472,Z2472⟩,⟨Z3620,(R Z7073 u80 80),Z3620,Z3620⟩⟩,⟨⟨Z811,(R (R Z5119 u84 84) u109 109),Z811,Z811⟩,⟨Z1770,(R Z5756 u107 107),Z1770,Z1770⟩,⟨Z2676,(R (R Z6749 u68 68) u80 80),Z2676,Z2676⟩,⟨Z3858,Z7204,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4286 u26 26) u90 90),(R (R Z7469 u80 80) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1105,Z5298,Z1105,Z1105⟩,⟨(R u71 Z2023 71),(R Z6084 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u121 Z3048 121),(R (R (R Z6846 u28 28) u68 68) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4654,(R Z7643 u28 28),(R u1 Z398 1)⟩,⟨Z1372,(R (R Z5403 u26 26) u90 90),Z1372,Z1372⟩,⟨(R (R Z2291 u76 76) u107 107),(R (R Z6329 u80 80) u104 104),(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,⟨Z3441,(R Z6939 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z649 u109 109),(R Z5031 u109 109),(R Z7832 u116 116),(R Z649 u109 109)⟩,⟨(R Z1605 u127 127),(R (R Z5562 u109 109) u117 117),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u121 Z2542 121),(R Z6610 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3708,Z7098,Z3708,Z3708⟩⟩,⟨⟨Z887,(R Z5151 u84 84),Z887,Z887⟩,⟨Z1820,(R (R (R Z5792 u107 107) u109 109) u117 117),Z1820,Z1820⟩,⟨(R u62 Z2777 62),(R Z6766 u68 68),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3880,(R Z7256 u28 28),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z247,(R Z4334 u107 107),(R Z7499 u116 116),Z247⟩,⟨(R u7 Z1137 7),(R (R Z5328 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2162,Z6148,Z2162,Z2162⟩,⟨(R u126 Z3197 126),(R Z6866 u68 68),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z484,(R Z4916 u84 84),(R Z7737 u28 28),Z484⟩,⟨Z1393,(R Z5435 u109 109),Z1393,Z1393⟩,⟨(R u62 Z2351 62),Z6386,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3505,Z7018,Z3505,Z3505⟩⟩,⟨⟨Z695,(R (R Z5069 u84 84) u117 117),Z695,Z695⟩,⟨(R u1 Z1672 1),(R Z5625 u109 109),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2608 u116 116),(R Z6701 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3758,(R (R Z7135 u28 28) u116 116),Z3758,Z3758⟩⟩,⟨⟨Z961,(R (R Z5179 u84 84) u117 117),Z961,Z961⟩,⟨Z1836,Z5838,Z1836,Z1836⟩,⟨(R u120 Z2858 120),(R (R Z6787 u68 68) u80 80),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨Z4084,(R (R Z7285 u104 104) u116 116),Z4084,Z4084⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4160 u84 84) u109 109),(R (R Z7360 u28 28) u116 116),(R u65 Z24 65)⟩,⟨Z1025,Z5222,Z1025,Z1025⟩,⟨(R u38 Z1928 38),(R Z5984 u68 68),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u121 Z2955 121),(R Z6811 u68 68),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4452,(R Z7564 u116 116),(R u71 Z321 71)⟩,⟨Z1203,(R (R (R Z5355 u26 26) u90 90) u109 109),Z1203,Z1203⟩,⟨Z2214,(R Z6226 u116 116),Z2214,Z2214⟩,⟨Z3322,(R Z6891 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u12 Z550 12),Z4967,(R Z7763 u28 28),(R u12 Z550 12)⟩,⟨Z1498,(R Z5474 u107 107),Z1498,Z1498⟩,⟨Z2423,Z6472,Z2423,Z2423⟩,⟨Z3593,(R Z7058 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z746 71),(R Z5096 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1746,(R Z5680 u109 109),Z1746,Z1746⟩,⟨Z2659,(R Z6736 u68 68),Z2659,Z2659⟩,⟨Z3805,(R Z7178 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4254 u26 26) u90 90),(R (R Z7446 u28 28) u80 80),(R u1 Z41 1)⟩,⟨Z1076,(R (R Z5277 u107 107) u109 109),Z1076,Z1076⟩,⟨(R u7 Z1987 7),Z6029,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3018,(R Z6832 u68 68),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z338 7),(R Z4595 u107 107),Z7602,(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u12 Z2257 12),(R Z6288 u116 116),(R u12 Z2257 12),(R u12 Z2257 12)⟩,⟨Z3378,Z6920,Z3378,Z3378⟩⟩,⟨⟨Z615,Z4997,(R Z7813 u116 116),Z615⟩,⟨Z1580,Z5525,Z1580,Z1580⟩,⟨Z2481,(R Z6556 u28 28),Z2481,Z2481⟩,⟨Z3647,(R Z7078 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z840 65),(R Z5125 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,(R Z5762 u109 109),Z1790,Z1790⟩,⟨Z2686,(R Z6753 u68 68),Z2686,Z2686⟩,⟨Z3862,Z7223,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R (R Z4294 u26 26) u90 90),(R (R Z7479 u80 80) u104 104),(R u12 Z158 12)⟩,⟨Z1113,(R Z5308 u117 117),Z1113,Z1113⟩,⟨(R Z2055 u56 56),Z6100,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z6851 u68 68) u104 104),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4696 u117 117),(R Z7655 u104 104),(R u65 Z418 65)⟩,⟨Z1376,(R (R Z5410 u26 26) u90 90),Z1376,Z1376⟩,⟨Z2297,(R Z6340 u80 80),Z2297,Z2297⟩,⟨Z3447,(R Z6949 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z653,Z5037,(R Z7843 u104 104),Z653⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5589 u107 107),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z6636 u104 104),Z2560,Z2560⟩,⟨Z3715,Z7106,Z3715,Z3715⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5158 u84 84) u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1824,(R Z5800 u107 107),Z1824,Z1824⟩,⟨(R u62 Z2790 62),(R Z6771 u68 68),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3884,Z7265,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z268,Z4350,Z7513,Z268⟩,⟨(R u7 Z1145 7),(R (R Z5333 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2171,Z6168,Z2171,Z2171⟩,⟨(R u126 Z3205 126),(R Z6871 u68 68),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4937 u26 26) u90 90),(R Z7741 u28 28),(R (R Z490 u76 76) u90 90)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5439 u117 117),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2360 62),Z6404,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3512,(R Z7032 u116 116),Z3512,Z3512⟩⟩,⟨⟨(R Z702 u80 80),(R (R (R Z5075 u26 26) u84 84) u90 90),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R u65 Z1692 65),(R Z5630 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,(R Z6712 u116 116),Z2613,Z2613⟩,⟨Z3763,Z7146,Z3763,Z3763⟩⟩,⟨⟨(R Z968 u84 84),(R (R Z5188 u84 84) u117 117),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1846,(R Z5874 u68 68),Z1846,Z1846⟩,⟨(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R (R Z6791 u68 68) u80 80) u116 116),(R (R u120 (R Z2926 u116 116) 120) u128 128),(R (R u120 (R Z2926 u116 116) 120) u128 128)⟩,⟨Z4104,(R Z7290 u116 116),Z4104,Z4104⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4128 u26 26) u84 84) u90 90),(R (R Z7297 u28 28) u80 80),(R u1 Z6 1)⟩,⟨Z976,(R (R Z5198 u26 26) u90 90),Z976,Z976⟩,⟨Z1871,(R Z5934 u104 104),Z1871,Z1871⟩,⟨(R u57 Z2939 57),(R Z6797 u68 68),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4392 u109 109),(R Z7522 u28 28),(R Z295 u102 102)⟩,⟨(R u71 Z1161 71),(R (R Z5340 u26 26) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2183,Z6184,Z2183,Z2183⟩,⟨(R (R u126 Z3210 126) u128 128),(R Z6878 u68 68),(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u12 Z499 12),(R (R (R Z4943 u26 26) u90 90) u107 107),(R (R Z7746 u28 28) u116 116),(R u12 Z499 12)⟩,⟨Z1461,Z5448,Z1461,Z1461⟩,⟨(R u62 (R u38 Z2368 38) 62),Z6416,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,⟨Z3531,Z7041,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5081 u26 26) u84 84) u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1701 65),(R Z5648 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2632,(R Z6720 u68 68),Z2632,Z2632⟩,⟨Z3780,(R Z7156 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4182 u84 84),(R Z7398 u80 80),(R u65 Z29 65)⟩,⟨Z1044,Z5230,Z1044,Z1044⟩,⟨(R u38 Z1934 38),(R Z5996 u68 68),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u121 Z2960 121),(R (R Z6816 u68 68) u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4506,(R Z7586 u116 116),(R u71 Z327 71)⟩,⟨(R u120 Z1217 120),(R (R Z5361 u26 26) u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u12 Z2246 12),Z6244,(R u12 Z2246 12),(R u12 Z2246 12)⟩,⟨Z3339,(R Z6896 u104 104),Z3339,Z3339⟩⟩,⟨⟨(R u12 Z559 12),(R Z4983 u109 109),Z7772,(R u12 Z559 12)⟩,⟨(R u126 Z1541 126),(R Z5495 u117 117),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6500,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3611,Z7064,Z3611,Z3611⟩⟩,⟨⟨(R u12 Z764 12),(R (R Z5107 u84 84) u109 109),(R u12 Z764 12),(R u12 Z764 12)⟩,⟨(R Z1759 u102 102),Z5693,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R Z2664 u116 116),(R Z6741 u68 68),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3830,(R (R Z7192 u28 28) u80 80),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4266 u26 26) u90 90),(R (R Z7456 u80 80) u104 104),(R u65 Z69 65)⟩,⟨Z1086,(R Z5285 u109 109),Z1086,Z1086⟩,⟨(R u7 Z1996 7),(R Z6044 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R (R Z6839 u28 28) u68 68),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4606 u107 107) u117 117),Z7622,(R u7 Z343 7)⟩,⟨Z1358,(R (R (R Z5392 u26 26) u90 90) u109 109),Z1358,Z1358⟩,⟨(R u12 Z2262 12),(R Z6304 u80 80),(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3388,Z6928,Z3388,Z3388⟩⟩,⟨⟨Z625,Z5015,(R Z7823 u104 104),Z625⟩,⟨Z1590,(R (R Z5551 u107 107) u109 109),Z1590,Z1590⟩,⟨(R (R (R Z2506 u80 80) u104 104) u128 128),Z6580,(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z2506 u80 80) u104 104) u128 128)⟩,⟨Z3670,Z7088,Z3670,Z3670⟩⟩,⟨⟨(R u65 Z851 65),(R Z5132 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u107 107),Z5772,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2735,(R Z6758 u68 68),Z2735,Z2735⟩,⟨Z3873,Z7244,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4300 u26 26) u90 90) u117 117),(R (R Z7488 u80 80) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1125,(R (R (R Z5318 u26 26) u90 90) u107 107),Z1125,Z1125⟩,⟨(R u121 Z2117 121),(R Z6112 u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3119 u116 116) u128 128),(R (R Z6858 u68 68) u104 104),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4907 u84 84),(R (R Z7692 u28 28) u104 104),(R u65 Z428 65)⟩,⟨Z1386,Z5424,Z1386,Z1386⟩,⟨Z2310,Z6356,Z2310,Z2310⟩,⟨Z3473,(R Z6992 u28 28),Z3473,Z3473⟩⟩,⟨⟨Z663,(R (R (R Z5057 u26 26) u84 84) u90 90),(R Z7852 u116 116),Z663⟩,⟨(R Z1654 u128 128),Z5596,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2581,Z6661,Z2581,Z2581⟩,⟨Z3733,(R Z7128 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z917,(R (R Z5167 u84 84) u109 109),Z917,Z917⟩,⟨Z1829,(R (R Z5812 u107 107) u117 117),Z1829,Z1829⟩,⟨Z2825,(R (R Z6777 u68 68) u116 116),Z2825,Z2825⟩,⟨(R (R Z4058 u26 26) u90 90),(R Z7273 u104 104),(R (R Z4058 u26 26) u90 90),(R (R Z4058 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4138 u84 84),(R Z7303 u80 80),(R u1 Z17 1)⟩,⟨Z983,(R (R Z5202 u26 26) u90 90),Z983,Z983⟩,⟨Z1885,(R Z5960 u68 68),Z1885,Z1885⟩,⟨(R u57 Z2947 57),(R Z6802 u68 68),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4404,(R (R Z7529 u28 28) u116 116),(R u7 Z309 7)⟩,⟨(R u71 Z1169 71),(R (R Z5345 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2188,(R Z6196 u28 28),Z2188,Z2188⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6884,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4947 u26 26) u90 90),(R (R Z7752 u28 28) u116 116),(R Z540 u76 76)⟩,⟨Z1475,(R Z5465 u109 109),Z1475,Z1475⟩,⟨(R (R Z2396 u102 102) u109 109),Z6440,(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩,⟨Z3548,(R Z7048 u104 104),Z3548,Z3548⟩⟩,⟨⟨(R u7 Z719 7),(R (R (R Z5086 u26 26) u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u38 Z1723 38),Z5667,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨Z2637,(R (R Z6726 u68 68) u104 104),Z2637,Z2637⟩,⟨Z3786,(R Z7163 u104 104),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4200,(R Z7419 u80 80),(R u65 Z33 65)⟩,⟨Z1051,(R Z5249 u107 107),Z1051,Z1051⟩,⟨(R u38 Z1945 38),(R Z6008 u68 68),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u121 Z2964 121),(R Z6822 u68 68),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4560 u109 109),(R Z7591 u28 28),(R u71 Z331 71)⟩,⟨(R u120 Z1228 120),(R (R Z5376 u26 26) u90 90),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2250,Z6260,Z2250,Z2250⟩,⟨Z3353,Z6900,Z3353,Z3353⟩⟩,⟨⟨(R (R u12 Z570 12) u28 28),(R Z4987 u117 117),(R Z7801 u116 116),(R (R u12 Z570 12) u28 28)⟩,⟨Z1553,(R Z5513 u109 109),Z1553,Z1553⟩,⟨Z2459,Z6524,Z2459,Z2459⟩,⟨Z3616,(R Z7070 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u12 Z775 12),(R Z5115 u84 84),(R u12 Z775 12),(R u12 Z775 12)⟩,⟨(R Z1763 u102 102),(R (R Z5753 u107 107) u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2670,(R Z6745 u68 68),Z2670,Z2670⟩,⟨Z3839,(R Z7199 u80 80),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4278 u26 26) u90 90) u107 107),(R Z7465 u80 80),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1101 u30 30),(R Z5290 u109 109),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u71 Z2019 71),Z6068,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3033 57),(R (R (R Z6843 u28 28) u68 68) u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z387,(R Z4624 u109 109),(R Z7630 u116 116),Z387⟩,⟨(R Z1365 u28 28),(R (R Z5398 u26 26) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2285,(R Z6316 u80 80),Z2285,Z2285⟩,⟨Z3434,(R Z6935 u80 80),Z3434,Z3434⟩⟩,⟨⟨Z637,(R Z5022 u107 107),(R Z7828 u116 116),Z637⟩,⟨(R Z1602 u127 127),(R Z5559 u109 109),(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u57 Z2518 57),Z6600,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3691,(R Z7093 u116 116),Z3691,Z3691⟩⟩,⟨⟨Z859,(R (R Z5148 u84 84) u107 107),Z859,Z859⟩,⟨(R Z1817 u107 107),(R (R Z5789 u107 107) u109 109),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2744 u61 61),(R (R Z6762 u68 68) u116 116),(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨Z3877,(R Z7253 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4319,(R Z7496 u104 104),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1129,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1129,Z1129⟩,⟨Z2157,(R Z6132 u28 28),Z2157,Z2157⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6863 u68 68),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z440,(R (R Z4913 u84 84) u109 109),(R Z7734 u28 28),Z440⟩,⟨Z1390,Z5429,Z1390,Z1390⟩,⟨(R Z2319 u61 61),Z6376,(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3500,(R Z6997 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z683,(R Z5066 u84 84),Z683,Z683⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z5618 u107 107),(R (R Z1658 u80 80) u128 128),(R (R Z1658 u80 80) u128 128)⟩,⟨Z2596,(R Z6680 u104 104),Z2596,Z2596⟩,⟨Z3739,(R (R Z7132 u28 28) u104 104),Z3739,Z3739⟩⟩,⟨⟨Z942,(R Z5173 u84 84),Z942,Z942⟩,⟨Z1833,(R Z5821 u109 109),Z1833,Z1833⟩,⟨(R u63 Z2842 63),(R (R (R Z6783 u28 28) u68 68) u80 80),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z4073,Z7279,Z4073,Z4073⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4150 u84 84),(R Z7353 u28 28),(R u65 Z21 65)⟩,⟨(R Z995 u28 28),Z5210,(R Z995 u28 28),(R Z995 u28 28)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R Z5974 u68 68),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩,⟨(R u121 Z2951 121),(R Z6807 u68 68),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4434 u107 107),Z7554,(R u71 Z318 71)⟩,⟨(R u71 Z1175 71),(R (R Z5350 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2207,(R Z6216 u104 104),Z2207,Z2207⟩,⟨Z3318,Z6888,Z3318,Z3318⟩⟩,⟨⟨(R Z545 u107 107),Z4953,(R (R Z7757 u28 28) u116 116),(R Z545 u107 107)⟩,⟨Z1495,(R Z5469 u117 117),Z1495,Z1495⟩,⟨(R u63 Z2407 63),(R Z6456 u28 28),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3579,Z7054,Z3579,Z3579⟩⟩,⟨⟨(R u7 Z725 7),(R Z5092 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1736,(R Z5675 u107 107),Z1736,Z1736⟩,⟨Z2656,(R (R Z6733 u68 68) u80 80),Z2656,Z2656⟩,⟨Z3800,(R Z7170 u116 116),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4232,(R Z7440 u80 80),(R u1 Z38 1)⟩,⟨(R Z1073 u117 117),(R Z5269 u109 109),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1981 7),(R (R Z6022 u68 68) u116 116),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z6827 u68 68) u116 116),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4590 u107 107) u109 109),(R (R Z7595 u28 28) u116 116),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2254,(R Z6276 u104 104),Z2254,Z2254⟩,⟨Z3373,Z6913,Z3373,Z3373⟩⟩,⟨⟨Z603,(R Z4994 u109 109),(R Z7809 u104 104),Z603⟩,⟨(R u63 Z1566 63),(R Z5517 u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R Z2475 u64 64),(R Z6548 u28 28),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3633,(R Z7075 u80 80),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z814 1),(R Z5120 u84 84),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1773,(R (R Z5757 u107 107) u117 117),Z1773,Z1773⟩,⟨Z2680,(R Z6750 u68 68),Z2680,Z2680⟩,⟨Z3859,Z7211,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4288 u26 26) u90 90),(R Z7471 u80 80),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1106,(R Z5299 u117 117),Z1106,Z1106⟩,⟨(R Z2024 u104 104),Z6089,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u121 Z3059 121),(R Z6848 u68 68),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4666,(R Z7646 u28 28),(R u1 Z404 1)⟩,⟨Z1373,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1373,Z1373⟩,⟨(R (R Z2292 u76 76) u107 107),(R (R Z6332 u80 80) u104 104),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3443,(R Z6940 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z650 u109 109),(R (R Z5032 u109 109) u117 117),(R (R Z7835 u104 104) u116 116),(R Z650 u109 109)⟩,⟨Z1606,Z5566,Z1606,Z1606⟩,⟨(R u121 Z2547 121),Z6620,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3710,Z7101,Z3710,Z3710⟩⟩,⟨⟨Z897,(R Z5152 u84 84),Z897,Z897⟩,⟨Z1821,(R (R Z5794 u107 107) u109 109),Z1821,Z1821⟩,⟨(R u62 (R u38 Z2780 38) 62),(R Z6767 u68 68),(R u62 (R u38 Z2780 38) 62),(R u62 (R u38 Z2780 38) 62)⟩,⟨Z3881,Z7258,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u38 Z262 38),(R Z4336 u107 107),Z7501,(R u38 Z262 38)⟩,⟨(R u7 Z1139 7),(R (R Z5330 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2163,Z6160,Z2163,Z2163⟩,⟨(R u126 Z3198 126),(R (R Z6867 u68 68) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4917 u84 84) u117 117),(R Z7738 u28 28),(R (R Z487 u76 76) u90 90)⟩,⟨Z1427,Z5436,Z1427,Z1427⟩,⟨(R u62 Z2354 62),Z6392,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3506,(R Z7020 u116 116),Z3506,Z3506⟩⟩,⟨⟨(R Z699 u80 80),(R Z5071 u84 84),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨(R u1 Z1677 1),(R Z5626 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R Z2610 u116 116),(R Z6702 u116 116),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3759,Z7138,Z3759,Z3759⟩⟩,⟨⟨(R Z964 u84 84),(R Z5181 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1837,(R Z5853 u117 117),Z1837,Z1837⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R (R Z6788 u68 68) u80 80) u104 104),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4088 u107 107),Z7287,(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4162 u84 84),Z7367,(R u65 Z25 65)⟩,⟨Z1030,Z5223,Z1030,Z1030⟩,⟨(R u38 Z1929 38),(R Z5988 u68 68),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u121 Z2956 121),(R Z6812 u68 68),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4478 u107 107),(R Z7568 u28 28),(R u71 Z322 71)⟩,⟨(R Z1205 u56 56),(R (R Z5356 u26 26) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2242,(R Z6228 u116 116),Z2242,Z2242⟩,⟨Z3326,Z6892,Z3326,Z3326⟩⟩,⟨⟨(R u12 Z551 12),Z4977,(R (R Z7764 u28 28) u116 116),(R u12 Z551 12)⟩,⟨Z1499,(R Z5475 u107 107),Z1499,Z1499⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6476 u104 104),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3594,Z7059,Z3594,Z3594⟩⟩,⟨⟨(R u71 Z748 71),(R Z5097 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1752,(R Z5682 u109 109),Z1752,Z1752⟩,⟨(R Z2660 u116 116),(R Z6737 u68 68),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3806,Z7179,Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4256 u26 26) u90 90),(R (R (R Z7448 u28 28) u80 80) u104 104),(R u1 Z43 1)⟩,⟨Z1077,(R Z5279 u107 107),Z1077,Z1077⟩,⟨(R u7 Z1990 7),Z6030,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R (R Z6834 u68 68) u104 104),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4596 u107 107),(R Z7603 u116 116),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u12 Z2258 12),Z6292,(R u12 Z2258 12),(R u12 Z2258 12)⟩,⟨Z3382,(R Z6922 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z618,Z5000,Z7814,Z618⟩,⟨Z1581,Z5527,Z1581,Z1581⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z6560 u28 28),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,⟨Z3651,(R Z7079 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u65 Z843 65),(R Z5128 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1791,(R (R Z5764 u109 109) u117 117),Z1791,Z1791⟩,⟨(R Z2687 u56 56),(R (R Z6754 u28 28) u68 68),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3863,Z7224,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u12 Z161 12),(R (R Z4295 u26 26) u90 90),(R (R (R Z7481 u80 80) u104 104) u116 116),(R u12 Z161 12)⟩,⟨Z1114,(R (R Z5313 u26 26) u90 90),Z1114,Z1114⟩,⟨Z2083,Z6102,Z2083,Z2083⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z6853 u68 68),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),Z4704,Z7659,(R u65 Z421 65)⟩,⟨Z1378,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1378,Z1378⟩,⟨Z2299,(R (R Z6342 u80 80) u116 116),Z2299,Z2299⟩,⟨Z3458,(R Z6957 u116 116),Z3458,Z3458⟩⟩,⟨⟨Z654,(R Z5038 u117 117),(R (R Z7844 u104 104) u116 116),Z654⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5591,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2570,Z6644,Z2570,Z2570⟩,⟨Z3716,Z7111,Z3716,Z3716⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z5159 u84 84) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1825,(R Z5802 u107 107),Z1825,Z1825⟩,⟨(R u62 (R u38 Z2792 38) 62),(R Z6772 u68 68),(R u62 (R u38 Z2792 38) 62),(R u62 (R u38 Z2792 38) 62)⟩,⟨Z3885,(R Z7267 u104 104),Z3885,Z3885⟩⟩⟩,⟨⟨⟨Z284,Z4352,Z7515,Z284⟩,⟨(R u7 Z1146 7),(R (R Z5334 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2173,Z6172,Z2173,Z2173⟩,⟨(R u126 Z3206 126),(R (R Z6872 u68 68) u116 116),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z4938 u26 26) u90 90),(R Z7742 u28 28),(R Z491 u90 90)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5441,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z6408,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,⟨Z3519,Z7037,Z3519,Z3519⟩⟩,⟨⟨Z703,(R (R (R Z5076 u26 26) u84 84) u90 90),Z703,Z703⟩,⟨(R u65 Z1694 65),Z5633,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R Z6713 u68 68),Z2619,Z2619⟩,⟨Z3764,(R Z7147 u104 104),Z3764,Z3764⟩⟩,⟨⟨Z969,(R (R Z5193 u26 26) u90 90),Z969,Z969⟩,⟨(R (R Z1865 u104 104) u116 116),Z5886,(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z6793 u68 68),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R (R u120 (R Z2928 u104 104) 120) u128 128)⟩,⟨(R Z4108 u117 117),(R Z7293 u80 80),(R Z4108 u117 117),(R Z4108 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4130 u84 84),(R Z7298 u80 80),(R u1 Z7 1)⟩,⟨Z977,(R (R (R Z5199 u26 26) u90 90) u107 107),Z977,Z977⟩,⟨(R u38 Z1873 38),Z5942,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u57 Z2940 57),(R Z6799 u68 68),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4396,(R Z7523 u28 28),(R Z296 u102 102)⟩,⟨(R u71 Z1163 71),(R (R Z5342 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2185,Z6188,Z2185,Z2185⟩,⟨(R u63 Z3228 63),(R (R Z6879 u68 68) u116 116),(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨(R u12 Z503 12),(R (R (R Z4944 u26 26) u90 90) u109 109),(R (R Z7749 u28 28) u104 104),(R u12 Z503 12)⟩,⟨Z1464,(R Z5450 u117 117),Z1464,Z1464⟩,⟨(R u126 Z2386 126),Z6424,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3534,(R Z7043 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5082 u26 26) u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u65 Z1703 65),(R Z5663 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2633,(R Z6722 u68 68),Z2633,Z2633⟩,⟨Z3782,(R Z7158 u104 104),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4184 u84 84),(R Z7407 u80 80),(R u65 Z30 65)⟩,⟨Z1046,(R Z5231 u117 117),Z1046,Z1046⟩,⟨(R u38 Z1936 38),(R Z5998 u68 68),(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨(R u121 Z2961 121),(R Z6817 u68 68),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4508,(R Z7588 u28 28),(R u71 Z328 71)⟩,⟨Z1222,(R (R (R Z5373 u26 26) u90 90) u107 107),Z1222,Z1222⟩,⟨Z2247,Z6248,Z2247,Z2247⟩,⟨Z3341,Z6897,Z3341,Z3341⟩⟩,⟨⟨(R u12 Z561 12),Z4984,(R Z7794 u116 116),(R u12 Z561 12)⟩,⟨(R u126 Z1542 126),(R Z5499 u117 117),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6508,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3613,(R Z7066 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u12 Z770 12),(R Z5109 u84 84),(R u12 Z770 12),(R u12 Z770 12)⟩,⟨(R Z1760 u102 102),Z5696,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2665,(R Z6742 u68 68),Z2665,Z2665⟩,⟨Z3833,(R Z7195 u80 80),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4268 u26 26) u90 90),(R (R Z7459 u80 80) u116 116),(R u65 Z70 65)⟩,⟨Z1088,(R Z5286 u109 109),Z1088,Z1088⟩,⟨(R u7 Z1997 7),Z6052,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R (R Z6840 u28 28) u68 68),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4608 u107 107) u117 117),(R (R Z7625 u104 104) u116 116),(R u7 Z344 7)⟩,⟨Z1359,(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),Z1359,Z1359⟩,⟨Z2279,(R Z6308 u80 80),Z2279,Z2279⟩,⟨Z3390,(R Z6932 u80 80),Z3390,Z3390⟩⟩,⟨⟨Z626,(R Z5017 u117 117),(R Z7824 u104 104),Z626⟩,⟨Z1591,(R Z5552 u107 107),Z1591,Z1591⟩,⟨Z2507,(R Z6584 u104 104),Z2507,Z2507⟩,⟨Z3675,Z7089,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z853 65),(R Z5133 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1814,Z5774,Z1814,Z1814⟩,⟨Z2738,(R (R Z6759 u68 68) u104 104),Z2738,Z2738⟩,⟨Z3874,(R Z7248 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4306 u26 26) u90 90),Z7490,(R u7 (R u1 Z206 1) 7)⟩,⟨Z1126,(R (R (R Z5319 u26 26) u90 90) u109 109),Z1126,Z1126⟩,⟨(R u121 Z2119 121),Z6114,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3120 u128 128),(R Z6859 u68 68),(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4908 u84 84),(R Z7694 u28 28),(R u65 Z430 65)⟩,⟨Z1387,Z5425,Z1387,Z1387⟩,⟨Z2313,Z6360,Z2313,Z2313⟩,⟨Z3488,(R Z6993 u28 28),Z3488,Z3488⟩⟩,⟨⟨Z665,(R Z5058 u84 84),Z665,Z665⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5608 u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨Z2582,Z6664,Z2582,Z2582⟩,⟨Z3735,(R Z7129 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z926,(R (R (R Z5168 u84 84) u109 109) u117 117),Z926,Z926⟩,⟨Z1830,(R Z5817 u109 109),Z1830,Z1830⟩,⟨(R u63 Z2836 63),(R (R Z6779 u68 68) u80 80),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R (R Z4060 u26 26) u90 90),Z7274,(R (R Z4060 u26 26) u90 90),(R (R Z4060 u26 26) u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4140 u84 84),Z7309,(R u1 Z18 1)⟩,⟨Z986,(R (R Z5203 u26 26) u90 90),Z986,Z986⟩,⟨Z1888,(R Z5964 u68 68),Z1888,Z1888⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6803 u68 68),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u7 Z312 7),(R Z4408 u117 117),(R Z7541 u104 104),(R u7 Z312 7)⟩,⟨(R u71 Z1171 71),(R (R Z5346 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2196,Z6200,Z2196,Z2196⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6885,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z4948 u26 26) u90 90) u117 117),(R Z7753 u28 28),(R (R Z541 u76 76) u107 107)⟩,⟨Z1484,Z5466,Z1484,Z1484⟩,⟨Z2401,(R Z6444 u116 116),Z2401,Z2401⟩,⟨Z3550,Z7049,Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R Z5088 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u38 Z1724 38),Z5670,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2651,(R Z6728 u68 68),Z2651,Z2651⟩,⟨Z3787,(R Z7164 u104 104),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4216,(R Z7420 u80 80),(R u65 Z34 65)⟩,⟨Z1054,Z5253,Z1054,Z1054⟩,⟨(R u38 Z1949 38),(R (R Z6012 u68 68) u104 104),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6823 u68 68),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u71 Z332 71),Z4564,(R (R Z7592 u28 28) u104 104),(R u71 Z332 71)⟩,⟨(R Z1229 u84 84),(R (R Z5377 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u12 Z2251 12),Z6264,(R u12 Z2251 12),(R u12 Z2251 12)⟩,⟨Z3357,Z6901,Z3357,Z3357⟩⟩,⟨⟨(R (R u12 Z571 12) u28 28),Z4989,(R Z7803 u104 104),(R (R u12 Z571 12) u28 28)⟩,⟨Z1554,Z5514,Z1554,Z1554⟩,⟨Z2461,(R Z6528 u116 116),Z2461,Z2461⟩,⟨Z3618,(R Z7071 u80 80),Z3618,Z3618⟩⟩,⟨⟨(R u12 Z777 12),(R Z5117 u84 84),(R u12 Z777 12),(R u12 Z777 12)⟩,⟨(R Z1764 u102 102),(R Z5754 u107 107),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2674,(R (R Z6746 u68 68) u116 116),Z2674,Z2674⟩,⟨Z3840,(R (R Z7200 u80 80) u116 116),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4280 u26 26) u90 90) u107 107),(R (R Z7466 u80 80) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1102 u30 30),Z5292,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u71 Z2021 71),Z6076,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3034 57),(R (R Z6844 u28 28) u68 68),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4636 u109 109) u117 117),Z7631,(R u1 Z389 1)⟩,⟨Z1369,(R (R (R Z5399 u26 26) u90 90) u117 117),Z1369,Z1369⟩,⟨(R Z2289 u107 107),(R Z6324 u80 80),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3437,(R (R Z6936 u28 28) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z646,(R Z5027 u107 107),(R Z7830 u116 116),Z646⟩,⟨(R Z1603 u127 127),(R Z5560 u109 109),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u121 Z2535 121),Z6604,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3696,Z7095,Z3696,Z3696⟩⟩,⟨⟨Z864,(R (R Z5149 u84 84) u109 109),Z864,Z864⟩,⟨Z1818,(R (R Z5790 u107 107) u109 109),Z1818,Z1818⟩,⟨(R Z2745 u61 61),(R Z6763 u68 68),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3878,(R Z7254 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4322,Z7497,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z5325 u26 26) u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2159,Z6136,Z2159,Z2159⟩,⟨(R u62 Z3191 62),(R (R Z6864 u68 68) u104 104),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u12 Z453 12),(R Z4914 u84 84),(R Z7735 u28 28),(R u12 Z453 12)⟩,⟨Z1391,Z5431,Z1391,Z1391⟩,⟨(R Z2320 u61 61),Z6380,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3501,(R Z6998 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z684,(R Z5067 u84 84),Z684,Z684⟩,⟨Z1659,(R Z5619 u107 107),Z1659,Z1659⟩,⟨Z2605,(R (R Z6684 u104 104) u116 116),Z2605,Z2605⟩,⟨Z3752,(R Z7133 u28 28),Z3752,Z3752⟩⟩,⟨⟨Z943,(R Z5176 u84 84),Z943,Z943⟩,⟨Z1834,(R (R Z5828 u109 109) u117 117),Z1834,Z1834⟩,⟨(R Z2848 u56 56),(R (R Z6784 u68 68) u80 80),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z4074,Z7280,Z4074,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4154 u84 84) u107 107),(R Z7354 u28 28),(R u65 Z22 65)⟩,⟨(R Z996 u28 28),Z5212,(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5976 u68 68),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u121 Z2953 121),(R (R Z6808 u28 28) u68 68),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4436 u107 107),(R (R Z7559 u104 104) u116 116),(R u71 Z319 71)⟩,⟨Z1182,(R (R Z5353 u26 26) u90 90),Z1182,Z1182⟩,⟨Z2210,Z6220,Z2210,Z2210⟩,⟨Z3319,Z6889,Z3319,Z3319⟩⟩,⟨⟨(R u12 Z547 12),Z4954,(R (R Z7759 u28 28) u104 104),(R u12 Z547 12)⟩,⟨Z1496,Z5471,Z1496,Z1496⟩,⟨(R u63 Z2413 63),Z6460,(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3589,Z7055,Z3589,Z3589⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5094 u84 84) u109 109),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1740,(R (R Z5676 u107 107) u117 117),Z1740,Z1740⟩,⟨Z2657,(R Z6734 u68 68),Z2657,Z2657⟩,⟨Z3801,(R Z7173 u80 80),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4236,(R (R Z7444 u28 28) u80 80),(R u1 Z39 1)⟩,⟨(R Z1074 u117 117),Z5271,(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u7 Z1984 7),(R (R Z6024 u68 68) u116 116),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z6829 u28 28) u68 68),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4592 u107 107) u109 109),(R Z7596 u28 28),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5383 u26 26) u90 90) u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u12 Z2255 12),Z6284,(R u12 Z2255 12),(R u12 Z2255 12)⟩,⟨Z3375,Z6918,Z3375,Z3375⟩⟩,⟨⟨Z609,Z4995,(R (R Z7810 u104 104) u116 116),Z609⟩,⟨(R u63 Z1568 63),Z5519,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2477 u64 64),(R (R Z6550 u28 28) u104 104),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3644,(R Z7076 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u1 Z817 1),(R Z5121 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1787,(R Z5759 u107 107),Z1787,Z1787⟩,⟨Z2681,(R Z6751 u68 68),Z2681,Z2681⟩,⟨Z3860,(R Z7217 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4290 u26 26) u90 90),(R (R Z7472 u80 80) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1108,Z5301,Z1108,Z1108⟩,⟨(R u38 Z2031 38),Z6092,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨Z3071,(R Z6849 u68 68),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z405 1),Z4668,(R Z7649 u28 28),(R u1 Z405 1)⟩,⟨Z1374,(R (R Z5406 u26 26) u90 90),Z1374,Z1374⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z6336 u80 80),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3445,(R Z6942 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R Z651 u109 109),(R Z5034 u109 109),(R Z7838 u116 116),(R Z651 u109 109)⟩,⟨Z1614,Z5570,Z1614,Z1614⟩,⟨(R u121 Z2548 121),(R Z6622 u116 116),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3712,Z7104,Z3712,Z3712⟩⟩,⟨⟨Z909,(R (R Z5153 u84 84) u117 117),Z909,Z909⟩,⟨Z1822,(R Z5796 u107 107),Z1822,Z1822⟩,⟨(R u62 Z2781 62),(R (R Z6769 u28 28) u68 68),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3882,Z7262,Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u38 Z265 38),(R Z4340 u109 109),(R Z7502 u28 28),(R u38 Z265 38)⟩,⟨(R u7 Z1141 7),(R (R (R Z5331 u26 26) u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2164,(R Z6162 u116 116),Z2164,Z2164⟩,⟨(R u126 Z3199 126),(R Z6868 u68 68),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4919 u84 84),(R (R Z7739 u28 28) u116 116),(R Z488 u76 76)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5437,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u62 (R u38 Z2356 38) 62),(R Z6396 u116 116),(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,⟨Z3509,Z7024,Z3509,Z3509⟩⟩,⟨⟨(R Z700 u80 80),(R (R (R Z5073 u26 26) u84 84) u90 90),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨(R u1 Z1678 1),(R Z5627 u109 109),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2611,(R Z6704 u116 116),Z2611,Z2611⟩,⟨Z3760,Z7139,Z3760,Z3760⟩⟩,⟨⟨(R Z966 u84 84),(R (R Z5183 u84 84) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1838,Z5855,Z1838,Z1838⟩,⟨(R u120 Z2908 120),(R (R Z6789 u68 68) u80 80),(R u120 Z2908 120),(R u120 Z2908 120)⟩,⟨(R Z4092 u109 109),(R Z7288 u116 116),(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4164 u84 84),(R Z7372 u104 104),(R u65 Z26 65)⟩,⟨Z1032,(R Z5226 u107 107),Z1032,Z1032⟩,⟨(R u38 Z1930 38),(R (R Z5990 u28 28) u68 68),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u121 Z2957 121),(R (R Z6813 u68 68) u104 104),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4484 u109 109),(R Z7578 u28 28),(R u71 Z324 71)⟩,⟨(R Z1206 u56 56),(R (R Z5357 u26 26) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2243,Z6232,Z2243,Z2243⟩,⟨Z3328,Z6893,Z3328,Z3328⟩⟩,⟨⟨(R u12 Z553 12),Z4979,(R (R Z7766 u28 28) u116 116),(R u12 Z553 12)⟩,⟨(R u126 Z1530 126),(R Z5479 u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R (R Z2449 u107 107) u109 109),Z6484,(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3596,Z7061,Z3596,Z3596⟩⟩,⟨⟨(R u71 Z749 71),(R Z5102 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,Z5687,Z1753,Z1753⟩,⟨(R Z2661 u116 116),(R (R Z6738 u28 28) u68 68),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3823,Z7185,Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4260 u26 26) u90 90),(R (R Z7449 u28 28) u80 80),(R u65 Z66 65)⟩,⟨Z1079,(R Z5280 u107 107),Z1079,Z1079⟩,⟨(R u7 Z1992 7),Z6032,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),(R Z6835 u68 68),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4600 u107 107),Z7612,(R u7 Z340 7)⟩,⟨(R Z1282 u90 90),(R (R (R Z5388 u26 26) u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2259,(R Z6294 u80 80),Z2259,Z2259⟩,⟨Z3384,Z6923,Z3384,Z3384⟩⟩,⟨⟨Z620,(R Z5012 u107 107),(R Z7815 u116 116),Z620⟩,⟨Z1582,(R Z5528 u117 117),Z1582,Z1582⟩,⟨(R (R Z2503 u80 80) u128 128),(R (R Z6562 u28 28) u116 116),(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3653,(R (R Z7080 u80 80) u116 116),Z3653,Z3653⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5129 u84 84) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1792,(R Z5766 u109 109),Z1792,Z1792⟩,⟨(R Z2692 u56 56),(R Z6755 u68 68),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3864,(R Z7225 u116 116),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4296 u26 26) u90 90),(R Z7483 u80 80),Z164⟩,⟨Z1118,(R (R Z5314 u26 26) u90 90),Z1118,Z1118⟩,⟨(R u57 Z2086 57),Z6104,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z6855 u68 68),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4716 u117 117),(R Z7671 u116 116),(R u65 Z422 65)⟩,⟨Z1379,Z5419,Z1379,Z1379⟩,⟨Z2304,(R (R Z6344 u80 80) u116 116),Z2304,Z2304⟩,⟨Z3469,(R Z6961 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z656,Z5040,(R (R Z7846 u104 104) u116 116),Z656⟩,⟨Z1634,Z5592,Z1634,Z1634⟩,⟨Z2572,(R Z6648 u116 116),Z2572,Z2572⟩,⟨Z3718,Z7112,Z3718,Z3718⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z5160 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1826,(R (R Z5803 u107 107) u117 117),Z1826,Z1826⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6773 u68 68),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩,⟨Z3886,Z7268,Z3886,Z3886⟩⟩⟩,⟨⟨⟨Z287,(R Z4356 u117 117),Z7516,Z287⟩,⟨(R u7 Z1148 7),(R (R Z5335 u26 26) u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2175,(R Z6176 u80 80),Z2175,Z2175⟩,⟨(R u126 Z3207 126),(R (R Z6874 u68 68) u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4939 u26 26) u90 90),(R (R Z7743 u28 28) u104 104),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5445 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u62 Z2364 62),(R Z6409 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3521,(R Z7038 u80 80),Z3521,Z3521⟩⟩,⟨⟨(R Z704 u80 80),(R (R (R Z5078 u26 26) u84 84) u90 90),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u65 Z1695 65),Z5636,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,(R Z6714 u68 68),Z2620,Z2620⟩,⟨Z3775,(R Z7153 u104 104),Z3775,Z3775⟩⟩,⟨⟨Z971,(R (R Z5194 u26 26) u90 90),Z971,Z971⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z5918,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R Z6794 u68 68),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128)⟩,⟨Z4113,(R Z7294 u80 80),Z4113,Z4113⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36126 ok36126)
