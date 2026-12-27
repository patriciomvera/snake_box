import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s39660 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13691314252) (lf 91264834388006) (lf 90117)) (node (lf 12819095703) (lf 9150666019036560490540) (lf 12819095703) (lf 12819095703)) (node (lf 141300197695665) (lf 1117015860944126048) (lf 141300197695665) (lf 141300197695665)) (node (lf 62129454243941) (lf 6051252706886319079432) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 112709673787525) (lf 1035911484024471576) (lf 118759604682840) (lf 112709673787525)) (node (lf 125906229502117) (lf 918836583665713206) (lf 125906229502117) (lf 125906229502117)) (node (lf 113813212455107) (lf 1130514566540247052) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 666609717644263436) (lf 2007219) (lf 2007219))) (node (node (lf 46732801187861) (lf 8412526031313100505116) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062944631225090188) (lf 9150566947541339553850) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 48384216547348) (lf 137999447277600) (lf 48384216547348) (lf 48384216547348)) (node (lf 3227913) (lf 747678907372978196) (lf 3227913) (lf 3227913))) (node (node (lf 119307817394313) (lf 7084360466799689891884) (lf 119307817394313) (lf 119307817394313)) (node (lf 101716973625493) (lf 123158993305676) (lf 101716973625493) (lf 101716973625493)) (node (lf 123710025195727) (lf 138004682702958) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293515) (lf 972862187813601306) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1597587) (lf 1117015861950873696) (lf 7453367404769078444074) (lf 1597587)) (node (lf 123705863954589) (lf 102266661453876) (lf 123705863954589) (lf 123705863954589)) (node (lf 1613893) (lf 1117019159479009382) (lf 1613893) (lf 1613893)) (node (lf 16175177957) (lf 7231871349203642138632) (lf 16175177957) (lf 16175177957))) (node (node (lf 1187975) (lf 8412634115505134338072) (lf 1071961172301643838) (lf 1187975)) (node (lf 11879637129) (lf 1080976068271767606) (lf 11879637129) (lf 11879637129)) (node (lf 130305886871749) (lf 1103486372243030036) (lf 130305886871749) (lf 130305886871749)) (node (lf 2023543) (lf 738667311682322444) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670533) (lf 8043618171436002656284) (lf 117108525670533) (lf 117108525670533)) (node (lf 16040468655) (lf 8043699256020504772672) (lf 16040468655) (lf 16040468655)) (node (lf 16577716375) (lf 134701181108260) (lf 16577716375) (lf 16577716375)) (node (lf 3227925) (lf 81370840350740) (lf 3227925) (lf 3227925))) (node (node (lf 120407194837147) (lf 1035922479140749356) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622837) (lf 119860995244116) (lf 16711622837) (lf 16711622837)) (node (lf 141302345490649) (lf 138004682096710) (lf 141302345490649) (lf 141302345490649)) (node (lf 83571943604235) (lf 1071957877122252832) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 10000375941) (lf 16643981319) (lf 96762392526896) (lf 10000375941)) (node (lf 1335331) (lf 8412670159695316156468) (lf 1335331) (lf 1335331)) (node (lf 1026937276495052932) (lf 1130494775062216712) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 131957436235950) (lf 101164197216264) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 2214731785) (lf 119856968712216) (lf 111057654333510) (lf 2214731785)) (node (lf 58827831861283) (lf 123152416636982) (lf 58827831861283) (lf 58827831861283)) (node (lf 7449731147) (lf 134702523662358) (lf 7449731147) (lf 7449731147)) (node (lf 1153058410315284696) (lf 7453340366678639755276) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10671562903) (lf 8486421093999130017820) (lf 10671562903) (lf 10671562903)) (node (lf 12953460911) (lf 8412724209487914467392) (lf 12953460911) (lf 12953460911)) (node (lf 66526963769369) (lf 1130500274902138922) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244321) (lf 1071957876451164182) (lf 3244321) (lf 3244321))) (node (node (lf 18143888187405) (lf 8265060173910305767468) (lf 18143888187405) (lf 18143888187405)) (node (lf 102816351084699) (lf 1080980466318524500) (lf 102816351084699) (lf 102816351084699)) (node (lf 15369789603) (lf 5460866824533992112136) (lf 15369789603) (lf 15369789603)) (node (lf 1008892087498440732) (lf 999887084515360800) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 9731907717) (lf 8412490000317058220056) (lf 909834889216999492) (lf 9731907717)) (node (lf 55528894275619) (lf 123157382692916) (lf 55528894275619) (lf 55528894275619)) (node (lf 7047094341) (lf 1130534357481406472) (lf 7047094341) (lf 7047094341)) (node (lf 1153054011731837104) (lf 972852292208869384) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 10134659219) (lf 9150666008041444212760) (lf 10134659219) (lf 10134659219)) (node (lf 24741897609229) (lf 16107044918) (lf 24741897609229) (lf 24741897609229)) (node (lf 1728595) (lf 1130500273828397082) (lf 1728595) (lf 1728595)) (node (lf 17248952545) (lf 7010456383720266088468) (lf 17248952545) (lf 17248952545))) (node (node (lf 84122774184073) (lf 123155772080156) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187603) (lf 9150666030031676768320) (lf 3557187603) (lf 3557187603)) (node (lf 51683154083866) (lf 138000521101360) (lf 51683154083866) (lf 51683154083866)) (node (lf 3326251) (lf 720660607472500762) (lf 3326251) (lf 3326251))) (node (node (lf 2214846487) (lf 8412724198492798189612) (lf 2214846487) (lf 2214846487)) (node (lf 864796144299262110) (lf 126458467762266) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1099008066820014244) (lf 666607518621007880) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 98963160465419) (lf 882795692287361060) (lf 98963160465419) (lf 98963160465419))))) (node (node (node (node (lf 548871) (lf 1026937272333533268) (lf 1071947978162110502) (lf 548871)) (node (lf 1318945) (lf 954862082686631988) (lf 1318945) (lf 1318945)) (node (lf 1153027620231119024) (lf 136354475212896) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 7584161895) (lf 7231844327605877866504) (lf 7584161895) (lf 7584161895))) (node (node (lf 95118293049477) (lf 102264782405656) (lf 882809985938522174) (lf 95118293049477)) (node (lf 1368103) (lf 1116994970222805046) (lf 1368103) (lf 1368103)) (node (lf 113263389532354) (lf 137998105378828) (lf 113263389532354) (lf 113263389532354)) (node (lf 2023603) (lf 6125012663782550487052) (lf 2023603) (lf 2023603))) (node (node (lf 99516071190675) (lf 9150395794262824747036) (lf 99516071190675) (lf 99516071190675)) (node (lf 3288719399) (lf 1026922976736215098) (lf 3288719399) (lf 3288719399)) (node (lf 119311307530437) (lf 134700912672800) (lf 119311307530437) (lf 119311307530437)) (node (lf 3195149) (lf 792714903646765076) (lf 3195149) (lf 3195149))) (node (node (lf 7969714099905612644488) (lf 8264952087519248678956) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1098977826827436180) (lf 125358016593996) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14967070927) (lf 138001460625470) (lf 14967070927) (lf 14967070927)) (node (lf 3277151) (lf 828753601639006240) (lf 3277151) (lf 3277151)))) (node (node (node (lf 872488965) (lf 125351439925259) (lf 909820588586516522) (lf 872488965)) (node (lf 123705863938201) (lf 8855301945472603127860) (lf 123705863938201) (lf 123705863938201)) (node (lf 6778691653) (lf 136354877866086) (lf 6778691653) (lf 6778691653)) (node (lf 15906676909) (lf 6494019600652427411464) (lf 15906676909) (lf 15906676909))) (node (node (lf 1302663) (lf 9150503878454858579992) (lf 107759119417412) (lf 1302663)) (node (lf 12416491657) (lf 1026937269984591926) (lf 12416491657) (lf 12416491657)) (node (lf 129756131049668) (lf 137998642053140) (lf 129756131049668) (lf 129756131049668)) (node (lf 16712130791) (lf 765688907164893196) (lf 16712130791) (lf 16712130791))) (node (node (lf 7822122132367603810436) (lf 9150422815860589019164) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226791) (lf 8855355995265201438784) (lf 12819226791) (lf 12819226791)) (node (lf 135254427451542) (lf 1130500274633703462) (lf 135254427451542) (lf 135254427451542)) (node (lf 3227927) (lf 828750302432985110) (lf 3227927) (lf 3227927))) (node (node (lf 120407194820755) (lf 11543167020) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184537) (lf 8855446078252865290324) (lf 136902151184537) (lf 136902151184537)) (node (lf 140752589668568) (lf 138002266128458) (lf 140752589668568) (lf 140752589668568)) (node (lf 918817895927611416) (lf 855771897110446112) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 13221666949) (lf 7084252369413516525592) (lf 972874283515314224) (lf 13221666949)) (node (lf 11208532131) (lf 9150539922645040398388) (lf 11208532131) (lf 11208532131)) (node (lf 12027736546106338197510) (lf 138001058430984) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1974385) (lf 855758700689211400) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 9150593950447406153752) (lf 118754235842630) (lf 5436088337)) (node (lf 96218878664867) (lf 1035953265466703926) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 137998776188950) (lf 14966972619) (lf 14966972619)) (node (lf 1153058410180837560) (lf 76971183226892) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 13745439023113) (lf 8412670146501176623132) (lf 13745439023113) (lf 13745439023113)) (node (lf 11879686289) (lf 9150593972437638709312) (lf 11879686289) (lf 11879686289)) (node (lf 14564368537) (lf 138000118366250) (lf 14564368537) (lf 14564368537)) (node (lf 3227941) (lf 882787997316579350) (lf 3227941) (lf 3227941))) (node (node (lf 17594132365324) (lf 8265096202707324796972) (lf 17594132365324) (lf 17594132365324)) (node (lf 1126002723126591642) (lf 131955623329876) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876069) (lf 6272523563778688778248) (lf 1876069) (lf 1876069)) (node (lf 1116978477548142603) (lf 828755800930730020) (lf 1116978477548142603) (lf 1116978477548142603)))) (node (node (node (lf 106507) (lf 94568200896536) (lf 107764488405060) (lf 106507)) (node (lf 11611185315) (lf 9150611980239078457396) (lf 11611185315) (lf 11611185315)) (node (lf 7046995977) (lf 1130488178260787212) (lf 7046995977) (lf 7046995977)) (node (lf 140753663525040) (lf 909801898499457032) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10403111059) (lf 7527046286976412385308) (lf 10403111059) (lf 10403111059)) (node (lf 24741830492172) (lf 8855301948771138011194) (lf 24741830492172) (lf 24741830492172)) (node (lf 1745107) (lf 1130514567479771162) (lf 1745107) (lf 1745107)) (node (lf 3162371) (lf 7010483405318030360596) (lf 3162371) (lf 3162371))) (node (node (lf 101715631349911) (lf 9150611967044938924060) (lf 101715631349911) (lf 101715631349911)) (node (lf 12148170915) (lf 8486457149184428113996) (lf 12148170915) (lf 12148170915)) (node (lf 120410684874907) (lf 138000521297968) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260721) (lf 7453250302382673575962) (lf 3260721) (lf 3260721))) (node (node (lf 4228112411) (lf 9150593961442522431532) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 9150666044325327929434) (lf 35738356162593) (lf 35738356162593)) (node (lf 57731273252903) (lf 675614715594063880) (lf 57731273252903) (lf 57731273252903)) (node (lf 12080701492) (lf 972867685371740196) (lf 12080701492) (lf 12080701492))))) (node (node (node (node (lf 1106053) (lf 1117009263874179083) (lf 855785095679164458) (lf 1106053)) (node (lf 53330676293657) (lf 1035926877187260468) (lf 53330676293657) (lf 53330676293657)) (node (lf 1597507) (lf 126459138850916) (lf 1597507) (lf 1597507)) (node (lf 8121032805) (lf 720650714149552136) (lf 8121032805) (lf 8121032805))) (node (node (lf 774704907479523460) (lf 8412580072309605793816) (lf 104458973921342) (lf 774704907479523460)) (node (lf 11745419427) (lf 1035933474257109046) (lf 11745419427) (lf 11745419427)) (node (lf 1679437) (lf 1103472078591655956) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 7453178237092054122508) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283283) (lf 1008892084880850972) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243499) (lf 8855473085556978401338) (lf 4228243499) (lf 4228243499)) (node (lf 1098997070630109380) (lf 1103475378200330276) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3162383) (lf 101165002522644) (lf 3162383) (lf 3162383))) (node (node (lf 7969822190145161560200) (lf 8855247897879028072492) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 30239992635415) (lf 1080976068272013388) (lf 30239992635415) (lf 30239992635415)) (node (lf 53332690018385) (lf 134703328313412) (lf 53332690018385) (lf 53332690018385)) (node (lf 3244399) (lf 855785095008075808) (lf 3244399) (lf 3244399)))) (node (node (node (lf 2483134469) (lf 1080990363466727526) (lf 855785096081817648) (lf 2483134469)) (node (lf 123708011454617) (lf 8265060178308352278580) (lf 123708011454617) (lf 123708011454617)) (node (lf 125908377182403) (lf 136355548954736) (lf 125908377182403) (lf 125908377182403)) (node (lf 62129856929895) (lf 765686708812726280) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1695903) (lf 8486457120597125791768) (lf 999906875724660804) (lf 1695903)) (node (lf 96768164659336) (lf 1117009263874179126) (lf 96768164659336) (lf 96768164659336)) (node (lf 129756131000460) (lf 137998642249748) (lf 129756131000460) (lf 129756131000460)) (node (lf 66528373178456) (lf 828759097855049740) (lf 66528373178456) (lf 66528373178456))) (node (node (lf 7822230220957885309060) (lf 8412580074508629049372) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 35737416605713) (lf 8412670166292385923136) (lf 35737416605713) (lf 35737416605713)) (node (lf 6510288981) (lf 1130514568285077542) (lf 6510288981) (lf 6510288981)) (node (lf 3162395) (lf 6272631657866327261206) (lf 3162395) (lf 3162395))) (node (node (lf 981871590655615122) (lf 8486340038001930223660) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34638576115755) (lf 1026937270387376212) (lf 34638576115755) (lf 34638576115755)) (node (lf 140752589619360) (lf 16845176912) (lf 140752589619360) (lf 140752589619360)) (node (lf 1035911486239457304) (lf 8191237162221244547104) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 188423) (lf 8486204919017992585240) (lf 104465953243198) (lf 188423)) (node (lf 11476983971) (lf 981883681927544884) (lf 11476983971) (lf 11476983971)) (node (lf 4765294601) (lf 137997836664840) (lf 4765294601) (lf 4765294601)) (node (lf 62129454063665) (lf 7453367386077380771848) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 8855464059666025971736) (lf 111057654382666) (lf 11879456909)) (node (lf 837765199746654370) (lf 15301640246) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6510223439) (lf 1130525562327777302) (lf 6510223439) (lf 6510223439)) (node (lf 2056429) (lf 8781559983183671934988) (lf 2056429) (lf 2056429))) (node (node (lf 48929945346057) (lf 9150539909450900865052) (lf 48929945346057) (lf 48929945346057)) (node (lf 12953460881) (lf 9150611986836148224064) (lf 12953460881) (lf 12953460881)) (node (lf 123709622493337) (lf 1130525563669954602) (lf 123709622493337) (lf 123709622493337)) (node (lf 3227943) (lf 999881586957139990) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 8855392013067104190508) (lf 88521223348365) (lf 88521223348365)) (node (lf 35738356211759) (lf 123159932829786) (lf 35738356211759) (lf 35738356211759)) (node (lf 55531914428452) (lf 630578719991365640) (lf 55531914428452) (lf 55531914428452)) (node (lf 954857684640038923) (lf 792723701350400036) (lf 954857684640038923) (lf 954857684640038923)))) (node (node (node (lf 1155085) (lf 8412526029114077249560) (lf 12348883014) (lf 1155085)) (node (lf 125906229436579) (lf 126455917625396) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047159817) (lf 1130494775330652172) (lf 7047159817) (lf 7047159817)) (node (lf 811091) (lf 972852293282758664) (lf 811091) (lf 811091))) (node (node (lf 7748434236364146507923) (lf 8486276978811053899804) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 95119232770189) (lf 8855355991966666555450) (lf 95119232770189) (lf 95119232770189)) (node (lf 1794259) (lf 137999044902938) (lf 1794259) (lf 1794259)) (node (lf 3227907) (lf 7969714097152671875092) (lf 3227907) (lf 3227907))) (node (node (lf 119309428007063) (lf 126454307012636) (lf 119309428007063) (lf 119309428007063)) (node (lf 837768498751226002) (lf 116561923440716) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1126020317460381850) (lf 16845832262) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3350935) (lf 882806692369694746) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 9150611975841031946284) (lf 6375858207) (lf 6375858207)) (node (lf 4362469408) (lf 1026943867457142880) (lf 4362469408) (lf 4362469408)) (node (lf 131407143526567) (lf 5903651732698609958920) (lf 131407143526567) (lf 131407143526567)) (node (lf 442379) (lf 101166210400294) (lf 442379) (lf 442379))))) (node (node (node (node (lf 1204359) (lf 14630469639) (lf 7231979454286396899370) (lf 1204359)) (node (lf 87046201075363972919820304) (lf 12080037940) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 15235326147) (lf 9150666049822886068324) (lf 15235326147) (lf 15235326147)) (node (lf 60480320979018) (lf 7010501413119470108680) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 918828892453707908) (lf 9150449835259330035736) (lf 972881979022901310) (lf 918828892453707908)) (node (lf 11879637157) (lf 1008918473160097846) (lf 11879637157) (lf 11879637157)) (node (lf 43985633099844) (lf 1103478675661520916) (lf 43985633099844) (lf 43985633099844)) (node (lf 2040053) (lf 7231844329804901122060) (lf 2040053) (lf 2040053))) (node (node (lf 99516071190661) (lf 1080949679992520732) (lf 99516071190661) (lf 99516071190661)) (node (lf 7449600047) (lf 12483117114) (lf 7449600047) (lf 7449600047)) (node (lf 14967054547) (lf 138001058660388) (lf 14967054547) (lf 14967054547)) (node (lf 3293455) (lf 1071957876316946452) (lf 3293455) (lf 3293455))) (node (node (lf 85231410240267290920763402) (lf 954857684640120876) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 531454995955236886) (lf 131955086458956) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 53332622901328) (lf 16844980294) (lf 53332622901328) (lf 53332622901328)) (node (lf 3342703) (lf 101165807829024) (lf 3342703) (lf 3342703)))) (node (node (node (lf 9463472261) (lf 1106026) (lf 101166881767472) (lf 9463472261)) (node (lf 8265006124671624773784) (lf 8855355988668131672116) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 125908377182341) (lf 1130488177992351752) (lf 125908377182341) (lf 125908377182341)) (node (lf 13503521126143398363182) (lf 792708308187611144) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1140957193) (lf 116558433779736) (lf 999906876395864132) (lf 1140957193)) (node (lf 1400875) (lf 1080983764853276726) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1130493676490096662) (lf 6376005711) (lf 6376005711)) (node (lf 141303956299993) (lf 101164465651724) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 10256524826167014998022) (lf 9150449837458353291292) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11216124826914795126800) (lf 116561118134336) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5973385241) (lf 134701315325990) (lf 5973385241) (lf 5973385241)) (node (lf 3293467) (lf 855785094336987158) (lf 3293467) (lf 3293467))) (node (node (lf 1286173) (lf 8412580083304722071596) (lf 1286173) (lf 1286173)) (node (lf 34088820228122) (lf 1035944469642133588) (lf 34088820228122) (lf 34088820228122)) (node (lf 6778806339) (lf 138003608305758) (lf 6778806339) (lf 6778806339)) (node (lf 10200743943) (lf 972865486348402720) (lf 10200743943) (lf 10200743943)))) (node (node (node (lf 1237127) (lf 85772107743256) (lf 999903583229689918) (lf 1237127)) (node (lf 15235113123) (lf 8412724202890844700724) (lf 15235113123) (lf 15235113123)) (node (lf 7047159879) (lf 1130522262853320712) (lf 7047159879) (lf 7047159879)) (node (lf 62129386946608) (lf 882780300735184904) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 1204243) (lf 126454038577176) (lf 122052770775120) (lf 1204243)) (node (lf 102266259726498) (lf 131948912394294) (lf 102266259726498) (lf 102266259726498)) (node (lf 62128917192781) (lf 1130491477735243802) (lf 62128917192781) (lf 62128917192781)) (node (lf 140754267570412) (lf 828744804740546580) (lf 140754267570412) (lf 140754267570412))) (node (node (lf 48930482233353) (lf 8486511165991677591580) (lf 48930482233353) (lf 48930482233353)) (node (lf 8855301943827497320592) (lf 126456722931776) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1794139) (lf 138001058758704) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 999881587628425238) (lf 3195179) (lf 3195179))) (node (node (lf 86321998758028) (lf 8412697176895033917484) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115691405471) (lf 125358956118106) (lf 106115691405471) (lf 106115691405471)) (node (lf 1099008066820260036) (lf 828743704423596040) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 864790093561856052) (lf 101166076461092) (lf 864790093561856052) (lf 864790093561856052)))) (node (node (node (lf 80999653353768227677749252) (lf 9150395792063801491480) (lf 122058139484240) (lf 80999653353768227677749252)) (node (lf 12148056197) (lf 9150666023434607001652) (lf 12148056197) (lf 12148056197)) (node (lf 58829979639883) (lf 1130500272888872972) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023669) (lf 7010429357724455305228) (lf 2023669) (lf 2023669))) (node (node (lf 29139004497941) (lf 810733698457960476) (lf 29139004497941) (lf 29139004497941)) (node (lf 130303739076749) (lf 9150539925943575281722) (lf 130303739076749) (lf 130303739076749)) (node (lf 14698569875) (lf 1130496975696117792) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 6493992585651732906004) (lf 3293443) (lf 3293443))) (node (node (lf 101715094446217) (lf 9150666010240467468316) (lf 101715094446217) (lf 101715094446217)) (node (lf 29140413874196) (lf 8486511192379956658252) (lf 29140413874196) (lf 29140413874196)) (node (lf 12913153249393756454942) (lf 134704671424600) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3342663) (lf 882790194729222170) (lf 3342663) (lf 3342663))) (node (node (lf 14966595743) (lf 126455380754476) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 1035951066711900256) (lf 106115691323553) (lf 106115691323553)) (node (lf 130857387704486) (lf 7231817306008113594376) (lf 130857387704486) (lf 130857387704486)) (node (lf 1116998268757737483) (lf 1071957877524906022) (lf 1116998268757737483) (lf 1116998268757737483)))))) (node (node (node (node (node (lf 155653) (lf 13690830859) (lf 91266445000742) (lf 155653)) (node (lf 14966579351) (lf 131952938975276) (lf 14966579351) (lf 14966579351)) (node (lf 141300197695649) (lf 15033253984) (lf 141300197695649) (lf 141300197695649)) (node (lf 66527500755045) (lf 6125039683181291503624) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 95118293082253) (lf 1116976278525100056) (lf 1071975470918910040) (lf 95118293082253)) (node (lf 125905692565637) (lf 981886979388424246) (lf 125905692565637) (lf 125905692565637)) (node (lf 120410416455883) (lf 137998105182220) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056439) (lf 6051207673089068548108) (lf 2056439) (lf 2056439))) (node (node (lf 46732801122309) (lf 8486313007608072929308) (lf 46732801122309) (lf 46732801122309)) (node (lf 1062946280693858444) (lf 119859250413626) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 396363501956268052) (lf 1130514567882424352) (lf 396363501956268052) (lf 396363501956268052)) (node (lf 3260681) (lf 6494019607249497178132) (lf 3260681) (lf 3260681))) (node (node (lf 119309428072601) (lf 7527082324569524437036) (lf 119309428072601) (lf 119309428072601)) (node (lf 1098979476296319140) (lf 8486529206778466173004) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 123710025195679) (lf 1130511271360757822) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342667) (lf 84669375315994) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1597603) (lf 1117015860944044043) (lf 909820588183830570) (lf 1597603)) (node (lf 106113677910169) (lf 7527136372163099492404) (lf 106113677910169) (lf 106113677910169)) (node (lf 55530505150531) (lf 15435907174) (lf 55530505150531) (lf 55530505150531)) (node (lf 16175177933) (lf 747672309632122888) (lf 16175177933) (lf 16175177933))) (node (node (lf 1302673) (lf 8486421091800106762264) (lf 107757508804676) (lf 1302673)) (node (lf 12416508041) (lf 1117004865827602486) (lf 12416508041) (lf 12416508041)) (node (lf 112713566560397) (lf 1130507970007253012) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147495) (lf 7453232280287582666764) (lf 8121147495) (lf 8121147495))) (node (node (lf 117110136348821) (lf 8264979100320919928860) (lf 117110136348821) (lf 117110136348821)) (node (lf 11745452199) (lf 8265060184905422045248) (lf 11745452199) (lf 11745452199)) (node (lf 135254830153938) (lf 137999715991588) (lf 135254830153938) (lf 135254830153938)) (node (lf 3277077) (lf 999880487445594132) (lf 3277077) (lf 3277077))) (node (node (lf 102814874558611) (lf 94565113970732) (lf 102814874558611) (lf 102814874558611)) (node (lf 136901614280857) (lf 8412724220483030745172) (lf 136901614280857) (lf 136901614280857)) (node (lf 123710025179297) (lf 138002265931850) (lf 123710025179297) (lf 123710025179297)) (node (lf 9060139019) (lf 7231979448788838760480) (lf 9060139019) (lf 9060139019)))) (node (node (node (lf 11074117765) (lf 16643981323) (lf 96764003139632) (lf 11074117765)) (node (lf 2617548835) (lf 8486457135990288580660) (lf 2617548835) (lf 2617548835)) (node (lf 8412670172895966150788) (lf 1130496974085505032) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957436039342) (lf 972878683709308936) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 3288473609) (lf 8412724187497681911832) (lf 118753162035270) (lf 3288473609)) (node (lf 90067113590792198824411146) (lf 1080987063388209206) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6375989319) (lf 138001058545686) (lf 6375989319) (lf 6375989319)) (node (lf 1153058410315284664) (lf 855760900383555596) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 711652314142883974) (lf 918820093004709916) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 16174686383) (lf 8486511185782886891584) (lf 16174686383) (lf 16174686383)) (node (lf 8120901657) (lf 138001058709546) (lf 8120901657) (lf 8120901657)) (node (lf 3277089) (lf 855766399552307222) (lf 3277089) (lf 3277089))) (node (node (lf 17594132414484) (lf 918828889097732140) (lf 17594132414484) (lf 17594132414484)) (node (lf 1126004372998078634) (lf 1117009263874359380) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15504007363) (lf 5682227753418909384712) (lf 15504007363) (lf 15504007363)) (node (lf 1026906486007955484) (lf 87967910199328) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 10268778629) (lf 8486276976612030644248) (lf 107764488208452) (lf 10268778629)) (node (lf 55528894341157) (lf 8486529193584326639668) (lf 55528894341157) (lf 55528894341157)) (node (lf 5436383241) (lf 1103463281961631756) (lf 5436383241) (lf 5436383241)) (node (lf 132507124990128) (lf 999873890375745544) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 10403094675) (lf 131951596797976) (lf 10403094675) (lf 10403094675)) (node (lf 26941055082509) (lf 16643981366) (lf 26941055082509) (lf 26941055082509)) (node (lf 6107603027) (lf 138001058578458) (lf 6107603027) (lf 6107603027)) (node (lf 17248952513) (lf 7231817312605183361044) (lf 17248952513) (lf 17248952513))) (node (node (lf 101715094462613) (lf 8486529180390187106332) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959873587) (lf 131954281152576) (lf 3959873587) (lf 3959873587)) (node (lf 50033282596890) (lf 1130522265537675312) (lf 50033282596890) (lf 50033282596890)) (node (lf 3178801) (lf 6272631660065350516762) (lf 3178801) (lf 3178801))) (node (node (lf 4228128799) (lf 8486511174787770613804) (lf 4228128799) (lf 4228128799)) (node (lf 105565935485086) (lf 1080983764853407834) (lf 105565935485086) (lf 105565935485086)) (node (lf 1892455) (lf 6051207670890045292552) (lf 1892455) (lf 1892455)) (node (lf 1080962874132037643) (lf 90165322760228) (lf 1080962874132037643) (lf 1080962874132037643))))) (node (node (node (node (lf 286739) (lf 1026937269984591883) (lf 828759099868315690) (lf 286739)) (node (lf 35736342732825) (lf 981883680853508148) (lf 35736342732825) (lf 35736342732825)) (node (lf 1153027620231119008) (lf 1035953265735155812) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 8121032807) (lf 720650711867850760) (lf 8121032807) (lf 8121032807))) (node (node (lf 112710479093893) (lf 7527136356769936703512) (lf 7969876249829001691198) (lf 112710479093893)) (node (lf 10846928735012479320070) (lf 12482723894) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 119860593524939) (lf 1130534357749841932) (lf 119860593524939) (lf 119860593524939)) (node (lf 2056419) (lf 7010456379322219577356) (lf 2056419) (lf 2056419))) (node (node (lf 117108257235091) (lf 98966515908636) (lf 117108257235091) (lf 117108257235091)) (node (lf 4228259887) (lf 9150611983537613340730) (lf 4228259887) (lf 4228259887)) (node (lf 119311307530389) (lf 137999447556128) (lf 119311307530389) (lf 119311307530389)) (node (lf 3244301) (lf 855785094202769428) (lf 3244301) (lf 3244301))) (node (node (lf 7969822190145161576596) (lf 8412526040109193527340) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1098979476296204436) (lf 1035940071595622476) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14967070879) (lf 1130525565012131902) (lf 14967070879) (lf 14967070879)) (node (lf 3318163) (lf 7453250305681208459296) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1409359877) (lf 1080989262411497483) (lf 8191264189316566958122) (lf 1409359877)) (node (lf 106113677893777) (lf 9150449850652492824628) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042086981) (lf 1117024657037197418) (lf 55531042086981) (lf 55531042086981)) (node (lf 15906480301) (lf 7231889363602151653384) (lf 15906480301) (lf 15906480301))) (node (node (lf 1433735) (lf 112160387203096) (lf 909834882237677636) (lf 1433735)) (node (lf 12416589961) (lf 1035944469373550646) (lf 12416589961) (lf 12416589961)) (node (lf 112713499443340) (lf 1103503964429336596) (lf 112713499443340) (lf 112713499443340)) (node (lf 2040055) (lf 7453250294686092181516) (lf 2040055) (lf 2040055))) (node (node (lf 7822230220957885309074) (lf 102265050841116) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040452263) (lf 9150503900445091135552) (lf 16040452263) (lf 16040452263)) (node (lf 135254830153878) (lf 138001058676774) (lf 135254830153878) (lf 135254830153878)) (node (lf 3277079) (lf 720658409120333846) (lf 3277079) (lf 3277079))) (node (node (lf 120409073901723) (lf 7084387488397454164012) (lf 120409073901723) (lf 120409073901723)) (node (lf 16711622809) (lf 9150593983432754987092) (lf 16711622809) (lf 16711622809)) (node (lf 123709958062240) (lf 1130534361910591562) (lf 123709958062240) (lf 123709958062240)) (node (lf 954846692946640920) (lf 882793492593016864) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 13221798021) (lf 7822122132363240767512) (lf 8781623053369664536624) (lf 13221798021)) (node (lf 11476967587) (lf 116560312827956) (lf 11476967587) (lf 11476967587)) (node (lf 5436399685) (lf 1130507969201946632) (lf 5436399685) (lf 5436399685)) (node (lf 62129856913489) (lf 855758701360300040) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219409) (lf 123155503644696) (lf 122052770775110) (lf 5436219409)) (node (lf 102816082665643) (lf 125351439925302) (lf 102816082665643) (lf 102816082665643)) (node (lf 16040714443) (lf 1130514567211335702) (lf 16040714443) (lf 16040714443)) (node (lf 2056411) (lf 76972793839628) (lf 2056411) (lf 2056411))) (node (node (lf 48929945346069) (lf 8486457122796149047324) (lf 48929945346069) (lf 48929945346069)) (node (lf 16174686381) (lf 123158187999296) (lf 16174686381) (lf 16174686381)) (node (lf 16711950553) (lf 1130514568553513002) (lf 16711950553) (lf 16711950553)) (node (lf 3309861) (lf 8781532967083465801750) (lf 3309861) (lf 3309861))) (node (node (lf 88521223397525) (lf 8412670155297269645356) (lf 88521223397525) (lf 88521223397525)) (node (lf 9224227823600260169882) (lf 136353669906516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139018789) (lf 6493884492663606050824) (lf 57731139018789) (lf 57731139018789)) (node (lf 10470088732) (lf 765702101975515172) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 221195) (lf 810731499434704920) (lf 12348686406) (lf 221195)) (node (lf 12148056227) (lf 125356405981236) (lf 12148056227) (lf 12148056227)) (node (lf 7047159889) (lf 1130491476795719692) (lf 7047159889) (lf 7047159889)) (node (lf 974947) (lf 972852292208951304) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 7822194192156302082076) (lf 12013723795) (lf 12013723795)) (node (lf 26391299260428) (lf 105565599039546) (lf 26391299260428) (lf 26391299260428)) (node (lf 14698586323) (lf 137999044706330) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 7231844334202947633172) (lf 3187075) (lf 3187075))) (node (node (lf 119307817394327) (lf 125354795368476) (lf 119307817394327) (lf 119307817394327)) (node (lf 12148170899) (lf 954875278302806092) (lf 12148170899) (lf 12148170899)) (node (lf 1126021967331868874) (lf 1130534360165761072) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3309873) (lf 765696604417376282) (lf 3309873) (lf 3309873))) (node (node (lf 6375596059) (lf 123156845821996) (lf 6375596059) (lf 6375596059)) (node (lf 4362584112) (lf 131956025983066) (lf 4362584112) (lf 4362584112)) (node (lf 61029808365607) (lf 675614716265152520) (lf 61029808365607) (lf 61029808365607)) (node (lf 12080021515) (lf 90166933454884) (lf 12080021515) (lf 12080021515))))) (node (node (node (node (lf 1204357) (lf 14228185172) (lf 101166478917674) (lf 1204357)) (node (lf 53330676293649) (lf 98963160481844) (lf 53330676293649) (lf 53330676293649)) (node (lf 5033746499) (lf 1080989262411546724) (lf 5033746499) (lf 5033746499)) (node (lf 8121098345) (lf 6125057697579801018376) (lf 8121098345) (lf 8121098345))) (node (node (lf 918820095555379332) (lf 8486367048604578218008) (lf 972881979022819390) (lf 918820095555379332)) (node (lf 15503515811) (lf 1116998268757737526) (lf 15503515811) (lf 15503515811)) (node (lf 44535388921925) (lf 1130493676355878932) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 8781343810401557757964) (lf 1859763) (lf 1859763))) (node (node (lf 86321931657349) (lf 1026906483658768412) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468971) (lf 126456320278586) (lf 7449468971) (lf 7449468971)) (node (lf 1098997070630109332) (lf 1130496975964553252) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3211535) (lf 972878684514615316) (lf 3211535) (lf 3211535))) (node (node (lf 1269787) (lf 9150395803058917769260) (lf 1269787) (lf 1269787)) (node (lf 34638307581975) (lf 1117004865827848268) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690018337) (lf 134703328591940) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260783) (lf 882806692772347936) (lf 3260783) (lf 3260783)))) (node (node (node (lf 4630618117) (lf 1117019160485757030) (lf 101166881488944) (lf 4630618117)) (node (lf 123708011454609) (lf 8412634130898297126964) (lf 123708011454609) (lf 123708011454609)) (node (lf 125908377247941) (lf 1130480481410842632) (lf 125908377247941) (lf 125908377247941)) (node (lf 62129856929871) (lf 7231916385199915925512) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695919) (lf 954846691000483864) (lf 107759119499332) (lf 1695919)) (node (lf 101166211170440) (lf 14227767350) (lf 101166211170440) (lf 101166211170440)) (node (lf 1695823) (lf 1130534358286712852) (lf 1695823) (lf 1695823)) (node (lf 8121139304) (lf 7453277316283856453644) (lf 8121139304) (lf 8121139304))) (node (node (lf 1237015) (lf 8486367050803601473564) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 8486457142587358347328) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526963769429) (lf 137999850012710) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195163) (lf 6493992586751244533782) (lf 3195163) (lf 3195163))) (node (node (lf 981886983952629915) (lf 837764095804915756) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34638576050203) (lf 8855464092651374805076) (lf 34638576050203) (lf 34638576050203)) (node (lf 1859683) (lf 138004682096720) (lf 1859683) (lf 1859683)) (node (lf 1080947482513244184) (lf 882793494874718240) (lf 1080947482513244184) (lf 1080947482513244184)))) (node (node (node (lf 319495) (lf 702645111867277336) (lf 909831590682116158) (lf 319495)) (node (lf 12013854883) (lf 8855419039062914973748) (lf 12013854883) (lf 12013854883)) (node (lf 5973352519) (lf 1130514566271811592) (lf 5973352519) (lf 5973352519)) (node (lf 62129789796432) (lf 882780299124572168) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 10805715081) (lf 9150611964845915668504) (lf 972888577166475338) (lf 10805715081)) (node (lf 95669055742114) (lf 126450951569462) (lf 95669055742114) (lf 95669055742114)) (node (lf 7583965263) (lf 134700241584150) (lf 7583965263) (lf 7583965263)) (node (lf 2105589) (lf 76972793921548) (lf 2105589) (lf 2105589))) (node (node (lf 18143619751945) (lf 116558702215196) (lf 18143619751945) (lf 18143619751945)) (node (lf 16174817457) (lf 125357211287616) (lf 16174817457) (lf 16174817457)) (node (lf 136903762026649) (lf 134701583761450) (lf 136903762026649) (lf 136903762026649)) (node (lf 3260711) (lf 82470351978518) (lf 3260711) (lf 3260711))) (node (node (lf 720662262378037388) (lf 9150539918246993887276) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 96111964126363120197550110) (lf 8486529214475047567450) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 57181383196708) (lf 630578721601978376) (lf 57181383196708) (lf 57181383196708)) (node (lf 94565113888779) (lf 855785095276511268) (lf 94565113888779) (lf 94565113888779)))) (node (node (node (lf 24740152582149) (lf 8486313005409049673752) (lf 130854232637510) (lf 24740152582149)) (node (lf 12148121765) (lf 1080962874132480052) (lf 12148121765) (lf 12148121765)) (node (lf 1663051) (lf 1103475376589717516) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 999873891047030792) (lf 811059) (lf 811059))) (node (node (lf 1220629) (lf 774704904928591900) (lf 1220629) (lf 1220629)) (node (lf 130303739125901) (lf 8265096210403906191418) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728707) (lf 1130534358689366042) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 8191075026037589147668) (lf 3252619) (lf 3252619))) (node (node (lf 88520954912905) (lf 1080949679992946716) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482805) (lf 9150566957436944203852) (lf 1482805) (lf 1482805)) (node (lf 1826911) (lf 138002266783818) (lf 1826911) (lf 1826911)) (node (lf 3211591) (lf 101165405175834) (lf 3211591) (lf 3211591))) (node (node (lf 10805829787) (lf 125355869110316) (lf 10805829787) (lf 10805829787)) (node (lf 106115691389105) (lf 8855464099248444571744) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805726941351) (lf 6051225685288554807304) (lf 135805726941351) (lf 135805726941351)) (node (lf 12482723851) (lf 101166210482214) (lf 12482723851) (lf 12482723851))))) (node (node (node (node (lf 1335431) (lf 14630469643) (lf 855777393057972266) (lf 1335431)) (node (lf 87046201075363972919787536) (lf 8412553066105004310580) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161633475) (lf 131956697071716) (lf 14161633475) (lf 14161633475)) (node (lf 60480320978986) (lf 7231862342004387381256) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 139275) (lf 105563317338136) (lf 104460584615998) (lf 139275)) (node (lf 12416508069) (lf 1026932871938015286) (lf 12416508069) (lf 12416508069)) (node (lf 43985633099788) (lf 1130500273425743892) (lf 43985633099788) (lf 43985633099788)) (node (lf 2007269) (lf 720652910891106316) (lf 2007269) (lf 2007269))) (node (node (lf 117108257235077) (lf 1116978477548355612) (lf 117108257235077) (lf 117108257235077)) (node (lf 11879702699) (lf 9150666026733141884986) (lf 11879702699) (lf 11879702699)) (node (lf 16577716441) (lf 1130507971080994852) (lf 16577716441) (lf 16577716441)) (node (lf 3326223) (lf 855765300040679444) (lf 3326223) (lf 3326223))) (node (node (lf 85232590831888008332066826) (lf 981879282806997036) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12953526453) (lf 136353133035596) (lf 12953526453) (lf 12953526453)) (node (lf 53332622901280) (lf 138003608223814) (lf 53332622901280) (lf 53332622901280)) (node (lf 3252619) (lf 972878685319921696) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 868363) (lf 855780690921766960) (lf 10000343173)) (node (lf 8265006124671624773776) (lf 9150503893848021368884) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1026937276964839618) (lf 1103469878763061256) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 132507192058063) (lf 855785093397463048) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2214731789) (lf 8412697165899917639704) (lf 1071964470836527172) (lf 2214731789)) (node (lf 32438747504683) (lf 14630469686) (lf 32438747504683) (lf 32438747504683)) (node (lf 7449747535) (lf 1130494776001740822) (lf 7449747535) (lf 7449747535)) (node (lf 141303956299961) (lf 972878683977744396) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 10256632915856673923078) (lf 105563585773596) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11216124835161333678096) (lf 8265123235300205346880) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 66526426865689) (lf 137999850209318) (lf 66526426865689) (lf 66526426865689)) (node (lf 3326235) (lf 101165136740374) (lf 3326235) (lf 3326235))) (node (node (lf 18143888236565) (lf 864785693569187884) (lf 18143888236565) (lf 18143888236565)) (node (lf 32438948806682) (lf 8855473099850629562452) (lf 32438948806682) (lf 32438948806682)) (node (lf 7181492323) (lf 1130534363252768862) (lf 7181492323) (lf 7181492323)) (node (lf 10201653272) (lf 999887084515278880) (lf 10201653272) (lf 10201653272)))) (node (node (node (lf 1368199) (lf 7084324427007554584600) (lf 104465953521726) (lf 1368199)) (node (lf 8338730055520019054755) (lf 8486511179185817124916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5973270537) (lf 1130525561388253192) (lf 5973270537) (lf 5973270537)) (node (lf 132507192107185) (lf 8781532959386884407304) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1543675923) (lf 1080947480969691160) (lf 130849266532432) (lf 1543675923)) (node (lf 1417261) (lf 136347495776310) (lf 1417261) (lf 1417261)) (node (lf 7584096337) (lf 1130493676758532122) (lf 7584096337) (lf 7584096337)) (node (lf 17249018097) (lf 675621313334919188) (lf 17249018097) (lf 17249018097))) (node (node (lf 396334361072549908) (lf 1008892085552283676) (lf 396334361072549908) (lf 396334361072549908)) (node (lf 1466419) (lf 1080969471202246720) (lf 1466419) (lf 1466419)) (node (lf 52232909840411) (lf 1130507971886301232) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 1071939182069088278) (lf 3244331) (lf 3244331))) (node (node (lf 87971467526284) (lf 981879283881033772) (lf 87971467526284) (lf 87971467526284)) (node (lf 864796144299262110) (lf 1035947768177016922) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1099008066820260004) (lf 666607516339306504) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 918833285130780683) (lf 7231979450987862016036) (lf 918833285130780683) (lf 918833285130780683)))) (node (node (node (lf 81000833945388945089052676) (lf 98966247473176) (lf 12348883024) (lf 81000833945388945089052676)) (node (lf 15369412773) (lf 131953475846196) (lf 15369412773) (lf 15369412773)) (node (lf 58829979607107) (lf 138001058463756) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056437) (lf 7231790286609372577804) (lf 2056437) (lf 2056437))) (node (node (lf 46731190542357) (lf 7084360458003596869660) (lf 46731190542357) (lf 46731190542357)) (node (lf 792728653582860428) (lf 116560715481146) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 46734814781461) (lf 1130500274231050272) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 828752501322055700) (lf 3318163) (lf 3318163))) (node (node (lf 119307280490633) (lf 131951865233436) (lf 119307280490633) (lf 119307280490633)) (node (lf 3557064724) (lf 1008918473831350348) (lf 3557064724) (lf 3557064724)) (node (lf 12913153249393756454942) (lf 138003206307928) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162443) (lf 882790196339834906) (lf 3162443) (lf 3162443))) (node (node (lf 10671579287) (lf 1080958476085968940) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744817) (lf 8855473106447699329120) (lf 141300197744817) (lf 141300197744817)) (node (lf 135255434215590) (lf 693629114103578632) (lf 135255434215590) (lf 135255434215590)) (node (lf 12885426187) (lf 7231979452087373643814) (lf 12885426187) (lf 12885426187)))))) (node (node (node (node (node (lf 286725) (lf 1008922873824018516) (lf 972868784883367974) (lf 286725)) (node (lf 14966841503) (lf 136350985551916) (lf 14966841503) (lf 14966841503)) (node (lf 141300197630113) (lf 9150666047623862812768) (lf 141300197630113) (lf 141300197630113)) (node (lf 7047274597) (lf 828750301493461000) (lf 7047274597) (lf 7047274597))) (node (node (lf 112710479126669) (lf 10200989720) (lf 130854232637544) (lf 112710479126669)) (node (lf 125906229436549) (lf 1035930175722176566) (lf 125906229436549) (lf 125906229436549)) (node (lf 120410282221763) (lf 1130522263121756172) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 6272568601973985820684) (lf 2023651) (lf 2023651))) (node (node (lf 83417800140907063963435012) (lf 810733701947621404) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 8412724206189379584058) (lf 1433647) (lf 1433647)) (node (lf 46734747664404) (lf 137999447359520) (lf 46734747664404) (lf 46734747664404)) (node (lf 3293449) (lf 7453250299084138692628) (lf 3293449) (lf 3293449))) (node (node (lf 119309428007049) (lf 7822230229749414133804) (lf 119309428007049) (lf 119309428007049)) (node (lf 1098979476296319124) (lf 1026932872340865100) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 15101321423) (lf 138001460543550) (lf 15101321423) (lf 15101321423)) (node (lf 3178833) (lf 972862188887408666) (lf 3178833) (lf 3178833)))) (node (node (node (lf 873787397950718084) (lf 15033491552) (lf 93463857643562) (lf 873787397950718084)) (node (lf 88521223381137) (lf 8486367063997741006900) (lf 88521223381137) (lf 88521223381137)) (node (lf 5704884293) (lf 9150666050922397696102) (lf 5704884293) (lf 5704884293)) (node (lf 16175177901) (lf 747672310303211528) (lf 16175177901) (lf 16175177901))) (node (node (lf 1433745) (lf 918817893981454360) (lf 972885277557702724) (lf 1433745)) (node (lf 12416589989) (lf 13690830902) (lf 12416589989) (lf 12416589989)) (node (lf 130305886871693) (lf 1103489670777962516) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121147447) (lf 828755799320117260) (lf 8121147447) (lf 8121147447))) (node (node (lf 117110136283269) (lf 8412553052910864777244) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226795) (lf 8412634137495366893632) (lf 12819226795) (lf 12819226795)) (node (lf 122060287918230) (lf 1130534359360454692) (lf 122060287918230) (lf 122060287918230)) (node (lf 3162391) (lf 81370840432660) (lf 3162391) (lf 3162391))) (node (node (lf 120407060603027) (lf 1080958476085542956) (lf 120407060603027) (lf 120407060603027)) (node (lf 12953526425) (lf 8486511196778003169364) (lf 12953526425) (lf 12953526425)) (node (lf 141302345490593) (lf 1130525565817438282) (lf 141302345490593) (lf 141302345490593)) (node (lf 123154362793995) (lf 855771895499833376) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 13221601413) (lf 6641530511643681980440) (lf 972874282441506864) (lf 13221601413)) (node (lf 2885984291) (lf 954862084163272756) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276964839556) (lf 1130500272620437512) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1080995317645164718) (lf 101164197412872) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 5435957257) (lf 1008889886529028120) (lf 122052099571782) (lf 5435957257)) (node (lf 90068884478223274941366282) (lf 1117015860944044086) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449731143) (lf 1130507970141470742) (lf 7449731143) (lf 7449731143)) (node (lf 9445854497302812229816) (lf 7453367388276404027404) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 1253401) (lf 9150503880653881835548) (lf 1253401) (lf 1253401)) (node (lf 132504104607919) (lf 1008911876761583680) (lf 132504104607919) (lf 132504104607919)) (node (lf 15101272277) (lf 1130507971483648042) (lf 15101272277) (lf 15101272277)) (node (lf 3178789) (lf 882787995034877974) (lf 3178789) (lf 3178789))) (node (node (lf 17594132414476) (lf 9150503889449974857772) (lf 17594132414476) (lf 17594132414476)) (node (lf 1126004372998078618) (lf 14227947604) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 15504007331) (lf 5903588682303826657288) (lf 15504007331) (lf 15504007331)) (node (lf 85770967531548) (lf 1071944679627227168) (lf 85770967531548) (lf 85770967531548)))) (node (node (node (lf 10268844169) (lf 774702705905336344) (lf 972885284000301124) (lf 10268844169)) (node (lf 10773132750418740527108) (lf 1026919678201331764) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7047159877) (lf 1130484879725854732) (lf 7047159877) (lf 7047159877)) (node (lf 1153054011731837104) (lf 74773770584072) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 12013707411) (lf 136349643374616) (lf 12013707411) (lf 12013707411)) (node (lf 26391299309604) (lf 8043645209526441345082) (lf 26391299309604) (lf 26391299309604)) (node (lf 5704933443) (lf 1130507970409906202) (lf 5704933443) (lf 5704933443)) (node (lf 17248821441) (lf 693635711173345300) (lf 17248821441) (lf 17248821441))) (node (node (lf 119307280507029) (lf 1026906484061798428) (lf 119307280507029) (lf 119307280507029)) (node (lf 3959840787) (lf 136352327729216) (lf 3959840787) (lf 3959840787)) (node (lf 122610245066907) (lf 1130525564072607792) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211569) (lf 7231889373497756303386) (lf 3211569) (lf 3211569))) (node (node (lf 6375612447) (lf 1008900881645305900) (lf 6375612447) (lf 6375612447)) (node (lf 105015844126878) (lf 1117012562409242714) (lf 105015844126878) (lf 105015844126878)) (node (lf 61029942616135) (lf 828744803935240200) (lf 61029942616135) (lf 61029942616135)) (node (lf 1116991671687872519) (lf 999889283538534436) (lf 1116991671687872519) (lf 1116991671687872519))))) (node (node (node (node (lf 548899) (lf 116557293109332) (lf 792726997603581994) (lf 548899)) (node (lf 53328528777241) (lf 1008905279020384308) (lf 53328528777241) (lf 53328528777241)) (node (lf 1153027620231053472) (lf 8855473108646722584676) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 66528037642341) (lf 720650712538939400) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 112711552835717) (lf 7822284261949826400280) (lf 882809987549134910) (lf 112711552835717)) (node (lf 10847144907794593103878) (lf 1008911876090232886) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119860459299010) (lf 1130488178797658132) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056403) (lf 7231817308207136849932) (lf 2056403) (lf 2056403))) (node (node (lf 99516339626131) (lf 918820090991263772) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449485359) (lf 125356808634426) (lf 7449485359) (lf 7449485359)) (node (lf 117112149942421) (lf 1130534359092019232) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260685) (lf 882806691967041556) (lf 3260685) (lf 3260685))) (node (node (lf 7969822186296669536392) (lf 8486313016404165951532) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 34638307680295) (lf 8855473095452583051340) (lf 34638307680295) (lf 34638307680295)) (node (lf 1008928926708908190) (lf 138001460822078) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3342687) (lf 7010555469509138186272) (lf 3342687) (lf 3342687)))) (node (node (node (lf 2483101701) (lf 15301640199) (lf 93465468338218) (lf 2483101701)) (node (lf 123705863938193) (lf 105565196386356) (lf 123705863938193) (lf 123705863938193)) (node (lf 117111747289283) (lf 16107044970) (lf 117111747289283) (lf 117111747289283)) (node (lf 1080994217999302828) (lf 765686708141637640) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 1695879) (lf 8265096191712208519192) (lf 909834883848290372) (lf 1695879)) (node (lf 828759099600830600) (lf 116555346772022) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 129756131049612) (lf 1130525562193559572) (lf 129756131049612) (lf 129756131049612)) (node (lf 2023655) (lf 765688907835981836) (lf 2023655) (lf 2023655))) (node (node (lf 7822230218758660702340) (lf 7822284264148849655836) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16040583343) (lf 112163071557696) (lf 16040583343) (lf 16040583343)) (node (lf 135254830104726) (lf 1130507971215212582) (lf 135254830104726) (lf 135254830104726)) (node (lf 3293463) (lf 7969714098252183502870) (lf 3293463) (lf 3293463))) (node (node (lf 120409073868947) (lf 7527109346167288709164) (lf 120409073868947) (lf 120409073868947)) (node (lf 1116998273120764056) (lf 123159530176596) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 1153045214564909216) (lf 138003608223824) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 1008889888475185176) (lf 882793493264105504) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 1105927) (lf 8264843990133075312664) (lf 1071953475720249392) (lf 1105927)) (node (lf 12013838499) (lf 8265123228703135580212) (lf 12013838499) (lf 12013838499)) (node (lf 5973270597) (lf 1130511267736879112) (lf 5973270597) (lf 5973270597)) (node (lf 62129856913457) (lf 855758702970912776) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731940489) (lf 8486529178191163850776) (lf 130849266532422) (lf 9731940489)) (node (lf 102815948431523) (lf 1080989262411497526) (lf 102815948431523) (lf 102815948431523)) (node (lf 16040845519) (lf 137998776270870) (lf 16040845519) (lf 16040845519)) (node (lf 2056379) (lf 909804095912099852) (lf 2056379) (lf 2056379))) (node (node (lf 18143619768329) (lf 954848890023739420) (lf 18143619768329) (lf 18143619768329)) (node (lf 132504104607917) (lf 8486529200181396406336) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101272217) (lf 138000118448170) (lf 15101272217) (lf 15101272217)) (node (lf 3162407) (lf 82468741365782) (lf 3162407) (lf 3162407))) (node (node (lf 88521223397517) (lf 8486457131592242069548) (lf 88521223397517) (lf 88521223397517)) (node (lf 1564735) (lf 8412724223781565628506) (lf 1564735) (lf 1564735)) (node (lf 57181383442500) (lf 630578719320277000) (lf 57181383442500) (lf 57181383442500)) (node (lf 10469212171) (lf 8191120070829955956772) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 352267) (lf 7822230218754297856024) (lf 118759604551750) (lf 352267)) (node (lf 15369281699) (lf 1035926877456089140) (lf 15369281699) (lf 15369281699)) (node (lf 5973352457) (lf 1103472078054785036) (lf 5973352457) (lf 5973352457)) (node (lf 974931) (lf 999873890375827464) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 8264916049926136627228) (lf 12013756563) (lf 12013756563)) (node (lf 97318390292645) (lf 7822338323837052616762) (lf 97318390292645) (lf 97318390292645)) (node (lf 14295916739) (lf 1130522264061280282) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 720657308937617428) (lf 3195139) (lf 3195139))) (node (node (lf 101715094462601) (lf 1035913683316555804) (lf 101715094462601) (lf 101715094462601)) (node (lf 12550824099) (lf 8855392030659290234956) (lf 12550824099) (lf 12550824099)) (node (lf 1126021967331868826) (lf 138001461477438) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3277119) (lf 792718203792261146) (lf 3277119) (lf 3277119))) (node (node (lf 4228112407) (lf 8486529189186280128556) (lf 4228112407) (lf 4228112407)) (node (lf 4362584096) (lf 136354072559706) (lf 4362584096) (lf 4362584096)) (node (lf 65428391780391) (lf 7969669054559328321544) (lf 65428391780391) (lf 65428391780391)) (node (lf 102258474139655) (lf 972867686445547556) (lf 102258474139655) (lf 102258474139655))))) (node (node (node (node (lf 1335429) (lf 1117012563415990362) (lf 972878685991010346) (lf 1335429)) (node (lf 87045020344130017658339344) (lf 1080962874132054068) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 13624713411) (lf 1117018059967381604) (lf 13624713411) (lf 13624713411)) (node (lf 61030076801099) (lf 6272631650169745866760) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 918828891648401540) (lf 864774698452910104) (lf 104460584534078) (lf 918828891648401540)) (node (lf 15503581351) (lf 12885426230) (lf 15503581351) (lf 15503581351)) (node (lf 44535388921869) (lf 1103473178103300116) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 828750301761896460) (lf 1728691) (lf 1728691))) (node (node (lf 99516339658901) (lf 1035913683047727132) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243495) (lf 1080966172667363386) (lf 4228243495) (lf 4228243495)) (node (lf 1098995421161226388) (lf 1103478676735262756) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3244303) (lf 999900282278887444) (lf 3244303) (lf 3244303))) (node (node (lf 50031738724379) (lf 98967589650476) (lf 50031738724379) (lf 50031738724379)) (node (lf 65425170161687) (lf 13691076684) (lf 65425170161687) (lf 65425170161687)) (node (lf 53332689952801) (lf 138002265882694) (lf 53332689952801) (lf 53332689952801)) (node (lf 3285391) (lf 101165807747104) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483200005) (lf 15435874315) (lf 101166881570864) (lf 2483200005)) (node (lf 7084274890716363292816) (lf 8486421107193269551156) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 117111747289221) (lf 1130484879457419272) (lf 117111747289221) (lf 117111747289221)) (node (lf 62129856929839) (lf 792708305905909768) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 927837191354318982) (lf 8855392002071987912728) (lf 8191327254005001420868) (lf 927837191354318982)) (node (lf 101166882275464) (lf 1008926169741606966) (lf 101166882275464) (lf 101166882275464)) (node (lf 5436465227) (lf 1130488178931875862) (lf 5436465227) (lf 5436465227)) (node (lf 8121139288) (lf 792710507210866700) (lf 8121139288) (lf 8121139288))) (node (node (lf 30238650343447) (lf 864776897476165660) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672337) (lf 954868681233039424) (lf 62125695672337) (lf 62125695672337)) (node (lf 53332287332377) (lf 1130522264866586662) (lf 53332287332377) (lf 53332287332377)) (node (lf 3244315) (lf 828752501456273430) (lf 3244315) (lf 3244315))) (node (node (lf 981886983818403986) (lf 102266124582956) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34088820293674) (lf 9150611997831264501844) (lf 34088820293674) (lf 34088820293674)) (node (lf 6913040483) (lf 134704670769240) (lf 6913040483) (lf 6913040483)) (node (lf 1116976279532273688) (lf 8781532972581023940640) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 581639) (lf 8855139800492854706200) (lf 104465953325118) (lf 581639)) (node (lf 15235080355) (lf 9150566944242804670516) (lf 15235080355) (lf 15235080355)) (node (lf 7047094343) (lf 134699301863432) (lf 7047094343) (lf 7047094343)) (node (lf 62129789796400) (lf 7969876220142187741192) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 11879456905) (lf 125354526933016) (lf 118754235842640) (lf 11879456905)) (node (lf 102266259734699) (lf 1080990361923141686) (lf 102266259734699) (lf 102266259734699)) (node (lf 6510223437) (lf 137998776467478) (lf 6510223437) (lf 6510223437)) (node (lf 2105581) (lf 972854492306014220) (lf 2105581) (lf 2105581))) (node (node (lf 48930482233365) (lf 981870487788011548) (lf 48930482233365) (lf 48930482233365)) (node (lf 16174686353) (lf 1035933474525855808) (lf 16174686353) (lf 16174686353)) (node (lf 136904298930329) (lf 138000118644778) (lf 136904298930329) (lf 136904298930329)) (node (lf 3309863) (lf 972859988790345750) (lf 3309863) (lf 3309863))) (node (node (lf 87971467575444) (lf 116559775957036) (lf 87971467575444) (lf 87971467575444)) (node (lf 11732412989545260630046) (lf 1026940568922259546) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 125909316706469) (lf 5682263782215928414216) (lf 125909316706469) (lf 125909316706469)) (node (lf 1080958476085461003) (lf 101166076264484) (lf 1080958476085461003) (lf 1080958476085461003)))) (node (node (node (lf 42333143932933) (lf 810731502924365848) (lf 972888582535184458) (lf 42333143932933)) (node (lf 11611185285) (lf 1116991671688314932) (lf 11611185285) (lf 11611185285)) (node (lf 58829979623499) (lf 1130496974353940492) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 1071931485487693832) (lf 679987) (lf 679987))) (node (node (lf 29139004465171) (lf 9150359765465805717532) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390243469) (lf 8486457139288823463994) (lf 97318390243469) (lf 97318390243469)) (node (lf 1728659) (lf 1130493677161185312) (lf 1728659) (lf 1728659)) (node (lf 3260675) (lf 720657311219318804) (lf 3260675) (lf 3260675))) (node (node (lf 101715631349909) (lf 1116978477548781596) (lf 101715631349909) (lf 101715631349909)) (node (lf 3557179428) (lf 119860458373196) (lf 3557179428) (lf 3557179428)) (node (lf 53332690034767) (lf 16443179088) (lf 53332690034767) (lf 53332690034767)) (node (lf 3227975) (lf 972878684917268506) (lf 3227975) (lf 3227975))) (node (node (lf 10805829783) (lf 1035922479409578028) (lf 10805829783) (lf 10805829783)) (node (lf 106115691389089) (lf 9150612004428334268512) (lf 106115691389089) (lf 106115691389089)) (node (lf 135255904018658) (lf 6125012661583527231496) (lf 135255904018658) (lf 135255904018658)) (node (lf 1026926274868150283) (lf 972878685722574886) (lf 1026926274868150283) (lf 1026926274868150283))))) (node (node (node (node (lf 1597575) (lf 1026943867054456843) (lf 855777394668585002) (lf 1597575)) (node (lf 88521357631641) (lf 837768493851426868) (lf 88521357631641) (lf 88521357631641)) (node (lf 15235375299) (lf 136354743648356) (lf 15235375299) (lf 15235375299)) (node (lf 60480320782378) (lf 738665111048454152) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 253963) (lf 7822338305145354944536) (lf 972881980096708670) (lf 253963)) (node (lf 11208532105) (lf 1035940071326974006) (lf 11208532105) (lf 11208532105)) (node (lf 42336164282380) (lf 134702523645972) (lf 42336164282380) (lf 42336164282380)) (node (lf 2007253) (lf 7453205258689818394636) (lf 2007253) (lf 2007253))) (node (node (lf 117110136316053) (lf 10469425180) (lf 117110136316053) (lf 117110136316053)) (node (lf 11879702695) (lf 136351925076026) (lf 11879702695) (lf 11879702695)) (node (lf 14967054487) (lf 1130514568150859812) (lf 14967054487) (lf 14967054487)) (node (lf 3178773) (lf 882786897804951572) (lf 3178773) (lf 3178773))) (node (node (lf 85232590957989897477251082) (lf 1008900880973873196) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 106115288703129) (lf 981901274113589332) (lf 106115288703129) (lf 106115288703129)) (node (lf 53332622835744) (lf 16442523718) (lf 53332622835744) (lf 53332622835744)) (node (lf 3187075) (lf 999900283084193824) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 1117024658043895920) (lf 882802288686039088) (lf 11074084997)) (node (lf 8265006124671624741008) (lf 112162266251316) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 954875284410613892) (lf 1130491476527284232) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 132507192058031) (lf 882806691161735176) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3288473613) (lf 8855419023669752184856) (lf 111056043720774) (lf 3288473613)) (node (lf 58827026571307) (lf 1026943867054456886) (lf 58827026571307) (lf 58827026571307)) (node (lf 5302214727) (lf 1130496975025029142) (lf 5302214727) (lf 5302214727)) (node (lf 136905775325369) (lf 101164465848332) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10256632915856606773254) (lf 8265060165114212745244) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11879702701) (lf 981890278997311552) (lf 11879702701) (lf 11879702701)) (node (lf 8120967257) (lf 1130534359494672422) (lf 8120967257) (lf 8120967257)) (node (lf 3178785) (lf 972878684648833046) (lf 3178785) (lf 3178785))) (node (node (lf 18143888236557) (lf 9150449846254446313516) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 9150621005030519259220) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504023779) (lf 134706147213416) (lf 15504023779) (lf 15504023779)) (node (lf 810733703893778460) (lf 87967910117408) (lf 810733703893778460) (lf 810733703893778460)))) (node (node (node (lf 1122313) (lf 7822194189957278826520) (lf 1071961177267748926) (lf 1122313)) (node (lf 1351717) (lf 1008905279691817012) (lf 1351717) (lf 1351717)) (node (lf 7047012361) (lf 134699302060040) (lf 7047012361) (lf 7047012361)) (node (lf 141303419363505) (lf 909801896486158344) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1812111379) (lf 1116976278525526040) (lf 1071975465952804952) (lf 1812111379)) (node (lf 26941055131685) (lf 868406) (lf 26941055131685) (lf 26941055131685)) (node (lf 6510223377) (lf 1130494776270176282) (lf 6510223377) (lf 6510223377)) (node (lf 17249018081) (lf 7969669061156398088212) (lf 17249018081) (lf 17249018081))) (node (node (lf 396334361072533512) (lf 8855446047466539712540) (lf 396334361072533512) (lf 396334361072533512)) (node (lf 3691421747) (lf 1116998268758081600) (lf 3691421747) (lf 3691421747)) (node (lf 50033349713947) (lf 138000521019440) (lf 50033349713947) (lf 50033349713947)) (node (lf 3260715) (lf 7010483408616565243930) (lf 3260715) (lf 3260715))) (node (node (lf 1302559) (lf 9150566939844758159404) (lf 1302559) (lf 1302559)) (node (lf 105565935583406) (lf 8855473103149164445786) (lf 105565935583406) (lf 105565935583406)) (node (lf 1099004218327990436) (lf 666607517010395144) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 1008905281637974068) (lf 855774094523088932) (lf 1008905281637974068) (lf 1008905281637974068)))) (node (node (node (lf 81000834017446539126980612) (lf 954846689523843096) (lf 130854232637520) (lf 81000834017446539126980612)) (node (lf 15369281669) (lf 136351522422836) (lf 15369281669) (lf 15369281669)) (node (lf 99739700883462732043010058) (lf 1130507969470382092) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007267) (lf 666609715362562060) (lf 2007267) (lf 2007267))) (node (node (lf 46732801155093) (lf 7822230220953321111580) (lf 46732801155093) (lf 46732801155093)) (node (lf 1062946280693907620) (lf 8265123232001670463546) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 48933972254741) (lf 138001058627616) (lf 48933972254741) (lf 48933972254741)) (node (lf 3178761) (lf 738671708118220820) (lf 3178761) (lf 3178761))) (node (node (lf 119309428007061) (lf 136349911810076) (lf 119309428007061) (lf 119309428007061)) (node (lf 101716973740181) (lf 8855446073854818779212) (lf 101716973740181) (lf 101716973740181)) (node (lf 1576312102422429726) (lf 138003608961118) (lf 1576312102422429726) (lf 1576312102422429726)) (node (lf 3195211) (lf 84667764621338) (lf 3195211) (lf 3195211))) (node (node (lf 12819095707) (lf 1116987273641803820) (lf 12819095707) (lf 12819095707)) (node (lf 141300197744801) (lf 126458870415456) (lf 141300197744801) (lf 141300197744801)) (node (lf 135255904018598) (lf 693629114774667272) (lf 135255904018598) (lf 135255904018598)) (node (lf 112157300195339) (lf 882796791127900198) (lf 112157300195339) (lf 112157300195339)))))) (node (node (node (node (node (lf 548869) (lf 1008922871206674443) (lf 972868785957175334) (lf 548869)) (node (lf 8191210140627843104918) (lf 918833285130797108) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 869299194036617376) (lf 131956428636256) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 66528037642343) (lf 7010483398720960593928) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 112711552868493) (lf 9150422813661565763608) (lf 882809985267433534) (lf 112711552868493)) (node (lf 8412526040113556504708) (lf 102261695397942) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 981897982156300482) (lf 1130525561656688652) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023635) (lf 6493929530858903093260) (lf 2023635) (lf 2023635))) (node (node (lf 86321931657363) (lf 8855247889082935050268) (lf 86321931657363) (lf 86321931657363)) (node (lf 3288719403) (lf 123157785346106) (lf 3288719403) (lf 3288719403)) (node (lf 48384216432660) (lf 1130525562998865952) (lf 48384216432660) (lf 48384216432660)) (node (lf 3178765) (lf 828759098391920660) (lf 3178765) (lf 3178765))) (node (node (lf 6789122479188201341064) (lf 8043591158634331406380) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 9002839869819446395028) (lf 9150611993433217990732) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101321375) (lf 1130514569895690302) (lf 15101321375) (lf 15101321375)) (node (lf 3211615) (lf 6272631663363885400096) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1089541) (lf 15033171979) (lf 93465468256298) (lf 1089541)) (node (lf 106113677893785) (lf 864790091615698996) (lf 106113677893785) (lf 106113677893785)) (node (lf 6778626117) (lf 131956831289446) (lf 6778626117) (lf 6778626117)) (node (lf 15906676941) (lf 747672311913824264) (lf 15906676941) (lf 15906676941))) (node (node (lf 1695889) (lf 8855355973274968883224) (lf 999906875724578884) (lf 1695889)) (node (lf 11879620745) (lf 1008922871206674486) (lf 11879620745) (lf 11879620745)) (node (lf 130305886822541) (lf 134700107087892) (lf 130305886822541) (lf 130305886822541)) (node (lf 7986798647) (lf 7231889365801174908940) (lf 7986798647) (lf 7986798647))) (node (node (lf 6641530511650192507012) (lf 837755299711893532) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452267) (lf 918839884214009920) (lf 16040452267) (lf 16040452267)) (node (lf 1108007568621060246) (lf 1130496976098770982) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3211543) (lf 1071938082557460500) (lf 3211543) (lf 3211543))) (node (node (lf 120409073885339) (lf 1116987273641377836) (lf 120409073885339) (lf 120409073885339)) (node (lf 16711688377) (lf 1008922871877861460) (lf 16711688377) (lf 16711688377)) (node (lf 141302345441441) (lf 134703731245130) (lf 141302345441441) (lf 141302345441441)) (node (lf 864774700399067160) (lf 7969849211738563002400) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 11074183301) (lf 702645108377616408) (lf 96764003221552) (lf 11074183301)) (node (lf 2886000675) (lf 8855392017465150701620) (lf 2886000675) (lf 2886000675)) (node (lf 6912860231) (lf 134702523547656) (lf 6912860231) (lf 6912860231)) (node (lf 131407076245678) (lf 7231979435594699227144) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288604689) (lf 8855446045267516456984) (lf 6979977286) (lf 3288604689)) (node (lf 90068884532267569981440010) (lf 15033172022) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449862223) (lf 1130511268676403222) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521802424) (lf 909804095509413900) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 18143619768341) (lf 112160655638556) (lf 18143619768341) (lf 18143619768341)) (node (lf 12953460909) (lf 8855446067257749012544) (lf 12953460909) (lf 12953460909)) (node (lf 16711885013) (lf 1130511270018580522) (lf 16711885013) (lf 16711885013)) (node (lf 3195173) (lf 882787995705966614) (lf 3195173) (lf 3195173))) (node (node (lf 15944663597068) (lf 112161729380396) (lf 15944663597068) (lf 15944663597068)) (node (lf 1126004372998013082) (lf 9150666041026793046100) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1035953273856082082) (lf 6051162634893771505672) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 1116978478555529244) (lf 828753601907441700) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 684626317392527492) (lf 9150359763266782461976) (lf 999906881764573252) (lf 684626317392527492)) (node (lf 10773348923200854310916) (lf 8855464075059188760628) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5973254153) (lf 1130485979237498892) (lf 5973254153) (lf 5973254153)) (node (lf 140753663541424) (lf 909801896888844296) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 14161191059) (lf 6641602571436743295004) (lf 14161191059) (lf 14161191059)) (node (lf 26391299309580) (lf 864793390150582330) (lf 26391299309580) (lf 26391299309580)) (node (lf 5704933395) (lf 137999044624410) (lf 5704933395) (lf 5704933395)) (node (lf 1157561459784024256) (lf 828750302298767380) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 88520954929289) (lf 8855464061865049227292) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550840499) (lf 8265096220299510841420) (lf 12550840499) (lf 12550840499)) (node (lf 122610245001371) (lf 134701986414640) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244337) (lf 765696603746287642) (lf 3244337) (lf 3244337))) (node (node (lf 2080595991) (lf 8855446056262632734764) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 14630600794) (lf 1581121) (lf 1581121)) (node (lf 61029942616103) (lf 7231799291609604079624) (lf 61029942616103) (lf 61029942616103)) (node (lf 1116991671687872523) (lf 90166933372964) (lf 1116991671687872523) (lf 1116991671687872523))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117009264881107028) (lf 792726999885283370) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 1026919677798301748) (lf 53330676293661) (lf 53330676293661)) (node (lf 1153027619828400288) (lf 9150621013826612281444) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 7584161893) (lf 7969714090555602108424) (lf 7584161893) (lf 7584161893))) (node (node (lf 112711552966797) (lf 8265006119719660945432) (lf 909831583300108350) (lf 112711552966797)) (node (lf 88859811120685952352403462) (lf 1026926274868150326) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 119860593516738) (lf 1130491477332590612) (lf 119860593516738) (lf 119860593516738)) (node (lf 2056371) (lf 693631313126834188) (lf 2056371) (lf 2056371))) (node (node (lf 117108525670547) (lf 954848888547098652) (lf 117108525670547) (lf 117108525670547)) (node (lf 3154468903) (lf 1035930175990972474) (lf 3154468903) (lf 3154468903)) (node (lf 119311307415701) (lf 1130494776941264932) (lf 119311307415701) (lf 119311307415701)) (node (lf 3293453) (lf 909828289731313684) (lf 3293453) (lf 3293453))) (node (node (lf 7969822190145161576584) (lf 810742498040643628) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638307680279) (lf 126457528238156) (lf 34638307680279) (lf 34638307680279)) (node (lf 1843297) (lf 1130534361105285182) (lf 1843297) (lf 1843297)) (node (lf 3211631) (lf 792721502327144480) (lf 3211631) (lf 3211631)))) (node (node (node (lf 1409392645) (lf 15301640203) (lf 972870984980430890) (lf 1409392645)) (node (lf 123708011454621) (lf 7822338320538517733428) (lf 123708011454621) (lf 123708011454621)) (node (lf 125907840311491) (lf 16643981418) (lf 125907840311491) (lf 125907840311491)) (node (lf 1957999) (lf 7453250292487068925960) (lf 1957999) (lf 1957999))) (node (node (lf 1433759) (lf 8412670144302153367576) (lf 972885277557784644) (lf 1433759)) (node (lf 101166882275492) (lf 1080980466318344246) (lf 101166882275492) (lf 101166882275492)) (node (lf 1062962225558880396) (lf 134700107366420) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 2039929) (lf 765688909446594572) (lf 2039929) (lf 2039929))) (node (node (lf 7822230220957683957892) (lf 8043645193033766928412) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 8043735284817523802176) (lf 1450033) (lf 1450033)) (node (lf 1777753) (lf 137999849930790) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 720658410730946582) (lf 3326231) (lf 3326231))) (node (node (lf 837756402579759250) (lf 8043618180232095678508) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1531963) (lf 8486529211176512684116) (lf 1531963) (lf 1531963)) (node (lf 140752589668512) (lf 16442523728) (lf 140752589668512) (lf 140752589668512)) (node (lf 1026904286984699928) (lf 7969876233336327274528) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 73735) (lf 8412417942723020161048) (lf 882809992917844030) (lf 73735)) (node (lf 15235063971) (lf 8412697181293080428596) (lf 15235063971) (lf 15235063971)) (node (lf 7047012421) (lf 134699301781512) (lf 7047012421) (lf 7047012421)) (node (lf 62129856716849) (lf 882780298453483528) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715085) (lf 1026904285038542872) (lf 999910174259544138) (lf 10805715085)) (node (lf 102816082649251) (lf 1117018059967332406) (lf 102816082649251) (lf 102816082649251)) (node (lf 5436465229) (lf 1130522263792844822) (lf 5436465229) (lf 5436465229)) (node (lf 2105595) (lf 909804097522712588) (lf 2105595) (lf 2105595))) (node (node (lf 48930482233367) (lf 8855392004271011168284) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030833297) (lf 1026926275271098432) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711884953) (lf 1130522265135022122) (lf 16711884953) (lf 16711884953)) (node (lf 3211559) (lf 972859988790263830) (lf 3211559) (lf 3211559))) (node (node (lf 86322065875085) (lf 954857686116761644) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244535) (lf 1008926170412744794) (lf 35738356244535) (lf 35738356244535)) (node (lf 57181383442468) (lf 7453115184498247565320) (lf 57181383442468) (lf 57181383442468)) (node (lf 864785690750451723) (lf 765702103586127908) (lf 864785690750451723) (lf 864785690750451723)))) (node (node (node (lf 614411) (lf 8264952076524132401176) (lf 122058139484230) (lf 614411)) (node (lf 125905692565667) (lf 8855473082258443518004) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047094281) (lf 1130493675819008012) (lf 7047094281) (lf 7047094281)) (node (lf 974899) (lf 74773770665992) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 8412490002516081475612) (lf 14161240211) (lf 14161240211)) (node (lf 97318390292621) (lf 8043699252721969889338) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916691) (lf 1130525562596212762) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 720657309608706068) (lf 3219847) (lf 3219847))) (node (node (lf 119307280507017) (lf 8855473069064303984668) (lf 119307280507017) (lf 119307280507017)) (node (lf 12550824083) (lf 9150539935839179931724) (lf 12550824083) (lf 12550824083)) (node (lf 1126021967331803290) (lf 16443179078) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309887) (lf 855785094605422618) (lf 3309887) (lf 3309887))) (node (node (lf 6375596055) (lf 1026915280154820652) (lf 6375596055) (lf 6375596055)) (node (lf 35738289045536) (lf 8486529217773582450784) (lf 35738289045536) (lf 35738289045536)) (node (lf 61029808136231) (lf 675614717875765256) (lf 61029808136231) (lf 61029808136231)) (node (lf 119855827861558) (lf 1071946878650482724) (lf 119855827861558) (lf 119855827861558))))) (node (node (node (node (lf 1597573) (lf 1117012562409111563) (lf 101166479114282) (lf 1597573)) (node (lf 87046200935750735069642768) (lf 1116991671687888948) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 14161584323) (lf 15301689444) (lf 14161584323) (lf 14161584323)) (node (lf 61030076604459) (lf 6493992579054663139336) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 918828892453732493) (lf 8855301930079440338968) (lf 909831585313407038) (lf 918828892453732493)) (node (lf 1035923583015338118) (lf 954875276826345526) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535388872717) (lf 1130496974890811412) (lf 44535388872717) (lf 44535388872717)) (node (lf 9224480056518695862450) (lf 7010483400919983849484) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525703317) (lf 85769020948508) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468967) (lf 1116994970223198266) (lf 7449468967) (lf 7449468967)) (node (lf 1098997070629994644) (lf 1130500274499485732) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3260687) (lf 101165002719252) (lf 3260687) (lf 3260687))) (node (node (lf 50031738740763) (lf 918828887084285996) (lf 50031738740763) (lf 50031738740763)) (node (lf 531458844581576742) (lf 9150666036628746534988) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 53332287299617) (lf 16442327110) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309935) (lf 909828290536620064) (lf 3309935) (lf 3309935)))) (node (node (node (lf 4630683653) (lf 131948912394251) (lf 972878686393663536) (lf 4630683653)) (node (lf 8264866511433774596240) (lf 918833287144243252) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 125907840311429) (lf 1130485978969063432) (lf 125907840311429) (lf 125907840311429)) (node (lf 110620845065368920025317422) (lf 792708306576998408) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1187857) (lf 9150539907251877609496) (lf 972885278631592004) (lf 1187857)) (node (lf 101166882259080) (lf 1035947767908483126) (lf 101166882259080) (lf 101166882259080)) (node (lf 5436465223) (lf 1130491477466808342) (lf 5436465223) (lf 5436465223)) (node (lf 8121024600) (lf 855785093665898508) (lf 8121024600) (lf 8121024600))) (node (node (lf 84022336846697872777953286) (lf 8855301932278463594524) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11215908654132681342992) (lf 9150539929242110165056) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120901717) (lf 1130525563401519142) (lf 8120901717) (lf 8120901717)) (node (lf 3277083) (lf 6494019608349008805910) (lf 3277083) (lf 3277083))) (node (node (lf 981886983952621714) (lf 8265006130714777223212) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 34088820293658) (lf 125358553464916) (lf 34088820293658) (lf 34088820293658)) (node (lf 7181475939) (lf 1130534362850115672) (lf 7181475939) (lf 7181475939)) (node (lf 1116976278524854283) (lf 87966299504672) (lf 1116976278524854283) (lf 1116976278524854283)))) (node (node (node (lf 1122439) (lf 9150287705672744402968) (lf 972881985465417790) (lf 1122439)) (node (lf 12013887651) (lf 119858847760436) (lf 12013887651) (lf 12013887651)) (node (lf 5436399625) (lf 137997836746760) (lf 5436399625) (lf 5436399625)) (node (lf 62129789599792) (lf 8191237149027105013768) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 11879587985) (lf 8855473066865280729112) (lf 1071975465952673872) (lf 11879587985)) (node (lf 102266125508770) (lf 15435874358) (lf 102266125508770) (lf 102266125508770)) (node (lf 7583965261) (lf 1130534358420930582) (lf 7583965261) (lf 7583965261)) (node (lf 2007277) (lf 1071933684510949388) (lf 2007277) (lf 2007277))) (node (node (lf 48929945329673) (lf 8412724189696705167388) (lf 48929945329673) (lf 48929945329673)) (node (lf 132504104607889) (lf 8855473088855513284672) (lf 132504104607889) (lf 132504104607889)) (node (lf 1117015867454554264) (lf 1130534359763107882) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3162411) (lf 82470352060438) (lf 3162411) (lf 3162411))) (node (node (lf 87971467575436) (lf 8265123224305089069100) (lf 87971467575436) (lf 87971467575436)) (node (lf 106115691405487) (lf 9150612001129799385178) (lf 106115691405487) (lf 106115691405487)) (node (lf 130307497435301) (lf 5903624711100845686792) (lf 130307497435301) (lf 130307497435301)) (node (lf 11543085067) (lf 972878685588357156) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 42334217805837) (lf 8855247886883911794712) (lf 118759604551760) (lf 42334217805837)) (node (lf 15369347237) (lf 12080463924) (lf 15369347237) (lf 15369347237)) (node (lf 58829174300739) (lf 1103478675124649996) (lf 58829174300739) (lf 58829174300739)) (node (lf 64877763379250) (lf 6124985642184786214924) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 46732801122323) (lf 94568469331996) (lf 46732801122323) (lf 46732801122323)) (node (lf 130304007577741) (lf 954865382698156090) (lf 130304007577741) (lf 130304007577741)) (node (lf 14698569923) (lf 1130494776672829472) (lf 14698569923) (lf 14698569923)) (node (lf 3285391) (lf 6272631656766815633428) (lf 3285391) (lf 3285391))) (node (node (lf 119307817394325) (lf 10469851164) (lf 119307817394325) (lf 119307817394325)) (node (lf 3557179412) (lf 8412724216084984234060) (lf 3557179412) (lf 3557179412)) (node (lf 53332690034719) (lf 16845832272) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260743) (lf 882790194058133530) (lf 3260743) (lf 3260743))) (node (node (lf 12819112095) (lf 8855473077860397006892) (lf 12819112095) (lf 12819112095)) (node (lf 141300197744825) (lf 125359358771296) (lf 141300197744825) (lf 141300197744825)) (node (lf 1108016365720846502) (lf 7010456377123196321800) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1116998269764829248) (lf 101166210678822) (lf 1116998269764829248) (lf 1116998269764829248))))) (node (node (node (node (lf 1335443) (lf 1080987064931844192) (lf 8781505956480817807402) (lf 1335443)) (node (lf 106113677910173) (lf 9150422829054728552500) (lf 106113677910173) (lf 106113677910173)) (node (lf 1017928978064244931) (lf 1080990361923174502) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 58830449360938) (lf 738665112659066888) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 81605370723245044590002182) (lf 8265060162915189489688) (lf 8781623061066245931070) (lf 81605370723245044590002182)) (node (lf 12416589991) (lf 112157300195382) (lf 12416589991) (lf 12416589991)) (node (lf 43985633050636) (lf 138001058529300) (lf 43985633050636) (lf 43985633050636)) (node (lf 2007221) (lf 7453223273088327909388) (lf 2007221) (lf 2007221))) (node (node (lf 99516339626117) (lf 7527109337371195686940) (lf 99516339626117) (lf 99516339626117)) (node (lf 12819243183) (lf 7822338327135587500096) (lf 12819243183) (lf 12819243183)) (node (lf 16577667223) (lf 1130525563267301412) (lf 16577667223) (lf 16577667223)) (node (lf 3195157) (lf 81369229738004) (lf 3195157) (lf 3195157))) (node (node (lf 102815008792731) (lf 1026915279751790636) (lf 102815008792731) (lf 102815008792731)) (node (lf 12416622745) (lf 9150566961834990714964) (lf 12416622745) (lf 12416622745)) (node (lf 53332220182560) (lf 16845176902) (lf 53332220182560) (lf 53332220182560)) (node (lf 3219847) (lf 101165808025632) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 16107044875) (lf 882802289357127728) (lf 13221568645)) (node (lf 8265006124671490523280) (lf 8265096207105371308084) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 1026932878448541828) (lf 1130493675550572552) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131957436235982) (lf 101164197134344) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 5435957261) (lf 9150566928849641881624) (lf 999910174259494982) (lf 5435957261)) (node (lf 58827831877675) (lf 1035951066443415606) (lf 58827831877675) (lf 58827831877675)) (node (lf 6375989323) (lf 1130500273559961622) (lf 6375989323) (lf 6375989323)) (node (lf 141303956054201) (lf 7231979437793722482700) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 10268893331) (lf 8412634117704157593628) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849709) (lf 119859653066816) (lf 132503030849709) (lf 132503030849709)) (node (lf 6510288921) (lf 1103478677137915946) (lf 6510288921) (lf 6510288921)) (node (lf 3211553) (lf 101165136936982) (lf 3211553) (lf 3211553))) (node (node (lf 15944730714125) (lf 105564659515436) (lf 15944730714125) (lf 15944730714125)) (node (lf 105015911211163) (lf 126458065109076) (lf 105015911211163) (lf 105015911211163)) (node (lf 15369789635) (lf 138004682096744) (lf 15369789635) (lf 15369789635)) (node (lf 864776894657298439) (lf 972865486348484640) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 9739988966106397196292) (lf 8264916047727113371672) (lf 107764488126532) (lf 9739988966106397196292)) (node (lf 55528357404707) (lf 9150593965840568942644) (lf 55528357404707) (lf 55528357404707)) (node (lf 5973352517) (lf 137997836943368) (lf 5973352517) (lf 5973352517)) (node (lf 140753663541484) (lf 74772159971336) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1812127763) (lf 10201415704) (lf 1812127763) (lf 1812127763)) (node (lf 26941055131661) (lf 1117024657037197366) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461298487312) (lf 1130496975293464602) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 17249018049) (lf 675621314945531924) (lf 17249018049) (lf 17249018049))) (node (node (lf 88520954929301) (lf 9150593952646429409308) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857203) (lf 12885770304) (lf 3959857203) (lf 3959857203)) (node (lf 51683154083914) (lf 1130514568956166192) (lf 51683154083914) (lf 51683154083914)) (node (lf 3309867) (lf 7231844337501482516506) (lf 3309867) (lf 3309867))) (node (node (lf 2214846491) (lf 119858310889516) (lf 2214846491) (lf 2214846491)) (node (lf 105565935583390) (lf 9150621008329054142554) (lf 105565935583390) (lf 105565935583390)) (node (lf 9003074083391570215076) (lf 7969660047360073564168) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 1026919677798285323) (lf 882795691616272420) (lf 1026919677798285323) (lf 1026919677798285323)))) (node (node (node (lf 86321394720901) (lf 1026904284635512856) (lf 999917876880851032) (lf 86321394720901)) (node (lf 99517413499013) (lf 864793387331960886) (lf 99517413499013) (lf 99517413499013)) (node (lf 99740291179273090748661770) (lf 137998105100300) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 666609716033650700) (lf 2007251) (lf 2007251))) (node (node (lf 29139004465157) (lf 8264952078723155656732) (lf 29139004465157) (lf 29139004465157)) (node (lf 1062946280693907596) (lf 981886980462428218) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 48384216547396) (lf 1130507970812559392) (lf 48384216547396) (lf 48384216547396)) (node (lf 3211529) (lf 738671709728833556) (lf 3211529) (lf 3211529))) (node (node (lf 101715631349897) (lf 810742494550982700) (lf 101715631349897) (lf 101715631349897)) (node (lf 99517816152213) (lf 9150593979034708475980) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321435) (lf 16443179112) (lf 15101321435) (lf 15101321435)) (node (lf 3260747) (lf 84669375234074) (lf 3260747) (lf 3260747))) (node (node (lf 14966579355) (lf 11543593004) (lf 14966579355) (lf 14966579355)) (node (lf 106115288670369) (lf 1080987063388291168) (lf 106115288670369) (lf 106115288670369)) (node (lf 1108016365720846502) (lf 693629116385280008) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 1080976069815566412) (lf 882796791798988838) (lf 1080976069815566412) (lf 1080976069815566412)))))))
set_option maxRecDepth 524288 in
private def p39660 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a2c34185f5052d276e0fb81fd040208140ee8d4119be32f46a88cf9061a01ac02884c7018e027c38886eb0ec60c3436683dd07ce0cec3268d548e6f1e5439b4009803e470401180150da20ca465982fd0e621b3c36686cb07ba461c1f283e7012a024405881dd040a08040fb84910372123c20782a30cc200248cd8cbf197232d46658cd105ba185c2ad89daa33701448cd861713fe185c26086cb235e0b7466d8d1f1a46156c3268be2a35f33ec6708c45029a03048e54009801232f28cdc31300da357c68e8d031b4a0b7406384c7232d002667c8d4119be35446a580c7061a01ac06f84c70ab60022659c6cd23a11cc636886cd19661cc48cd8329235e0bf48e8c25105b1473e36691cea3371cc465986d10d9a47840ee919b1a1a474417e91e3864a0f928f0d1e11ad646be36691af07b947863988d3d19660b6c36886cd065e0bf419282d9003e4704679806b23c246d40638d0d239a36028f0c6cd064a0b6400d91870966462c05a82051b7546d618480530d9a477c8cb4731a36a07743988cb305e2355c03682f51ad60c1c1028dbb2316080466b805103ee3434063809f0e221bac3b182db066e1b348efc3e707b946d636691b523bb0ca41f251b59b0246d48d08d0ca36b1cc465982f51ad60bc46ab8d3d00a60c1c03682db0d9a466c1ee83e72369476e0f38136a3b307348d151c78f3a1d32398cc8b196647548e88d0d017601a436887311aae0c048ec8205040207f46dd8cd719e6471c0a691daa38f01448c5919b238e027c18782991a79476665991d5063e1b348ec51db854e31828ecd1af07c1475e3cf87328e63322c65991d523a2343405d919b063e01a416d86cd0d960bb416c8d25003e008c01891c119e606f403c87070dd61cc48eb83e101620814100848f1b76335c6d580df0ab6066a8ebccb3235e475636886cd05fe0c0c192877ea3a70c0c3bfc24b05b11bde04f87330f3e1c4a004c19b0e661cdc37786f70e261dfc04f800908f947460fb86cd07f30c7c1fc83e0996732cc6c051cb80a201b436691c7013e0aec15e8b18a38f037c02891c6a3471b3436581b2996746946ab86cd1966015c05480ab18c20f848e683f31a1a472c6b54cb38d9a32cc8e691a31ad6473e1f983dca39b1b340fb83f507c1468e8d28d5723460b746928cb31a1a0aa463091cb809e031c8cd830700da46cc102820103fa36ec66b8cf32316053406f91c9813e471e38a91c58de61ca409c51c183fa0f7a659d1a3234a355c03686cd014a02bc1828329063e34f46b582dd05be34946458043012206e41ee83e707ea343465982a918c132ce8e0814502a605346598cd7238703840a151c1818e466c02982150e7a1d0c37586f70e221da404f833b09a636ca8dfc28b237b1cac3ca8752a37704dc02f87250f3a1bf28dcc215020a1cfc8dbc79f0e3d468e8d291a31aad46be1f98d80a34701b48d483e7235e468c36683e5060a0ca418f8d3d1ad6014c8dad18f1b6546ce36683e4a36316dc30c51af8d1a1a0c10282010a5946b60648214a3571d5404f86fb0e3146a636683dca34f1b343659198a34b1b3419282d4a347466c6868d8123431b348cfc3f507b9466e0ee86cd0d96077c0f0919aa33b091c145519b99ae33cc8ccc0e9036d465e19b9195813e464e3b191918f3a1c428c7c0cb066e1d8c3758711013e12dc6d0518d808202428c5c4c31b41462636680a901560f928c3c6cd230b028c05283e4a30709ec8a143df8d9a1b2c0db43dd87be02bc1ee51818d9a0cb432380b107c145fe29e82558c261ac2129c25304aa1a5a8bec351081d45ee04284b0a2f31a8c30586b0a2ef0cbc1f551758d321b6c36151738d321b6c3605171849e00928b5c69909d2151c8b5516f89c615828b4c11522d145b610883eca2d7048c28951698d320d9c1d18384a2cf1a742748549022e144a8b2c20f07d9458e34e8367023a0e128b0c3f30ccd457e34c86c0a2bb08bc2d843578d9a0f141e3836d05a50d161ab83450169171e00f80210b8d456e042822d03ad456612c9157864e0b4a8aac22b010a075a8a9c32505a1454619182d2a29f189c21984a8a29b1a6c288514b8026008421e5149849a092c1e45147878a0f241259145864a0b4a8a1c69f07360e0a8a0c15f227f0384093513da27a3ee422a8fbea27b11ac22c8fb6a27744ec73584551cc11b2636e86c8a27744c473784591cbd44e619c874d226f1e743b143c98d9a0f2289ac0a3014e1632899c0a7016208da898c46b08a63992897c05701a605cc033512d8f2a1caa895c367070544a60568024849f09341278696a24f132424751258d561b02891c0d303ea059c11a51218cbe19a4190911f899a02d288ec6df0d91446e35486c689bf12d426f511981a607d40b38236a22f034c02b91158302019a11fc0e1025108e611f80a30471444e34c86c8a2231b3458c510f81ae0d62886c3210c8914ae29586870a49442e629855b18b5442634f827b0bc1441e37286d8a20b13cc27a86950cfe0e0c881c28504e20092880c6a50a821ad287fc67f0db143f623a855ea1f70c9c16a50f984a20b4287bc68d0cfe43d631586d8a1e711d42b150f181ce03bc0ea50ef81de06c2876c6a50d6943ae27684ef004943a635a90e78cde0dd2872c3330cb1438e1b183cf076943861288323052d437e26b84db16fd) (ReplayFast.packedGroup 6 0x1bc377830d17ba46948ea91a119f2078404f87150de61d4490d8c430552355468985e704860a3290dc05303c2027c38a86f30ea21c4437586fd029a017c0028d550bce0a328d0d1a117c5478604f87150de61ca409e51d5a34a02dc06380c3017a33e46218c7500ae05fc90d4bdda4222f8c8cf80530e6213040378b8b0dde0c3436882db23aa2f7417e82a91aaa310c32680c3232a07740f091e123b233e25eed1d505b648448cf8731098201bc37780090da21b3c36686cb0d161a0c19282d92486007c8e09249236a031c66c86610bee342c32685e717ba489c60f8475011e2e32924c1e103ce3362908d19f0e6213040378b8b0dde00243669211197a0c9416a82d924860b6c00f8cb72382031c65a81df2369484630b8cd4a3db47b419c4cd58da21b3c34586830cc217dc66a91fd8c9a179c60f4be39716330c8f29243016607dc36683dd17c6079c0f786cb19c648446be4be39716479492183250d9a0f741f381f70e6213043778d4323fa31ec8ec8ce30e62479492183251a86185c8cf84c100de1bbc18686d10d9e19946bb80cb0c9e2f8a637c2dd18dd44be01d912ea33f00248cf8d2aa48f00ac02f523d8d96079c0f78cdd1a6e484690891a2a33f0024366923d233e33da91ec73100121bbc5c58cbb00a21304037830d0d9a031c0f0809f0e221bac3b18d3b0c9a48f2921c6cd23fd48fe69885ef1b292e2e5c5923f248549163cf8708a32b465419c524380121cc4920cd2f0bca34ea91fcb8b0e6248e62f785e71b3d2f8e12380530d9a1b2c5f192390dd61d8c91ed1df067548ee0658d32a4731c443ab809f032e0b1a91bc043012148d6912922aa46701b4029824724020b143a792318f3e1d6290dc03900cd4856117840ea3c7014c9004b8b8402469c39886ef00121b44367868b0d0617fc8f18b8b066a19849074335861a1b2c3279229066a0afc5ed806d241a34cc6cc8ceb2402131490d8750a41f1b349038c1e9717478c004920d0d061a2c2ff8201234e1cc4377830d0da21b3c5c58cdd24021d3437587630cca33ac065864f241d2e2e36891e3057248cc17e825d04ee48c400486830d1617fc39886ef0d9e19945c5923513b61b2c913808f091602cc90a523580da1b343658da3243e34c4065864f236a2f740cb8b1097171b343658617161e2f6c60f8c0b032a19342e9896d084e023c5c551399a62314c90080c3227148ce00486830d1617fc4fc5231a462029490a5231a3aa478c00486830d1617fc10091a70dde1cc436886cf0cca27e416f8c7f18d2320c3278457244e4894619522f813e01ec909c7110f3a1c1a901c0450129478e8f192131886352422b8d4ca3c7080436691e3240548b605e82e3067148ae01c809091e323c4481826312c548a63668b12a44f1b343658bdd162206544b7522580b248840338167244705840ea5221807200ec0ec52039a9201646a6921508a6112c0528d4f1a8e05bc901521f898213146ca521b8de6065c90d521d8de6486e38a809ea427080490952198f361dd290bc3251a85485610091b2a41f1b3460f8b11057e0ce2906c05300aa34ba905c24105b14806123828ca3e735743c8c5ef1ac51bbe3778791188a03049008cfa8f23002439891f3242635646948d41048e47ec18b80530da21b3c366868b0d060aa433085f71ad20bf42f3828d0ea21bcc3c88d610c9627dc31b9207857e2c428f9c6ef03ee33ec0648d60a3cb1b3c36691f29ac7104c22446ef8e6247ec0048d29062e014c36686ef015e07740fe8ce100d6027c38a86f30ea235a42f3828d0482091c16c8d408ddf1bbc0048d290e6248349098d41236602cc6b191e5240d358e123831700a6482c8d38ce123f60c5c02987510de61c5404f920f03d633ec6b28d631ac1484e36691e2a41b1b34035806d19c235041ef8325003e0b62903d1fb062e014c366809f0e2a1bcc3a883e5064a3504123920aa40b0c9416c52018d9a48141ee51e5a41e47948ec8cfa8ddf1cc48fd80091a520c5c02986cd0d96475463c91a500d235041ee9207241a480404f83e50166483c67d86ef197e47940f791a31aca4846117858c8ddf091c18b8053234e33846ae81eb0bde359414686ef1ac1483e0ef81e119c2469c65f520d848e0c5c02987150de61d44905c28d2413179c6b452078d9a0f7463c80bb19f648161fa8d58a40700fc033520180d207740fb809f017633ea8fdc4c51ab91bbe029806909760c5c3a886f30e2a02fc04f81dd0e9e1bbc3be8d630992357c6ae8617092a104c23f4d638d9616342d18d6308a63572004c6cd065200240ee83e493b7193c3268db080131cc44ed800906521b348fd91ff83ee0f928fdc6cf0d9a47cc189806d06521b3414d82a307ba0f941f38205040247ec8ff91fd18d6319c637919b186547fe67d8d17188a466c65f51fd80da0b7c05e91eaa3f7131c2628d9a93b700248ea91a506521cc436689db07c947e602f8003026d47de03c833723eb1c248f6c79f0ec90026004829b0d9e1b348f681f723e7103c1ee51f18f361ca28f7c7290f361c528f6c32923651bee37d876aa3d70c348cb805123d3015466451e780d601b466f51e599c2079c65f51e199be079c65e51cba39634628e8c1d12319472e16e8d42a35f1e74392519b80a200b4060814d2323017c04f91910df90026194800900b6)) (q (ReplayFast.packedGroup 6 0x2d5436683dd07e6338a5aad11116aa48745adcadd079e2d7a5aad211065e36341f5868b0cf60a9436885db244e0a7c34189bb169e0d2c5ad86010bf62d52913c347074e0d4c4fd89ef0c1a27f2908d211243b0d1c4ff521196be44446b683cf15b90aee15d9110a34308bc2064d239b0e13046c743b18d9a0ec2646c24b05ad1c7e0fe83e487630b5c16a801f015e0f7a15dc2bb07620eec1b18adc87632b741d883cd05b619ec34586cf0da20f3c41c8b5f0e3e338c14d82a507360e9466e8ce1081a29dc46f839305be32d463481f50286033c02191d1003e0254646828701fa17642198bc48e3f19ec347868b0da2336c8a18a7704c6176c60b43b187620f3433d868f0d161b3c3688add079e2d7c38f914314ee46841d38c2f242207cc2068353185a176c60b82630c1a348a908c3a511be1a3c8a18a77234e19ec365868b0da21b340db80e32422176c60b8263192633d2908c2b907fe47645888c7905c2345a8d0c6cf081607cc8ec8c7b05c2346238fc6cb0cf61a3c34186cf0d9a0974392840b03e61b0c0db81b3185e038c113822f070a237c601871f14ed1c9612e91a08e3f150487443658c061aca15dc3b707720d941b1835f05761c7c39286ef1872338c15582a919c20b7466d472585b6339462591a7198a484463e80cd2456486c0e68ca319fe051c8d38cc5019a48ac0e68cff03c2486c6518051026e1c94395879d0f2a1c743a99227233a00d4696829d1a35484617082df1a360a9c6ad471f8d961b349088ce5234e331490e8cff03e606dc8ec80e318fa328c05c81490e3d48768d38cc50182053438f51a783f6469a38fd21d009e0b6c02f86fd0dfe1e743cf874d0e3e4674696922718fa0b8416f8d1b0532356a913c6cb0d9a486c6518105037206cc0da80a30026024290dc6cb0d9a486a90ec6cb0d9a00a40158c7d1946486e07181cf03694846027806d0d9a0024377921107c20774100820503ee32d46778cd90182053409b872b0f2a1c5c04f9217898612e46cc521199c60e6c50946ef80121b340fe92110dde0f82004c32d063e0022377c1fd0d9a1bbc1a083e48ddf07f4377832d236548460fe86cd065e0024907c32d07c9474606791d0a3ff1c7c3cf86fea3fb0d7c1db51eb99be185c674510ba21630e28f2c6cf0da213348c651e18bf6191a8eac4cd0b1946d68ff840ea3530cbc36786d100120cb48d980b1231b19a43215189819a48aa88ac0e323813556051918c98cb355488a8c65037631a288ac1c1037a32326aacc8f19b206fc6354c939926051c65c4d4780b208040a14ccf81a608d2637c79d0ead2c465888c6f18e9331e1f3833a97bb1e6c3a84b8b818602f46194b1185c60b7c68947018e821bce3cd87008dd7014c923433580a24782004c6cd07ba1bcc0048bdd1a621cc43778b8b0dd646a4693806d1a5e1314341868b0bfe48ec65d83350da21b3c36683e707ea33dc0f091eb0cc234ec15f864d0bca2c42375cd2f098a32ec028923b061a1b348f283dd03ee490c1f380b3064a48f4693806d013e1c4469986eb0c9e1d8c19d46f397161cc437786cb1a8e46248f29187248602cc1928d55091e005c010841523821bcc6648cc708a2113461b9115199d1bce8f38053061a350c6b88ce3048e13142f781e7051a1d4437987151aee44e6065809e9aab351c5ee8d729a8f014c19a8bdd17161cc4377830d00121b44367868b0d06486c6a382a90cc217dc6aa8ccb18a636a432685e711ae053468191cd064a352c90791389aab097436692391aaa27e413989db162229bc8d2c35f06e9355691c91a9184e193491482bf1aa9351e19a8bdd0dde002439886d10d9e1a2c34186610bee351c68e8d23235219342f382fd1a26483c4fc4d478d1619ec36885db056246948d482fd1a8e19343188d5505ba27e26a3ca0305ba0b8c6a48c751aaa17bc0668039181a02542e584a31a8d46a636686cb235146961218053061a1b4491f8da9234a0a344fc864d0e9a0bf437583250ec6490c19c80c71a05469616d82dd234a352a66ac41509610cd6366833507b90e46058848e866b2f745c586cd0d960cd41c88ccb235232f21c8c33517ba2e2c37780090e621b34365839119aa349c8d4c32505b2008c247919f81620f9266ad19f242e33528cfc6cb00a20c341fa8cd501660c942478d4919f2008420884c50bde031c0f091c108921dd48f3921c99ab1b34346868319130f94102852c87231b346a58d31064a0b5416c924305b6007c68191c1018e078467483e500d608148da84c71b490cd65ee83911ae600241c891e5248602cc39886ef0d96123c01091c11a561a0c34585ff0da21b3c332830d1ae217bc60f833524650e460368b8b0dde002439886d10d9e1a2c34183f50cc217dc6448cd523fa47540f080c7072213146cf4c899a76193469785e5183d2f8e06380c318792f7637780090e62467c5f18bdd0c2e322406391a907ea4752644c73117ba185c9088be3233e130403786ef061a00241c881dd03c2079c91382df23aa0fd436886cf0d161a0c33085f716be0ccc60f85e7191247646785227848e1b3416287570dd61d8c8ef8336a4371b341d283dca3ab1b44367868b0d0619842fb91fd1a150e46029830d0d9a46d404f82dd0e2a1bcc3a8919d07220f748d0c39b06ea29da5eed21117c6467c02987310982) (q (ReplayFast.packedGroup 6 0x35346a88cf90ab615ea391c7950e454bf6266918ca5f7123c264852ca5ef4bdc66b52f99abe350430b8d6aa51b168c294527da4fa4a346a052f78c2e32f2979d2f319954bd66ab85ef1a4d4bce1c98ad6a5e30c546934cd183da07c466891a719dd2f6e6968d8f0d961a2c34185ff1b0a17bc5ed528587d22b9293cd27925094bbe1f49284a3f747ec6b552ed8c9a2faa975c64f25d31b2c5f552e7899a36b2972c1e903d6362a971c30f23394b862f78be0a5bf17fc5f052dd8f3e1df296dc31b01694b6636682d525af0d3c05a52d5808a024a969cd270bda31c2968c5e91b194b3e63e85ed1a894b3618f83e4a31b1b3c368918ca5971b2c24752c98c9e4652963c393258b185c54352b19b4636cc30b92b0a587355c2f68c8aa5631a2c34186cd256234ca95bc1e900d64ada960c04301314636195918ca57f13346d9470587261c1295ed2bd1b2a12d46cc52bd897a12dc6d152bb86160c5469452b9899a478634586830642478295bc0df07260cd295ac5ef23554ace2f28b0ea56317fc930c5ef161d17b618d9260871b0e343268db88bd71e6c3ba8790871b0c6404f87150f361d44366919505b60b5c12091ab051617b42f5838ca55f19446df4d8f8e62363a956c3ff1ae54aae6d5868b0d061b342ff923f16251bce379875a93570b7c4d552a981a219a2953c6cd064e0b6401186cb0996123a952c32705b14a8e36586cd16070ecc581471b8e36027a950c3b30d9a0e5294fccd10ab6332a94ec4b51b6536c63cd86f09b3f36c46cf846f1b314a6e05880a30d961b440488097002e011424784a88af716542bd52998a1e05942ab5297808a024294ac04f029a04e2949c415091d47ae15d91eb19e536c622e84571b610e5630b8b18871f0e541c786768c6718cc5af521fa43e368425e8daaa5231c4404f49ab87d20ecc4d5528f8da219a2946d27d06163512945d1e719be091c8d55287815e1b341208247250d464e04f83e923260cea18bd28b062e0c64696528b9a7a0c546c7438d871a19da8d5d1ab05194a262628d00a50f0b6467c41338ae604ca93cc6cb0d9a49e41e78b02a50b1b2c59f4133826647e2940c04f25014a0e1d983d2a38b06e410a91c50e814a06016805ea4ff355c92c8d24a4fb0c441838d5aa4f731ac90d8c8ea4170fa419d51f98d061a3429651bb815e1b348ce828b241633e2382c04f0e0a1e2c3aa828b001600148dd4705809e1c1439691f8a317131c8c552798d962aea93bc7950ed949d68d381f3196e07f466283e903fe334493a81dd0d9a465c16d83b1197a0afc575527589863322939c4bf013d49c66ad8393197d49be366831f0e3d49b68f88734a4d71e2c3af52698642191a933d26719e549661259258a4cf0ecc6ab526584960bfa931c0e11a8d1de63b88778a4c31b3417782d4a427484c04f525f8e26027a92ec3210cbd496e6a083b31ab5496636682ed05ad495e3808214a4ab1a2c34185faa4a71bcc385525181be04da927c3b305852f4e5e984751705493603682c2996b32d404f524b83e6076a924c31b05b1491e3669210a48747c43a0523d8a5e16b291bc75f0f161c3a17ac0d105ea48da913c2310b614846128832305b1214e42980f901fa2532429c8b30202214a8f6c78b0df146a6009803903b606d265ac7950e2d32ce31785fe96ab138c29d85008eaf1c6404f472599ca469c662430586be0dda15dc6cb0d9a0aec5aa91a9196a469c3928d5b198a01443ab8cff018e078418280af016207fc6c591ed1a8a0b6465980231a5a123c1848d8700de12fc8ca86490c8648f28f6c0c700da0c1c8f68d8f0c8619248ca84c31b0947b62639210860b469c3928cc50eae33fc0f080511ab61b2c36681b70366007c01080e303b60c146a291ed244e363c90884b30982123c6c35211860e01b40639210a44f1a0c3469227099a14b2913c6cf0da246328f6cd5b1a8a0c1c03680c70d9602cc2478d87244e0cac6969233048e178c162863f0eb219248f652279ab63514183806d018e489c6c74305a34e33140f080c700a21b2c36683b105b2023c0598305064e122c6c78d8700de489e2609211a44e46523abc7251ab61b2c36681f3036e06cc8ec801f01c606e463e8ca300d202f401780790e121c1c3cf879d0eca1d5c90882d9060a0c9c19c923d9b1e489e3278d88a42331f40348d5b1a8a0c1c1628247048a34b468d829b1ad91c9636786d116b627fc5738409081a0e6c0f991d90606444453b835f0e4932d68d48ce5196a2d6e1f38b5b222132d615d91a919ca27fc5aa8ce106161b3c3688ae7081232d466f91e7244e0bf466e82a9048e30e416280c3226f1d5c89b8336996b1b3c5aa91a919ca2b9c204839b196a0ae4193921114ee48761af83ba95cf1b34573521199e6338436786d10d9a33ac3328b158c9e2c5265ad1a919ca2d5415d86cf247a337490e9211196a103291eccb3244f1b444ff82fd0536338a908cb5523521b3c90e83e708120e9c1d29210996b07d465a839315b948465aa8ce12352339418582bb244e48443a6879d0ec60cdc0658ceaa44f2d5467091a919ca0c2c15d86d10d9a0e4c4ff8839185e32d40a1801f05b2337c17e923304ee33c43018c16a43b44448d48b5b19c9484602986cd233a0a2c9058cde95cf2d6c57351a996aa1bbc8d48ce096ab0aec5aa86ef0576) (ReplayFast.packedGroup 6 0x14c9454a83843a019a486c0b1015e2434321491f817e46aa486c34b25351dce36886cd095a075c48683b30ee62a0c1c98d3319ee247c6384a838d9a32dc666891f18cd24366a68cf91a4e31d465e8495037a0e4c4864a818d9a321c6838dad123f06f424a891e92831b3c2d78d9f0d961b348858c5b18ae30f42ca8afc8ee71b2c3668a87150611d4540457b8af6367c581457b8d0601cc05891e10d1617fc2bd8d311b5648fc97980b123c236ac91f86830d1617fc36581f525562f841d981951a9625c42f681d68af701cc05891e1062e1a0c34585ff243e483403581dd015e1b344a08b0f03f231942bd82b924b217b416a82d903ae0b6c1208773150a34bc65d8cf725a6343c20980df037a00c405d800f17b601e2542c393199232dc63385ef017646aa3b9c773248248e43b9c6cb0d9a2a1455b8195122915ee341868b0bfe1b342bd87731a5e349c69d83b30c2e4aca632c6830d1617fc36586cd1a7a335c6d083931b7e17a45428ab724ce06542f681d712292c3e8fc894180e602c48f086cf03ea080c58782ab08164c1493c4773872649841d98cbc8af71b346ca839587664b12039c0731b3e4b42039c073057215ec96792591a3600c46968053072a348c6c78d8700d61b3418d82d90482361420985ef1282331406f800f0dda1e7c3b98d62928334b41ca8d8f1b0a17bc341868b0bfe367c625807305724b3c6c386cd06360b6400f801b0bda1b440a184ad1b1205840b3849503b231944a0493d8c961d762f38c268af707a40358395062e01cc2f6921f0eba15ec6988ccb1b46320405f92b68af71b442f684ad24b20c6c36682d505b60b6403581e90af61a0c34585ff241a090415c893d1a6a35141558d2a9a8b1b442568393199a319c66484950bde2e3a69ac5ed057234d46cc92d31a8a34ca69ac6cb1a6a2ada6ccc5ef1b3231fc6a2c495154934d65698475153924f60358cd71b664b0c93f8da101be35122bdd21f241a15ea3aec683072a1a2c2ff921f241a1b34039831b05b2007c00d82d505b617b492c82b90da21d74256857b01aa0aac05a814302c205bc0b3858503b231946c08d9b25a634d46998cf70b2e24f424a8d729b3735c467e8d771af617bc2cb89588ebb0e54366807306360b643ae8b0f8d061a2c2ff8d9f0d9631046308c5122164b821cac6cd00e60c6c16c8d9f0d061a3458784cd072a366c61c439580e62c3c26686cd06360b646cf86830d1a0e546258d9b8eba14b2587c6cd06360b6400d92d90c850e56035839500e60c6c36682d505b60b642f69259241a4ae495e857b0eba2c3c6988ccb1b46320418a839301be347e05f8334961f4ae4906806b0bda1b3418d82d904820b5416d9259161e037c68f855b068e49e268fcdad1b36347c6438d45882600c424a80bf00fa003c5edcdb10e152c3e36884ad0d964a7c6668c670fdb12545ba457b9b3e15ec629475d803e006c341868d028605bc291457b9b3e310462b8c3f18660c540188495017e065e909807c80e71a2c34186cd00e60e548f581e91b0e34b46a28d8f0c2e17fc6c28bdb0bde065c5874395872a339495c8cd0872b4ae49724073a3ce367c1ca857b23d6489458186cd076601cc6988ccb07262a2a039d201076648a406a8073255a0e4c1558cc280e70ecc36586cd0fda2a0c543847925ee185c23d80df1a7a091c95b813d0e561ca43ca879b0dea1d7439a800f05860664013807305b606e40488c8a96072c0c62552618d9a0e4c6648cd725ee4982956d2a11a7948a66cf86cd188230dc9638c60a44b15ec8f583952402367c6218d451a4e32f402980df072604f439587950ea60a9c689cd1304860a2a6cac68b0d0635242ff92f515ad15ee1ca857a96070aac6b6457b8d061a3495c852c872b4bc42bd839523d51df61a080b4872b1a0c34585ff0efa035436683951606361a1cac6830d1617fc1d983951a6236546d585ef245136de1a180b4872b0ecc341868b0bfe1b341ca851d1b6e185c5879239248136de6d08db708b236fa1cac3b30d9a0e549518dbaa2471b341d983951b012c0e6968d851b1e17bc30b8bdb161e0654912896c8f0f4ac46cc477d9b3e1a2c34186cd1882312c6298c610766185c2ff926118a115ee02c83210af6035c05a857b01ae0c846cf868b0d061df461c92e70f0d1df6266857b01ae367c581877d18b61e1c1ff8d7c9607035c6cf8c53255a1e1e91291228efb4834259857b01ae0c84978920123ce1a2c341855b0efa1e7c3898787013e2c0c0b385790b1e08f4973c35318fb17ec3204b038ab612cc6cf8c5709ba15e23bec55b099a12cc06b86cf0efa2c0c0b392a31b123614209847d0922125463e8039012a445c1a385a904792c0e2ad8d9f0d961b345818c4a8af70c8402c92011b3e4b9c61c8ceb19b20354064857b01694b9e97391e0a60f035405a52e7a5e24804266857b260e4c249518d0701924b9a984cda30192340a983cd89019233fa951c55b25454bfe6cf8c3d0192315a978cd9f18860aac6a15201a4020c441878d2ca4034bc46a2457ba41a133425991e71b3e027c2bd92ff24024b4661c82ab19c54806259920d013e1c543cd8751099a4c1c6968d8525a24802983cd9f24f2442c1558d73260b156c6be53039a6e4c062ad9278a5ff0c841a99255a4aa19022bdc7170f2a1e242598d4b19be)))) (q (q (ReplayFast.packedGroup 6 0x1c5c3ca876d0436185c95b8d26843707a469e8d5707264a0a0cec6cf00e610340ce838d0ee508663678073081a0b0c95d81e900d6367c365821918a634c46af8dab1a06014c1f480c7125e0b1c6d2857b0e66163410d87430f2a1c5c3b4809f0c66482a399c4b30f2115ee6818c8103ae15ea163cd9f18a6015c68181e900d61b2c366918b013e2cfc5758711032a1e7449d873d2442075c10a80cd0f0d08663678073081a0b0c95d81e900d61b2c163875f071a08643998cf71a1a33f43ba858d1b3e30f40668039123e015c341868d124214a23bac05325121b3405982d51a0a0b6c06592c88e674aec1f487751a7a1b3c36886650e6634ca3bac0c707d207a403586cb00a61efc260809f0e221e7439e87750f22086c2c6479180a61b3405982d505b6465a3bac1e900d6031c02984c1013e1c543cd87751b3e1e4462847bf80a6031c1f481e900d6367c3658c610bd6163410d87430f2a1c5c94e809e8437163c066803900ae086c3c3c14500cd17ae02986cd01664afc16a82db231d086695d81e900d61b2c0eb8759016616342c7821919ee34349448c6b00a602f404f87150f361dd43c88d00843307a403583e9018e17ac63881bd0f7e08622f5c1e900d6014c10c81bd1916130404f87150bd631fa10cc6cb04310e363678073081a0b0c3c3838d26051e1e36786cb0da23434683855b0cc24bb4685438d8d9e103436583e90f0e2cfc06386cf081a4c042ae84c100a607a4035838c8f0f36ec2ad92ee8ebf1b3c20692bb03d201ac6cf86cb188a34a467d91fb1ad64c046b2875f007203343c3858d123e16c24d9c05305191e1e0298cfb0d9a02cc16c8d611aba090406492b48ebf014c0f4806b18f202ec04f87150f361dd48f947598da21b348e982d4858f1b3c039840d05864aec0f4806b0da22434332920d0ebe0ecc3c38b230e261e7c3ac82c7048e4ab2163c6cd058e185c68683e9255e2ba23afcd5719f235341f487338c9e2d8a2bdc1bd1275067603986cf081a15ec3af8733257606749518d36921b4be492d9110858701cc16183270d161a0c36786d10cd231f2161c2c3016202bc32186cf00e64a3a2bdc6cf00e6103448642c380e64aec0f4806b0af634c46a58053048e0ecc49782c31b3e314c01c89ab135b05fc6b949ab81a624d602b8066899f032c25c809e8587352c6af86d10d9a0bfc64082df017a0b0c3ac879f0e26027c6d184ad099e26b2497cd4b0766357c36786cd081a340c1f48aea923f015c48f492182da019a10cc219126a24bc3a1847919691fb638b809e8ee74c046b2475f8da21b3417f81d70ebe0ecc3b987ed0ab6341c4d58c868fdb1b2c3668ae5135e0fa416f8c6a8ee71b2c3668cfb18f235940de855b12411d7e3658d4118ea33e46a881bd07d2156c49747339b3e1b2c3668c43188a30f488583b3250915ee03986cb0da215ec3998d2707661d7c3b984cd0b1a1fb458782fd055234aa3f6cd291a4e34cc36886cd05fe12b4638849505be26b23b9ca851a6d1d7e3998d27076601cc694857b00ae1b2c36786cd081a1dcc67b80cd00720fa4572855b150234da399c0730af64aec0f4806b0d961b440298a830e6613342c685a313661fb41d98247161e0b6c17e8afd05860aa43af878b0e3235dc591c4b522712c3e01c80d300ae48ac114806695fb1b4417e82a91ab126ce26686cb0b1a168c95d86d10d9a0bfc25687ed07662bf46b08c8305be26cc4d7847513592bf657e8c8508a631fa57ec4b50766034c02b86cd017e125495b89ad05be0b8465f8d1702ce00f403347ed9a9a353c2298d488e67014c95d81e90fda2bf41d98247150a36b425a8732950b1fb401c80d300ae2a12399c0d300d63594065809f0e261e7c399875905860b6c91591d1037232b406e819895fb00e406980571aa22a162ad8aef02fe019a3f6c6cb0da21b3417f84ad0fda0ecc57e8a851ac236b416f855b135d2bf636882ff0d961b3463c8c870ab626bc58882a915df1b3c2049278950b1b2c3668495135a2bbc16f855b1ac91fb63658c751aa235342ad87ec950701cc2bd805725761b2c367840d0ee6033401c819d150313342c685b1123f1534033419d819a014c0f4806b121a0ecc1238a810e261e7c399875905860b6c915891f037206740cc80df253d2a064a08d611a0a36b40639272928312d404f80cb019233ea48fc0cd2469243636785af0d96350467c8d511a9a0fa42ad859516751dce3678073081a1b2c36884ad03ae2434266858d0b6214743b9490d8da20bfc36586cf0d9a16bc48683b31502156c4908aef15fa2b944d78077041e31aa486c6cf0b5e350463a8cf91aa2353424a83e90b2a2c8a2bdd2bb03d201ac6cf8c4118ae310c6228053019612d41d98247013e1c4c38b879f0f2a1ccc3ac876d05860b6c16f82dd186630fc021857b23a2033c61a809101ba06e40cc457b876607a46cf86cb0d9e30f44a083e9099a163494185b10726147461b40738d9a01cc05781dd0af633946748cdd00de014c18a890d23d633cc92c85ed05aa130466d8c6905b600c448f8197017e33aa48fc49519d5243666e831500a633a403781dd016202bc366864719d6178c25a890d0bda0b646348241123d24366748ceb096a02bc05886470bc633746cf8c3903ba028c0548a85017e03246348cd900722a0c4864a85862a) (q (ReplayFast.packedGroup 6 0x1cc6cf86cb0d9a04ec0f981b7003e0cec9008b030d961b340f981b7003e0cec06b91d903260aec8d382190482137c18b86d1095a0e3226fd1a703260aec0f991d90d961b340db821923460b1c009801901ae089c033421987fe0aac10c433b8d9a492218bc6cb0d9a06dc06c801903260aec8d386d1064202d425684b3099a33441478d4b1996368c640806d1a3d0a3e14792788483090466142c79b3e312210cd2791b3e1b446208c53186e0e4c23a84ad154904ee6cf8b0300e6064c8d382bb0d9e0864155840b027617b436884ad058d04ee039821905560cec153831701aa137c0a28d73234e086c0c982bb25ee07b41208d2b02761cac3ca8753233a344a2aec683072a469c34680e307be07fc49a817b0a4d137e1ca8934899f038c012439580760e521c6c38d1ae50e5636586cd23510e3693c92f708ea2a941c98d270c2e34f219dc0730432035419082ab24aa0d2c1d886cf081601cc9008d7324f2015c8d3821b03260aec368806f08f211d46a18cc303da090455284ad243600e4695919d0eaa1e2c3c387190e5a027c09b80db191e032465442c7a4f235cc23a8cc304822a92147c475154909061c98d2a843701440298cba8433064c15d91a71b3e1b2c6208c53187a30dc029831500de078c1c9821918c2130430b8c43076249642f682db187e30cc05d8031032e11d455d421980de014c6cf86cd0642315c97f84b5013e1c543cd875104320a3c120824705b2310a10ccd9f18be17a462840739b3e01cc10c8c390546338a10cc0731b3e086c03992470da20b1c19d821905460a7417e8d73071a4bf4891438d87661b2c3668d591afa156c4d782dd1a31086619d83b3058e01cc9238d9f071a0e5410c829b189108666cf8c450d961b443668c3f05fa08621cacd9f25fa442a1c6cd9f188a314c36786d118c219941c6433b80e6491c6cf8c430546350a163c0730542367c14f8c488437312c1518d6c833b031c05d8c7880e71b3c3688073033a3384163821b19d60cec67986650c9e33cc66e868b0d0617dc3ae8cf086771b2c0fc84cd0b1a168c6768ceb08a6339a10dc2c7033a33740298ce900de01cc67292bb19a233bc10d8cf319d201bc6708d9f18720aec36786d10cca33ac97580cb099e193c23a871117321e7425687850072445c26f859119d9086e677921719ca334466e8053257633846cf8c390d9e1b4467580cb0436338c0bf82a919b619a412191ab072a178c0578640843733946688ce100a633bc26787110f3a1d8c06583e704360cea163c19d19d201cc67292bb19c21b3c2068cd919ca337415d82c7066311e497742c780de0b1c10d8cea858f031c0f180532325086e3288cf0833b067410d42c3864e191a10dcd891b0a11546c6419d80d601cc6cf81e925760b0c0ce821b03f20b1c6298d311abe36ac6d180530976032c327809f0e221e743b18331135a0e5606980570ab90cc66638d5e858f0b0c03986cf0da2067410d866503f215cc10492bb03d201ac16385eb072a0cc4577857b16b634ac6bb847500a6032c3278b230e221e743c284df0b36114c6b8457b96c6193c6bb433180e60b0c0ce821b03f20b1c6cf83310af63102198c07325760b0c0ce821b0d9e1b4433282c703f217ac2608615072a18cc33d868f0d061c5c069817f055208d411e89db0b461b0419881d107120eb2198c05303d201ac36886cd06060b5c5018241066248e48d547179b3e315c3278717019e1ccc61b839315c11cce6cf8c5703f205a4628823d0b46114c62c47179b3e315c3688c33095a12545cc463393b62d8a30ac0730586067410d81f9058e17ac48686152542350a30ac6cf0da219940fc85eb0af60e322f5cd811b3e31842bdc0d300ae05fc2aec2352442019a163c6cf0da2199495d81e900d61a2c34183e708120b1c1ca85f713b6157491d8d3306761dac3c58719241a2c8a2aed239184d0e5636786d10cca1a2c3418d291ac217dc49e8d68871b367c3668c4318ae0ecc30b8b14858f0f9c36581f91b3e31846b58d3d1b66034c15484b501963494163863319160b6c16e922b1aae08bc2f5858c84370b0c039821b1b56357c698868b0d061b3c368855c84370e3416180730c2a086c1ca8d370d161a0c36786d10cc217dc2bd43958d161a0c36786d1072918569808dba871b0b0c039868b0d061b3c368838d1a62357c6d5855d8cc217dc2ae8da8871b1b3c0398409033a0b0c34586830da20e3430a8d37072b19842fb83948c2b0e3410d868b0d061b3c36886610bee0e542bdcdb90abb19343ae43958d96156c9748be7071f18c45f0438d84360f9c95d81e900d6367c6308dbb02fe0aa48c582c7191600e46cf89ab18c10b1e69280bd05c618ca10dcd650ab635ac69486cb0d161a0c90492de84330b744d7419d858601cc95d86cf081a08640ce8d311abe340c02983e9018e0b1c6d2820319960e4c54a419d843202bc3678073081a0b0c366819d0ae6080c93c821b05aa1d641c78cf7196e0e4c54a8b5b08ea0e321c7c2db24f2157495d81e900d60e541f480c715ce11e431986150af632ec1c78a948c6734f42bdc053232d0e5693c855d0d9a34a49388a9516b643f41c6ca8b24f2065448e808f1549086e367840d25761b34486821b19ee33e46868cb707260e5210dd27903d201ac1f480c715ce11e497b8051013e) (ReplayFast.packedGroup 6 0x1efe07081428f3f079c06f81388f3b0cb41f0479b879a0fb23ccc1df037600ac1d8475580be1bf48d787548f2f47c409c47958832105c34b4791865a0f8a3c6c6fd235e04e23c5c6db22251d6e13287490eb51e261848787817a00c417187708f0b135c24c4783850e1dfe2df80248ef7109427f47538ea61dd6896813c8ee72f7414542c5860e0b123b8c06923ed065e03481968edf014c8d5476d807624d23b5c1e123351da637291608ec701b4927475f862a4ada3aec69922491d6636691468eab078494a4751861e48ca3a6c46d2261017e027805e833301ac0cc428b80a60a2a03ec06900f9066e035819a80f301a403c447f80de11fa224c055089104f6028813c8273014409c413780a204da23ec06f08f901ee034807a8e97136424c46f18f361bc23a4c79b0e911c863cd87208e8f1e7494846e98f3a1ba23a1c79d0ef51cce3b887988e631dc43c6472b8f161e5a394c78b0e951c963ca87888e331e543a146ed8f3e1bb237cc79f0e8d003e37c800e8deb1bd400746f18de2003a376c6ed001d1ba6374800e8763030402783b08e2f014c971471581be01448ed438f83be0e3a004c00923651b2634c86c88e271a6488d47118d3244722edc69b0bb50e1e34f838687131a7c1c4429780b60a5a1e2c6cd0789144e34e85128adb1b2c2b6456f8d9615ba2b8c6cb0ae115ae365856a828701640a145d98d3617622f0c69b0bc1177634d85dc8bbf1a6c2ef45178d3a145a288c69d0a21145634e8514870b1a7c1c2438b8d3e0e2a1c1c69f07051b0e34c86c28d8f1a6436346c58d321b121e5c6cd07950f1e36683c687871b341e1409f88e6027a387c16324c51c2635491728dd71a7c89546c1807e445a346c05b21c119ee6cf8c5a8c67367c62b46159b3e314a2f6cd9f18a117ae6cf8c4c8af7367c61e455d9b3e312a26fcd9f18bd0b1689b82c488f71a9c33b44778c4e1b620b4c05903ea05a40a143b1a4ae017a1cac1f500b2057c8e1438f80d603740dd8198871b030c375433b88061b64313839b050d0c5e02c81f502ce050a15dc62b05f90a3e0f4828d24860852146c1e900a60e4c92840678072015c06680668483169c36c421b83f2168c11b42198b1a13c42b8419d8f161dba04fc07324de1b2c04f8be7013e067415d409f80e6473c6718073063e1b341f280b107ba1b2c3458683033a0d4c321809e833b01cc18f86cd07ca08148e7930482771dc43c1409f8bee1cc41c792e880e708646b98073043235b2039c09f00e607cc8d181cb23b201bc0c991a704320aec367813b0812137c93c847908ea0674923927d198601440f6821b053a2c4468c8c9f18f600d405e8196843704ec10c8d58833b01cc0c991a704320aec367813b0812027c0f991d90da20904256828e813f08646b6807302760864163806f03260aec367840924f211e404f9247053a49f40ce927d1ab233f40f68051018e0fa48e59196833b01bc8d391e90719027e0398193234e086415d86cf0276102493c8479058e01bc366821b04824aec0ce828d015e028c0ee833b1ab20e5467e877f0d9a031c1f49197013e29fc38a82bf0f36325c3948316872b1574039433ba34e32dc65f80c724e90a368d3819305764aec120821b24f211e41ca80570d961b348d181b701b2038c0ed80cd00ce051466181ed026e47bc19d4219827601cc8d38d9f0432314c6c38d5f19960a8c15492bb00a234c468e839304860a2c3aa878b0e1e0a340f991d9234632040dc833180d202f4171803100f10a36039813b0432367c62982a31a620aa468e82431b0e4aec8d38ccb00a20e4c145874d0f3a1d8c6af819305761b3c366840d1a06031c1f48a7f066e0afc16d83b11a95086636586cd0662015c15182a9043207cc069817f036e004c0334219a34e086c0378193033a1c946968cff1ab6363468d81e10612031c121821907be02bc05881ff1b16485c8d585e30bce191c6c7421984860c240378193057603640718ca3006a08648d5828d08ee185210cc5e91b090676367840d234e086c198806f03260aec95d927908f211ec23a838d03da17b405780a3033a33ec67b8cf507264a1c8dd87550f161c6437c809f017a49ec06d8218833b07b495d91a70436067490d857b018e0fa404f91970e220b6c3ce83b124561cf40dc85ea833b06743ac863307d22c448cb463398f2345c6a082e10062065a2f6d1a704364aec1c686cb0d9a06dc06c80e30bda33dc67a8c8f0726090c01a828b0c2b003c8f687548bdb1b2c36681b701c6468c0dc81ed2576469c10d857b018e0fa404f91970e220b6c3ce83b10e7a17ae10a814719260b7464b457b843634a464d8d1724e2090c8df8316871b469c65b8cbf1972078c06383e9232e0b6c16e83b119790cc603781930576469c6cf86cf1896311461b84df061601440f6840d17c630f41c683e907620b6c198919689bf01bc0f991a3039606e48ec91a71b3e311461b8b8b186630d4185805103da00bc26f80790e121e7c3898b2318ad137e6cf82db05be0ec4621438d80de469c6cf8c4517c630dc61e805103da0fa41c68c3501b6051c26f81ff18b612fc8e444df9b3e469c61b8051238a468a1c6cd9f18863114368921b18660bfc16f89be867701bc4a0809f1ac2031c682431781b6051c09b413b9b3e04ec14f82a11891086601a800e8277))) (q (ReplayFast.packedGroup 6 0x11fe20a848687ab15940db400588fe18dc395878080070ecc16f80050332000c0058760800b1ce439b926b0e1a1d8c0028078863307c418c83d48ec30c1c3b05213819e0734048520d89e6107434b46638cc61b54333413d83da04f2490c4831879079e0f380df0376051c490520b84160fb2904c4cb083a1222900cc7d0b5d21c64389201109e03f44a4520181f20404457487190e2240407d8a40a3f701dc0e451f78d9a1b628f9c6a30d61140e21485030ce217428f7c67306f147b621491eb8b6e17328f4c66d0a01479e21386110b9947862e7866b0d65476e0fb8d4e89f719c427d85d0a3b30e9c8a351cf83ae07540208094a39716f42ec51c98c0a47162da85cc99ff176c2ec804b19fd470e1b58111071146fe31885bb0c3146f6315808f05fd46ee2a88cf8a3671aa48a351ab81e60de28d4c27305f5468e139838aa33b405c75e82df2071466e35385bb0ced465e1718ea4a3271b7c8c7c6ab0d85462e35486c2a2c313642cc51478dbe1b0a89cc32f05d5444e2a59112a26f08c42075131885613fa895c6210db144961a98668a24710842ee511f81fa0dda88ec10106ed446e07990bea2231a94359510d86ba03e41bb510b86ba0dda870c54519ad433e2db85cea17f14cc65450b588ea18627d8c5351ad13ebe23a861e9ebb03f42804ee98756444a770c3a922253a5e2dd8e8b857e186a6d8c36307690ede1b183b69b5b36c46d68ee9037e3a5a6d8cdb11eb939ee153840e9cf31a7c36c46e9848e1ba21dbc195076d36fe11481d69b770f3c1f64db98a6643b26d9c5331ad11b16355854f0dbe1b126d8cee103823a2a6d6c1bb037a39e21dac2bf076936ae36986cf1b53095c12c86969b4b1a5c12c83c89b47322c2474da182320e2a6cdcd9b0b22165c7d84d9ba16a16547d74d9983fa0efc0d74d9589421b626c6c0d71b1707e405a4d8186360bb4168c24b05a10fe60fb83f89ac33af40178f169abb35740fb823d046a36040fb83dd075a36146b083cd07c602ac194831f064a0f240e581a30712097413c826b04e609ec0128d8d1b161b843334d8b9b1636545df8c111b12309a6cac6a30c161aca6c7c6a30d65363635685c30bed362e6188a051ac62d926c4c60f0852174a303c6070d65361e02c852a9b0b1514624c4e9189136060fb87909afb150c8764d738a5a138427f4d718b6e17426b5c68d056135a627185009acb12542498e7a9ac70ccc1f54d6186ce0f726aec1f7047a34ee3558d3a8ec30b7c6ae47338e661d826afc0470259357603c92372499356e052823c9a77152c69d4d5989c643f26abd25300f1353e19280b49a9b030c02f4d4981da06da6a2c05123911bce379924c9a87091c9264d418096009269ec24505c2493269dc6dd22bd34de8fa8338996b07f41df8cb49a6b0efc8a94d3380ee127a698c54508790bde17b80d1012934be04781da9a5b133488645558aaa1b22695c5b50b9d34a61d083849a4f0e9c3884d25822a0e12691c2730705347e08e839d0709347636f86d88263038c0d7412b8262004c09543a38d120e8c1c24d1b864a0f8a68cc4eb0a21345e2a38cf89a271b2c36c4d0f8db61b62686c5310a0d342e034806d1a0f098c1744d058ce61742681c6210cd111160378069093910ee21d80170889340602284a319ff105421e4cfd86ba0dd267dc6930bbd33e6275851299ef13ac28a4cf585020e22678c08f096133be219851499db14f435a4ceb8dc60d4c3304ce58a661ad2671c27b0715338637285a899b71b8436c4cd98d22176c2ec804b082e10f266bc4e90a25335621985de99a314bc2d44ccd8dca08bc2054ccb8b7e1762664c4210a21331e0d3856c998b0d6c1bb4cc38b82009265fc06b00de311265dc675077532e63718cb786a6103a65ac32507c111de34d8476995b1b8c36c4ca98a0219b435a4ca38422167a64dc66b0b99325e09085148eff17043bf4c9389d615aa647c1a7191713c42b64c87867e4b5a642c6790db1320e104923c98ff15142d44c7d845a088405a4c7b8aa2035c11a4c798a5e1ad2638c123071131ae19982e698d304040e34c6784f60e0a632c3a5081d318634d86d898bf05f40ea4c5b8d3a1b6262cc24b05a5314e037806918a5315e037806d1895314e26c849a98a301ac0348c4d841e0712625c5b70c3d31260918512988b138c2b1471f864a0efc38f4c43819e02d23abc48b07a73354247419d8eae06741e94c419da217bc7634c3f8072024a61ec589187313c42b54c3783f603a40d74c35814e02943214c3381da0d9c0d747838d2e093c3c1413783da0e4c09b4be389e215fc2b54bdb828614740c84b8b81c607cc0e581ae96b707dc11e4b3b811e075a591cb230972130c85e4b23a19e12dc85f428d87260a348de828a8e2f0e4c06d8717237a04da58ac79508792c4620286d8961f13a42884ae983a22ba2581c6850d852bf637e84b90e8d2bbe101814295d70c841ac86230cba1b62574c15f04692b9e2da85d095cb02e4014805e95170ecc0f48198950b0f6405a4a7f840a29fa541c129026203941c1473f842e01ec922873e95031e542204a7f865a447a4edc079020a1c8438547018e02085a49ec93d020926be2ea8696935b0d7c1da42f985f21b624a0c023087d24f68d7871c925f0cb43224921827249b40cd491f849e0a1a486c03d1269) (q (ReplayFast.packedGroup 6 0xe040dc80c1029a07847ac8fe28cf7203c33d817d107a41ac6cfc45d20f520f622b83f28cf749bc3e3880f1ea216846cf801d002219ec939883c8cf7203c93787c71ea2168c2d08fc10cf615140608d9f00b20064008812d02521a7c1c081b90db23f947f084571e8a41bc7ef4fe1818201647a38fe120df07847ac4fe5803a0044220862708793f066cf801d00223eac7dd850f088210f40be8fe49f773e6422b8f949f573eac22b8fac9ea3367c00e80111ea23eec22b8fc1216241bc939c50f08823f9421e506f82fa05dc7ce4fc18b4e3f027ddc01d0022429c8378fbb0a1e110421e817d0b4e3f9631392349ea319ec02c80190022030493990a720de3d44287817d03c204b4094838103723d647f2527388ae117486c4f598e024a0233dcd9f00b20074008867b0a1e110421e869b0c4e1b642d385a11f8205347ac4fc19f82115c7dd467b80b249cc22b90a71e8a168c33d5273a1623d1c2d1814d1f5949c63378376a4df1f1c4124ddb9bb611b423790c89bb7430c23890c6901f015c4078cef9bb633bc78f526d89d21452407c80f08ae495e22e8f24901f015c92b8ddc8f8f163c0ba85990b1e1e0405680a900b214bc29e8531101e14ac2c68cf902ea1e0402c805724da14bc29e85310a7e167440787b50412045c0c783a50f8d49b60ba8598a42f1ed435a91790d6e1a843d88611242d49ae2de85daa4831a443428528a46b00640088e7902591f1e3e3820f0fed417e22890b29eef1b8c8fb4f61995a3d3a2fec5fd0d0a17e27a7c0a9014248d274dc47108b641c241ed05f08ba41a23ffd06b09bb1144831417580ae49040ba8e3f07e711bc83841e783ce3d840df8e9a83cf07040dd8e8e82eb05d4231846f08da490426884d509ba136c3c0805903ce051493583f31e9e49847a2867b829a3eaa1f9c67b0f0202a4050805b00b200740088237047a072c20183f50ffe0fcc34e86d9107a10fc7a28ffd210e1d7c7bb47ff8d361b6431386210ffd49ae0f3817508de490402c926b02923d4a935d24102ea33be2378f20907b188c41e43f3803a00442ab84412149079e0ba924109ba079c1f9846f08da01647a990c91e42060c01580db0eaa3ef21f9c46f08da1e041f947a989d233ba0f3c17508de11b4920878103ce0fce35b87b483cf05f48644175a4821e0402b81e70a5e14f4298853f0b2e203c3da8e0b02ea335a0f3d24100ae398c93584d109ba39843d4814502fa060c6ed8e0b00ae01646f481e101b6016c71180ad015602a46a2830f062a0c247168e491c6a0fcc2c683e10ab20efc0f38dfaa4d7015c05680a900de01ac72e8dfb0f5f159c2c647a9a482015c02d8e2300b237a426884dd015202843d48e0b046e08f41fa8e4903da0e4c18a875f1bf607340e58dcd1bb601a406d83348f531e0492080571cc2155c02c8de909aa39942308e4f24c2376c0a387b50f52184421987aea4b718ac678524189b6490422a84530f0220f635b883c8ec3090c3b0524188ae115422984d109aa1e0405680a900ae49047228e7124d6155c0a2925b0b1949ae22a845700ae1e042298e71089639649308de12482495405680a90142152493586e3047a1634928814724b549ae02b845508ae112c72c926718ba19ec36c5267803a00443118621087d496e22a845700ae1e042298e71089639649308de124aa3174920867b0152028492d9251030608f43d984030db149860be850f0aad496e0f0855901b6079c09c8dff0e4e159c96e8dd51cd148d60c1823c9baf02b400e92349bab104c23e4dc589c613fa33dc0ad0152015c365858d0cf537066e18dd71b8206f46ea4dc39b8637140df8df09b8707040dd8dc2a4a7098c2e952358c4612223ddd2431c7d1e0691e92350f021eec2a380a90142051411e80190022494c9289255028e495c09683a124b3015c71f84551c89495e02b8de108aa376a92ac05900ae37bc22a8de8a4a7016423784571ea605347de525180ae384422a8e0a8f771eec91a524f8c4217623d9c7ad0f66135431187a8a487115c231905ea483015c92090cb08de398a920c45708aa39ca91fc6290db148f635591d8a47703f42834f4f80b2115c7a7814d1f711ece3d684db0f6548d602c92350a5548ce355923c8f0348ec3558781015a02a402c92330b1948f602c84e90a5148ee02c87810a5548d605680a900b21634355923389e214a2915ce43029e37923c0c7bb0f0248ca912c1471bc93b66912814d02a63b62912cee702923ca290fcdeb028e37723c0c0ad0152163436585470a361a6491a87810d7e0e9c90f922b0db1487e00e8011087a48ec9128059029a487a91dc0571cde397c91cc44f1ca548ae0558623014218ac1ac805b00ae0e8491582b0a46b02a428d8145014208f41d38780a467151c3dd86ab24661e060a280a90142451c11e8780a4671eec02b92351cda051400c8011247648cc91c523b80b23d667ac845d1ea148e60a4814d1de548d60a280a901420e9c11e5233874204b23ddc54f0f7548ae008801b0c4e18ac1435229834e075276dc14d02a63b6a912cfad244311a47e151ffa3fe017a90fcf4d243711747ab52178ede1eba67dccfb07051e0602c80571e7639040a68f988edf016c3b1c5bd0bf51d86184876e8e6f1a4434a825a8e1b03b407281d48c6f02c4053816b0479159605380a50c8d) (ReplayFast.packedGroup 6 0x399c7128e0d097a104c0f081390e5e1de422485e91cdd12e606d84b8866b1cb4380801d00220cd42a4843c866b1c0439685791b3e060c0a2861501b6015c24884a30e621d5470681e106691d5630a802f0af21c046cf8183028a02fc92881e102ea1cfa398c579018a015c6e884551ba512e618485ec866b070425c83348bdb07842f6472d8af24a3a394c06900de3a8a2bcc0c50c2a1c046cf8183028a15e422b845d1f8515e606d85788e03203c06245ed818e35122d1c551046912e63cb870a84371ca413340c584360fcc0628ddb0435031630a821b018a12e2269c0a90142004411a82370126129c88340c5830617b402d84d30292036c3d0870107ea3d3c2d180c508de400482090c5071a07bc3c640c58292016c0269003218e410c8658309018a0e340f78afc8e03134c02d87012006431c8219095061203147a8470180b611bc800904121220c240618f5089a7016426946f386660fc22f6c7010de617b2380c3ff0e021c1692b846308d2431a380c0ab01420074008926706b218ac314843e8df70a942ed45ed9bb60ffc02b85ed048309047a746f38cf620f225cc21b09723edc2378fbc89a73d342378f5289731bcc0ba821b08de12e430a80c10056134c37d41758b1e05d237dc0591ea50ec60f083b08de7086c30a80591e9a168606d81530af3030401587548973086c30a8153018202a4050805b00b2006400881b9038206ec25c90011e9a3b247be81e1012206bc16d83af0af20bd41778fe3204a4a04121830f0de515e600c80a9035e0ebc02c8f4d00b640048208701071a1c1437e909118de36646a190248973086c02c846f1ea6086c237805b200618540dc821b08de16840e08ecb015200640d8821b0c2a0284008809301221bec17a82ef08de118c25c872d094643047f3902700de15e2396c46f08c642a225cc4b9096a43042518567214d1bee0f08019015206bc237815301821c04398872d0df612d486047318e0202840088093012218ac05480190362078423181530182015c2f684a30ace20f485386d90b2a12e438286fb210e3f843d2472d80da01bc81183bf0e0a423a380c01906120c54187903b1b32403237dc1e102a60304015804d232116860dd8f7e8af30c3c3b544d383c21c0219cc1e101821c0210dc0570c2a38fc94e8e610436382c19c8e5f0b1e015c02c8de903c2036c0a3813923e21d043978731189e17b405480a1003200440648217037207040dd8dcd1bf6024c04881b10c56156436c85a11cc612e42bc433980ae01646f486151c7e086c70581e101b6051c09c91f10e82397c0648175042e06e40e083391b9905d62ca81748673032402b80591bd2078406d814702721cb437d912d00b6388c050804d0022024416d87a31c5a0ce417784db09a638d43d283090fd91e8e064805700b237a40f080db028e04e48f887410e4e48c402d8e2301520064036830f048e351492684d1075e085c0d781bb1bf50ce6050801101220b6c02d80571c460bbc71a8309018e0ce203dc1c100f51d7e03682470dd90cd6017807b817601ea10dc057253a398402c8de901b61e8c72f8f4f00ae01646f483f51c9207b402d8e2307fe38d418483930436032c40f83350ebe01a46fd81cd1b99207e02b8c4f0bda134425a84d31cba207c6eb927c8f47015c94e8e610b4e15149478057189e17b494d421b8306016c02b8e2300b237a405480a1043608d473183ff07ea07bc71a8e491cbe0c24065839309721e8c19a529d80ae1d3472f529b9fca1b6239fc1c10e7d4a562ec92918d2214527a4d26d0aad38267048e0d0896382a30acf490c2a4a3e02b928f1c9e397c2308e64a51f015c94792391cb14a3e227844b2517015c737528988c2397a943c05b250b1ab42fd5283889637aa91cc455247149fe2258e58a3f315cc02c91f89c43388c710844f1c4d1c060a6870100bd49f666d8f60a4f31ab42964f49a4f211a42318f49218d49ee171807ca4f33d2430a9257a14611bc8544d5d87ea35728f1c6bf0db13d6631091ca9e93117422b84510c2a42ca677c14d1e9118566cf91e30c2a3d64677925724f1100620086d8a4f3015c6ee4f5999de015c22b84551bc133be02b8cef1b3e478c30ac6150ae6007400c80110a1e3d640be8441025a0e0493ad2590bb549ce15f90e2a4b3016434886850a59367e02b927324b2367c7205259a4e6115c92c527380ae38fc1f9c3f320d549be34a92358d1214b28f1c6150ae6361a7f0c0ab01521b941f14d91815a02ac00e92cb239a01ca407c0571f82203a41ecd9708c6364230ac83d1fc218547e0506f84c60dea7f0c6151bb620f27efc30f23c53f0622b845d08b643527a8c1ed0e0920f630a80572276399402b880fa27639c402b913b08a639ba3e3c6250db1111e184824305c6065c03e84470e162f744d9467b803a004434e869b0881185633d926f101e015c3e3883d1ce6203c937867b0f8e20f42d08f510896015c30a8e591eb3143c7f2461580ae137c02b8c5d0db1027e04f86149ea31f1c33d8057101e49bc737883d80ae11542278e530c6639b4720850f1fca16840be92348f8f19ec937880f00ae007400885ed1cbe38fc731817d0b421f1c23092731c9d1f1e33d80571cc919ee937880f0f8e19ec2a2845108c6108402c801900221ffc8628f4d02fa168c09681291f6e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fd4037806d0c42085c81590291f16165462b881c842f029412882d305aa092c418409d8ce2158a000c6670fea1ec42488095008200e404b81b90136000404e806b00de01a4036882920563da47178f05039a3e2c0a9805f0e061c6410b8595093520a62488095002a0944169831b0922025401c80430561202e0d3856e888b1ebc3ed85f90cce1ec4248880b014e122c2448023002e105420d856d0fea1f4c04c81cf0a2a1f543d787b10922026431082870889202e33387b10922207c9018097012a005400b80430ffa122405982d3088a1f52403c1a70fa315b434a83c8888b1ec436a806b00da188422287d11ec63f347e581cd0b5e3e1c2ca881d0856201a3e8c7d1084a202a3e8c2630fa1207e3fa866780d201b433347fd802e010467b848c8fa7029405382d3004612222fcc7db0f5e01a403685f90ccf20dc3e986211a0e20a22fcc7af0fb61ff440f85f900de01b40348eab0f621fd4248866701a20bdc8149203007240842318e2e8ccf01b403786d50cce18bc30e45f9903e1ebc3ed87fd0fea09442fc80a505a60b5412583551063188436a806b00de01a44188e911d3e0efc419c7cf01a60ac2418c0cd056117e63d787db0fea094440f87fd0c4201bc03488310bf220cc12582871d9e00f40258dcf08d23b122fcc06900de0944394865b06363b3c76882d30bce09642fc8834906701a4037806b1d2207fc15880570cc61f86266832701691f3e03780691d823acc74e840d07d21f843e7483184a21ec42488095002a00e4021882b85a60c6c158481f8f5e1f6c3d887f5092201ac03684c90912122c0118017082a10742b3881f1eca3d9c2258f6a904316ec30f481f80d601a412882d705a602941928327012a0f147498e8f1d121a24407c5ef0bfe20d23fec7b10fea12443eac7d50c5a01bc034806d05d2127430f825d084216cc2ee47f58c5218943f1cc5710551f4e41b86250fa51f6e3ed87ae8fa310ac3e847db8fb61ec23f0c2630fe91f7e11785ae8f8f069c39647b18f62189c40147b1905e342c3e3862b0f611f1e62b87d28f63315c3fe47af8f5e01bc03487b10f8e1f8a3edc06f00d21f1e26b849a8f67183435b47af8fb6189c3d747b18c421ebe3f08c570fbd1eb635491d88f570384009802119ae11023d3c6930bf51e961b383c48f4710ac6b847a1a1d2242a3cbc1010a6e21e23c6c84b0a6e215a3bcc0d70b551dde30786090c26303a3bac4570e091dce2de85f48ed71dac89d474d8ed639bc3a68e708ed73f046ed463f884e2e3a014c0290c7d0f5607783d48eab090c18a828a8e7f033461f472f807603840b081288e5b13ac2b6470183fe04c20cbc0bf0976065a35ec6970f2a19ee2e280248cef1b8c332464187920f92128c25122a118fe05c8d5700bd18560fa80cf15d115ee26487ae8af303a46a344d38dc21f1a19ac02b1a99092635685f4848308041f1417584920a5a09ac63f01661902062c35d0ced013602c804d00ae031492a8dea818b0314026805908ae486a026c0c5026a114422b845d009a42ca09ad28f009b013419a87011b3e031430a80f300ae04d40ba814904824a2c2bc854709a6383433d805b00ae38942f488330c2620c493390e11ec1134e0a4857901b603cc02b85e309a615ec3978e0d1cce12f420990e100b6015c7128f4f07ea1124725877703da0e4c3ba44d380ae134c3988e0c8af7090433d86d88af3090433d80571fca1b6435f855709a7169c706424180ae36442bd41758e0205d42a38d9f0e0205d435e8421066a14bc02c87ab0a961e042b98d7282eb0cd4380852f242d04d619a87010a5e18540a39217026a163c33d87011b3e1afc3c091f90a8e4a6a09ac615028e0cd438087ad0a9618540a383350f5a007400887b5026a11040ba86a10d461dbc3d84175866a1c0430a814718f21ed209ac4470c29013619a87010c2a00740088135028e05d43d68d310c2a04d40a3833502ea1e8406481e1018a115422b867b1b3e016c02b84910482374c71384a3094e39a42698e39009a00d41528e1e89a7051c25b84b8809b0314209805708ae115402d8e270c2a051c26f83350f42036c6cf804d1c72100415287a71c3e090c37a912d026e0faa120c02f0e7d04d6062845508ae1c046cf81350482494433d80a100ae00740088d910e62134c21f86d90c5202546e944d39b2219ec02b86d9094e374a120c135018a115422b867b066a1c046cf80570eaa36442bc8dd309a6129c11782408af31c046cf80c508aa115c33d833500ae0074008843f1ba63644050801109a60254117862904810cee3a789b2826b031419a87010c2a367c079802f0af21cb4870867b003a004400d87551b223d3c39883ff0db21ecc3b5843f092218ac19d80bf08aa115c02d8057009a389c71c81351c3d1dae05f845508ae016c02b804d0bae389c7348e391c3e125409a475588ae4942396c72f0e5a007405692cb0e0203146cf84570cf61b64928873188063d3a397c0ad003a1284244472d8c2a03146cf8701066a15e4223c0f321c104d6121830924f6111c38581350ee515e633d84571fca007405680710af24b2c008843d0e5a49442d38d948e5b478c2ab4579803a004421e8fe509590cd6380854d018a18546cf87010af20cd43968455030614bc2a7925102ea1adc410472d8306051406d805b00ae) (ReplayFast.packedGroup 6 0x3bb4775844b1ddd35166a2896a9de70d2c7794f15966a312c5984d0f8d32343a779c011091e0f0420e841b0d9a3bca782c6e10b5d3bce33486d30d2e198c35682c29dc30ae4768ce9f14ed3ace16586e3069a19dc247801d0042105475984b1069a19dc3668087016a32b41ec8ecf8d020f12759c3bf036207cc2064677899619da008ceb300213b3619292009d93092c1418e909d8f312c5854ec58a66141a759c4850906023c6478eb303b2075c2b684f91d8a0c0c12580471d213b16760831b01ae0b6496d8015043a04b2759cc8f090612140d281a1011e3acc1818ec106924b6a760c01b01560b62759c24b04ea3a4268ec6991a393ab6057823c802300446454ea98c3a3a9e3188bbe9d4b18c430e4ea38496177a74fcc4b14d53a761a383029d27136c6164e9185b202ac0124e8f98963072730c04b0961244e876891299d304048854c3f983a20f65fb88399b722b423e2cc2f0ef3300c6dc8adc87770a0c2ef4011857211cc0c980110ef20eec41c883d18c21f1241cc2b91631204e25185e0877711cc15c83bb14ed1de63bc82cd035a120c2428473187e0ae441c87cb1026318608087c38c3e19cc1bb47798f861b843bc4c3f901200940438c3e8ef30b340d68483090a0ae423987e91012009404384b11cc21084025880d06061de4674852f0ce213fa3e1cc610f861b2c23982b903261b6434d8e899632312c90e8b0c9633487458c4c6183261b2c15c84730f86318467343bb8c3e19cc1dd8a209cc707cc05a4e39869a19da3e1c5690906121436581ad059a1b643e18809004a021c2d784b101ae38e2730c2cd035a009472ec437096138e602583029c5f312c5fb4e2d9896187c5d189570ce6447266fc60b17dd213690e8b048f8303f4080884c80231f040088cde9c4f46fc5384e238a66374e6e985009c3f09dc2f04dfb98962eda6cfcc4b16a526be2148d708023004469884b10ad212143658d9f135e1a146edc2770bb5374e338861e9ba30d1c2034dab84ee0c0a539c6a114e6095453a49af8da636ac16c80ab0636009418180ed135d373e10688909b9b0c9c3314d9f9a6211026cccf111dce165478a4011859a06b425884851b3200426cdc1010a0d00462588483090a00426ccc4371b23013401240118882004402589231011363e30791ec9ae7136c2cf4d57841e070a674c61f14ca29cc30785cc99bf337c6988ce89a9b0c9c3304d458202083c7734d438202083c7784d31802a004c16c80af035d342e05280a305b2007c0d74ce98d9631846744cf3841e2d82674c7c1096212142204ce798de29da671c34b0cd1337e3e085690906121436581ad059a1b643e18809004a30fe258804b12470d2418147c38cf230fa3e0c1930906121415c80710946023404387c30f8220245308cdf18d2248a66fd21d15e5248e90e892299bb29646258a5c90130b2c0d580b48f831f743e08c6910091f0e17887c3101217840c982b908e6203441ed21d15f520365208c4b1489202615c8473035a0b34012880d1896202492c85de8f870bc42f080710f8620f2493c501124b19d41bb47c5a43a24aa3e1c193057211cc3e18c69243a249c62589248f87064c15c8473059606ac05a87c518d2312c3e147c598d21f1261fc0590a592ba61938642907b01c40c986cb187e2ba45168c4d12151646297883d0b22165c6cd84fd1de520f641e90b10b263eb2574c6df14fa315c5744c6f8c3e19cc2db83bb1435315e3528a1898831aac3734ae98dbe14c45744c3f8db21a642988bdb94fa2bf68768a1895d31ad453e483d89fa3c8c2c98eee906f083c2cf400589820012001c30b000520d62a086b69067080c5ed4771817a1dc2162c06d058920c63018d8e903f109c8e4471783da1c5a146c3150519203e018927a8ebf014c3af47fd88ba48e23ccc1530f3115ee0ff857a8e63169c398407b805e01ea3f1c20123b91f6e10287908faf153c77047d58736338a3e7c06b00de33a4673806d19be491c66e92a719e61a2c341880e83671b2c36681b5004206cc058848f03fa01ca3d8c36707850f560ff83d48f5f151c91947298dba444a362c3a90d890c8e19190f88ccf024c02287fc8cb7189431182170cb6029c04b8095100e005c246465b8c4a188c10b848b0912201c00b8098842f1f4c2fc809480031f6c3d787b10922199c00087d50c521f8a000c00100d201bc10b806d1d561ebc31286210cb602cc169824b1d3e20bc13187d68cb7000410b865b00d20004036806f042e3aac31282510c4201ac74887af0daa029416982d504960efc74f83551065196e034806f1d9a3b1c034806d00de3aac31282510c421ebc32d8e9f04960a1c01e84571b9d196e394806f00d2115c6e780570cb631042fe88348cb71884312806b00d201bc748806d1d561b5432d90fb064e0efc05a81f30f9d085e3d787db0cce1ec4248881f042e1f52414c48b091213ac40ec4150a291c6624584890046106c66382d6842f085c000806900da3ab43d787b109221c642658ea908ae372475287f58556198a38cc06900da3ab424484151d4e112c75445f9802a005c222c2d30166122210bc7af0fb6207c1288667088a0c9c10b444584a21ec424882d300461224265821780de01b42fe8821106900063d787db0bf2199c3d88491088a1fd43ea80010daa033c2d780d10cce)) (q (ReplayFast.packedGroup 6 0x1b3441c8bd51786347457b4bd5907209541668d4d17aa2bdc5f284e31ea645447138f5d11b9389e1148d2f0226041c7138024a2a314bc2d582290a7223727a9c2cd011e3d4a57bc6cd059a023c6a690c115ed44ee20e85d89a9b00746a6508f811e11cc4628227211e075a877c533149f30b43d98c1690731b3441c8a4f1789430634c86dd0db1293e271808f08e6293a678c4e3188a064c0ec81d701e63ec428088df0a5e057c2954bd58d9a34746174b9d89e6009241ccb9d17aa2f9434c8d1d0db22cf436e8bcf0a6220e42108cf09073023c28384ff01e613ec697825d04120c0c19783f08ef300440b88255059a0ae48068779218220e4877512d8572312a889c6e10b5143ee29190f98d22092241cc4731bf611cc625883917ee3c1411488d516ab03f45aa50f7a1da2b42877c6cd1a1e432e2398e8ea1830b3480682b908e625523bcc01102e21de45e2502983b203cc1bb4779a05229443bc508f832631123bcc779211d429e8768adca11f1b346878c2ea0770d2c1814af795ee496a815c22f0dca16ba10ec21d016940a62659023891e389e20a925a8d7708940964255859a0b2c36682b908e61aec34d86d9201a3f3453b8e270dba29f412a8a4aa0433114079819303b1389e5258e271fc229f4530853314f6184c30f866b0d61389e7138a7aa01b1b3434d86d9011e32b43708f53a4b610bc57b8d4d815a123a57bc42f086e123c01280a70162068c0ec81d7020e08f235dc2b908e61aec4064a518dc2197a35dc47305721aec271808f149f31140c981d901e61414210925a8d7729446258a4e82e300440b882b908e61aec57b8d4d1ea5400e35685229f0f1ab42ff4f5398963e1c04e819516192bde15c84731a9a25566258bd88d7700440b886bb12aa25dc15c8d4d15ed2c262a58aff8d56148a57bcaff15ee3d4c5844955802205c44aa86ba95ff065490e495595fe25545ce8d6982020c1204ec09d0c3d1aee00881710d76353650d82d90166123c547c41d151d287618d8d4c9437096412585da8d770ae4239880d0d76312c6378a1b149e065448046bb943a294448281951889081e16c8023091d05c60b886bb057211cc1038bc917962f14630c61f0cd625ee30986b28c0f15342914207a01a0b2c0b886bb040e3f3415c847318c225ec303861f0b6619c429b90028c0f181c8108c228c0f1a8c303497b92f604048858ae098c30ae42398c610c3e25f42d986710ce604046b44c6198c225d2810c5bd049140365258473057205c435d8a7d14ee095653d861f0cd614dc12a500389fe3f2e21085d89f8314bc2804ed18202187c2d986710ce635a61bc850504ba10842ef4c6182023aa2547c4150bb1233e8768a12840f1aec1658011057211cc6b48ed10dca081c74f8dfb18c23e1a103cd6914ee2f147e08fcb040e2f545478b550d12233c2a6852b028204fc1f181b107893f2e2148fca951f2f545aa88cf0a9a14ac2918141151d3f0660a8be512ea3d4e271810108521412768c2b90d9a43dc36c86791da23f046fd86791f0e04047a98dd29f9b132c3214fc1978a25dc87b810117ce138c711cf530a0135a67688d691bf638bc7118f87989625aa711c1011c463a3a6b4cbc5180625dc0808c2f0a6635a45f34f679896187c4b4866b19c93d3e93886b29d53442c56d4ea58326355a6dccdb911f1204e906848e8d7705c400882b90d7602b405380b10902132c7c386df0dba08ec7e68fe1102611cc7a78ea51f823aa2409ca77178a0b3436e86df12ee300c0808813096210dc7b380250d5613d4070852c90270bc44094fe18b7a3daa7e6c6dd0dbe0ae42398fe1096201c48018e2f1f9a37ea801ca77178a2d7c4bb8c0302023f9e10781c89fc311cc2108fe71d3e37ec625896b1fc22f627f3ca77178a10847e54fe58b6a18042e64fcb97ce3f844bb4fc19f96187c27185bb1f8225c27e6cc4b1b3e306c7e6896a9fc3040427185049f9b083c2988d729f8304047e04fcb90422f826d5c3471b553f062988500818b138c062447b86ba11ea35dc01102e23e1c247841509622ba4247841d08360bc41778f6b0d763e2e34682ae8d771aec35f85229f0f1a648fb4f7f856a0bb41594f6b8d5217d26a2cd450a9e3d827b4c97302022f02752cc071d4a2ff2754cea917913d9e7498b5f12ee083c7774f6584460ea42054f63820203f442c4f61883600843558f51828614b27a7c82114e105c66a181709e2b0d2c3324ef3804a0dbc767c4f50d2d35163558523151f1a548778a8e9a87132c5e6c34b0cc51dae2968523027e155a3a6c76b0e992a3e1f183c487a7040407e884882e30d2c0b84207820225920b8c011091e105420e85d9002205c417883d282e300442478ef3083600741658303010e02d40b891db03ea48d41e2417188e60044759848f003a10540108017025e3bcc3668d0f06060b2c04380b51d9e0ae40b883cd1dc2081c5478c4b179a2e8c4ab8ce915792f367a88bb6840f2d7c10387c5974e256c2c8cce91581081e10391651299081e7a78975122e164487641718572081c76887c5151e312c0b88ba3179a255c5fa810116aa05044614171976e16446a283ad02e2350c4b54a8f9c5a3c542c88c4b151e43b45a847c58f8a2f127a9c52f0a453b3e36686e11e0a1b648ed8ece9ea316447a7891312d13d3e0808f23841e) (q (ReplayFast.packedGroup 6 0x47e44a14bef89e23b8415c8f7f195a11cc791852f0a4619e435586ad23ee1b845f78c150a662fc25f7d1e31042040460790bf17dd3c8e3bd86ab1612148c21d854f025608e44388f231ba62d3c4b28bf1084a48061078eea9e4708e449f8b251e462dda3bdd2010ef630548fc89648ef7187c338877aa4032e1c49f91f9820232a28f1cf6712ad477626a8498a32313542cf4ee188e63b828a8ca69189629d2656c6cd034e15b43e8867f09f2106c1668cad23ee122437080a7016244a404481d903ae044c11e513b8996191a877c27705f9432e17a85e08f232aec8768bec8cef3dfc33b80b1091e106c008879103fa080491a83c88f2302c4247841b07860f1c34481fb0a5919de0088f7f0cee432c1e3879107c60cfc33150cb80223dfc33b81b100420dbc24783c301660f8a33bc6cd0dc60d3417e82ff0cee0be4247868100420f241e1908f83fa06c27c4cc871eba09bc17e4f7f80221f440d58ec91efe02ac7c4902987c60f0a7cec34b05fd3e263e880590ad248d27bfc01109061f440d581ad090a3d4a7aecc87004a023417f4f53990e0bf417f808d04d20092764c6e31d8f0d343344c6f814631ba744c3950a550b261648e2f1d1220e46788d4d09d2152440e8127049649b4251903a9d67083c10588c29d230d1c15782b1074a24d2744c2c91c5e20e46788cd70a56049c0b0874c9c5f0b246788d4d059a07c40478dcf192e496a6e7d0eb0a22144c20a8d99821e009264bc4150a1e0094177c1a303b107c616682c905de07c2426c61f0b661762177cd4d19e243ac21985150a22152440e80e10a5a1a1417747ab859a353467890eb086614441658eb3192d07c60f882cd0592353467890eb0d3a1b3436c82cb05721eac29785490a8a20744268c9706de0f14010848f226611cc1fb8dcf1b31374643d91011431373e625896b1c5e235460d820d09b63e626cccc0312ee237c7498d31841a167a40ec025024e20723d5c5110a5610d420a87ab0049342e6e7893099cf14f42a188c2909b0b240f882cd109a0b2c1668eb319e2325e6a6854919ce325a678c435011a12c264bc127192d339e010836f091e0f1466ec0b107c5325e28a8415004a0dbc0788241078921366a685110a2610d420a802501c2149241ac611106907c616682c91a9a100487581f085df177c17884b083e30b2434e86cd0db20bbc42681f0899f14442898415099d21360f98c970362169c071851283e30bbc42681f10d3a1b3436c86e70a8a16aa0f8c2ef059210041df869d0d9a1b6416682cb1a9a0ae43708bdb03e2325e0f9823b18df06c40538021091d07c668784011a9a07c463780e3024e009420a85490a2131be2398c4b080235342898515082a0094074852f0a5a1a8435a8c1c97b70b34219851501c644ec01241f18d3a1b643708d0f080207c4288851501c625562a4812683e310046a6849105b61054251848f004a132c07180e90a2629dc29686ad0a920eb414b8c0316be25dc1078d991f123e447cc8fa11d2a3e7407f8053062a07c40cb44018026005c1c8c39103610bbe1df81930d3a1b3416482b908e63acc88382ef016206c407185150866128c200809d12a9100605881b101c61454210851301d2004c053869d077e14b420085492265100616682cb17b624d43568297182e30b43078f7f0d9a1004181825d0ba52f6e1d28dd085df123c0108017082a06c4288851503e6049c0be84b105de101a426c2c9109a123c05881b101c6151c289484d802e10545c542c989d61214241856d19e23b04426808f034a06845398e9104960b2418180b501ae0354697925b1633143c3a64a73886a325a426c4eb0ada33c42428d31109a10cc28a80e31d223b2412c85de909b2134275856d19e2064c15c84731d1121360d484eb0ada33c46988193090a1b2c15c8473109a29cc67384330a2214542a88b1894e734c42398a731d22038c289852f17b529ce34e82b904b2092c6d48cd519ba3a7c53a853d14e52e2e28885150aa62c66071812694272e2c2d6484d89d615b469884850d5613ac2b686cb0d3a36a474880e31a2d06a6275856d19e2120c6858ec1109a007c0d482d925b63732426c6cb0d3a13ac2b68cf11a62064c24282b908e63a4412c824b1b5233543508e270dc21b6c5098b1918962134676921d1d8d284e2398c6f1425389e34e8d12942729d452e8a131bf714f48764cf189061214026880898c303cc6ab4809835a0b344048025010e2f5621a84b084ab02c40a14171828214aa008c01102e2023c12a8207107206dc0ec81d717aa057c0bb852a97ab357c0968303002a492241cc01f00420b643e1c0b3091d081e05780b1040d0f860fe83e08ef3008400b812c84ab05c400882b908e61de441c82550f8631845e44af78a861ad23e1c25510720ae4239861f0cd614dc35a425590720ae423982550f8637ec57b8bca8f871b3468e8bca84ab20e412a82cd1a9a0ae42398bd519e23d4c57b8e2711ca03f43e14cf19072095404782b908e6255430f8673013a064c8144bd59072023c15c8dab0d9a347486548db86ba0de241ccbc504aa20e45ea82cd1a9a236c7a98e2717ce2d565aa88de91b7095441c82cd011e35342398be719e2300c46d8c170c1a1adc297853b0b5608a446f48db96aa389c46d4bd5978a023c6d5902b17ce43bc5aa908e9073) (ReplayFast.packedGroup 6 0x72421582090b5e328685f8bf698c741bc5c44b318dc21f440c98c6900ee040485f837b04c62dda54fd0bf1701245e08089f3138e10ac3ad86e11d8a27aa2b4c19d17de15a45478489122e1a6c7bb8ce319061b8451d899314561f4452f80770c39245e48b8a9b8d361b3423986d90dc22a6c03b849d084217642f0920904ba44e43314a9b946214cc4e1d0ed140d245e34d86cd0db21b844c4853321da25fa3add1b10c5e197a2b4c56917de1b34239875b236218bc51e842b093a01dc4c988db8db6197a3adcd0f14d101d603a8c4a8ad32fbc1d784730ad21d6c535480d8c5e33aa3adca3d00eb10ac8d88313093a1e8c03b8075048a1d6c69e47498e92099230ec193189915a674f8c4b0c3a28cc4c58a590c5e01dc37092c305cd111687f856c833b2fbc2229233033a15a44068c8f1299203615c8473101a1b8c3438c4b1291203615c84731896085c4a48b310e32069c0eb80b304120fb41e683568ad306745f7844524660ae440688db04a20ae42398568901b11cc5f782b9088a48cc0ce880c91b7273c5b592c5176115a662588210c3a2ebc31785fc898723cc4b2826319fa245a0cec5690dc61a1c0ce8bef088a48cc12882b909862414479896504c60b9419786688d0f069c8fb867f0ad9130e15c847323ee19fc33c867d0ada069c62588210c3a32cc4b1419d8ad22fbc22292330bf206e4097819c83cb270c54f826311b506763718251057211cc3438101042e09441f383af23ee19fc6538c951956318c2b68055098601a40c983bf0386328488581e501760c540ce4687a57e187430f8c4b0c5e16cc7c38ee08ad32fbc2229233042e094415c847325922a6c2b4868712ea2e4c60a81a703b210ac2b680f309c21412343cc4b0c3e18744b485b30b7618bc0d38687181d2fe6114812c8ad32a6c5f792c9088a48cc12882b908e62fe4647856912ca3c8c418923512d915a623982b925923d9c2b492aa97f311cc5fc8dd3991e24125fcc61d0c3e312c31785b312023b840d386878bfe1a1c2b64a9b97de4b242229233057211cc5fc8a9b16ba312c5a84a9b97de2fe4964844524660ae423992c71536374a964c6db190612240118a1d943a0b4a6e9c9fd17264b1460a4c838db6338a54dca9b02020ae436684731a1e312c5fa92c90dc2320c6e94a9b88e60ae46258101041e4b2454d88211ba614bc38481c900ee27b254dcc4b22162a6a964c9f123f62e1a963d151257e312c30e861f1dc218bc2d98f6aa58b098c03b82e897f311cc5f782b9088a48cc74f81b9258a040465485698a5e0ae43668473191615a496385230cf21ab436c86e117e220c45fc52c79c5a1b8436c86790a454b1623982b91d3e094436692bf1896187430f8a591dc218bc2d986e1190a17fa222c01f0042111274fd0bf1d3e4afe4c78a65146e10ac959c077093948ce2fc8a8f0912286c8944e9fa17e3a7a7bfc98f146e01dc0e24bef8d9a343c5f74ec9a5663b241f14cad86ba4a3a5f7cf7f195a48cc4a9923317de3b245258b39257e1b8492a868107860f341f682090b5d4b0e1978660a543083c95683f106b60cbc9508374a57f4afc1ad837504ba0bf419783f1041e2eb295fd2ad17594af61a582fca5770cbc17e52b98a6645e295bd10b15894ad68768a0f142247ce30191f2a4673dfc6568bef1d924acc91992550fa21a040d59028a4672fbc76492af24654ace05280b3067e122417f801701254ac612e85e0a55f0d2c87752ad841e0f241e18193079a31341f78071065e0bfa919cbef1efe32b423992ad24662fc44ad8b7b14ba4a9e2159216a46748cc5fa92a716fd48ce957895711fe4aac297883124662562957d2af02020dec1bb825d06b60c041e48071032631a2957ca59254e28c2956cf7f195a4ab46178533255e4aac48252af8a6642fc46752ad97de3dfc6568473255a4abc4b492a712894abe9578b51254e2caa957c20f256204046ab81c9032601c41e382ff079a4aba958ca6914764a9e215849d254e35c2957c32f07dd4ab62998f7f195a4a7c85f92ab8d6a19b435b90e909fe172c4b552a784ba01c418052a386964a8612e82fca53f14cc57e529d8a5e249a945c41d19fd376e2448ce38996197a5f7cf7f059a2fbc6718ddb0d36495415c924d24ae4a2c5e18ba717724a6e29e9178a51711cc945882117794a2e23988210c3e2e943358cec99c71b6c6714ddb9bb6338a85fc101217d376e7bf8bef1bb629dc656928b12ed4a3e12e8374a5171b8c34d92551916064c5af81011aae300a940c101164e2dec93ed2671aad49ee15b873f0605499e0c98c8aa4af16f42ed85d9050610548948488a4ab1b848fb4ddb9bb62fba928c4cb0cc9376e15c84730c3e16cc6ed524d89f206b42b6524988e6312a5f7cec917dd491e3718668a473442c54f52358a5e48ce2789002a46320c453652018d9a343a770ca651042298a5f7c2b908e613c45f78ee118962f128f1c42723b93b865d88821175e187c30e86ad0b6619ac31785231ed614bc35a8bb497df13c477082b91efe32b42398bef1896478c29785230cf21aac8fb86e1240210ac90b8975243714cc4ad5217820224964928504a4032e4c2998b7aa3c7312c79186ab1612148c21d854f025608e442991e30856141a8f1c943164e2dec21492009e47312c791842b0a0e04044bb4f239726)))) (q (q (ReplayFast.packedGroup 6 0x323c09787610c42252431288eb04c61642473c62f0cc51d86301819d025e18842398bb711ce098c3b082630c4648d2473c62513a91d8603b91388c0706743128623191e04bc4c28a2f11fa01dc3108a410c4628bc23985f9884e1272173c35d154504be0ce86230c4218942398c8f025e0b9c4b2890511e6180c4a142e78c46188431282e7257e0404837891685cf2e145328cab13dd04be23988e911de165c0ce8621191e25ac47788e711d206743128623191e196c0008077020249342398c690326126c0e4856d0fa2077c064841b057209442fc848910420b9c174812f09661d8473b48ef833a323c4778623128d23be47388e9033a188c310810118c523a60ce8625191e23dc47788e9254e239a474c19d0c4a188c64788e711d20404885899691df06743128c8f11ce188447781011bb5260e1a9866291cf0674473847324d2165c4c152698c4628f24c1c62114d5239e647819d0c4a11cc1d786210c46239c4c58075130536e651e859714d52fbe8858ace89c30d54334419d89c2067464789528b2333f4487419d8372164434d8f771b7206742c8924d0d9a2fbc24181b9090a013466186db0d36236c3348ea505ea191c25886a9086e0094278824e97df164434d8f7709c22ce42708bef08e64a049344aada1da2ab2661c5e10bb610dc66152ab86ea19cc1ad861f0c320ae431791778786198c1e69176a5032f144ea8bad1796083c29e8ced0cd60fc430f82dd21d149a62708a4a8b2311cc5f784e10b2149761318cfd15593a7e1a984088b23292c5e289d5176e098c86786111d3e2f2a270cbef033a164435d869b1eee36e42704ea5a4ba19a2270d20109c11e86934866889c32fbc0ce85910d7613844b0897d0a623a94935825d0f4136e637085a91b723c1235dd24d0906069c403856d0d221a543ac83c50bbe0c94251843705a6075c35d801b23b53c8e349875889c3138478286e10b52164434d8f77037236e64808c8b0a9a06ac11a490181ae19a2476c25d0bb513862c8869b1eee23b448081011b722d945a586db0a621384106889b0ebb153c3ae4db99202040436688ed1b72343c95b4dd38a5e1d726dcc10124f932a6355917289c3070c270850092031b344768d0f14f923b62c89233020214dc28085070cea108495883788b2323b42c88bef120232a4647890511e625d413184291e4524062c88bef08e636e46e9890b25a223da476c591120223b494086e10b521a1c29792aaa503323c4ad8533255544b6239875a91db24042c88bef08e623b437085a90a5e1a1c3ad891291db11cc6dc88ed1ba744b440348eda55614cc4768ee1122136e6647896a920316446e985910d9a11cc4808db90dc216a42979281034e1112940d0ed11f136e62db861f0572201c6dc88fe9203323c4804b3181a2198a35dc08503ae1aec0ec459197de4a045988591020232a483786cd1a1e27f2654c6cd1a1e30522c8c101195214bc88990bf0b212cc65f7928108e64b0c9678c4b23620ae4317865f02022cc4968c263135d4b3e080910b15a14b0e5f7928125863d9c668c10119a23282964c37b06ee19d433785050b961aca668ccd119514b0e08086e11942442c83790bf13394a0653b847325024b0a963c32707854b168768a10a5871d6c535529f8a6e43b2940c6e10db6499a6dbc3551b6d499e53e9233a53e29827b3c61123d91a9e5588ee113a50d96353836495cf098c5734ddba216267a30ec62f0c3115a65478dda833b0674403856912a615a45e28569033a2fbc7b38a8f09122dc44ea8077099633ac6718b390dc21f4430e8bac9ecf15a45f784731ece48cc5208e9f14913d9e9198f66a46b0dd41ae8a96a4672dc44ea8bb7243701dc1319139a3620bac31790ff865e198a7b3ca2f1482263e2db91e68ad306744038bef0ad2242c4c7894311e6180c4b28a8f0912132c65988db12da25d435184cb11b625d467186e124361ad2301c2630856180c4ba8f238ba219c42da84ff12da14bc38446038ba6180c2e8896d0ce248d427f498f833a201c2b4898f151e12242658cb311b625f467186e11d4b25c495c8960931f2fbc0ce88070ad2242c239898f1e4611cc75289469e4711cc47788f51d3f1b6c3ad498f900e3a7c4c74ee184c633f274fce9f1d4b165c4b54e9f927e098c83792ab153f13f46b8498f900e23bc95585330eb61b8447645978856312c24e82e10f4515a60ce8bef0ad2165c4c78a8f0912132c46d8a9f17263a7c4fe4a9f899633ac54f8ce30dc21f44940819300ee31a2565cce3217e1b846014a9f99c642fc37089e4931f2fbc2b4859708e6040448b898f00ee442c24e842b15952a6e080906f182d263e8378b84922f040488589a28b2f11cc4c792bf151e122426588db153629d22b4c19d17de15a42cb8a8f0912132c46d891717363a7c5024917922e2a7c74fc07718d2064c3e84cb3a4d617f414c8662953f338c3708a9e994f0974935491799c61b8485f89ea8b2f15a40ce8bef0b2d138627081930ad9165e48b8ca7020211cc6598c6300ee1d6c634849b0392064c104856d0b5e138420d85010912165c6418bf49967040437086e30db61f440c98c6900ee2cac6ab8b7e994f040459884730eb627ca598c6e10dc61b6c3e889e91d4a26f248bc473122e11cc5988ca6995701dc9338c68994f04046318077093a) (q (ReplayFast.packedGroup 6 0xd748d54c6589d630244be8c3f9aae03cc289852f187e20da630c54911a530fe26a8b9a898f23f42638a9588e6189454a8d9f06ba0ae495183749763132c3314b5581e6331259bc52f18c233e2263c62500221a7492a84eb0ada06ac3e38473161246c462588310c5e0ae476483c30d121a4c26392a1123a25c4352866e96132b4454dd10b21da03cc297851291fb00443e3869d0c4a495447e4a6d89d6299602580470a2923f6312847314fa28b44858a6b14c246c4625862f05724ab434486930bea28641b28a70863349744e740758c422a3a008c011178a01d418c812f8d9a0bb203ac12f11fa04bc24580b3063202c424683e3004601d416983c30d1207aa03ac6db00e9260e67182d286330c644c18a418c4628de371912493070c6409788fd8916132c4c1478f8c4a38e22c8d0ff07d50c6609783190f1e1b842c8478f80220c643c78bca8f2718842de8cb30bb2132c217848e8f1f1884008812f175a2a3c24784cb19664a6c5df431986321b840088a410f1e2cdc3c9898f163d1e3e18c86e1025e004447e8a410f1e1e4e311912c8f1f1b84239848b099628da18cc01111fa04bc5208b3917962e84239831914c9157e05980b1090200941f1836f07850c662db861f23620c4c5d68649075e18bc2f1866f0cda0c642af85750c7119be35686b50a5e43ea18cc79324ee1e3c8eb866d0cde1a942af856306ee0c641c783ec94cb20c45df4a4180222eda51bc65f2556189413189d491fb0044525465b94ca48c453a45918c421642176c6231a1d07ae20d8a3680eb18940f54011825e0044311848d083601d458480110daa04bc03a86250c420bb453b89ff15362d52176c12f00221b54312865b0c42188c03a85a90a5e11cc17685a90a5e29b447e84e31762098c8748a40976344c44e34a6d97b2138c2808c4501e604040c981d912d50bb651e8a6b14ae06762158dc480eb0044097862309161234310841d099601d47b582ed025e004403a86230c4a18840ce49ef844e076a0cec48d083a122c2658f6b016202cc23989ef11fa260c0ce49ef88e62f64536819c80eb04bc00886230c422ec409780110c4a1884311864900e9066634485f480eb11cc4f78075075e30fc47e8c6503322902632c9eb0b2e2e0247ec9df0b2e2dd203ac3af00ea23f45204075947a01d45354011a4020042536c6c51ec128de7b0854f0a45236e5328a37103e29b2176cc17172a207c6114011825e0bb400888db0dc22d565f38a77185e25dc2d7822916a9236e008812f11b63194547848f099632cc6684ce38b823a8a668cc2f18064ae46114c6598ca305a655cd0506e9319653b89ff185e31946014bb1982e2f9c6178c03172a138c2999130802348040084a5191ea251c4b4467792d6251c47b40118cee0044370812f1e0a2ec42658a50976335342478757002e033c8fb921301221a041e48ecd078919de00886e1025e2ec478a84cb0eae023c33b4ca1809611025d8c6e1091607ae1a59250833b208415c8c4503260672008c12f03d60044547848f099633ac547848f099632cc05880b308e632845d88bec994314dc641c6b5107b1a8c3528ad6802307ac09780112516123239cc4250e5714c46e240118cee04bc8068011011e09bc18044c78bea2ff20ccc53309c646c4625831323e614042af8c4501ee15d42bb86390332475c3c741eb91b60bb4097847324ce320c0f58c1d140a098c67e8ae283d7138c32483af107a46c462592c9062603dc2af8c45098e07ac0cc87390e5620c431c4c8397a22fb45ec89df18cb14cc631c26321d12ec6622819315970f8c1ab4a41983a28142cb8b9a93df36e44ca48db825e236c6a1848a91b719dc008875b869646f2176c12f05da1d6c547848f0996236c53b8acb185d1d6e176875b14ee04044f74a2f8372122c24680b30162008c01082d30c0527be60b906f13fd1d6e0dc812f0cee123420e8cff025e06e433b82ed0eb5214e0df849c8eb72f9c60b8a77172a138c080842b0a0916465478ce3091d0bb62c882ed10a61b8c239875b259d26160c983c692930b4c1e148fd820223f4885906f15a123f64ef8db313d50bb62c8812f05da23f4547848f1906245e080877a91fb0bb42c88101025e23f48968916928f098c8674917983a2f6464184e3091e106c3558e2291fb040436d877ba2162b8a176c12f0b22040417681b90cee4b24239877b151e123c05980a70162338c370810103723b4415c860300260dbc04883c90962064c2108c451d8a2f423bdccd10dc23282176c12f0916123405984cb0046008417682d319d602c405981b90c050bb6097848d082a1074010848b099602c40598591037211cc71c860305721dec47e925105da177c6a28e8e9043312c4108c1091fb11cc36d8ed11d1d1dee0dc848b099638e42468021016202cc3018a51057211cc76886af0572312c0dc877b0a6638b2477c0fb10f523ae33c867d0be923a6752913a8b2304bc2c8847311d229ac8d8862f0cbe1b6c53e48e9951e123c6418a7c90a71a6c7bb45919ece16423e8c6890d2617d23b0cc4b0572180e0d8819c8b2304bc5358a8f091e338c3709232833b0f8c1e3412f825e067431186210c4a1b5464786030b222dac4a689cf00ee2ec413182e905d60ae419787d1032607140e3820910a63c145d38c4d18ca2cd22c8c603033a) (ReplayFast.packedGroup 6 0x188c2198a8f0962123c05980a70162260c04880130c0506a6008869d08e613ac3e3856d032606a47bb86250c460c4c173890914761f644c942e78626004427581a90d3a3ddc31086250f8e0b9c47a896904c616dc4f0835d12350b9e1898011035219dc173869d1eee189431189c50c4211cc4c084270a8a47744f442e7802206a4189869d1eee188c33b847304c6486c2db84eb05ce27861bc87cb0ba119de275856d0d3a3ddc31186210c4a064c4f88b8700ee25c44698b8708e626042a8867692e303e40e3467797ea135424d431380221f1c33b8313121523c6288842123d519de0d48011062619da3eecc790a2119de34e8f770c4218943e3896b0c2219da189c1a9002213ac2b6869d1eee188c3108625032611cc3ee85b723ce0c4a3eecb890fb227ca263c0f322150c4e5c48aa50c2244420d4c01109d615b40d58193249a1f1c18981a90fba168c478897d1812131c5b248f1973630245028b6511e225f23eec01109d615b4241848503520c4c92687dd009a20223eec7c716ca25f4310843309d614543ee80f30ada064c6ab8c08906f1704399c26d0bb506a618980110e6606a42198f5909d620dc28848098c4206ac4048f888353004427584330a2a03cc288852f035223b693886b4835300442198f5909d6145407985110a5e1f1c2b68621032606a43ee88ed1aae45e448148eda2f2296a3eecf0523a212c20d4c01109d61f1c2b68483090a18840d5924d035201347c4473386261ccc00884eb0f8e493431087dd151e12242658cb311da1ad435189708fbb00443e3890a8e67004427587c7249a15b40d585a3062618840c987dd0f7a1ccc5478489099632cc41b8cf901e6071c5968077137d1cce31084eb0e6620dc2888cf9087210540798489038e44a4038890184de240241bcb590d4631e23dec62109d62a3c24484cb19661ef441b88ed8a5e144467c843901e644a41bd85c111d924061668300906f1ad43518bfc90531a8c5c747dd802213ac3e3924d0ada06ac2d1831303261f7451647338c421cca3eec47310521f746268a3d00ee2652414c4c714c11cce935826f24ad131e3108d5701e614544148439082a44a4259c5c104de176a189c0110f8e131c275924d0ada06ac259890113c2288c507831312be24e447a826314a235c4210846508c214442cf82110a92215a189c7c709d615b40d58a0f06262d244de8263128e35c4210846508c214442cf820d0a922262189c4730f8e13ac2b681ab141e12440c983af01fe27a413184eb0e6503fe8d88c4b062631346ab80f301fe144c28a852f084220dc6b880bf04c634f491b807c9447278400887c7098e13ac926856d035612cc4808a23128a23d4515c263084e35c2511c9e1098e12cc2398a23165628ac4de4a23802213ac3e3924d0ada06ac2d189e1098e12cc2398a2313d22dfc515c0770bf1288e275856d032630fa4f0c0110f8e131c275924d0ada06ac2598901032625a44f086e11e0a16a4104855111a603e40e149e196a21f1c4b484eb0ada064c5fa8d5701e603e463085129203064c239899312022784507c6230dc218e678286390b5127864848a691456297c8a8820f0386071407982e1137314542108d709203242451581930b4628ec52f88f180ee3132418c6ad0d2d1cce6b887cb06f518e62a88901046912ce263801109661ccc31c80110f8e13ac2b68473009a244c3f48c4b106214bc15c8511084210d46b884cf04ba23c41b682930b8a096a489c9130a5e14f488989568c7318e45a9866b937e18444a3463989d611cc33589890a5e144421086389313184435b466b89d615b40c9866b0dc23c142d482090a5e15440e281c307e243a407c82e310c119ae275856d0326262407985130a5e19aa4c4c1c71aae0dec1bb89e10ce60b8430f466b8d6a27cc5fb866b041e313430f82df07e11cce00887c7098e12cc399896b0fd214bc4c047e9a1d2098c47b4733898e12cc239801109d615b40c987c7249a06ac2d187330fd216dc8f38b2c8fd32c943ec89b88e6700442398733236218bc3de89810a5e1fa24c0c4eb0a2233e447ec415009210fa3f4d0e904c627aa3dec20f21fe0fc2399c4eb0ada064c239873316ee1f644f0473389d615b40c9820f189a355c1f880f30a2614bc87482e313e512ce00887c71216131c00887c709d615b40d5924d075e12cc516862309d615b40d587c708e61ccc3de91b10c5e298437086651e0a31ec2d447bd94b21b8463f473389d615b40c98d5701e6144c28a852f084243b450786398c2247aa259c1930c9211cc2d187dd0fd231346ab87bd01e646c462585130a2a20a4189852f084212cc8f98d710c721ccc69e47e994461f644c045a38b461224011801d002e20742a884ce8b471b840538f050b4616a23eec98914621f6603b849d038e1f2e21080f30a291ef651980771315131e2638625002213ac2b681ab249a1f1c16487bd152a189434e8483090a4954275856d035649343e387dd0fb218943e58f528fbb11cc41288fd17ed1f6631292a08f7b120c24286250f7a1f647a947bd8906121431287dd0f7a3d4a3eec6250d3a120c92a84730fd21f7452c88fd990e239c8d847e98906121431287e91eba0db495644c78c4a004434e925509d615b40c987c708e623f42638c6516a216dc30f82b9254635c42108a930a2a))) (q (ReplayFast.packedGroup 6 0x792301cb7b13ca180c46243a98aa60ea4388456980221a7433386db0f7a13ac097856d03261f1c07f84730ad22404513890514ba083c7bf490189d615b40c9878f1012130a097c12f0ccd225607980f919f220d62a98864901320242758b4f112a26ec1318834912b03cc07c8cf90aa6225241ac1c306f2083433988950ba2154c66448099aae03cc68b4667802203fc40486670f8e25dc275856d03261a747bb862509d611cc5ca87d913fd199e00884eb0ada064c3e380ff0cce29d4513890514ba2cdc46747bd8c4a47da2b4c6210ad1199e07f80110f8e2024926866710691e3e5bd895b0fb22792333c6210f1e105421c8489009a0094053866712021e3c0268415087200942e084eb0d9a1a741b686970d4210843de8b9312ea30044e289fc8f7b33b43de49c589aa34ca3decb450f7a256a3c7c075091202b4310878f0c42261653685e0901303fc00884eb0f8e15b42418485249a202441ac83518051af635686bc92e327f4489cee115b520d66178c170c2214f435b480989d60134311843310123d6428a84b10082024405280d10fd3191c331478f804a06a62e085d881ff06a400880ff0f1e123420d817c8f1f1b6c34e86778c4647da301c07712e106a600880ff09d605f20ccc2631ae105f62a38afe81ff004434e86cd0352353407f86e11e0a16a42a88b090916123405980b10046008400b841b082a2134489881c81ff03fc53e81a901fe06642468415083a106c24584cb002211cc33b86030f1e14540be87e905720924625861f0b76303a3f4c625069602c405983e305fe073c1e346038352066424584cb0cee1e3c2468021016202cc07f84730c060ae474781a90332122c26586770f1e02c424680210166189420a841d0836004423985df04ba145407991ef130919de0d4819901fe0044246841b00ea19da3e1c2a10bf907c613189e0833303fc53e819903e2023c311801103521eae6788d4d0fd2496a0f8c199002203fc0d484e903e219de60e85b70cee27843c9c263140919de1ae8ae283e30c4c1b6862308661f0c28a84b1039e0f220ccc01114d2188c07f81a90cee06647178591138a145425880f300e21e4a0ccca6908e6312c15c81f109da13bc0cc848e83e311cc5348c4b057235343d58435082a123c05980b103e2157a3d5ca690c46145425880411aaa02440528c6f15951d6e02080d1012119de0d480ff0022188c3ad8e2f0b22271428a80f30cee2fba3c9c97d18123f9c5b247618c4600446788d4d17b61eaa3adc01114d203fc0d482e718390d96108859a82fb18942ec40ff81fe06a40be848d08e601d41b28a6a833302c4059860282fb004453481a902fa007c011848f016602c40cc82cd0eb6180a0ccc1a9002203fc58481990ec229848b3883510f51d865358a610f264a6c5384199835205f4011848f016202cc00f801114d203fc23982e70ec229aa0bec0110352188c6a6817d19e206640478a2f0961066600881a91a9a188c0be8cf121d629a471789c50a22157c24780210a9220720bec01101fe06a43118d4d02fa0c4c5358a8f21d6373c2978a7308e616dc1898a691a9a312c15c855f091e10540cc92b486cb28643528365236229c4317866e8c3b24d415b419994e6188c6a684730962145408781cf004a107430e819907212a3e0458bd4880329cc01284150962073c28a4391879245141e2431394d2188c6a68433151e1f0c258848f0116157a0bec01114d203fc0d48d4d08e60b9c53591b1189618bc15c817d0d2a13b41c890eb091e100405980b10c8105f60088a691a9a0c4c21a84150abe123a07fc1a9002205f407f484d8dc61f7c7828231103905f6534848d0046105420d80171a9a05f44268dce82fb29a42468023082a106c00b80211a9a1b8c40e85150a2205f40bb8cb694d31a74528c6231eed244e28a81cb0db2189456540ff835203fc267466b891a105420d891a899f123420a841b1236004207fc913002206a431180ff099e29443358d4d08e646c4625862f057229a4539891b082a128c517848f016602c40f847e9945e0b343ad44cf8022188c2678e2f138a246c2c8c69509de0e4484783c8899f24ec2398c4b057246c431780111a9a1fa42978591079a0e441e383c308020db426749138022244c584c6230d3a49521e5c3cb078d2a5608b929494a338bc3ad4913835203fc4898a51002129a634a917694a3353434e86cd14a213a48b3891b14e6339c2518a2f0d6a45e400f836d0d421af46084a51886628ce274891a9227004431189131c5e188c957896a9227004417389128f872a3c3e18982945f325c6e741f186da40a207fc1a908e606e40f885b701fe122c24680b3016200844c2c60307970ae430f40ff80221a743119255002207c40d48473236218bc5e680fe8627188c258851500822cc404840ff862619ac23985b70c3e0ae424881b9075e45941e68391130a03fa1c8c69509da13bc1c883ca92371444426c5150a5e208607988ec862711cc5a589eb04c64aaa0f8c1a903e2122c2468313037202c405980210c060ae420a841d099611cc42682491041213615c862508e62132189ca2f03e306e4008869d0c460c4c8fb86e103e219dc48d4a238a5e2c3a507c46b08ca116485149c58c46128c7ce491b97ee4a845a946778c464aba189c01103720b9c2748b0885cf) (q (ReplayFast.packedGroup 6 0x284218843909d21ebc35585a311b502864ad8439086210cc34d86cd08020d9c09183850712175c13886d90142236c3988cd6880310048b3895492f743b450549778b7618c430d49738d4a1ac24b2c5fb0bea0a54321495b8386100427491670a2a048c4aaca7d1ba229824a6c58d24b1250e05582d29237102c152840c920b20a41e2890183ee0752479c8750789236e43a8025114b068c1c840a183b6075490181a30142009243ac36d06de009212ac48b04aa14b2414c1d503b2033c11e4401880213ac0d385710f8e13243c885150a22146c2d18b5507211e462198499882a1222200c4010932453c43a88a50f2220a45f68c2f08422132452c4010932453c43a8573170227ac5e88c09180611d487e8a330ce219d4210861f093a0b841ba4875838610e421884e90ae61aac3c085470a26043c01285a38d361b341b685c10d2d164623a8784893312643c888290b4616445f645a3886610842d18591109b22545cd48298f22070c274851501e61dea3c8c84d14661084219853d0f2214f443a882917d521d629e8433084221d444ac47523b921d65cc88298c261ada3c8c6af104220a43c88475093a01c40ec81930d6a19b42b148298c4220a465390e8905320a435a484d8a7a429a41ac53f1945207608b89ee8fbb14bc28b44998d9a300c5e887dd084210cc5c084750932135c60387d91812459c4658543101343b456347dd9466070c60447d98c42343a3e2c5bf1b3214523c7c5d91e4617820e1c4e90385100620084c90af61634337c0af040a0d5a200c373080105f60be840101fe11cc3378bc9237e1e3c5df466f81fe05f4200847317922f2c8df8bbf0b7a1ab455986a50ec219ba3d5c69b0c4e47da200c59102fa1eac3e380ff08e61f148df84010916123405880210836105428a80f3022e050c885927915ad1f165708c312202459c47147ab81fe16446048c07158e1a944bd478f8b7a1aa47f087618bf6132c19586428ccf19cc1ba465b8a9e1c4a31cc35d06ee0fc4079820903a9130e2148c1682fb05f426142e7878a0f24192824083d70b9c4f2417d8c7207ac210817d0cb62f1421089770202343232dcba7242e256a31cc1eb082a05f432d86270d7618e42108bc50a6237145f3463982fa07ac20a86390cb7323c2464639974e1084239862709461aec5e784e320421412263c0771fcd07ae263817d01fe11cc32d81eb0cce1d842398639020248e4212874a8c73250c21286388ec33da48858ad88ccf2f044e78b6b129a136403b849a83d707ac313865b098e05f43668667178a30bc68e8977020249f45af466b8666195a333cbc50a6647e44bb465b898e05f43e245538b7a1772263cc8f03d703fc2638553091612340588c2f0d5607aa2a9cc030d361b3431386d90aa61b7c6174553a396133e61689ff16be308c749860921c9131e0be8c030ad233945e244a1898e07520bec4cf0f8e13ac2b681930d3a03fc239866702fa154c3358421094218b431c87ab0e961d845c9463992861d2c4b944a188421a7425086390cb61d863b088088c7323cc4b9863912c91d8636f91f68cd7133c27585110a2a03cc0be86670a8e27f48378c148aa705f433384cf01fe2ffc4f28c0117e2183c2a9842124a5154e27581c38a8e14420bec66701fe133c3e384eb0ada11cc33581c3084210cc3b0874b02fa2e4a0e1c4cf0f8e13ac2b686670cd6064c23985150a2203cc3ee878f038608342a987d9106a27f22a9cb930aa622923eec4cf09d61f1c2b6866709d6189c28a80f303261f740e3807109611f76288878f8a8e25d2335c19309d611cc600878f0c4e10cc4c28b8a8ccf03fc26784eb0cce19ac48d47ab972227ec3ec89728cd710842af8c1724a627fa333c0ff099e1f1c275856d032611cc333878f0cd610843b0874b17291d865c889fb138a25ca335c4cf09d6246a333c4eb0866246a32dcc2b13fa305431cc2630c1e174a267c4cf0b4713a42d14603882a12322d1c17d185d1646274817c8abf184c3088c12899f03fc60184cf0abd15a63528adc8abf14f452744cf8cd61006313843309d2176421985150c4e353434985c1083a0e4424780e3016210040d842eb88660b2434887dc859310cc0f2c6270bb104be12e82ea81ff004434e812f1a9a03fc3708b090f7a3c142d4848b091a154405980b10046008400b841b082a2074426851503962b2a07fc0ff059204bc0f2848d083a122c2658075099e29d47b588da899f0b2407f812f03ca123403a848b083a132c35782490cb50b2609781e5091a106c07f8011099e05f4246841508360b22267c1e5025e133a0f2c0ff03ca29da164c51501e63aa20f2c01103ca188c2af8a6901fe15a41648b5f254225da2b4c0ff1805157e0f2808f0c46004409787aa83cb079407f84c3982e0ea64ff831384c633f456e42e784c633f456041e58c4604bc0088433096229a46a681e519e2496c86582e70ec2145428882fd04de157c247802112a90b9e6a68591059a43aa0f2c4330c4629a417381a9062504be008869d025e07945348f770c4215144c041e5802204bc37084eb0ada06ac92687c70b46188c31c412f802213ac2b681930f8e03fc34e86cd08e6199c36d812f0f7a15a468e86210752079443a890514ba08347bf41e58986180c27581e50fb22254432820d038507965c288a501f2) (ReplayFast.packedGroup 6 0xfd48e780a70fa60864405495b8a6a328a402c33316f520061cf8d248faf0e7469243658a6a0d923d7c4c909151cae13d85dc815b028c4c1401180222d3c1b39183002202b45a7804d07ef0d9c3138a2f03460a144f785d90bb610bc88140ad814202b45d680ad0022289a056c0a100222d1400880ad17da14f45c840ad814200445a78367050a2c940d180ad0c4214c439c880113de3f2c6e240ad981e0d9c59281930d9a1ebc2de869b0d5a4a1c34b84f3139d0046008923d015a27941fb842f0fae298491e80ad13ca0fdc21787d700220284525923d015a27941fb842f0fae1084008872b14ad1f5e313895b06ce1ec41e481fd03461f5c4fc8cc28faf09c446d40ad8fae004451e923d01591f5e91e8011014212443eb80ad86ce0a140508b25033e068c0568805139e27e600d88da939f10f488185dc900b13cc40248db804a250c05583e30f61201634d86cd0d5602b434b4285823e0a141c447ef87421b0a3ebca6114ae1dbe39c8a4a8e67122400b812f825a2c22008c373002248f4097459d9612133e02281d882fb135441a412f8942028409781a7191e27842b9866f0f0205f44c186950d120dbc2b884c90fae122436a859d002e1054361915f03062014584412f825e128405084cf18261dbc2de86a90e661fbc55d8ba106ba33f41bb825d01fa176c46086d5118b0eac36147ef8b7a1fbc46284750e9610842ee825d19fa109455948c5954a2dc467e84e30a62097489184fe8fdf2f2439c8b988edf304c267812f01421dbc5ff87ef09c623146138b8f13f22d6456b8aff0666064c31c48c591b60d7446248dba33623165708bd515491fbe5ba8beb17c2277c59f84d90c6219aa3d7c7af17d62f844ef88db167d1ebe46289cf165a2bfc5c788db138d1dbe609812f014227943b783f70842308c21781a3033e189c3d7869310ea176c65687ee8f5f189c4f2895b07860f8c05587ae98471cac5df8b3913aa236c5e443f793ca189c1fb48c5977e2f2430488c49827308c25044cf825e128405084cf18261cce25086a90b7a189c4f28732899f308c267476f8c4e1dba46dc60911b5308e36687d898272f14607cb950e722f9a5ffcb7117422efc5e48bd588ea46fa5d3c983014607dc8e74b2d965a2bfc59f49cf97322bfc5f548c5918a27524c1c3c91a360f1246dc4db21c923165df8b39179218c4412c3330ca91276170849c900b357c2ee478f8306317a097c4a1247a04bc5a589eb0f1e301c1998639158d1f5e4f08bd48f1f27843108a2f0bb60d6c947476f8f1e05f421780a901560f8c4e746bb8d7615cc3c0817d8c4e1e3c21b876e825f128405081a7025e1b7c3d587d7175a064c0be47d78dbe2e9c560835d0fae447c462412f834e064c050812f18062eb40becb8115fe2f42097c4a10d9a189c687817d180e069c4f28193169620944f5812f17a11cce39991ca825f138c4f783330ac611cc31384ad0bb601c4097417d82fa028440289e50c4e068c254842f0f5f1ebc46d44a1802229f425080a1169e069c0088c8f0ae6292c607898297b71b542074983949614cc2cd459d8cde2ffa250ca61002300440508b4f1306323c2b984a11812069c6188b9b09b2167410481d709e201c42b88473093512860508b4f191e15cc008898317b6069c05084a10a66166c607c20922360752250cb71181e13642ce8ab304121282607c53d17dd2f6e5ed929f158d2ffe8e780a51595260e0d38621191e260c34a857100ea2fc6264848893070f241e2832513052fbe8768aae97b702845d64bd599fe33642b84bcf8572186a50ad0ed14292f0614985fa972343b455d4b8b8c4249aa5c2c6210bc12dee10883f096d743b45044b4f80222d3a5aac42514652d3e0508b4f16aa2dac5bbcbed0e722e6a5b5c53321da2aec29990ed1b8a10945524b5581422d3c513ca2718112d3e5d68b45979614f459bd0ed15652c964f0875907220054011843d0bb92c260ea81d9019e025257fc4e321e5260e4c182d314db0054011843c949f11d404e4a338d6a19b427f4a2f93c21d642ed4a2797a227ec29b8dc4941709f42f049fb884a2e024f7c5c10b7e236a399c42f0e651dbe4f086270bb2176c217914911b51cce3b7873311b51cc629c84ae880314f45d243f7880206a466588da80b71a943518aaa8023004439889e513c21eac31385d90bb610bc3ac89cf10ea0fdc1fd805a8e63189c00880a1034e067c0d189e5015a176c2ec842f04da44a446d848f0b1a01646c38557095a0e9439849e58c4e022c72e49bb8a7a2eb24a6c531158905f62bd817c815b068c0cf81a70b8216fc894894d11b500463d586270dce00442178437015a273c4f085db0eb21a543448437085e26ea4f0c6930b820e424e7c3c5078e0db44a149bb8d361b3434b8875015202ac1f140ad8f561b9c0088437085e069c0cf81a3015a26ec136804d11b526ee3139275198502b6313858d015a1ebc8944985930a297c2988a48930b14f429b8a3e930314dc553405b80ae016c15a4731839e07340c380570e6112be4648531116d0046313878f0c4e0284008857b095100460d186270d361b3400884af011617642f086910d261a1492c87828d77189c35d880a92b7286c4a1495590ea0f0a12dc01b04b60b3c05a49439286236a3d7c26d19851cc613688da8803353425440a192b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20b68b38864902b43b44d1401d803a14f44c4801c8fef1b8c74f43af834e0ebc647467384c619ca00ec09d00f6007453e84e90f2619ce1bd837501e619cc5ff85148f6b108428b43af8b16260a00ec01d075d1ec6135827911b500760918389003a1e6c66b852f214d1e6e12e84e9137100760918385073601ec61785b70f62048c1c2839f071209e4135807b0d8a00742c490eb0a2a1084216884c803b00743da87f7128608443cd83c28f6301ec09183890eb2069c12e86c5102a1744210851509da16261358279004915de308894712e62862280d0ed13510ebe1d7809c89431ecc53d447995fa43b441689a8875f0ebc2998988875f27545af8ab32202200445c409d80f6004404e8c1c84b7069c1e48759072209440d383c904b2008c1e283d9191e13c42c4857104b6455424442e9874a32e204ec07b140a01ec04e874300f620d404e92d114f9057e0d386950d120dbc66385710b12162c56580ab014a0ebc2808489002e2c2404a81d702ee057a04ec07b013a3022172c6230961027641a809d05ca01ec17443d189e6170c41842e997da0d9c4ad839b07090b961b388a4813b01ec502807b106a2b8c61784a112261e943d8819305720d9c0dc884110862d945f68597013a11e48b7857711760f444ad838904ba0ba41728d71017a00cc917495b81e604547d888e492270f3445dc8bb04ba26ba45dc36707120454472916d16c912861b381a70f4a0f244c183cd057219bc2b7847318961282452c1a70eb2450a41ac07b17951a9e3538a48905b098c8378a9f21d1201629990e91b8a172c35b4781a1da266a3b7cc6312f51d0e4898a748d773b84551466b8e861c1a2cac42b0b29164e12e8d7089432d741f68211100223720e1c2790711067615c862f0c3504be6b884fd06f501ee097807b00222fda097c12f00f6300a097c19d094204bc03d859313d6070c210866b1ae1164e4f585930d761e8c2cb826314991aee5188ee11531164e2c98a3e833b1284097807b22d245ac35d89d71382217c4e4853903391aee5e88bad0b2e227c21485391b89128603d89eb094201ec3358ac719fa2982250c12f00f645ac1b386cd05da1aac5e886bb1752138c1d0838509421b1a35dc6bb0c1e433a362c01f114919ae1318a608c73022c0ed4593939215d67708aa6825f1a6436681a70d56323c2788b8f0ae616242c5821906ce0dbc3c08bd50dbe1b140974501834e12145a78874875f08f41fb407ba47a01ea1d4c19303a905f62a38cd6825f050c0979155016a0f5c1e392db074e1022097c6ab091214a400b8547025d02861b7839080f700445ea807b01422d4c5ec8b890e7205f45db916711a9028605083af075229da1d7c07b106a02841d785750b26280c36d85010e7227522c9c3af00f620d40508bd50aea30fc36d850114561dba2baca3d172a2e644e382630db635c4280842916e10ebe5ea80a1075d1406355854722bd028641a807b0a02164c8b586ab22d215d40be80a11171165e23a85968aeb15d45cc463582460e122c9c50122d201ec5ea916b0b25165628387a301e609741c4459396ea23045d084d512b5140641a807b0a0245ac2c98b270e722cd22c9c59308ea478a2c9c6ab165215d636d87ee8a032f5403d8b21167a45ac597842b0d7635c2189c31314ed0ebe4ef8a5704c633f455d438f89b2167a03dc0110d9a0bb46268c1b189a00442488bd5117620145a98bd922ce0ebc60b89f314d62edc199807b22de064c31c8ad080f7138c199882f105a15dc2ba85950c6a0fc4109859324be14048eb9245071e01ec622861718d51656199866b0b2a0fc2402cc4d00222d4c4f9880511a922ee626801117aa45a48b58b5311762edc8b48367144e235245dc9d9100a22ea626c6cd05da2f5441a8c3f97d6280c61f8a7b04c633f45704c3f86ce45a48b588e3144e2f22611c0fd124d304e07e837a906b1aac6098834981f153c3558c0e96bf292c517c26319fa2aca41acb5f145e20d44344a2f945e2d7c402887b04c633f44424a2f97aa2d7c611916b145e21a48b589d50a6a30b61088d72945f0d9c3798209042222e42718a2f22de064c1e481d7057201c46354a2f8b2628ba611c9df100a23025afc6ab16be304e2a78c0f87561b1a5afcbd5167e2d7c4df8c0f168a28b2607c89b06ce45ac59c8a27944e3ec235dc25d0d752ffe21085d086af075441480af03ee0d5a5eac699034e2f543558c8f09e2162c2c48571171e12241b3836f002e10545658b090386029409680950a9e075c0afc15f0a512f560d386990d56323c278858b0ae615c43c08485171e21d40458acb169e356c0eb4b8f8d9a36941c84b4f8226022c0ec4b458c1e251a41ac4db10692cb62db861a964b005400f812c945f1404513c0f31a5127e6131837493df181469549e18a62273e2148dc48a0703f41318502915703f488547d384c61e8a399c42b23d51aee1d086ea894303cc7e043f783aa075c020812c81431ce445540118022069c05083f709421aec1fb80110942069c0508c8f0cde1ccc4c186950d120dbc2b884c90912005c584812d0a9e14a40b186c68e67028464784a1034e278434d86cd0d561b1427885890d2e15c41b7873287ef0fdc0088367034e1d643d283c9064a1bac3e98c8f0cde0f8a1fbc011034e0d9c1c8801b07ed1f4e0d386cd07b2) (ReplayFast.packedGroup 6 0x1d0e07181d68627135418946778106075a306c4f90ad9165e10283e287ef135451c4313884a14c4857425b87ae2a120f5c539118101ee008801d0a5e19bc03d40c5874e1ca203dc01d0a5e004406286e10c4619dc2d885a90d02088403d8983039a057e25687570902449a062c01d02be03140f5825b0a8620b212dc61104b507ae00e852f02be03141fb81eb0a86459c46f425b8a5e13a447841eb8a5e1ed42a1916710f503160af859704b607ac4ff85b713aa26544d489df0d4a031212dc59702be0074189853704b618345e447198a8621b22cbc36702be007440084798a6e150c45c415f82be11e42cb874314f911e600886dd1ba600720afc367003a057c23c8bcb100214e447244a18dca08bc2a285b0803b004400e871909411dbe7a38de708ae3d123a1ca05168a30c238cc545002219be372915c8943128400e86950cde144c08b836f0d8b1a242cac52915de148a250c66f003a004425086e10d0e4382250c595003a19bc250882119ad130e3528ae08943165426184a08d77069c2b846878d4e16c22cac4c30b2a19bc343801c8d4f08840e589828d0f165c274851114fa10843c98d708b2b19bc00886dd0b2a1a248af459580221b74337801d0b2a43840e585b08cdf00742a280108c37029405183e28b2f1d0c4fe45958022260c3378577844216ba2bac2290b61158615a890d055d14063028c248987057c00e43f786ce048c1c48759033e1b143d8851282bf3614008401d82be429c00e4319907a1ac20afc01d02be15dc280415f8022057c117831906af0e6c65c4319803a2cdc8768d8f15c1057e00e815f06ce0c641ad8805119d0c6618c815f06ce1a0400e801106ae1b8433b83f7098643a413187811b8a43b421589968987270c21584c31b8a261a261c5970edd0fde00886810dc219dc2b0435782be0d9c00e84a118c643b43d989a48633057c1b3801d0c360c620afc357003a057c55683f700221b8434f86770aea2f9c2618dc482bf0d5c00e86870b2a057c4e787808b2b1a1c4e7801d06ae1a1c0af876f00221b8434f86770b2a43b45524687966e007230dcc6316d5057e0d3807b0792057c4c14575834e2e9c1e2431f863e0f8a1fbca7718c627fa1abc01d03d60fdc1ab449d8b120e0a1fbc7b3139e2faa1d7c4f3241a107a1abc7b317dd0c66876899883d70ebc008401d80221b3400e86950d020dbc1b3849d06321b8433b86d90c360d5c2ba81a70ae2375c0f5435793a62f0c5b78a2b149107ae11786e1034e331c2c1858107ee07ac1ab461b80221a04370867706ce158435385758aea25c430d8a051b8a10ac35d461b93ba1f4c5b94319803a127418c4575947629d44c9859714a90c6600883af17960c6400883af0d0d15861b3836f0d2a00440d38cc70ae2160c2c08acb0912029400b91cf17f22c2224ec0110dba1a242ba425b928e292a00ec01104b6186c1d7849d0ac22f94271801c8ac3096c30d849d00220ebc4e789dd16e61e8c131859514a9127612d861b0022274c5b78bc3075e2e7c23a85b7084e187c24e8d70875f15fc647425b8c3615841d7825b17951a1e4e787188a0728041318a7884b70044372825b045e1b143ef85b10ae615341fb819322de277452a8503117d15861d7825b0ac20c645e14561875e2f2c12d869f14a21c6427180110dca08bc3ef85b10ae6146428d8b8f032615821d7c3af0d0e2f2a38ccd8f17d11a1e4e78bec8c3734ec00845758a96457a23cc01107421ca218cc9cf17c907ae3c785b082bf004405885830e32202a04ec19f0cdd01ee31180110dc2069c03d801b072101ee0d38687078a0f248ad85810b06353a00ecbc322622e4a008c15f003a004404e807b17ea07ac4268a59157a07c62748a9a83d7057c00e8011013a01ec5fa85371745027604e853d02bf004404e801d21ed04be2dd861a813b004400e807b183900760af801d06ce02740f58a5c813b07c43e3809d003a0d6c3e5409d83e202740af812f02be27aa097c12f0ae907c60af801d06ce298204ec09d1012057e00e869500f6057c0f883190a5e144c08b853d0a7e237218cc01d02be0c6423c835b100b0dd4131881488f30c640af807b13fa07c400e86950ce50c660af801d06ce01ec4678a7483e3057c00e8367013a07c42998319148907c60af90a70139057e00e835b0d2a1f1c0af81f102be1f1c23c8533145e275223cc15f0f8e00741ad89f90a01057e3e3853d02be1f1c00e836708f2089c17484a088f31f1c00e83671ba109563d7825483e307c423c43578dc60d14207415f8f8e007434a815f06ae19cc23cc53d0a010d5e1b3853d15f9057e00e815f0f8e0d5c23c89df100a275223cc357003a0d6c4fc4357803a0d9c3e383570a66292a1abc4791495057e1b3835702bd219611382e88f8f1f1c04e801d06b61a5403d8a0503e316dc0f847c7803a0d9c03d8a7c86af459c1b7836d0d2a1f1c0d385710b160d5c565812101560294012823d090a02540eb47cb89d218448f587cb06ed1e6e35686970cf7170c33d401d8f360074432412f84c604ba432c9eb1dc22b1a420c5c517811ec627687b08f37210400e879b14c221362978c488f3721043cd801d175a298429d8801119521063cd801d101120d621685148f37007403d8a5f003a01ec04e8c0102461e6c1c447b584c60dec6b880f30f69)) (q (ReplayFast.packedGroup 6 0x694591476b8312175400c842f0c42330c3b586850d2214bc09f85288ed706242de84211906286a0c4c019032e188441b842f004a041c0c484f9034a15c4386cd0103b1062600c81970c4220dc21780250bb60044055869b0fd200940c483dd00e612b43868085027e13d40838421039a03c434485290a5e1b044058aeb056a0cac10e84cd0ed5202e12e8663053217dc641894d1b8a268a386c3dd00e604fc27a810703aa1c34405818a83130aa42568189027e13d408381cd030603c440ac6890a5106261ee8073027e13d408381d50e1a0624405c1930d2e14bc21b47e9827e13d40838019085e0044680912703b21dac4cb8193086f1a8435a8b6a832f188421b8a0a8157188451b40198c4220dc34d819704ee0d2c957926b0bc2176c181868b0d261a142df8045248e336c58a80ab0032241440a86628f07033404a465d8b7e10c42ec4509845e32e204fc84d19b60a9c14c809e800702f400141a98bc2176c2df843c832f18843c181a91eb210c43e28837032e0f86026880a832f06a43c18f59086216f43e28621106e065c4ad92870049065e5af87830fd218ec515863d1eb206a428785090c42197492384310f8a20dc2de869b16120f84039819701da20c23f4c65d0cc51e0e32e8621165e188441b869b0c4206a432e804d0cd21b3c3e290eb0fd217842ec85150d261a1408787828fd306a402687c50862202c32e81a90c42491c3e2850f22ce2d3c0ed87e9014a2e623e2c6210d7b10e4505465d8c421af493582a7054a0b1c14c85bd0d361b6432e8f868d7b2e5415382a5058e188434d8cdb172a09b413e81a90c42013435e85d90d221f1235ecb9506a6013415282a704da09f45af834306aa06a42188b730d7a14bc40546bd8d7a143c54246bd809a025435e8225138d2e6604a8b0903b607cc11e4b9586860d541a981a90c4217842ed84390b820a5c5b98b93875a24d41594b73a2ce06a25a7ca7501292cbe3708668900b475c37f46bd83a627fc5b941a98c421af450585e10bb216fc345825d03521a6c66d8b4f009a2cbc4024b6b92261f7a35ec6bd0dc218845b5866896ef17cc34b4b75845e076a5b5c6bd0c421a6c5b585d5054e0a6467f809f19b52dce0e98ae10326222446f886913b221ea5b5c6bd15fb188434d85db0d16336a402c80521d22bf2542d081148b41b422e8e42938f02d492581d88d7b452c3108cd916be1a6c5b5924707ba2dcc12e827d0baa09b40268cff06e201cc5a786bd0c422dac5af8b730baa33fc66c869b248e0f74039914b04da0dc434b86a105ae19244e38a450a3614845ba907520da405482b8f3d00de015425e831103da29d481b9203150a3aec83b80bf23292dd6154851b0e992dce34d862124d6176c34586930d0a170458a803f05620a5c195866296d7452c3108cd916be1a6c1aa834316d6097413e85d504da0a9c1528b4f087a33fc1b882c70f2a1a8402689c716e315ac2b88c3d03fe02d25b5c35524060d4c1a186210d3649ac2ed868b0d261a142e08b15052e00fc02482b3075a076c0c1874c938f1ad44e34b5f8c421a6c5aed2550021241643a8904969f261467e87c793021f1a3c0c4390f012416875890500492d160528eac967b07cc0db4b3783b6075c0718d5e8fd308943f44b35809204b2597c95b004926664cc8b64965300940d188f2964f13cc20f4b23827e03c2014c0291c75065e0db80a9004900ce0198196867f0c04181833f05b12c860fb898295e715fc6454ae19db238149128dd895970b741f54ab1886213b428a4aad8d5a3b3a553c6210bb52a7e80591971f912a1680a903705be3aea53ac5650cc5297e0db81d694bb16342bd8a51840a0f12526c1a3021a0762522c62119b215ac5d88a2a80eb01d45d8848e9463045411e460d834a1832517c31b05a928ae03a8488900b201450d4a279fae3aec171903694372f2c6e28bec94070d9c1c249ff83f603a40a149df83fa06da4ecc2bf24391f5e1b387d693af105401249cf8a7a14dc57949c797962ddc60449c393863bc46ef814d1db920164028b9a9387270c6f681531e59270e0a381491c1d270625f8b229287250c4c949bb8046007c36581b7238202c44dcd2cb00e5268e52a91a51601260629e898093370cb43234913922628124cccb1d079e2b8a4cbc52f0a55262624284a8930f38dc81f8451208125ee7dd8e04815744a401280ab0fd1256e27c81a512b625c65f8857092b715ac2b68489034a44a20d0c1a10ad92416405810f034603c40ea816b1209253657c91a51491251e2838bca800b420c840901520da41d420985e50c2e00120c3c833030d250e50f82bf14e9244e61782bf1639146622a846f1c7d093e28c851b049d23c62ed86930705236e2ed86930b7e17041c488cf821a009245fc36906d600923c0c4310f0122ee4f4853113a522962c38f04909b1b8466d8661230201ca1d9d02f213a0ecc7c2478182462132398c781105112be39884af0a7e2eaa426d1c307120da4012482d89aa127a410c12307152056310832714360b62405d0eb004a043c28947b58f6a202629b89ba900b10945e547df963a487453e47d3811e12b23e5c11507151f1e4a68ab08f6b2f2c2988c088f67415c81b83e91f351ec61e788888f2713545cc478f81ca039c34b4225814e02c411e421d844a08723c0c1f903a9) (q (ReplayFast.packedGroup 6 0x38a266ac6ab0d8d330e3138cc29983019c1814cb384e61f2a64bc6251a1d0636085813f0a920632647c4332522187261dc30106063b0496d4bab804213dc19dc571067615aa4aac9cf059a25524e7c025035a23ca43ec36f1abd0eee3148439077521ae0688092908b1704137861c86c309cc17e40f586c203d41bb415798ba055c6d7478d81a6243225cc86b10fa040442344b78da61b5c334415788ae36720a5c14b196612e427e815701fa14dc34c869b11a647ac46e41578a6e325a0a5c14b0a7e12e40a586990d3a14f445b414b82961a7425c86991756150c456414b89721a7445c84b7097203cc0a5815502ae2114033878c908b1a6434f8b7503b20eb44ff8cc08f1b1a6434f8c47139e30ea38cc22f0b5912de25c869d0d321c6464784b702021e3225bcc8f0d3e1a6425b8844991f1a6434f853b01fa03ec484471989721a7434f8c8f19ca335438c4ce5991e1a742a1884a99ab12e4647869d196603e4888887c897332cc66a806319ca1a7434d8441082a35fc0a282ab02fe0a8c0b68d9d1b4e359c6848d3919a601bc25e84b899cb32cc6c9845f1b5d335666a8cb308da36ba671c297055933566598c5c99a3035c1814ccb907a1aca174c23105d133264af8101175533165da853117e932de29b853d174532ce22c846b1b2d329e469860f11c1325e34c869f0a7221e2647c6990d3a1a7c52488b701f22542641c95101fa242204fc09f0cbd31ee06881da98df3fdc79f839320b531ae1e790e307d60ae495d47a1865e1e82632c78f00491c062b887010ad5318e13191e098c30b341e44941802a250262fc263234931363148302988b09dc31485da987f034c11b4c258866144204fc4cd013d29460ff8a5080ab013c02880551bd11e0e1f4830b0f0d006e011801b002a255201cc0390f0516e64dc841500e5108e870854507df012428842678c520fba006c4cd17cd001e171800d000e1d3c92286f90a42099c2dc84230b99300631385e097ff1ab4420839700491c6e0f180c90e352fe65fc81bf03763a625fcce8d03823d7a5f7ce7d1dda06f47724be98702103a5f3c32d0c8505669158159029a3cf25eac01f024d2f0619482b09763058c5774ba79e4a115c790433785be0c1c19b4b9f9b52454a5ccc01317310cee0ff81ae861f0c3c19d4b99804210fa5cac02300420dc43ca4b938aa216c25b9c6290bb12dae06981f504792d7e36e85b0969f20a40fa81d4965f00ec89f4b23807604b2575c0d304792a5654a8b4b1136083449d4a95952a258410588ca952b08441078858946f10545f8475f8c4233aa19dc75f067528ae36a82fc943716042d44a0b823a0e2a4e7c22f0759271e025828693770e8413d83830d121a4c36186d50bb507b61cf81ec873322fc012810907090e5e2e185fa83db188413d88372212176c1c38419009204240124139872e0e640f681388a4f1a54344852690bb26ec42f853310b927064e989e90a6a219a4ddc5410a7627224d1d09520863b2c8a982df204d265e01f89348f5b1eb41d38f8a8f4316dc3d085ce929b012c4eb48a58c4a3dda074c05911e603a4012484d8bde179c838480f83e606ba0cdc0dd03be066a405cff50726415a1f8c0cb07e11fa60a481471c211e86596825d05720bf23cbc6292522177a3b5c6df1ec91cee2b989c08e1b188450546f78c52387a30ec62719a9148605e880e896718a425944f58d9a26ea25fc6e5244d12de07d8796886f01248a5812887df09dc935431186d60e120c4c54d0b5504f616583c681df154428940d986660fba04fc3211b1901d63d0865e803302bc0588642800b1a6c3108005221209ec47885db073e1a4434586930d0a336c1c49261021a1652002c62100320014047827720750016026862100320014370866906aa3a9432f869b0156065c41b80ef01b218ec04f807481df1884370866906aa153437085a90b620884890409f8dc219a41aa8ea50cbe0364265809e81b331f445280b4800b00640cb8621106e0014219865d0bb21a4428a810f1b2100160268189015600142ab83ad0f6a4194840844f20d900160c480190156065c3108837000a16f42ea8075875a01d405283430c3901d61d6829717260d5415740058c4220dc0088189000a0b5c00c8621106e065c055842f004a13e40d285711a0206e406c8557075a0f743da90771eea405475d906d20ae12dc03581e915160c4405f80550ded001631085db04ba0624008876b0c4220dc00c81970156062421780250aae1a6c00284f50d5a01d407583ad086d01d627a8528800b0044310883705ae03bc00c819701560624217802501b2155c24881b90d3613d400280e101d61c341d683dd00e641d47ba901520ae1a5c54585210e7641fc836813b097e156c6ea40058c42176c06c8621106e0b5c32483ad07ba3dd480a8f3d20ae0c44545873523e204f41c98ff505320a5c03a832b000903be31085db04ba062400880ef0ed7261425791a5139d03be0088621106e00640cb8189085e03bc01244379af61a5a077c0ef01d2064c2ab84370a51062600c8621031210cc54a4189809a00640cb8621106e06242ec86910d2616fc3f48621031217642df86930d2220dc00c8197004a041c59186210bb203a42df86850d22188497d84a8831300640cb8621106e10bc0c486910d261dac3f4c025020e) (ReplayFast.packedGroup 6 0x404c374c4110dd141d67888373005606e47b980dd23fe0412837c0db017a00bc6ba8d77020a1c7439091af0e1601e416f901306462e7c7f9813720a941b622d906aa0cb054c0a181f51f313e7683b8f9d20d915d636a8574a0871b8481fc669095a034451f503b8d2a13b4277858918e130960ff84c907be00849654a3f895a4a5c254486f8c5612c230ecc250d221872436c86d0a7e14e451f486d90de14c443650278a4247d491650219b520bea6c6c2671421254e1a58d0291df23bc6c6895301f2292a3cfc79f0e81402e134827500491e7e8f8879e9277402c49d4c8392d2183c4bc487990f2320c07d80f9149121e645b8857020221e2509c54514264382807c0f10cf529e653c88e0a01b1a4c7c3500b879e24727fac42509aa14c4283859f0382127a7f3c35f223d3cbe77a87e91e5d3f865cc85149fa3231c44b820f10a933ce6028cf312f13f3e13b8b849917147461b8c8a94272bcc2bf8a129f971a24340868f0d2a371a7e4c6930d121a3c34a8da924224a942fb4ec981da06d208dc10b02360092145c3150515356e22a8d5a9a7b1a7469e4bab890a2eaa19bc0bd066d256e00f895a80f7172403d401d8b920072001c1e900051c6637287189cfb1b8c764465b8756196a659c6ad1cf92dae1cf8cb2965f0584597416782ce2daa1cbc6ad072d2ba62658ae8833706ec0cd4ec183a23b02211c4e9084507ee0fd91989f8f1a0c34585fb026929762648a5c96e313c45b8433f8c4a0cfa25fc551097d256e009895a9f8318a49574db39b660ad27ddc0cf25a93ec60239170801747c45ee800b026d3e7622a90808947011420a84a3087d3e261fd86d89f0b159c8934d37817a34dc03c47bb8f7641aa7bfc11d1c2d3dde3128c5a9eeb3d840084d998c4e10cc32e924f0d22170428a8a731b313da61a8822b081d3d9e34d912a9ecb16f43b185f506563c821d4c0f307513d8e30790e48e931d243854f618c5647da7afc69b247d3d7631291069d3f09b474f4cdb8d3a336a7a9c4211a653d1e314834721dd3d16798868d078533fe02284ac8e9f30a46188631185d03d667f8e3a800f090c02982e3006201a43a78007248a1be4376833101ea099279bc6ad0a5106862c581a09dd3171416c409f813e19a2742c50f1de133ae0248cea9b4b3ba46d28e848a4b13ac87085450afe14941ca85aa81af035c11e4f358a5203842ca4f338a9e1b1a798c329052d3cb60fe83e2861f091c1874bb189d2335c2888049087e00842918bb10a51199e33385ce9e5310a428349cb81fa272a791cfc71fa60e4c79a42538be62ddc12983709e4313343214f158852109c5b643b1829a0ec2496c0f901fa24b277cc4c925253bc6024877908813ba60388da51e620b8c79b4ee5802a007c0944a6d803e008c5368cc308813b7608f810d0cf53b660248a809217242c76c80fb020221ca76cc8b101f2290a768c6e523ed0f6e100832907b53b3e0eb804103a93b3615f8976973b039c5ce4ecb8b0a16aa1c3c39f023a144c34a84ed09de0e1a4cdc2c313360f0a764c6251c4d3b1e3bf82811c293b1607181b09d83033c757c04101253ab654a82391f3526e634f88bf13721a5a3bbc7770a0218443058c0c8a031ddc2808c189d53160c0d045018b921ddc2804ea580460b5a751c6db1dd13a861cf87ca9d3f1dfc2ee4e9989b2194a749c62319b509fe08f827e9d1f189413a903a9d1b047c6e74e878dc618947634e83917e0e22740c5dd0d260e2273fc4350a2939f62e185f49cef150c8404e5d8c560c0a13fc27f1b9d390e29b86b69c7318943344e2f8042005c0934e2d9c5a03ec07e89069c5b253c07c8a469b1713246c54dd59baa3ad475082dd1d5d29e64bc80f914f138a636a84089b573cec78881491c81341e300865282b305646d5437986be098c4ec82bf1a0e06fc1bc4e2389d2309270bc54919ad385631485de9bdb18442e94de784fe04941c44ddf804a43ac41a4ddb8c5600426ecc6d50951375e3668c5a8fa718ac3e94dd59baa403c1708fd09bab0b8c16f8fce9ba712bc7894dd18946480a6e7c36707111fb673f8e8108aa39f2392c71f080d0c7618e829685170e4c145457d8fda1c942be4dcb878a0b625bbc5f116ed372637085b08eab0e4c3aa4dc79b520b626dcc057260d35063ca8d408017002c1454db18bd226ca3a8c2dd0ea12e8e946852c96b3020c0ed44af895e14dc2a1853d1159150629d854117452c4e46e88871b62220a586c62506960d8256bcb5916260f3c56b49bf95a22d4c1e78b0c936b26fc4d483cf13691ec644287b1113536ce0ba82b69b573e6c70281511e5136966d282e105ba3a1a6d2ce8305be3cca6cfc9a71383442c4c9485d90ba27026c6c8ef11710a36121828c9b0f10542204d7b879207f41e1490b90a2252c07e890291df3d8c477890a9abf28344ce8263157906be07681ae95f72acc57d83cf16710e1e2c483869ab7115c93f4d4d88c2430a6a2c015004611026a1c5bb216934f627488309a53188413d88f09a3b05ec15b4d1b879e0ed268bc27b171523b607c88ec9a1f18a46d54d0d857e2cb2682c2e105be3be2680c6db231d33fe7c8814d1e712fbe0a48f0a8e0b117438241e783ce2fba672cce519fe371c16e8dca99ff0b7c1708e1699e316f494247a78d121e9a675c50f088133966e48e1505c6)))) (q (q (ReplayFast.packedGroup 6 0xe1a3eec42101e61f72732c4e90f350cce5cf8512837f0ccc0df4349867a0d2405a483390660762731c9df0819377e0918a028e2b0d9c38a4b95972a10fa39bc2930e6d36e61598db1055d36de15982af007e36c606a89349b33028c9014b4f93fe2d3a6c5c2af1b720aca480c1fd12011df6772838886470d443be409781a2025a026c04d064506ee02681ba8fc301343f04d81809a398a012c04d0049066e026819a864f01341934d77809a40ea6adc04d2015046e026811a80b3013402c409f809a027a6a7c04d1b3135360268db6870f01341c34d47809a3a0a6a0c04d1d8d347e0268d8a94db01345364b9d809a2e7233dc04d0cf51e6e026879a9a0b013476e49b9809a26e2667c04d1a812536026894c998f01346ef4955809a25524e7c04d139d1dfe026877e99870134779477d809a1df25ffc04d17fd07b602681ec873301341cc4b29809a2ca210ec04d04392dc60268b7091b7013446d4905809a24124ebc04d13ad096e026825a917f013445f4781809a1e022c4c04d0b1121d6026887491e701344794c9b809a330a643c04d23b531f602692da98cb01346a74c43809a321a61cc04d188530de0268c7c94ff013453f4345809a0d125f7c04d220902d602680b4973f01348754b1b89a60072578c367073e348a565cf6100f52a2e29d86b693b7064c15c921c87530ea48fe493d8d3e43d249dc62b011e0c023d0c7a10ca924ae64d86b291e342e4856855b1ef5233e1cf86ea90ef042424ec04d093921360268e9e900f01344038cc7059a0092419cb3d03b5203e21685109017013408f88ce900b007c1668b3c8fff11447ff4775845e1b9429785b08e7b0a0431488f08e6b1b8c68147238c46316a390c6e524291c760918514890f156424347178c52316a38ac27318e11c0e1e78acb21c51bf607e89248deb023c72e46f190163cf2374c1230a2a1a541c246778c424422325c6310ca5168e1158676899f012426743f98a920fe22d0c60f1809157e1ed8e6f20be431a262c74f21410fe608e8d1f07d71a5428943db8eea356c732438d89aa136c5784335a142425c30b901c864f1a6c36685a31de50c8e34e878f0a1a3ec218bc64b0ca2412a123d21105f908563078b1a8197157c60a860f185502f605e8eb901963ac205ec0bd017e40d20f4c441087a078e313926a83bf113c6a641c1a16e432422590d4837f3e3c75a81bd1ed906ee8758514835f0bfc36a85b0804b13e427b802483371a44807405f8336201402f416b97de38ea09bc1fd077a06ba082cb6908522e0a06ec93b1255015e02b803b18c903063bb9080817342144268ff6816f38b442a810110ed02a668287ec813740b476982df208d01e686b864d208901661ee8875130500de7888037140601e461b8f7300b20dcc1c5838506d6026c81a82f51b020a6475c90131fe600bc0df824700a602a420885888153037403586f10dea1cd43918a8b020a41540a28d4681370e2c139838506d601e405490550402050c0a286890d2a0e2c7888037140630dc7b980dd06e635d46bb809b173e3ae4809802f037e02f416f89da81530e141b5838b1e2200dc5018079186e3dcc06e806b06e60c2c0f491a301363ae401781bf017a000c809832305a23fcc057832700a6050c83e8145020a1c743a384c520d501e603c838b04e6026a03cc38b04e63c440548f3b140601e481a8d810532404c7f980b707f21c5c82a40b7854e36aa03ccf111d7200bc0548f3b006e280c1b9832f00f2092c19182d122a63fcc05280af20aa0e4c05c8f73037e03040a280b7046e1b9420440c181b624f438a40b9806e30cc1c240799d723c44054803714060dcc8098079037e3dcc40780ed070902de0a28ccf1b5501e616f80bd1e2200bc79d80db00f21c2c3908105028a1e346d5409b806e010c04d809081533c4479d8f99006e280c1b9838b070a1a5434480a91d72010c04d8273012102a60f0814701b600bc0e080bb020a46e405487210e1601e416d906f07d502a60f180db020a46e438e83e9235e40d409b82991fe5026e01b80cf1f323c440668e4102a600ac0689035016e280c1b9809b1e7630dc7b980dd0376077c08291b90e460f9c1f4870320aa0e341ed8ff28137033c0668f991e221684720404f835e3b240548bab117d00de1c2836b071606e4788837301361c7405c804f062e3cec06d80c120c600dc08281450f19030634486950d8214a205cc09b0e7a1bf41c58273070a0dac0dc8a031e223e6402f8e4100ae0a741538ff320f640d406385891d4a075480980b91e76051c0f08717042a477c82a40b993fe05bc83b845920d5017e01580c102a6017a04dc38506d60e2c12681b914063c441b980b91f32026c720802b0182054c02f86ff236e041406d80dd1e763dcc02c81fb106630e44a687fe8137471c1c58273070a0dac501809a8173471c1c58273070a0dac501804f0137015c14e82a71fe641ec81a83090b123a9480982471b6241aa027c38506d60e2c0dc8a031e220dcc720804f005602e479d8dab01b6041438e87230e06017c19a809b009a40d46c0829920263fcc3748588817302e44ff816b018741b483b40b9870a0dac78880b9028a419205cca0300b23c447b980dd00d600ac027838506d60e2c12681b906e6041438e90750172030c75c903500860a646c080251fe6) (q (ReplayFast.packedGroup 6 0x1343fe90ed15551ff6876801109851006200804d0c26182c3fe852f0a6e11942a1846b1486273457a8aab17762ee4458809f16d234cc4a5885f10ca2cca42fc35d1a351006026860b08021ff6305804d0ffa4b143058613009a43b45558ad521d228cc12e842117091ff630586110aeb43b456444c3a3f22452193c60b0c22258c5d78c0b217e298a164c4312299094e8708e2f2075046e1b38d3d0b8a417a026c04d04a6184430982c9098614bc2a18c1b11c613bc218843921c2042c08d829317fd0b261938267064e094c2de82c9009a184c26184650a8611ac29e8575118d1e0613d87811d011c1613d8ea08987013430984c30d6915d64f38b7d22ce34cc4ae4327809a18445f986131bf62b32026c04d216a0134133804d064e09cc026832704a6470c2ba86cd06ce379c2fac69d1cc915d602683270c4a0d2c58691450606484403382b088b31c143fe92891c9d0c9e2ba804d064e094c356885f04d22f344aa85f512d60e5c238845905360a7471f4955809a09d4134825306961abc1d68955072e0a7428cc519138b390422e906a92ab13a435686cd0d3a21d45bb85610146186c4aa80e923aa420a4b5c5490bea0e5c14d829d1489217e1a586250d5e0bf418182cd10be459c2a486410e7e2ec415b485f875a019c15b45758c220134193834b0c4a094c357857504ba43dc29e8a59234a2c12320c549209517d608d8e168aeb0bf490882af05620eb40c2817919ad0c9e743804d84a615d442f86411eb210e4310865d171616f435684e921c217d4026832707ba16e2320c25310be15d43108b8b0d5e001434e8ed1191a19023afc475057e01dc75546418d3a188476886e11eb219745c585bd0d5a438463f8a130ebe17d4026900f0b0e18f434786410b71217e2ba8f590842094c2de82c90d5e00144b589c50a8611ac29e885f113e34cc4b049c5a1da15d41298f59084216f416486af000a27124b5c96b0ae927165528ac7123a27144d4496b84a62e2c27485490a26188432e810b220515d6129857512d62e4c89c852f0d5a285627489d19e6a43824b5c57504a6230e46191388aeb094c2ba89d10c220e1c4b549d18aea18444e88ce7227127467bf82528aeb2744308857512d744e429784650a8611ac04f8a15109d15d612989d10aea18442a8809f21da1194235896b142b18444f98d3317112746129861115a244e429e81f114b1253e89b80b4918714f42a1861122ce230a2bac61115a1094e80e826704a510f625786b484a7407421e82530c2615d413d8aaf0d4a27444a78ea115ee22d24a7c61304f649ac3138b6d0b7a1cac2108aaf0d4a253c699846b0d6915d621e82530c262abc5238cad203a094c21e8613155e274450a855324d610843138b6d1752253c876852f0a8615d445a4ba99a6611ac8764a159bf62ea221eca15203a09ec80e85370879078e13d81e2942b330c12986130a6e2852661c537203a43a412e843c901304ac3f6443da2a2154a129d01d171609ec35690fb0a5e40745c58f590096188434d8809013e10f48a58cd919660e5c66185230c7a0a648f28252a1f740745c5827b203a2e2c8aa825d21f5455629b915499871b8431088370d9a2e2c7ac804b0b7a1a6c3568cc3072e0a646815155a03a3d648a8c421146520063708edc830f0e7c34f8801022a1a3c0c351498c22184c60d51458d3e09cc578839f161a3f241c1513f814a0a542b0501da03a44ee29b91398c2243da89bc63b0cc544b62a18537115d44ae1178010a24b19ec2fb51238c7617f2890c43107c1273630589cca23f10bc0f2511b8f1e04a264dc627193543f6309860b14dd3a0613d8e8089df43f428884ed09de440a882c0250ad51c861a3872094a718a48834a39947229dc23a8a52a20709f41368d90a2032e7c07750ff81ce2cd287ec5dd0d221442740c5dd1d0216fc2e0900a81df046c0774dc383ce117422a8dc31bb93736169831b1b9929d696a80d114e943ee8748a4a880314dc20050ef97e203fa875c5e10bb610e43bf50e58dc63d9a86bcd910efe10bc9274c9b8bc210bc64d50cb8cba10cc3d485d90b82046a85cc5491c4542d63709043869638e266fc6cd16352e4e3708229172523a642788a100ee218232fc6e10cbe188c47490429817184466f4bd397a6302a856cd4d056114ce4618533115d429e6d482fca12f004c04a508f86561582841c4e90a5941fe3058c10a0eb1cb42648700834313c40d0506f8dc638a4330470189d61c022fac63b0be941b602281daa0cb0b3417e505f8d22170c289900b824a402a825d04b0a261444216811aa09713b45cf811b086a145a822c5c50d22170c08d85128cbf1b84311865ea077108c81d43ef87de144a04fc6e10c46444c04f8dc8a07710fc587501d8c222eda807c0e30369402e0888d909fff16048154bf38c262fca7c7c39b14060d9c8a1826b04f23b9434f86cd173a20c43cd8d05022204247c74831973a20c27d8c4f30f3508ce119917c9f1f0d9c8a1839b1ef709e43ac8a031edb038c0944f3d811210fa779c3a51d613b961b3839b1a45061e1b581869dbb188c3344ed38a8a2c3a764c5450e31061e11481db09a63a4c01c81871e093b1e37291a09d6b0e6c8d14eb18dca44da0fdc22903aa07ec0c543398eee416a016c02d06713a7e6d482d69d073ddc00843878aa2) (ReplayFast.packedGroup 6 0x257626d864a91b71ab4274854513a10a16310828511b51c766bb871c926f24dc108895c945f470c6a08e150d26379a498c9311d66342c5a048778d2a21da35ec3670d79284e3668e8293db1a047e4450d8a1a43fa4e4c5bf223d20d6276883493470b6c4d14957802a29b245dc9c9117524c6498884f0422255a4f3c6e10f79278e8349071089641ea4e4c5370a7a27224e6c0491505268631385da931b189466d496f852a0cf415649238c56021c491496b824a17d24adcd7b2051255618189550601256649d86f512ab0cf416c41318e021224058813120e9110e024844292a710a4213889c929709e46d0447988f21ada48ac429084e2bb20e1c69f1db2070c54048ed945e0aba08dc6cd0235235e36584f10f35230e13c8049071522c68888abc9147402c2c4838a912b0d9c34f8a811db209e46e7443d804210f243bc369201639fc45f48639ef61baa2b4c04d0ad21aca39ec39f117e1cf242fc04d2221214e297831690a312044b2483189da1272405c6e71c4d0c5e02686b680f30c5c03c47fd845e1d0c5ba47c5852a1df600c8f211ea11cf61cc801f09391cde2e18b268e6b069457946bd873e21dc50146b590a643ca32fc1730b61182e3058b9e8cbb1cfc6b54637868e3bca305c2cd0e6d13be7c284ee8aeb068c6c845419a0a20c202fcf6f20a638ec82c8f911e16156c02f453381123a3a0d5c1ab0a6615bc34a8a508a6706ac2b84247848e0ac2277ca511305016e33686a50d46016c54e9131159102860d680a089871504299449f86a60adc15a817506560ca4837432782620e12175c32704f209ac17541a1834213c43068f50887b13cc2ca44018d2a0dac2ca432787060e2c08f88be85d7202c45f838482170814100852a81df0d9c37580ef1e5a1d62077c3670dd631641e1409f86d21df2026c04d013e1abc3bb80ef0c26182c56a810b0e7a0e7c193410b809a027c309860b15aa03bc357877702161c14193410b8c26027c305804d13ee2b54357877701de25bc1758bfb02162eec1c383279afa235a085c613013e182c02680ef0d5e1ddc0858b8d0a6e2d52175c6130c16042c5c684d51fea34cc5dd84211d01042e309860b15aa09ec6008433253e2eea04fc04d01de07b404f810b0c4209ec46d8aa70d260a12085c611009a182c07781ed1592027c0858187080107b63128b0d04e60d2c346830305620abc1cf8066813f07b407782eb013e188432e883720164382175c1ed01de042c13d8621238643aa0f6c60b01de0134175862104f6442455384210d2607b419385370a8622c2193c6b51466016a175c32705d6182c308804d175e258c4f68b83084a2e0c959847317c62f4a193c04d05d60c9c077827b154e1a4c35781ed095e182c8768aab122a2a747fa8abe864f182c3088baf12c62e0c7fa8c0a85d70bac026865e85d70bac3528623021603bc3578197106e435c1b581ed08790bae311810b0c1603bc02686af0f8e2aac8a891088217182c308804d021503c60d18b2903b20f240ea80f10106169c1fe8637190d07c621092b281df0c9c02686af0c22182c07790fd14c60014308860b14c618840f88e1f086615d20f8c60b120626340f88a3500ee0bac232846b093d0bae30592c483e3182c3088a6314221a94175885e81df182c3098327009a03bc56a86a503e21ad42a1916711ad07c6026860b0c2603bc56a8611181a0c9c0f88c450d222a6a0f8c04d0c16184c077896f15aa1844606832713ee07c4297846509de2ea42198b8c83e3184c30580ef009a1ff2077c0ef0d5e0014077832703e22e4c3058611009a2b24200cd7d119907c619380ef009a230c310865d0d7a353c0f8852f106e0f820f8c6bd0cba182c41b8d91021e256c0dd842121da2afc5698a9d112a2ada077c32701de100437089530c16184402681f1159110060268401098615d6312834b1c3e09dc53a8302898718942198e1e8803182c308810b959237ec60540ef864e013404f862102160bac20086bd0cba182c232854308d620dc5cf80ef10a2228c699886288030134193809f021643b431086bd0cba182c48a8837173e03bc440854311d90bae370862108663b7425882f51709042e04f860b064e013408586a505d61004232846b0a7a25644f18d3316f11006193809f009a43b408542eb85d60c9a085c6210cba182c48a8abf15a6268429e87c5106e23b46c888810216432c54e84d500ee34cc24d842108ea33dc55b409f8c16184402689ed1592258c3528ced181644e42978465013e2ea45c141a98c5206a209fc13f24810c9e02686130c160c9c5dd85370ff90c9e200804d0d5e0c9c2ba84c30e6915d6370860b0c22252c2ba8953175d252e305861112a6298a2bac6e112a614dc305861123f2258a193c401009a0c9c2ba87358c4a182c3088baf069609dc0d4c6f5060602240d445758d5e130e002913a864f1004305804d0d5e0c9c261890314b60d2c13b8fc10d1a0abc1588735075a06140bf8a25041e44f2261c04d0c16130c5558dfb1749130e026860b0a6e130a200c401009a1844309860b0aea14bc29b84650a7a2ebc4e68aab17762e9434d8621013e2d745b48ba9129515d6305804d0aea4b1242fcced14b515d602685750c26182c3fed0ed15a915d6305861108021b3402687fd0dc23d9c2ba44c3a1da130a3fec60b0802))) (q (ReplayFast.packedGroup 6 0x1b3c5b6839b22860e14153912f17d1015e1cd805680b7371c17d405780b6015c02d8b6d05d6008403282270fae0e8c08a87cb0e0a2dac12e82a7053a103c20381db072e1b5401c877703aa24444ef892f131210845be883d1bda2fdc8bf8c1a80cb0bac00b8b6d159224d405280a306a2101c56a83e504e6004202dc35716da44bc56481730715015e02d8b6d0d3e460c13d87d517de1a24349836900ae2e94897803b223624d4218835117b6177a02dc05b16da09cc1a38ee51d6a44bc20784070daa49ec18183611222248c0338c6502f6042a02dcb6d0fc60a74153803d04d62b4c50183850d2a1a2434988bf072e2ea41fc8065177204dc5d89153079a464c3bb9189122224bc0a0818b0a5a14bc102858d04322eac20a805b140a1d3c4d1809b089642ea0a0d189028205bc291858d175e2eac21d4bb9880e2ec688c91170a512ea65b682a7007a2b2449a9185080d2b4e5b687e3232609ac153803d225e2e7420784070daa2ea434286ad0eee2b4c1fc806502f604241cc816116da0a9c01e9189021614ac5d7843b04e228fa5d7c3cd0382107c45d84c904b631944d1845301352b4e35691890eee278c5d784ad15a6361a5d7c77716aa41ec44f8e7712ff437c4bf8c0897532db43f1803d04d62e745d2869f16da1f8c01e826b173a0dfc153912f080e464c49a9263014a028c1f28f8f0eee2ea44e685570a512ea63ca89e28fc70e0c5b6838b0d121a5489786eb17520abc20383290fc632225d4c38316da0e2c01d86890d2a035449a8ba582f605842944ba38d121002522c0210d5a29125c9c321026a3c848014b8d8aae1d325b3d20d095618b20b5c16b1e71227678a8b67084e10a426d8dab11392d9e213842916cd2e2e34a868917452e260948021088213725c2c3b5170727c43078a00956f0e545d146d18d961b4403985b9156d0ede1db8ada96fb1d3c842416582ca14b25bcc45916aa1d325b6c39b0a3105960b2852296d31ab48924311872a0c440a1425584aa00842464617a1a6185c8174b558a1e10da5a0c55b1cd12c167e184571f792bd67978153029a3b7a4b8caf5150a11c4232846b1ca5079e0f3897108a2118c84841e7a112391c22b9086837b079c6e0845117f21fb458281bd1dc52cce21d8a84955b2ab47d88d90962f118c22b903c960b3bac57bc4511dd92bd65428af508ce117c7374af59cb211b48594af380421102576cfb319de3962564c78d15912b5637583e4957b08142bb4877824621da542cabd150a11842318e70950b39ac23490d48fd31fa46f747238e4610fa4b8ce490896392a461c6d5236a38a2453c8c3082a2732327c64f1509227e45388c709ae227a3b7c76f12e24a0c6f449cd917e2732453c4d509b6229a569c42d201517962f285e70bd241ca2f2cff10bca3fe224bd07b20d2125c75e4313a1be2e5c5e3831318092b26897838a957b42dc857846f1ca90e76024844084470bc41e44173873a1b8c1538173081e10245018223241e198a458c8b11f310e8e1ce8711228e05ec1d147ff8ffe38821dbc975162e0edc5f24ab78962122a30bc61721b92ac6010801702512abe541838a951b189c2178cfa94db1d3c09a90dc94c7274c8f689f084e3253420a827108811ffe3ff846308ae3ff23ffc7ff2001157e719844b1c69116622c855e941b38ac72d86171ca125c623184511e991eee4868935024a0e2a119c6e50465146628c8a0c89bb1eec4b884dd1c8121de2168a6c893b21dc24e464f9d3639042298e3e80f301e486e90490c9e43523f7c69f0fdd2836722907b08ae41c23f7c367140627dc3f74a078d26107a4fbc6930b8617144e6d00b0709267690389f6931f2394604820d12f925fe26a8b9692e3490c2258e3c922302cc8cf48b188c63e4a11fc383070a011c11f417382e639ea422c04919d6008409447ef8a161a5a35ac9cd07151ac621486a389fe19c42e641bb8d521fba021cc8f0866189c55884b1008606ec4228091014e123c8a7456989d625c420a857086371bd449d831b1b8d0e1e37a91bd24b61f4c125804b082a2534594860d10710d3e8f486b0850315a442f8281067f013435b85371565024e1a78093067d0a061408a63070e217c02682811432111c7a744c78d5e2aba140c28110be131a140ca63050242e442f8a63009a0c5c29e8abd23d6108454d428190be0a04263c981062d0a06458885f14c601348b384c7023a0a0435b852f0d69131e0268a6310be459c35186b70a5e263c26380f30d6b33e428b84210d6a14f4488899d156a11d495944c79e9e283450388f9098e25fa351c04d14c6217c4589167062e2a3435186b58a7a2a62351c52f19f21acc351866d0a2e108429e8911156a11d435a4a8d81e61a8e3598f4f0d4636324c7c53d1519016e02d86b09163217c02686b70a7a22c44c78a98955f1f1c35b4a9da2ce298a193cc33064d2a6e2a48b0e83233eec0c84281823a0a02467c27b119d28d65948a351b2128be2198cf685030a045178cf5156210e445f4a7580460d2c6ad862520c929b643b838492e313ac4b8872c94c7217c4428543062d29662de8d3c948f082c49b4a458aae1652496d12701fd0f4e1e9892d1119290e090810f0efd28d60d1890100b128ce92d89d70fa50d3e31280a5069e3f2c17e49d184ce09dc3148f8b05f902de05b8e2d1169) (q (ReplayFast.packedGroup 6 0x9c482a905b08c2413a094c231194d036609b836714061bac13c804f00ae0c9c06c812901c6260c1e28a5103ee16aa19dcbe30ca10c9e09b836714061bac13c8d2300be04a4071875882b30ad489f8f44826f05641c2836b0d121a5409b859482b304dc0ac827b07061a543448f3482b30364558839d02b106f65e183b515f105664b8813781b20564139813682b3013c0de8159070a2e2c188c1f5062109c6140899882b30c9c0de804f02b209ec5f783830d122ada0dec04f0e5209c41c2836b071609e434986890d1e09ec06c804f00ae1a7c19d8143037a02bc058843b1d261f144b28db286770e141ad8ae1067506f64ff8143014602440de427184e20c9e394804e85eb16d42e6881f0852245454b83cf163d09c606c805707ba056413d8a830d6a1c342a98135050208fe4cc874f20b9056606c884502b108c6309861111a1056602b83dd050226640f340d980be036407ac3eb0709036602f811101ea144406c8b7881eb1a5441840d9885a127202fc545009f013c139805f1a461a3c34a83670d12227409b405f809e348c5d1804f2346348c34782730d2a0d9c344889d1161013e02f804f06ce218a027c05f009e03641c2868900ae1b1c07a40d980ae0f74140823901b2026c01d872f01aa2a0c14e81590f1612bc3d986f1152505661408c3519aa050625780791861036602b80d90f1603d62578eac81b3015c1ee828104721a7c06c81590f6205042ae89bb0e2603d413c81290b8e1aac3c741419626219a027c05f00ae155c42a89bb02820e2c1c2825d04f20dac45f804f0136019c06a80a3186a463c11f8cb3064e1b5411884b104e212b2118c23907ba08c44f785b715ae36b44b6404f84f222fc1b586930d2a215402b83a3009e0fe404882f5014a30d41f244ab8d62433c45943f9847212ac1fc8ae089570f7411c87b11b5a21621fcc855028602bc00c87c507cb32cc6d943a38aae26ec42a805707ba10ec04c87e30d56248a0a0c05f10aa155c4dd80570d560f7434f81410136019c01d80d5014e2a0c368825d06fe446c76c918f0b661b542588231047f0f7411c8931183626fc1f28fa88463173c3078f150ba1050602f813704f2155c4dd8b88826f1ad426e41258daa12c206cc057047e1efc1bf87c5056d017e02b82810472036402f83670dd6280c3ac80ef01e6149c0c980a50f7604943c5815910ae23246ab8898824b015c1b380ef0dd602943dd834304d604dc7a282b480bf017c0928ba307090496092811101e6015c06c805f0f160f74140814104d616245cf880f046206d682a905b08d61154849414180be03d65d1838280bf015c06c80f504d609e44e681b5070a20d41ad8689013245d419d805704f209ec13581410472017c570433b85021ec44338887076a237202fc02104ba27fc28e805e836b03d41358279139a0364458814181360a9c14e8663072e159207ac05707ba0364140838b070603cc092850f0d1222fc8ba80f500ce0b9411887d681eb0e0c34491750716143c349850b01e6015c07a875b056d03d61ee828104720b94118892301ea239206cc0570d3e036436683670dd6280c077826b04f609e4088900b014a02bc5cf80910ca205044078d190c5a333c6208e268283143c0a0920d090a18b471386b90dcd0506255862d0a8e202a09bc6cd0d5a1fba06cc05707ba228c12e826b04f609e45cf89cd0042036404d8067053a029c61a86d1026e203c0a0900d0be9050666a8140826f036404d88a304d609e44e68c35053a019c13d825d00ae04dc1c28835201a151c0a0c2810eee41ec86f83a2826f028c05382810d3e0dfc28781410d5a1a142a38b270e9e11cc09b414180420f74368920d0e020fe206cc8a304d609e44e68021173e050406c86c507090366010826b04f22e7c02b83dd04720dfc0da81590b2a1aac06c41b58042015c34f8143015e02c43e28d550da23ec46d94141914609ac13c89cd00422e7c13d80570472148c0a0883515c202640da8cf713ae0cea0a0c057114609ec13582790a46050435688e88283228c1bf805704f609ac13c8523173e0504474c547047203643bb817282831a7c4fb81408a472734010825d07ba1a7c0a185470a46147c0588d550dce4a641bf86d116ce1b62451c38323861a5434488a30b2903663d8828110ce215c47088c91132083c06c48a387060da48e188a307160494474892f013508c611889b4925f30d41b48cb3014a0a5c6dc49239916095420f48e9871622c628784dc913b1a7c04d806701aa029402d48559a02155a424c6ab1e6920f656b8605137d1f8e11c8ae10f62227c8448ec3113a23a23ebd05b20a2115482a47d5916238123e2c0af01460d62328c1b11305149e4ff9263078906d63d883dd047206d44348dad10922154427889f1ec5148e4e68835013200840a189ff15de028c3dd805f87ba08e40de89d700be06f421089bf01ba370c2e941bd87ba06f406e81e6880b0d6467143f98286163484143e59f1a19447d243a39856433c60c439b975636421b0c63118210d5e5ce8bff0d5a1f14659423192fa263c8fd8b9a843310140eb41739c8a3e7c0a68f3e82830b1c34b4137985e01968d88c1c80af019402b8b6d073608cc04d83f91d62153411882a705420d04337838b07061cbc2938ecb0b0e362a04dc90d126a00ec1c540658d1e) (ReplayFast.packedGroup 6 0x46413988210aad046608c80170042013c02b855702461ba46bb838504ca2c24344852d0aca07fc901823d03b5046608c862f0b86077a132c311028636640ed41df80ae013c140899907ba155c3568005024620842fd8b4f053a05ac46e8867110e343446941198232013c02b8557024635dc1c28b4f0d1214b42668d2d0c8a0294847411980ae005c01083dd00c201cc0278557104217d43d38091853a1462030c04f00c23494344809122ea04643898134823301842a78091809e0bac20a81c100ae013c03087cb04ba3494344811516d61c1417584150dd2106c1ee809103ce00e40c0816f03a615ec2964091937e266457d84291bd9018634f9209009e0bac03084150dd202442ab81c08123106c20a81190d561b2c12a40618d121004904804f05d610543748855026a1a243b0405b996e3312027c1df00b6013c35e802106ce015c048806082e32f247538bc4812315345f181710ca1018602d804f1296280c35e81df00c203cc467916315e2015c04886850d562c9c21087b50502251a0b8ca5102e1077e030805b009e1af40108af106ce015c24280ef015e1942048c3670d9a1a7c90687951bb203bc05286d90122188c5b34061809e016c46791630876280c03081c18382283c13290b308a642a20e0c1c103be42bc22a90a484cb117c22690c6842b153c66a41198d560eba030c17b08b1016e0308d230d26311402d40939c9a426c22b909480b7013c0308d230d123ccc0308d230d1e015c1ee869f0126016c7498281133204640bbc74f026a1ddc8504119809e0184139869f0126348c347805b1d26252c39e83690a9a32cc3158695254a2e4c17e405b80c209cc02d834b0c4a49ea02dc09300c2468c079804f04e6282c02b83dd0876032c14080f500b61ddc3a781352175016e69183690d121a3c34a91a304e6252c0a2869f06e6178c02d81771fb5016e93d82150232016a10ac6d512de05ec32f417785b60cf443582d91d7e4064018824504ca1d1437c91c70dfe3f7c5728ffb0542391a08cc73f056d024e03091a3009e09cc69186890d2a024c1a58b0d24222e94156409380c2348c347809300ae1b9c49e41098eee1312065c9bf15f60c9c7944093809e01841398a0b1a460da48d1805707ba252c1408093133210ec06580f5866a0cec5da40cba1120c4c86f817719e63e8a030c04f00c2032c2aa8d290196018402b83dd009e252c34f80f51d26188c39e86cb00e60a042408757133246242ae40f580ae013c03080f505ea10ec02b82811332013c4a5806101ea0f7419a873d00460b5c80c82811225032e027894b0232032c13d8a8d0e79032e030804f0aaa015c027828100c2266408480f505022664065825d185e433c4d7860f1791032e1c5838301e60d6c0de84290a0a19c42e680cb170a085208cc04f00c2015c1ee8119137609ec1c583830d120da414082d713320dfc09a874f1226407a1bfd26b0daa1d8c3b98f65052a30d41ac8d1d0b510d8e8888ad082330184027855500ae046417ac9bf0502042208cc04f00c203d402b811905ea1b241408c2f17961ddc3998b9a864f266429b8afa85eb0464027894b0132018407a80570e260a044cc83dd08760cd475f82f504ba0c762e98d7101950bd66c1869f07160e0c7ed80f30d2a0d6c3448e9f037a406428282e10ce22e0c2e640f58aa2047407a4119809e1534030c06102323352168c5c310a10ace15b831d056505964df8ad7107a0bd209bc5d31a5618fa08cc0610a9e013a084cb0b159e30541b182d080c3018413c827b04d6097402b8137009e08c44cc810902322eac1cc4119876e30744d78bca821304dc030825d04f608c408c827904d6013c08483988233307419a89ef1ae23082084c23100ae04dc030827b087626641ee8397053a079a030c06107060da4349835b009e0e2c08c810901e6015c09b83dd064e2a9c118899905ae06f40b2839b076e0b443da8f2882cb10ec04c833b1fb63afc845816520310cee2128429170d0cd6213842916dd0c9e030838306d20d6c027838b0232042409b805707ba08c44cc833518620b5c1938a8d07310cd602b899907ba30c416b81bd064e0e6c1db8d8f18390c9e04c90df1fba4264761901b02cb0b8445d40618a5e0e0c1b4869306b6013c1c58119021203cc02b813700c22a9c118899902ca0e6c1db81bd1e520b4658583b513e106f60de89d282cb013c09b805707160e0c3498061154e08c44cc817b07ba10ec0f34061809e0e2c0bd838306d21a2434a81190212015c1ee823113320b4461883270736078c0308164864f437c82a42d1826e0e0c118805713320d6c6188c2f183a183c53191ed037908c602b8280826f3dfc02740d9841a082c5a4406180c2163489a80b30809018605780a30809017e464820f1131013e02b804f01b2026c56480a300c2186c02f8137155e09ec14e8dc90d920c9c1184137809e0364564809b00be029c02b861b00c2028c052813704d609ec14e89cd173e0084289851106fe229c20c82730b621b845af833b05a2190c1408c2f1f0e26642808334826f0e0c8e186950d89017e06c809b0146015c030805f155e0a7413d80a70c36019c368804f0e5204da1d1c44b21190ce622a844f211104de193869f04623a4c21d8136864f0d9c5018f6d130508c609b844105020e5c4cc8338826f))))) (q (q (q (ReplayFast.packedGroup 6 0x4124803803106620b8c1218748815b026c05687771b9e00ec49a81df0282143c140874f02b342ec86d844b219905060ef877705021d3c07790db08a64332056c15906ce373c01d89351eda02b209bc04f0742028c02b809b009e0e84051877709be1a7c02b86e702ca0e7c0a08c4902461c741b38f751b9e25045cc825d199e1a8463c81371839059602783a10146015c04d8057009e0e7c1d080a30eee0d9c1688dcf04e60a043ac89ff02c90b461b387770a4e0a040b2c239026a1d3c7e28e751eb6053402fc05f10ad05063bb84af0aae03be1408a6c8147013c1cf83a100ae03bc15582a90546028c0a087a718e105060338141071240340ed801915d5050601d89350aae0a0461a81408147015c02783a1073e03bc15482a3014605648e1816507121a541b483971b2200fc28a4165814605648e183dd00ce00ec1be8935014e19ec3688d3c82b308e41ee84af0aae01847d3909d1262452417a40a38dce1a7c1b38dcf007624d4051898302b23dd4091843b095e155c14082ea82b3038c05188d70361046e57a87e91bc103be02b804f074203bc08d828102ca0df460e926d02b20b4217ac60f19e5059602b83dd009e0e8414089990aba34f42d985c50b86402c1c4825d04e60bd40b285ce823703bc08d87150021046e1b386cd01de013c1d08057073e046c2978d3d0b8a170c140900b1b9e0974188926d08420c72188cc19126235cc5fa411b823603be02783a100ae0e7c18883dd050230744cc8c310c1e03ba188c04f07420e7c25785571666015c373869f06ce3dd4188838104e6097411c8557095e0a043ac89ff138604a425588d28623013c1d080570dce0e7c257855716661a7c7ba8dcf047e2a12175c31301ea42ba168c42105020afe60e91eb185d09564bc920b16c108fe558839c837700fc0c3c4e1126903761408a05050230bc58e8b6524e62b8a04dc13505020f7404d40cb93fe1474396406181ba2bec03080ca82cb18440acc60f1861045658582bf13e103be2ab84af2139026e4cc810880c303ec3d8404f80ae1a7c0278061022a05944f380ef06ce1bac1a180a504d6061c04d815882cb015c02780610d3e0454140872913320f740c386e102ca188c7498d1300e61574175848100ce1d5a0b2c05700c21ca40b2827b009e0a044cc8d8507ba10ec07a904e82cb013c03081150dc20e0c3478f670d121a7c7498695030e059412a83830d2a1a4c410843b062105ce8408f9f029e3cfa08ac115047e0d9c3758a03009e3494293805700c21a9c13d825d1a46377c14080ef014a026c394877702e606ea11fc0610e52045409a805705020f7411f41fb81662f9c96341bb91c2234c6c488b6822b013c34f81150d9a0d9c3758a0305d609e40868fb0822b013c08a83831a4a0e141358279021a0d5c17541158d5a0184027869502ca045402782eb0d5a1a541b581a199660e5c195877c82cb15fc30381a0822b04542a681fa80c301841b3804f1a46004208cc0b319b9018602782eb00ae013c08c8165000a018414081bb084232cc60e91c9185105968ba81650d1218d20ddc05705020f74374867702ca266460e8cb3179610a46148605211905963c591750376215208cc06100ae0f74027816505020b444e48339084221dc20b836102120e2c19d81190c1e1814613436195ae0d844df433b8676306a19cc06102ca013c1bf82d100ae0f744e4833918360cec82e43398dd2008c19c8ea500ae0f741cc81710852423480c86050c1e267460f439980ae0e2e1ee905c86ff013c374816513920b4402b89bf15f62b5c2148361907a471208cc1710ba61ac412e852f02310cee1b08c16867309cc4ac42d180c232ca0ddc6891a49059602b83dd037601cc027828100c2059420c833906761e044dd870513321d3c168433b809e015c1ee81bb00e6059434f843b0246468c31686d922d61b9a19cc0570d3e3dac3e88c670dce348c31686d882cb06ec030804f00ae1ba419c838304f632cc0b243398d2a281a168c557095e427a0dec6010f4106ee030841d037a3dac4dd804f082a1ba402b816587ba05940dd41bd882a107402b828100c20f744cc872b0212107412441bb83760ce48438461212106ee84a83a3213504661c587cb1091018602b83dd009e018408c80730376188c17684ad0fa612a4210887705d62724140899905a234943e5835b04ba06f43da90932132115484e41bd850214bc4cc82f5037a0c9e28384fb09fd0b460338b8c8377013c175806102320b4409a86a903761b542548021082e10644b280b30cb61df2168c05707ba0464039804f00c21b9c73c813505a2129c1938d25022a1a54344869306d620cc2b584cd12c90c9e027806110ee0bac20b8a4485a3013c39b82ea8233018408c82d105da1a0c8ba42d1809e015c03082eb0502008c9528119161a26641ee891320210466027805705d6121401084cb0c8604d461a80190656046419386a905a10c9e02b86e71f8e39e208cc1b7094a075c518883280c30464680806086432c1c5a583cf158d018608c89bb00c2013c19082eb0e6e04d2190d16b0875077e05280a70c89046602781190e0a349403081df0641060601c818103b50c8634986950623107c17541dfa2ce10ea08cc04f0232077c624800508760702132c32106b1077e08c874d186a026a08cc04f05d6) (ReplayFast.packedGroup 6 0x1de14080770c523a747a38267068e19720f6c3cd135901de18b8077009a14dc8888ab283cf315c359413182020d3a03bc28101560c5c098807710be14f45614077800e04c418b852f05020134135807722222a8203bc1e722222b6448c89a5157207b403b847508be126a0f3c907132228e40f88ed282630c5c0268255047e001c18b852f009a095434d82350d9613ac67c8d1907de03cc21885690262064c0d688750462442c56e879b048e18c43258e9903cd08c653b879b048608c48df864b092a071a12ac25522222a92135c6e509d633e450d8d1907de1e442b48701035a12fc093425589ae444448e89a91ea63b4a11fc53d22222a6211ac04d046a013411f8475237e091c2a984210f09091e888853d157d090e29e8a5a847f444429e8ab4846b444429e8ac0846329dc47f895d120507b69598475157212fc88688bc83cf135c5c041e3899a33820e1d05120aa115c71d41bf9336310c33141bb8a92145a0cdcb8717ae11d460a41658d26066a021ca2f008505065fa8969041e2d4208fc987162e157a08ac1bb0561042608a8c1481df13a47f040dd9db6487a06cc9fd23d627c2051c0a91ded013e2a1853d1195006614088e4800f015c02783a100320a0400381c301460ae45868912815b0a045b240a3963a438c571409b81b20424108895e8033026c003801903d9026e1b380070136028c13d82848147001c04d80110dc21a7c00c83670d9a013c1d0805701ba2c6c29780a3133613342d440a380ae013c1d080070136004434f86cd01ba2c6c29780a301de373a051c00701360044370836700ae1a1a04fcba71bc1026e00c804f073e015c0568367133602cc058814109961334051801f0136027a06ec281183902b600c8367000e013c02b87f5015a09ec310883701b902b60278007015a03be1528662815b013c02b80070fea00641b3839f1b9e037404f80ef05620d54056850f08b102b6011801f015a047c68c89410c4628fc277852a823f02b43288a510a5503be34680ee81bb3d140a080dd2159042644c80d9127101867048fab08c6488200cc3670d9a001c34f8061003209cc29981e30a82373a00cc061000e345c02b8281009e0e8400880190c7a18ec61b81651b91018600383670d9a013c1cf869f00c20424139834b0c4a0c0c6e7806700820ac42f98b770be2182c88d410980ae0d9c00380610c7a256c027839f0d9a316416991591a7a027a030c007179a006602b800706ce01848918f870b8a006406ec0af05a635ea00ccd4d0cc5001e02783a100ae0a046188057009e0e841408019000e09ec06e86290211006600c81c300ae0a0402783a1037e1d3c6148c2f03ce281408f81fb857225da0f3c609104906fe003827b1b9e04343c08e8d06ce1b3434f81bf0aa500660e1804f073e0e8402b828111ca25f41058c2f00321d3c61485bb0de628145e7811e83c70b3408f4019800e09ec6e78367009e0e7c02b81e30b7a154c133843700c2470c00c8f868387015c140804f07422d920dfcfb103d104a66178b2d1839047e1398dcf06ce015c4ad83c9014a0cf415d82fb039e3aba084cb1d16ca31ac57140ef8522256a056c9ff05cd028e62c895a803307ec00c8fcd1e42026e649865080c30a54128895a805b3aa405a4007809e0e7c1d0805700c21ddc140813501361d3c1b380071b9e3c9c15482730eb223940df8e74800f015c030804f0742026c1b3800705021d3c09a81b90eee028c2c7839f0702047c35385271fde3f147ad802d1cea019c15589351dae413430d87830211001e02783a100c21ddc1cf8057050204d404d874f06ce02b473a806705560aa41518ed7209a373c7f790090a4e00ec12180071eb624d4145861b021102b602b8061009e0e8404d8367073e0a043a781350eee02b485d812901de06846e78f2704e61d6447281bf93fe05247ad41a18a1e08fa094c46d21b502b6140874f026a118c86d4061809e0e7c03082a9054602b409487a7071104a601d8935186a34147c340ad809e018415482ab073e019c0d08dcf025202b48d4412980ae013c1d0839f00c20aac15482a3050206846e7899907ba019c1c4836b201a006461a8c33046a050c6d6812919063c6c7a181471f510686027839f00c20a8c01d8935186a17f2030c0a3009e0e7c34f806108b2068413981e71b9e0e2434a868f0d120c6c46d843a8343028c0308d8503ce1164030804f0742015c14081bf13320f742ae81a10d5a070a0d0c69f0146018422c81e700ae013c1d081bf050226641ee855d08760e7c34a868906d62e8c11881a1117d08c602286391066169c6ca8be283cf1164030804f073e0e04091811f021a0e744ab8356837f015c34f86cd06ce373c13582790eb228d40d18fb082cb14bc00e8c1c815b27b41c44061814601840568b1921c105060598119129104de6d2814919c904a60948140815b028c7698061837e10ec09b8165009e0184139862b0712091c14f87a680c306fc210805702ca013c1d0839f0462018447280ad057d06fe02b816507ba013c1d0839f00c2079a056cb83015a30646b18b5082cb1b34356889508b1050642b88e1113206fc4334137809e0e7c11f8458815b183c12a40a3809e0e7c1d0805701461ddc09b806705560aa415180ad0282155c091871d0d82076a0a0c1b906e631242578fed1daa)) (q (ReplayFast.packedGroup 6 0x3f620acc34106a60d441d2822700c60a9c1a3800b0f86079405880070542016c0c080ed19360f7c0bd81db02de064c2b983fb031648a41df854f0eee056436c8d9d195e369c6698d211a72354c6de84130bde036c01a830e82b31ddc36b84a71bb62b2c2a8815902e245bc5ec418b81620d441a0811796e206da076c17b044e0d1c1d287c306a606040ed80ed094e189c2a7877713c503b61a08347074a002c03187c303ca02c4003835306a2089c150805b030243c40d280ed034605bc297832f095210849668ccd081601cc2a786d322ce146c34b85b3022e01343a78c31071218241f58bbc822f31bc18c874f07f1016e15382272446016c0bd81d480b7089c0c581c1020e045c4ab9129239e105c33787111936075c3bb801105aa129c02d83fb052214a202dc05b07661bc430b8a8683cb0d4c1a883a5044e018c15382a1068e001c191820503fe080c3b58ccd0816459c10c81d5012a041c0bd8c9b00b61ddc37890d5031e3fb2064c3a50a31002e11383a509920c8c005805d03fe08142058219068e0d446e884588017089c264832303fe0e94102840b03aa33341a98219068e0d446e880070ed6459c36a8203028a12ac00582a702f61784064805b213240147aa8f81051a3fa202dc7c700b622ec4c282631e450326064818f0de2016c45d82631309063e6af84db005b2b7c0168acc81933c8c3e38fd680170f9c1a381b9074a089c264832303ba08140ff820308160d4410c8dd109560514064818f1bca07946f88df71bea46b4005874083cb1e7c8d68e07051a380a0c7ce251c9637ac1468dfc8193089c1d284c90646080c0c783e7068e08140ff840b1d9e0d4410c80951ba2075408384ab0da61b3c0a28e41037203240f2824e819338647098de31be6032470041e58efe0792127c007049e0a1a255c2a109b912962ab8dd2893b1ddc78b43838706264a24dc22b0169120687386b288f308e4773447789d2151c3558f350a2511ae2de89a100ed0a0e141826f1b21117e5828e10889b076c0eb80e3164510de49b820d148e2d1a16ac01105a9107e1258007050d101634083c888031a2c62241bd8c6206f21fccadb134e00447458a8887eb0f7403943ef8dca11da1f5cdc50cae11ac32a43e590ea260a1f0c3bd1a910f5623784551c910e2e0ed838b03b10eee59083c4876f004c57943b59dde38340a48f2a875f019c591912f0e850ea60ed81d903e62baa1d1cc8d11d90e861a382770de90e7e1838786873b13cc593852d073713242c64399896636441418c9a871707cc06b428f851e496a164c55122022e7c16443898e9e2f945ef89dd1d2e2c0204bd189012e4b0415b412f985e244c0978c28832f188441b8197139236421c2c9d709590446088896a8707274c08088f481531fb405482e31e050dfe47a80f910cd06560ca8a5486fb12bc2ab80f5087625fc857436b9c5e20d21b4c9e910ce083447a43618242133c28a435994e62412132c1df04c90d5e53a8d9086ab011c143434f86b2443c63d4345899a198a00dc2cd00350d0e34a83ee815f02bc05886468117022c730433f86760a02147c08f1a5e0a3c0eb433d83460f2219dc007005b013401641e78346041c0ea402d805a04c425081e686570c8c206431d868e09e2147c0e316690326064828e805b00b40f3c6b70d661a940f34315966a12c2148c683190900b6098802d0522023c315822f0c6e2cdc74e42918d6e14dc5258c6313a909e61d2827884b70ea4182402d805a1adc12d813122ce013a12dd111130100b601684a1026100b6016863708f10956387857903a908fe35690f90a5900b619585c90c5a04c4372802d18b6375c713902b0f5e01cc4888205230e096a016c131063a04c4372902b05220d441a08255062a0f54016823e85233bcc148431583fe15da11fc255047e06da148c29106290cae743833a863b1dd400e41e78a7a2b1a098c281009a001c0f3831d2222131c0f3832b222204c2195c32b2222243c31b8a8b108d0cee0f3911106750cae19581e6826304c4559433b98c626a218ec92b0d6e1f747a7426b85020134135807706c509ae026831704d60c7413583170a7a109c19cd1eb18050c7629e8b808517228421288ae84a71514129426b800e0c7425f828b00ee09ac18e86af11b61dda18ec28b00ee09ac18e83390c262ecc4b38ce915990ce63098a66863b1844135c26b097e332c46d826b80ee0d8c03b831d04d618dc195cc631e9e275408088f684d718dc0038a6b04d6265218ec31d000e23bc7a7431d800e0c5643d8a8b14950a466318290851701347438ccb000e0ba446d828a8627184483f428b80ee04ac477828b08763bfc78e829104c6109c51e4311802a2132005c39300150bd6276880e85d7001c48f42e78daa2af2005c315001504c629b8130805b3ffc01642d18e3e075a086c021021a351a15fc6e314250a4643489a913aa14ec4b9428b95a244b44b9426b8d66318c62b425b84aa096c1354285868a096c204427b93ae4412089c11320d909e6113840e84e71a44521851484d7277c11fd097047d095611791ce848f100c1fa80730e2d090e55686950a5906060bd8180847f08bc3fe8a5e80ef08d4026807710be459c35b8543110908d642f833e81e321d41f08b9f1b22143c0784231877644820f8ce1514861e5a06ac0d50605) (q (ReplayFast.packedGroup 6 0xb4417d41c39332070a158c2fb24220ac215ec00714f509ee7a58e5b029a3ed212cc60513e1093e127888c84af1b6c821424b933e0cec4d342439852039e8e28c1c808710cc021861d008e039a0fec0070759039e073851683d3187403b406580ca43ba0dbc6cb036d007e00f8310835b07f41f041ab8d5a090a0cbca23095d04ee2ba83908253188441b8fc106964a9433140d9868e3d1c13b87ac81a305247ab40a1a362194c24985cc8127219c4c980fd13a502361e988fa80eb03e44af4065804a24b202ac5e10bb216fc881404b8dc218843348afd054a0a9c1638f66808316fc2ef402580ea009437080110096188c02a8065147e01d43708055004a028402080070022065c37080ff002e3e1436d86e3050200541c8835b08e6302404083cd078e0ae41408c1d189606aa040c28112fa45945b2406581020b9202ac00700a90106003804b19ee015402082e480ab012c31181ad0951012e012804b085a028421a88750d9617d40258435000e06b40f4404b8c46092c67f807504960094370801101421b4c31184ad147e0344331856500960db446b404b804a092c31180750dc2004451f84ad01a2001c05081970cc6159431780cf2312012c36d86e308421b4c2ac849104f6271c6c887db0822235c140835b0356023406c812900da0af403284b508fa04ec3a6809300b6147402a871a81b3036412b825905ba409422e8e3084b33f8c22e8e1c811b0e0c0464257a082117471b40d9a08e03647f582dd2059012e03a824b0dc2009405081970022188c128804b083e12b451f918901a20ac2025c251002a012c01f882a8497001c01280750dc6120c24281ad01fe0054025803f1f0a092c6e683c6849708141f18d4d178107a601280750dc200443118a3f0aca07a2050c01f014102e62f280b8835b01d437181ad01fd07a63118b31095906b62c584851f0a0f9203ac0250c4601d40d686cb034e1b643408758835b09640f48075004a1b2c3118e7904ae0e647c281ad049628720f4c02503d1096601286cb0c4639e407f81e884af1b2c7b341e98c4640fa03ac1e9004a188c03a903f034e10145ae41e980ea1b2c3118e7901fe159c0d6c4050db106ae4ba8a77223a2f0a046c377132901d6311808d00ea1b2c2b386d90d3e03fa03ac025011a188c24281ab143a120c334807504b2095c00a86cb0b1631f40688d3d03d20b920d5c6cb0889023631186cb0db2188c256867f0d76009431192a9147d00963118357071206ac012834b011a0c0c17e80870fc21992046c3890c461b2c01286d906ae023417884ac811b0d2c340862305fe0f0c0438a7f0cc100961c481ab082e023401281ad07f6102c62182bb086e2724141443787f60e240d5840b0d960bb462182bb0dc6097431184a908420a0460e8d71185d0dae320836a885f2d94604820f12f9102e1c48c3c87f70e2420b81ab010e0b2c61e80b4804b15c434a8c6100490e261ab86230d96159c241838908160fec36c440b8d020d2c52883c507923194043840a87f70d2c1c484850c46356c1818a2b011a0b346c8438986ae121424185670c46007c009836f139e29441e48c651886021c18182e507121b8c02c438980261b2c7b3838886af0fec926856b09ee105c0468356882f188c256440b8c460bfc18182e5059a25321fdc00701fd0fe638f82fe87e30edc0a143eb90f2202207dc0fb01f228221eac0670899024e04983d521221174725421384260fc42cf43d78d36294a1d9c2cb07ae0f1a1d0c227011e075c1d283470e4a46f2101c08f040624ea1ccc023002e0a1a1c4c72319410d4620090e4868707dc61f4341877e4812197c66b08f90c8e171830d0c9a34da187c6db23150bbe74485aa81cf04ac09380e70a210b5602081d10c2a015c8a04291892209aa146c55908fd096e7f98ff108aa3fda127c8ad041e212a111ccb1195e1b62103cd1f0fa5080e4ed81d883cb27248818c9a820f10dc7e840e581ca2cec69780e304ee326a072c0e503ca023c314827709660e644aa810705dd079621785bf16e5039607280230042070600b8a3281cb001c13b80e5003e023c31489e50742255443a81a3077503960478629095a03944f281c10906496c219828322520c5449d880503b1070611682210c521a6c3ab8d130b4a18344038283187503960e083a1044a1f4c34d80e50dce43d44e492ca81cb1f4c4e483990742089424792cb0742023c34d81a509f218340ec81f901ca1aac92d80d70d2e175437a41c1800a100464b41b78d9a081c1ef418f85ea0f141a188f2831711cc3a5410d84fe0d9c0d18a4d044604320c0c2cd00f505c60b883ec82f71b540418cd116b105c6104825a82b321c419f8878827f05ec09bc50f1669045e51288730422296a054c137014702a405140ed802a2f52064c6af06760eb202dc05b08bd018e03180c91c1a114c70740c988ae116c7df40639f6e382c2368fb880b7016c22e84551c19016e7db846f1c15002e1a983411e420d041a98351074a032403182a100160d1c00387c303ca02c402d80ed0cde070409f8039103a452c0088116827f0e9407680c90e220d4c3e182a702b21ddc31385db027e326a0acc3a501da41ec1d2907108a60e947ce40ed800e0d4c1a383a5044e032415087c3054e05bc0c080ed19360564666840b0dbe1ddc83d8c6f031e) (ReplayFast.packedGroup 6 0xe72029d11507ba0ef469e4033880e2f6c1fc401980b6014c01481cb039e04848b389ff05b604d400c80771b6227443bb90851e7e3af481c8f9f20d2125c83d805103c20c3401940778032016c26e4019805204848b3850f003236c43a640198052143c02d80530396073c8b389ff00324904626826f0461006609a89ff0eee05cc00c840705022df200cc71f05fe2f6c00c405ba2ce07f4250916703fa00a40e7834700b60bec1548b1908b1016e8b381fd0052073c1a381cb0e3e103436a8e9d05521d34930845880a70d2c014810f00b6189409181cf03260bfc65a80770dc21b6c029857b01fe027a029c0290c4a073c08782f105fe016c65a807705b6459c36d81fd0dc21b3c65a8121021e364409181cb039e27fc0c9869d013e0f041e88f4504b6014c2b2856080a70a040fe864900a603547a08fa1072602ea06ac281185207f42f38f9f03fa31bc05dca9311060844562405380a63ce475b905320623e4482e81e100d202ec18484c12329027e14082b90fbd01de62d81b700e5016e34e8e7d0dc60d34452824a8053438401480770042016c73e86e3069a0afc125405b89d2145403b8419086220d400b80210052015c870916713fe1a7409880d521c201dc41a916709d2144c28a8017029210c4014817d13fe06e43bb805b045607341a382fb0d1a3a4202dc09f07ce016c08d889f1fd639bc7ab8035076105263608935019a076a06ac4e90a2a01dc20c8431106a005c010802900ae144c297817d21c2459c4ff814901aa24343c68b588293459c4ff869d02631ab484181ff07be34f45ca81a723aa1f4206ac3e703721ddc015c09f063225fc7378f57005605241d888a911920e3c4704077805213a428a817d21c2459c098834701aa10fc00282770c5227fc6268077013607344bf88e5034b03741da40d5805203541a384e90a2a0224532803f056104c6014834709d229cc047862b01aa0bc46c881a5237a20e43e940d5805213a434e86cd034603543158a73011e34bc6638b1105e103560d186cd00524384274869d0262022406a8d910c520a0c16680a31f120bf2098c1db041205f48708029057e13a4289852f062e30244bf859e805313a428a817d21c2459c4ff81fd050204c401486cd02d6070c21f80d514ca0e2c0ed83030c4a25fc19988e4838743848b384e90c56023c1ac838b05e100a6140817d22ce07f487083dd133235b40b580290c56023c697838b168a474c8de416b82fa438438b80050dcd00a61ee817d22ce07f4274851503720b6c21f80d5007e3adc0b58028826305f4140916703fa438427485150842144c4ff8017106a04c40ed8b4503e6445c1f181c322ce27fc870817d09d2145421081fd050220d4218813103b607cc5a283e3044a1b4400b841900461a740d3858d24de06ac4ad8f45058630a4073c5e501cd04c603881cd00ce2b84454882d1191017e02f813112610cce2898b4f0d8236aa0cac195143d0bc6932830284972cf473141979b2221d46304187854a0bfa06acf3d0a29026e03380d51269017e04d805e818340cc82883e91f29028e00d8010805b0a8c051802d05421b8c20780d308120ca40fb894e805b028c17882a10546001c14e8d27005a0a5406085530a2e061c33781591e263c342328f16830f145c2a98d27030e065c1ea8158832f145c2524187830e0d0c20480670249061e069925b043e02d48958067126a076400989211679030601f89ab00ce0bc4051829305420a8c0168bdb06660a74935803f1b0e12b2016c0a305e20a841518007053a349c149802d0072061c0dc866f0666065c36a8e291ed2076469a824b01820df2125c3e7067601dc26190371fae3aec1cf9014832f0ccc337803924d6065c19d84c31e26289c43089cb1315065e3378d2724d60df20c3c29d0146065c935826b05420a8c00382f1052600b401c8d27030e0ccc0ac83eb1e0e3c4c77d82e310b9061e14e80a324d60a4c17882a3000e349c3728187193a327c36c4197853a0a84151800705e2028c149802d17b6034c31680c1932e154a016c0c1005a0ccc33780c113a2349c026837c805b2744693927b0e7e38a45ed82fb0666034c0fb8c8702b230fc78381e31e32193453d910b005903064e88d271e2e03040c3c33302b103068408d270cde0ccc25740a385420a7434680a300ce0bea051c389032e005417882a3000e0a7469380a30676061c135866f0496339c0604187830e335c19d8d27093a05643bb866f09864202051c389032e005434682f105420a8c003829d1a4e0f9c051818700ce1ddc1cc849c830f1b8c311818681470e2434682f105420a8c003829d1a4e0f9c01c80a30732092c3bb43999baa3af481c90171ac2219c4c9830701f21dc2125c197002a0a8c4d58cb88147028c4e0824a8713065c00a82a1054620dc4d58bda832f0a84151829d1a4e3cc414b84091c521fdc05286e5126a00fc2f0819701810d5e1bf89928667145c01f833285e30a84151912f17b60a74660835706760a7415182a1000e44bc20782f10dca0e641c481e907a90e2689782a10546001c14e840f0dca0bc41ab833b053a019c1c443998256019c0f4838999ce289a1abc00701e6349c188c77b14f90bc60798d271b3e00ec17881e907aa2a0a178c33b13e50b9621d8441008a397207dc4b901f6243c07e88f885a3)))) (q (q (ReplayFast.packedGroup 6 0x2dd2031cc5f1111014e0798202808f239c596401b84ee0e0412e801b01e60e94140837b14ee28ec4848a5512860654527401b84da09dc16b8381258203cc12e8e2f00361234297831706f629dc51d890914aa287c3af899280370e04023801b025603b45cf914c80370e04095850f05521d32000c0010036000435287f080370134359800180d201ac03187fb18a2209c1b98053003601dc00090c080d7006c3e64069800e1faa029c06d00c61fe400d87c900d601a40e381c518a203cc10588230f6e46ec029406d80361f2403187f900d601a440b8c511046071c0798cbf21c22042029c81118d2014a00dc84300c634ec00d405f81fa2eb200dc01b00221fcc035806d00be0ee200dc01b00de01f202fc7fb0fe60f3c3f8401b80de017c0398097013e0e6c00d409f812e02c4811401b80be01cc00d8b3b03b2260c1ca926e803701cc00d83bf063e46f200dc01b0346017c0398ddb24b628cc0458049007e1bd41c583ab0a9e193a04bcddb095901ce366809680df01cc072806f00da20bc625883a812f325c04b4073904e1b2c64b8072812f20fc4138c53100501f640d806b00de01b42b18cbb0fe5017e02f86db104e023c039c80318a620fa02fc69900e6017c36c407380de01a403686cd0d961f3c0398c7500fa3202039c7cf09ea1b2c366808f012e0d0416c80730166122a04bc7cf234e01bc0368cbd1a9604cc6128d50810f3b042d8407d907206da03bc1b30f9d018e91e884280bf001c0004053800e1f9a017c6111c8500b61a98145005a32e43fb83d9005e02ac7438663002208dc61f8565056a0adc14989c709b900be0168145005e08cc65c835323661c448ba849f0d12158488b80151e8900be0a2802d0466142402587f707b232e41a986e31d0e20043318097005e04ac0ac8f171e220a14026863b0996078c24f8f0f0d823594551910b147500be1a98e870466142402590e101da1db41aa82b6805b00b41a986e3028a00bc330913f118500be01683530dc618f44618668805b127c743802f1a020d4c1f3814500ce017c016878d197100b60a280671d0e00bc68083530dc60f9c68182af005a014c0268259153e18140844053828a40e475e9017233a0cdc3b292451fb2014c4f885210662264c24881b901f2109c78b8b5520d1017e614804d20723af480b919d060e0cdc4d889f50ece1d941608bdd248a26cc12d829d00a73f64290833103720a42017c251074500ae01585451c463b4c292804b08420a045cd8bed18621644617402b9da61514292802b22263be403e402b8052149431590e11da6151401584a302be0bba015c01900521494870802f00be161c762854508460bd402c818f0b0a021c015862b050226640bb8053208a07f43b6807680a71ab421190e109d21a743c789b90692014a02fc54521c216ac16a852a805f00a431584ac80571b341fa4029805600a48978b19005200647698a9b047100a601580f3005207f408e8281062100a60158029003213a401780630a1e2e6447e805f050202ec04f8be3015d02ee08c861b0216319418f81ae815f193c177858703621e944c18b2f1029027e1ee8999036901f634e898d13ce0fd202fc02b0a1e0064274805f00fa0a040a0805b103e30a203ecf3702c2193a031c02f00323b4c54d805e80b72514595820f16fd00be01580191f323e54229844b1f363e4c2a481a0805700a400c82db21c2335c2a4823903fa017c7738e95005e3e540158f97097a104c02d85591f3202fc24a832f00f9016e00c90e119ae15240fe823900be3b9c0148e951f2a00ac7cb8413097a00bc16d805b1f3202fc24a807d0e1648642248455050247140cd405b88963e62015c01919ae00ac27486030a2900ae870854900be07f411c852f019633dc077894113ae253401f826b15c223248c888a88053006439f80291d82016c031809f1da600aa04fc50f0c9d018e014805b00321cfc2a4864e80b7006439f81fd0a9225c40fe80190a92058c757861b014e3b0439f84e9084216e479b805b131a1ddc140824280b70064140842f00c500a60148e1703f900a687080190e7e00a42a48191037500ae02f87d4805308e439f8a9512f5006627491670032016c87080290d5a00ac5a787310a5900ae057805700521ab400c805b03b2020c04781d509d214541b091670d3a35742018267094601cc62d8b9505e60f1a014c01900b60764041808f22ce13a428983610a2a052429781d521c200a40dc85690c06027c1f3821f015e3574201824700e63ddc5cc8777028600aa057c05b09d200648b3851306c214540a48518813f13a402d85150032076404791670a260d840a4842103aa438401481fd050220a45a282c7185202bc0b58941052e039a02dc05b003213a48b3836100661d3203bd0571c7611c482d405b8a1e00648b384e906c200cc22c405389d21a743568d3d06e209348534033a25e24d406681d68053459c23b4019a2ce13a44ff80190a8e1aac29440198052048c0e7810f0242459c274869d00b60064356867b006636c41638d3d00ee0dc41268da906360c043148b9509b900ce01481cf0396016c090810f003219ec019828100a6027c36689991ad9027e0148121021e19ec3568123039e13a434e8d3d00ee0dc4126902080ef0484087867b0d5a459c4ff81a7033e21d421e85450a1e) (q (ReplayFast.packedGroup 6 0x6c50f41b38036285a0d8c01b149106be00d89d28357006c50041a1803627a20cdc01b1379065600d8a048323006c602418f803630c20c6c01b1735061600d8b1c82ff006c604417d80362f2a0bcc01b151105de00d8af882e7006c4d3416f80362b7a0b6c01b125105ae00d897c82c7006c4c94161803625420afc01b178d053600d8c2e8287006c03d87ab183904f609e80b4823f006c57140ff803629f2076c60d005d02ee275802e8037006c11a406b8ade00ba034c1a3062901862b5802e809b1cb4017400181760064390815f045e0d1c7638255074e1b94003806901da10ec1ea88e501ea17ac000804f009a0b9c168808301120bcc0358be7016a09ec337902b06521d3c28d87ff0bc63e1c5b4811f0ede0184349814d0e6a03fc0a1406b800e08bc1ea843b074e03d460e88e50b0a01ac3078aec82bf1b9418e415d8e0646920add229005d05660ad8159122e2f2a0adc00714f905661d0897c82af419c830855b1ee1052e6fc855b1ca101360268b36828738ac50687511c35014e8d2830504ba014a000c0011eb9050600081aa827f00041e8413b8002279a09ac001159504ce0008cde82630004269412980023dd2091c0011d2504760008cce82370004540411580022c52085c0010f1d04260008b8e81ff000440940eb80021ef2027c001220d013600082f880870004588403d80021b6200dc03d0036010a01ec04d050203fc00d80eb04ba001c07683a5217241ec2408096803703ac076826d01da03ac00d803d059203ac00d82a7055224343c6828100021b945ed840723ee461200dc01b0212010e027831680373b4c00080eb050203b40218a9d0d5e175c76890e10a4a151400d864e8087042454e800701da214c0214109850203b4075810908620e940c69102821315244b840eb81d603b207fc281015603b2077c00114ca0baa076c0ed050101a6000822f0dca18ac037806921ea023c59d84f5222a246c4aa40ed867601341b14091812233c2075c04d08d6332a064c263195501be0008f6080bb001c535403f84e616fc2e084390275000601f80eb0da61b5c33280010d361a6447587771b3a114c6d74001807e03ac36986d70cc2000401f80ef00ba1a6c34c806f02de019c47587771b3a35fc15480ec80df00fc077869b0cfa19e434c806e800300fc077869b0cfa19e434c800101fe01be6da87770bee0a8c6bc4001807e23ac07586d70da61984077869b0d321a7434f87771b7a334c6b38daf1b3a0c3425d844b1b260edc360813f1a12088c0a38000807f03bc084803f030a05b433c867f0a5100fe01f80c9021203bc075869b0da61a6434e86d70d3e0aa403383d5060621e408583eb1922326417182a30236088c08a8b82807f032408480ef01d61a6434e86d70d3e034c0bf82a9225e24d40338015007e0c0c08d809322ae01ba08dc6d701d60c0c34d86d30d32088c6488c99194a1fb42e582e313e1032608480ef023608240bf869d01de017434d869f019204745db88d514d6048607e815c823b1a6c34e869f019244b208dc04d0236052c08480ef023a06146da411d81de1a7434f83d511dd046e08480ef0da61b5c08d8179009a088a08dc0ef01d61b4c34e86d70d3e019c15483d50522042c64c87ed19220a8c1118c950c260c24813410b81de1a7434f8179025504266ba8d7f08aa35ba07fc0eb096d03be0ab80ef08ba11bc6cb40ef98aa1154627406f81d601bc63b8c6d05ba31ca076c69b0d3a1b5c6d78c5d0896364c21d83b712ae00fc1c240eb81de03ac076867d0cf217ea077c0ed0cfa19e415085fa81db03fc07680ef0d3204d43a78dbc81ff332c077c0ed0d361a643bb40ed81de0aac0768d7f0d360c4a076c0ed01de0aac34c8c2904b635fc2f48d6e81df0d4c34c8281185203bc302815681df1a6c34c8c1c81db0a84075c29f188e35fc2378d74801f091400740a18b6e028204bc09714c103a61af837713b24694079819304ba3b34614926b0aa6189c2ce40db84ce3d1c0fd8c288117022c143400f8436003a03ac07514c103460688e6e8003036c00040e799420b92005c00b04f1035631080d50db6463c37d868b0fb1035636d8d02819b04a4022c0cd008a2944133834b068a06fa066c6931889011625983510c523f3c1a58c4504ee1a4434285bf05fa0c0c16580450a5a090407440cb804a297407f40bf8d2a260a020c431008102ee20083d6800300042f640b380021bb2057c0010e8d003e000800e813f0e34583409789b60fda03ed18b0daa49aa03bc429124901ce0518b28805f01dc017807280ef01dc5f6802f805e2e4203bc8c100021aac0038a57005e20648ec8d3b167e2f4410880770a8e2e8407e815b16f645b41098ca306ca07bc18584d10af901de35591d9167e34ec5e88211005e32a46b98bea805f00bc46085430a7e2fb469d8bd0805f00bc039cc0f17d900be0178bd90a5e14dc29e8ba117a207a4211826d059100be297802f118207ac2a1853f17422fb45e886ab142900be039852f07561c4c7518be117d61804039852f07561c4c0178be1174247142108b0e80e70cfc5f6402f80e600bc5f6407380e6001c52b40739576442c07e8c0f118101be03782e105c634fa037cd1105be3452036c0eb02d101ae76482bd0e322f1c03580fd0a9a2392035c05714f6442c56f4069811e) (ReplayFast.packedGroup 6 0x18ac0478b3b03b208a42588a33151e2cd2006c01b0086003403785a516750036366801b026200040218205001a00a44c183e30d121a4c19485ff01960532021c01b000200ac021801b00020194315808f1676001c0ec82290ef212c4267805880cb0f3400d800100ca0824034808307da2ce2041c01b0082000411a842b019d01a600d800100ca08a40148041023207f411b843b02ad0196021801b00023b3c0ea898300b20d9c0c48778808b3ebc0c640438052006c000804101620884100890116763b3c0218487032e079c08781fd088603d40ab404380363b3c59d802900021b34098804100460084015813b01ea10ec3bb823711e100a611d801b0002010c0eb8045044208b401480bf039101161e383c505961a5461b81ad005d010e00d80890106010c0d68045034e04f2022c01b000202240218083040a00a40498058808703b40178173032d00a600d8001008200a43668131046a06b45f8800d040a053420e80b513060ca4344818f031a17fc30781e1014100a600d80070285006e020823500520634032801b029a16dc02284750796064c0a68019008501160328041046a05e40224065805206340bf8041046a063c0328069028200640e4821b031501a6014818f02fe05340c68475008208d40c6874b0032086a032c179032600a40a6801900ed010e57f817c8053023c09480650dce001c086802903b60064047862b02b201a2014c06502521b9c08681a30c5600a436683fd0086028c8de86f50782496c356811c821b023c0948b3b0766168c10c83fd040e0e1a014c6cd005205e4086818d0c56023c0948065167607643738007044e0ff40218019078a21f437a410d805205e41118041046a01140c7810d03c2341a022c01b078e0f1415c8695029a49240e44029829a088c0208235005206343158065037a063a014c041046a124423a80451d0e00a411185b502fa138c00380ff08f6047a022c235044616d40f086188083099c0208045029a0394065c22303c2350c0c640478b2e0f1a020c04500821b340bc80cb1ebe1b9c0d381ad0b4a3b3c0eb8083016a0b2c02383c90efe1a541b681c913ae2dca020c15f04ee0d1c020415f84ee0d1c0d4410d831e13640bf40f1a4d6088a020c6290606022417e82cd0d9a316c0f8804101e1032e0bc806b01da00bc348841b0c52065c14184cf0bbd01ae0bc806a80cb01bc36d801b01460194086827f1465019603786db0036028c3e980cb00ca0dbc0e0414380de023c0bc81d9167608a42d2802f0a1a496a099c535124d026604c8f690129031623a814c812705cc0e4405b884a1bf2025c05b06ed0026062804b001201fe885811e80970314038400b92a60a2a004c0c50012001c005803981fe04040b5400b888e05f2004c6e5045e16bc079822f03aa1b940ff80090b0a0caa004c6e50016001c00480f3045e07540008b75088e1bbc4ff80c50462012c01c81a500fe03f40e684d702bd01fe53d84d70389012e06286e5001608c40038001088e024c1f78143046a03fc13180fd234a05da004c6e501e62dd411781bb06a6103c763866f001201fc53f8768801303cc5ba8001045e07540dd83531d8e00240918095230a14bc02581330a9608d2004c1ff001106ee1178f0481f3071407c81ba84ab39cc5a08dfe84a33ae481a82e31fa9093679d81471f31092e498860f020d080e7438028804b058c1018024848f35c40a640618ae60182122c2230c0a08d2121c45720f509060a080608477050401742378ab2122a10ec559091900be2b6802e839315c401741c3890a00ba0d6c581005d069e2c1802e833b15fc0174179834e00ba0b9c4f7005d0506278802e81b71b2c01740d981b2036a018c031064500b6003802c827719ec0a04081800e0712038c00701fd016e1af835d02f100960b1910b02e5006e00d813b004a001c066402580363a1c0228028803701c431292bd02763a1c12e8007003601c41e6814d008a009402d8193034e00bc03bc17d15fe063202dc3c906b60dd407f404786de0cf2012c23500b61e8c03b401b800e009409d804700362cec0d681c8803704ec1e6801a80e30d2c038407781022eb200dc025005e3a1c02280cd046a06745308bad003601da0cec23513c2020659c916502c101c61df813b008e0f34743807116760202038c18d008a08d4213814d02760674038882d02fd067631285930605016e02d80cf87da070a040c08102fd011e1a581f71d0e011c3ce8662808f06740fb8e870c4a087411d80cf05fe0ae40a68045008e08d210ec21d065a198a10ec19d03ee3a1c10e823d1d0e186a10ece87023208720e4c0cb0fa506763708e38819b033400c814d046a067411b806500460daa0ceca6900e2067454d926d152a03cc0e4816a833b10846b8825d069616dc331819d057508de31284ac8037006c6644235803630720acc01b02b103a600d80e881b7006c06d4075803601d2119c01b06ad08c600d88e480b7006c02d40938036024a115c01b0705088e00d8c28825f006c097421b80360cd2109c01b06d1083e00d85028407006c1bf41fb80360df20f7c01b12fd03d600d80f483d7006c2d041e9803621e20f1c01b14f1078600d874e839f006c3f241cd80362dba0e3c01b1545071600d8a3a8387006c59541bf80362e5a0ddc01b128906de00d8978836b))) (q (ReplayFast.packedGroup 6 0x2ac11a401580e200540c7802d007a03f4020402d800e00f40168039002b001c07f818f007a3a1c00a804a80730e940f44035801200f2016c043006a00b401c80708087063c01e8e87002900b601e818f005a010201ac18f007a00b411880ab008600d417482350852001c01e818f1d0e261445d8263048d010e0c7803d1d0e00544328007046a06c40d7816102ee0de40a64035831e00f40168231015608d42148e8710ca001c1a9850704560c9c27f803504c6097c336867509ca139c0e780b3055e1c9c1448139036500fe2988037885200da01ec03d02fa0094038816b1ad2061201ec03d001a005201ec0ad04e206140b88070804b009400a4019860a001c00c403984ba469401f837a806f183c351402b8056117422a8e408057090c7224025800e0094002817c804b003407f816b020201fa00ac071023e00140128011029a005401586270daa00dc11888ab02f900de002854d045205f40c685ad0ae635640ce402580ee01c40028373003300e40be4005808e009407f80830a92011c0268043003229a40fe86cd000a011412283670222280a00cc043008e020c2a48545006e00647438239152a07f41ee82711f2100de012804d0086188c0238005046a00dc02b8163036a2034686814c806f011c0418549008a07f41ee8271007a115482840258086013402380830a9208c42a28005008a0914356823509d2009400c8015148207f41ee82711ada03bc7e98263034245b40cd402586e6010c02380830a92001411a84e900ca00dc3398e870049019602383730086013404185490a8a001411a84e90ce603340124043808e001403284e9046a01143078007008501960418045008e001411a860f02de001c53d854904620064040404d808e020c2a482310a8a001411a80450c1e01a400381bf084e019400c804c80cb019411a4069808e0014022820300d10096003802480d301ac0038195046a01a40a6406b846a109c2e581c7000e33f40e24069833203fa032c20f048d010e02181aa809b011c0028235008a183c10181eb036e07bc02640618356136c0d04037808e07f413883dd1ada00dc11c8060806f048c01b4061952a3e42022c0070089013629f8d30808b011c0028235029a47ac210926d01e601ba01ec0470462001c00281fd007a005403590e10846151409380e100c900f602381fd00d100de129800580f6385c002401b9f0643642ad90d0800b011c03d90e10f5200140f784e9006e07f41f3801b00ce0aa415582a31a1e14544cb80d3007a1fb477e8f091e023bbc17187890372084a01ec4e900f600dc00d8515008e07f400287a921c2020c29780570462108421c8431132e029c244814900ea08c40f180f922c20114030401b80f6335c023803703fa01ec87087a9000a07bc118803d034a0ffc3198057009a01b411186ad0b7a2964420826704921e9c841829b052a07e42668c3905a6006c054823280db01ec87087a9000a011c0f78231007a034406e852f0c12167c0c8403d806e011c03d90e10f5200140f7851f0a3a00f4026cddd1e4a117478f403d93fe013431981fd07ce08c401e90d91f0639bc863855b0f3211448688fc321660a3420191331ebe167201ec04d007a113c22e8e531bfa10c410e804e807b18cc72f90c51efa11a40a9855b21463edc85e816900da00f201bc04700f643843d4800503de41ec4e2804700f6438401b80d3132e3d2428b403780ce011c118807b21c21ea400281ef006e3c4483d8f99028e055479d907713fe14747b981d3009a41e483581e300ea03e42ad844f0e950116062874a800b011c03d87a921c2020c2a48005015608c40fe8239152a01ac77380070089020e03d8cd6810344340db407b808e03cc03bc00700df01fc07f406b83fa08e454a8f9880d30f74138905480cb3cec83b8151029e39048978f9880b30784097404f9cce156c7364047981e11da022c0f909aa01d201fc16d020205da01ec0210026045451b821d009900ae015803d02fa138c00a814d023e001c07f8cfd06ba09748cd80f0807b005401e825d001a176c349803e807b001c01e80fe802b003400a8010808719cc53d404190ca08c2017c60f0ccd005600a800d00f608d200ac235001a0074297804302f200ac02086d5002a1a541b3802f03922fc400b8b09010e36fc3bc401582f20f141e48391064a0054584808703ae30dc0d685a8808701140408043001a08d400e804504c614bc1bd8cab01e613f466b81cc808b053411a800d003a010c23a8c4b008a0b842fc40458b6e173c2328d70808700340ca4041817601340e48511035a126201eccfd023d00ae0bc800d00561a443498685021100ae014802b033a01aa015c02900561b34027803d001a0104017809d0b4a075c76780430792011c43a80a503860252021c21722b6070c63288f2808300a4015800d0d2a05cc1e4875907221224167818122b630dc11a81d71ba2177a015c1ad047500a600680108037087c24d400d829a003400d8001005232d40bc819f03260c7c8de802b00ed00a600d8001005600a41e182b9008208d40068179008605340c990f30b6e187c23987d3031900a600681790052010e271817c80530d9c07f800d07820d6c0bc8193029a0dd4879825d12760632006c01b008208d4014800d078e1e941e282b9059a0dbc0a685b7008a) (q (ReplayFast.packedGroup 6 0xd4019804701be14bc0618015185a306a00ac033018600a40288035008e0214108814500da00140228015011626a4559842915cd022e77088ab13a900560028014808b0014003812b11de011200ac0150066037c003862b051e023c017886f095a35141db8e850d82253414b80e90559021606f808b010a030e04e80ce811702a446a40858a5e02a401bc8e3000a00dc45c406d80a2001c53586050b6a001c0028a4b08521732028c051002a037c05488d880a3005406f852f000e30445388005177e10a491d4035802a037c0038005013a02a404380cf006a01b40308065009710a437e4035800a021c027803500a1005601980e5002a00a60258002802b001400a809900ae1b54072803301be001c00180c3015200a4052808522f63a1406c80e3011500a606f80a901ca001c0148d45138e265c6db8e8501160a54071402981be02a404c8057024a019c014408b8132015c36a8007056a0adc149808a8187037c047925b0fa610540738ceb015203a200ac0c301ca00cc00184db01be001c00280a90029030e01980468177181421491c4816f298426d8a6e81670e54061409f89b614c445a40198166006204bc097234a027a025c04b008d007e136801e8107020c05d90af211202dc29880d08177020c05d909908ce392a05dc0b7085202ea000c0d5000101f603e8000805f00bc5a240e9805e0e2a072c30f0001038e017834e81c300bc08b40df99aa000206ec02f0775036601783a881af00bc13240d3805e035a068c02f0641033e8ba8000819b00bc1e940cb805e28d2063c02f12610316017910e818700bc5a740bf992e000205ec75d000102ee01789be816f00bc57d40b5805e2baa059c02f0c3502c60178224815f0bb400040ad8e120002055d173000102a62a78000814f152c00040a3a2be0002050c6dd00010276355800081331aa400040958db60002049c02f168502360178932810f00bc59c4083805e0f72040c02f047901fe017823880f700bc4454077805e224203ac02f112d01c6017888e80df00bc44d406d805e2892035c02f145101a60178a2c80cb00bc4494061805e2d3202fc02f16ad01660178a9080af1b0c0004055805e216a029c02f136d01460178b62809f00bc5a9404d805e2d2a01dc6bf000100c61d58000801300bc0044019805e2d6a001c001042a00040178003000e001400c8e4100ce1ca41d783a8803300640614003805e00c47cc801920ee001c001887b00660014095824f1e2214c43e040338e520002018c02f00021ca411c4019803200048318031000a000c83d84691c82019c3c69117002600cc0058125231d00ce00080550bba1b54581401980621b0400c403180021ca47cc8033005e0004003800310f600c4788800520f6463c36a86db016e092c304890b24d6097467e80fa806700c400c806703b500c6835800720f600ac227803b20c6143c09b812b01c600ca013c5390a7e2eb2001c003003300647204003800e000c013824d1e22051400283d50255009e01780010062001c0018f99028a009c78880050a9600b4033820d0422076c0464031800e000c7cc814520ee053c0aa8f3b1e22009e07080051645000e0008729028a019c0a280d30006009c49a4003805e3ae40b38f3b00a2051457581f720aa07e483c822501a62d146c08f7303ba08e40dc804d04b60a74150907b1faa40d405e8251066200c418580031a6e1c1c83e90130c9202bc574873a809b00bc0b38f3b028a2bac0fb9055044a034c5a28d811ee6037c0ee804d121a3f52026c3930ea61d52025c4db0f25011e00080470db603545fb804b0c0a2ff43548007118a232c0028bad08520132025c0050002012c02380d517ee001c53086db158e3b8407589ea809b2eb401685390a0d012e0178001008e03545fb8bad0852001c19083dd20b642341d58ef1119600b478d4047800e00140258c07175a0134023842113f6039431389eb23962ff4304802f180e2d2c41286311805011e0008bad14c21bf4023404d975a301c5fb84290c1e0ce2025ca6112c2001401f80010202249c29c8047981e232a022c001005e1ca423c4043981e0002020cd3b000100fe0008c0f000e292c477910b1565005601780b7002900f612b80008073118c090403588523f9200fc957003d00be91e8000805b017c530402987b611bc23084551c9d009626f85eb08c218ca00dc01b004a00a40168469009e37f2016d0ab0ab63de2014c46f08c2052a012c02508de118472b40259cda11a4858401b84aa23c4231801a803300ac1f94015800e08e4083812b1dcd003623485068013072c11c4001800a01c400080250309000600c8009001a0614004805300120054324803d000200a411a834705b60f9c30781fb005e03d421d81ef0cb20e94113826123d63eb406382c503da101a014c03d002a03640a64009807a0024016802902f900b60a68035002a192401680e900c100a60bf802d00520dcc01c85bd006a3f9c118803d0a6216642b9892701e600fc13e826d008217642108dc501b603b48818371027d010611383a50daa189c04c81da807f089c1d2926b0aa6189c5ed81db02260bda01cc0150c92016201ac029030900b6016802f802a00bc11a402d807a002411a8263002a06bc01f81a0802b00f40c78e87006a00b40148071002a06bc0bb91a504c6) (ReplayFast.packedGroup 6 0x7002e00040058005001e02b429780030086308c46a4003801e00f4005800f015a14bc001801d000a000421480430a0e03f40318868800b0004007800900460d744fc803d0009002e0068015001500360218001002a304402588d88007010c0014005800a2752005c005177d00260028bb6800700140018001001200fc21492168013000c009885908521bf40004003800a0034000803f0086000c49f805b109d000e0078005008604ac438800d007e000400a80030012233494e80ac8013001401f80010a72366a001c00500120054000800b084a041429c820b0032000c57b400d8086001400f80110082003c00a89630006000401f801b10e2213c09580c70242003477a401f800a004401f8001020200540078927003714bc0568c108023003c0028011007e10a40218005002a00fc000890b124900460098429015a14bc6e280db015d0026002801b0042021c00a80010022007c02f808d020202740128008803f000401380050086033404c80a30a5e0022008c027003e026400180a30a5e009c0088021026a0004021802b00520004031805480570014021828e8053001404380fd0013001404380090a0d007e0028087002a000402180651156016200dc649001d0046020800f000a00840438429002a004404980ad0a5e007c00280150126000c043800100a6141c6cd8dc501e6317c4b0815b160d00460028021010e10a40088005004e021c00080bd0dfa01ea008c01b0022001439c80868037001401080870852010c002808700021bf400d40218042010c03b4021801e001400a8061010e02640128020804f025400740258a5e02aa00ac015004a000401380051dc2003c01e89d4804f02ec00ac0050052005402080268053005c02188d4802b001400b8bb70002005c07e804f0082011c00a8506804b001400b8043004a2aa443f8539000a005c01280011552010c611887e804b02ec011c005156500866118001800a01a400780950002010c43d804114c221b4010805d004604d451e84d51945008e50c8069008621ec0208a61042236ec5104021800a01a4021887b00822984108886d007e01fc09580211dea141c230859e8043001402188ee803f371400840178002003a008c0db017d003e0218041002e238c0028017000e007c010801105b61ee445c887b0b92221437b826706ba108446c88df124a25dc8cd810301ee13940078cfc802321ec442800510d222e40ae8ce91112004442c4021802e01ba00fc041000a005c45c88d5119614c401b401b8192015200bc007000a005c00f8041005a001400b80fd010e084404e8bc9003635ca00fc04114c2007c1088068803f00140138a611ae629ea00dc0050a5e009c05080a2802f001c00b801b003e01040028a61004e30b200fc01700d1006e003801714f500661058120802f00148858041156604cc5634015842200e46514013800a00fa004c0050852021a001c003002a060c00480a700fd002600a80a70006001400f8009076e001c00a803b087604a46a2837103061b04058802f0132006408d801303e6133a009c003002a001400f843b002e060c009803b01a6020476e8c35047d005e00a852f041215cc2cd80468013000c00a8183001207e400d4009800600540c180b1002e00240f9801b816a1162004c007001202c46d1801a802f000c0118021002e0e5c659816902760a7c8c6401b8482006c03381d88013001405880090ef2368c1208009225e006a00fc015014e000c00a8183016216f4000809912c900660018025239a16e200ac003006200140018015000e026405180a100fe0064058802f0d9e1b54056801f03a2002459287790c8600a434980dd1b96061c4aa40298006026408585f71ab60a7c181401f8132028c050802f016201fc00a8019003e00a4015817b1b02076404481650132028c05080b1015a2592015c00304ce001c04c80a3014202b412e82a9053609d4134802b019600843219124805710ec04b80828053099c050802f00fe023c92d87d3082a00a407480e68053001c05086cf009200ac49d877901421b3c04c8029025900ae0018099054a09d46ad91bd005301cc774810a802b001400a401f814202cc03f4015800602640518031002a028403f8067225e036200ac0030132028c05080ad0062001c1048015003e00a401390d51cd611748614029800600c4471401f800602b404c80a3014200c401780c5003e009c45c85311195007e04c80a3014202c401780ad0c8601e200ac0990146028400f84db175a29840148027002900a626d88ca803f02b447180ad0132028c050801f005600a45e4402b88de115c8644029824229ea00fc027013e231a00ac02d124d004e0fa800507e1000e00a800300fa0112001c003002a004c06f80a9000200cc00f802909b60132014c01504ba004c00280870002001c609806a803f01c426d807480270054009809100f9004e06f8013000a02a4022825d000e00540198001003e22045558c131421007e06f852f000e33f453080e1016e167a009c015000200cc06f8005013a02a400f805700521b540f28013006a0114028806d1e620a640ba802f00560302036c2b501ae02e2028c935053a077c05c4045802a027402b86d5000a007c06f80a90bc236dc1598297014a265a01ac01504ee026c1594015810a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39660 : (runProg 6 (evenMask 217) (s39660,get4 s39660 0) p39660).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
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
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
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
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3471 := (m.bitC 15 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4045 := (m.poolC true [11, 62] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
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
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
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
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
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
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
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
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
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
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h99 h100 h104 h107 h110 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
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
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s39660 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4550 u63 63) u127 127),(R (R Z7613 u99 99) u104 104),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z5310,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1650,(R Z5848 u117 117),Z1650,Z1650⟩,⟨Z2667,Z6779,Z2667,Z2667⟩⟩,⟨⟨Z286,(R Z4808 u91 91),(R (R Z7764 u28 28) u116 116),Z286⟩,⟨Z908,(R Z5420 u91 91),Z908,Z908⟩,⟨Z1898,Z6080,Z1898,Z1898⟩,⟨(R u121 Z2953 121),(R Z6899 u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z459,Z4946,Z459,Z459⟩,⟨(R Z1127 u94 94),Z5564,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6324 u99 99),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3353,(R Z7102 u104 104),Z3353,Z3353⟩⟩,⟨⟨Z590,Z5195,Z590,Z590⟩,⟨Z1328,(R (R Z5737 u63 63) u127 127),Z1328,Z1328⟩,⟨Z2429,(R Z6568 u28 28),Z2429,Z2429⟩,⟨Z3668,(R Z7388 u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4666,Z7661,(R u65 Z32 65)⟩,⟨Z788,(R (R Z5339 u63 63) u127 127),Z788,Z788⟩,⟨Z1712,(R Z5864 u117 117),Z1712,Z1712⟩,⟨(R u126 Z2809 126),Z6810,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4853,(R Z7796 u116 116),(R u71 Z319 71)⟩,⟨(R u84 Z1002 84),(R Z5461 u91 91),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1956,Z6134,Z1956,Z1956⟩,⟨Z3018,(R Z6957 u116 116),Z3018,Z3018⟩⟩,⟨⟨Z484,Z4971,Z484,Z484⟩,⟨(R u71 Z1165 71),Z5600,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2234 107),(R Z6394 u116 116),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3415,(R (R Z7156 u99 99) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z629,(R Z5217 u91 91),Z629,Z629⟩,⟨(R u84 Z1435 84),(R (R Z5767 u63 63) u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2486,(R Z6652 u99 99),Z2486,Z2486⟩,⟨Z3895,(R Z7452 u28 28),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4729 u63 63) u127 127),(R (R Z7713 u99 99) u104 104),(R u65 Z66 65)⟩,⟨Z811,Z5376,Z811,Z811⟩,⟨(R Z1762 u100 100),Z5980,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z6843 u28 28) u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4882 u63 63) u127 127),(R (R Z7821 u99 99) u116 116),(R u7 Z339 7)⟩,⟨Z1041,(R (R Z5490 u91 91) u117 117),Z1041,Z1041⟩,⟨(R u7 Z1993 7),(R Z6194 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3118 u116 116),Z7003,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u107 Z526 107),Z5007,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u84 Z1213 84),Z5632,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2261,Z6452,Z2261,Z2261⟩,⟨Z3471,(R Z7256 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z663,Z5261,Z663,Z663⟩,⟨Z1490,(R Z5783 u117 117),Z1490,Z1490⟩,⟨(R u121 Z2542 121),Z6713,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z4094,(R Z7480 u104 104),Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4778,(R Z7742 u28 28),(R u84 Z179 84)⟩,⟨Z873,(R (R Z5402 u63 63) u127 127),Z873,Z873⟩,⟨(R u36 Z1830 36),Z6028,(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨(R Z2926 u116 116),(R Z6865 u99 99),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z4901,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1082,(R (R (R Z5507 u63 63) u91 91) u127 127),Z1082,Z1082⟩,⟨Z2083,Z6252,Z2083,Z2083⟩,⟨(R u126 Z3304 126),Z7059,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z574,(R (R Z5041 u63 63) u127 127),Z574,Z574⟩,⟨(R u57 Z1245 57),Z5650,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6516 u104 104),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3525,(R Z7300 u99 99),Z3525,Z3525⟩⟩,⟨⟨(R u7 Z710 7),Z5292,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1603 u127 127),(R (R Z5831 u63 63) u127 127),(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2612 u116 116),(R Z6746 u116 116),(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨(R Z4299 u117 117),(R Z7541 u104 104),(R Z4299 u117 117),(R Z4299 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4566,(R Z7632 u116 116),(R u1 Z11 1)⟩,⟨Z758,(R Z5317 u91 91),Z758,Z758⟩,⟨(R Z1654 u94 94),(R (R Z5852 u63 63) u127 127),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u36 Z2672 36),Z6785,(R u36 Z2672 36),(R u36 Z2672 36)⟩⟩,⟨⟨Z290,(R (R Z4825 u63 63) u127 127),(R Z7771 u104 104),Z290⟩,⟨Z917,(R Z5429 u91 91),Z917,Z917⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6096 u116 116),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2957 121),Z6919,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z469,Z4950,Z469,Z469⟩,⟨(R u7 Z1135 7),(R Z5573 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2164,(R Z6342 u116 116),Z2164,Z2164⟩,⟨Z3373,(R Z7123 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z594,Z5201,Z594,Z594⟩,⟨(R Z1339 u94 94),(R (R Z5742 u63 63) u127 127),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2438 107),(R Z6584 u104 104),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3754,(R Z7413 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4679 u117 117),(R Z7673 u104 104),(R u1 Z36 1)⟩,⟨Z797,Z5349,Z797,Z797⟩,⟨(R u36 Z1726 36),(R (R Z5868 u63 63) u127 127),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u126 Z2816 126),Z6818,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4857,(R (R Z7801 u99 99) u116 116),(R u71 Z327 71)⟩,⟨(R u84 Z1010 84),(R Z5467 u91 91),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z6152 u104 104),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z3046 121),(R Z6975 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z488,Z4977,Z488,Z488⟩,⟨(R u71 Z1172 71),Z5605,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 (R Z2239 u99 99) 107),Z6408,(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3425,(R Z7192 u28 28),Z3425,Z3425⟩⟩,⟨⟨Z638,(R (R (R Z5221 u63 63) u91 91) u127 127),Z638,Z638⟩,⟨Z1439,Z5771,Z1439,Z1439⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6668 u116 116),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨Z4006,(R Z7459 u116 116),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4738,(R Z7728 u116 116),(R u65 Z70 65)⟩,⟨(R u65 Z840 65),Z5380,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1791 u43 43),(R Z5992 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2878,(R Z6849 u99 99),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z343 7),Z4887,(R (R Z7828 u99 99) u116 116),(R u7 Z343 7)⟩,⟨Z1050,(R Z5494 u91 91),Z1050,Z1050⟩,⟨(R u71 Z2018 71),(R Z6208 u99 99),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z3123 u116 116),(R (R Z7017 u99 99) u104 104),(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨Z548,Z5015,Z548,Z548⟩,⟨(R u84 Z1220 84),Z5636,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u107 Z2272 107),(R Z6468 u99 99),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3491,(R Z7270 u116 116),Z3491,Z3491⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z5270,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R Z1498 u94 94),(R (R Z5787 u63 63) u127 127),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2560,Z6719,Z2560,Z2560⟩,⟨Z4115,(R Z7502 u28 28),Z4115,Z4115⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4783 u63 63) u127 127),(R (R Z7746 u28 28) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z891 84),Z5406,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u36 Z1834 36),Z6040,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R Z2930 u104 104) u116 116),(R Z6872 u116 116),(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z424 65),Z4926,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5518,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z6272,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3317,Z7073,Z3317,Z3317⟩⟩,⟨⟨Z578,Z5045,Z578,Z578⟩,⟨(R u121 Z1270 121),Z5712,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2339,(R Z6528 u116 116),Z2339,Z2339⟩,⟨Z3548,Z7337,Z3548,Z3548⟩⟩,⟨⟨(R u7 Z719 7),Z5296,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,Z5835,Z1614,Z1614⟩,⟨Z2623,(R Z6757 u99 99),Z2623,Z2623⟩,⟨(R (R Z4310 u63 63) u127 127),(R Z7557 u104 104),(R (R Z4310 u63 63) u127 127),(R (R Z4310 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4583,(R Z7643 u28 28),(R u65 Z19 65)⟩,⟨Z777,(R Z5322 u91 91),Z777,Z777⟩,⟨Z1659,(R (R Z5856 u63 63) u127 127),Z1659,Z1659⟩,⟨(R u36 Z2680 36),(R Z6791 u116 116),(R u36 Z2680 36),(R u36 Z2680 36)⟩⟩,⟨⟨(R Z294 u69 69),Z4832,(R (R Z7777 u99 99) u104 104),(R Z294 u69 69)⟩,⟨(R u84 Z944 84),(R Z5438 u91 91),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1924,Z6114,Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z6926,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z476,(R Z4959 u91 91),Z476,Z476⟩,⟨(R u7 Z1143 7),Z5578,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2183 u110 110),Z6354,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3382,(R (R Z7132 u28 28) u104 104),Z3382,Z3382⟩⟩,⟨⟨Z598,Z5205,Z598,Z598⟩,⟨Z1355,(R Z5747 u117 117),Z1355,Z1355⟩,⟨Z2459,(R Z6602 u99 99),Z2459,Z2459⟩,⟨Z3821,(R Z7444 u28 28),Z3821,Z3821⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4698,(R Z7688 u28 28),(R u1 Z41 1)⟩,⟨Z803,Z5366,Z803,Z803⟩,⟨Z1746,(R (R Z5872 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2826,(R Z6824 u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z331 71),Z4863,(R Z7809 u104 104),(R u71 Z331 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5471 u91 91),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6164 u116 116),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R (R (R Z3092 u58 58) u64 64) u188 188),(R Z6982 u28 28),(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R (R Z3092 u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z492,Z4985,Z492,Z492⟩,⟨Z1196,Z5611,Z1196,Z1196⟩,⟨(R u36 Z2253 36),Z6428,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3441,Z7203,Z3441,Z3441⟩⟩,⟨⟨(R Z647 u69 69),Z5230,(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1458,(R Z5775 u117 117),Z1458,Z1458⟩,⟨(R (R Z2506 u104 104) u110 110),(R (R Z6684 u104 104) u116 116),(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,⟨Z4030,Z7465,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4746,(R (R Z7734 u28 28) u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z849 65),(R Z5393 u117 117),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1822 36),(R Z6004 u99 99),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2897,Z6857,Z2897,Z2897⟩⟩,⟨⟨(R u71 Z363 71),Z4891,(R (R Z7835 u104 104) u116 116),(R u71 Z363 71)⟩,⟨(R Z1070 u69 69),(R (R (R Z5498 u63 63) u91 91) u127 127),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u36 Z2035 36),Z6224,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 Z3197 126),Z7026,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z555,Z5019,Z555,Z555⟩,⟨(R u84 Z1225 84),Z5641,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2281,Z6484,Z2281,Z2281⟩,⟨Z3501,(R Z7275 u99 99),Z3501,Z3501⟩⟩,⟨⟨Z689,Z5274,Z689,Z689⟩,⟨Z1558,(R (R Z5822 u63 63) u127 127),Z1558,Z1558⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),(R Z6726 u104 104),(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,⟨Z4215,(R Z7520 u116 116),Z4215,Z4215⟩⟩⟩,⟨⟨⟨Z247,Z4793,(R (R (R Z7752 u28 28) u99 99) u116 116),Z247⟩,⟨Z899,(R (R Z5411 u63 63) u127 127),Z899,Z899⟩,⟨(R u36 Z1838 36),Z6052,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u57 Z2945 57),(R Z6879 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z436,Z4932,Z436,Z436⟩,⟨Z1108,Z5539,Z1108,Z1108⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6288 u116 116),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3321,Z7078,Z3321,Z3321⟩⟩,⟨⟨Z582,(R (R Z5050 u63 63) u127 127),Z582,Z582⟩,⟨(R Z1282 u91 91),(R (R Z5716 u63 63) u127 127),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2346 u110 110),(R (R Z6544 u28 28) u99 99),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3613,(R Z7354 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u7 Z725 7),Z5301,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R Z5839 u117 117),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2652,Z6764,Z2652,Z2652⟩,⟨(R (R (R Z4367 u63 63) u91 91) u127 127),(R (R Z7590 u28 28) u99 99),(R (R (R Z4367 u63 63) u91 91) u127 127),(R (R (R Z4367 u63 63) u91 91) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4645 u63 63) u127 127),Z7652,(R u65 Z25 65)⟩,⟨Z782,(R (R (R Z5326 u63 63) u91 91) u127 127),Z782,Z782⟩,⟨(R u65 Z1695 65),Z5860,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),Z6797,(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z298 u69 69),Z4836,(R Z7787 u104 104),(R Z298 u69 69)⟩,⟨(R u84 Z997 84),(R Z5457 u91 91),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6126,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6938,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z480,(R Z4963 u91 91),Z480,Z480⟩,⟨(R u7 Z1149 7),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2216 107),(R Z6364 u28 28),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3388,(R Z7136 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z620,(R Z5212 u91 91),Z620,Z620⟩,⟨(R (R Z1365 u28 28) u155 155),(R (R Z5751 u63 63) u127 127),(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z6636 u99 99) u104 104),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,⟨Z3825,(R (R Z7448 u28 28) u104 104),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4718 u63 63) u117 117) u127 127),(R (R Z7695 u28 28) u116 116),(R u65 Z62 65)⟩,⟨Z807,Z5370,Z807,Z807⟩,⟨Z1758,Z5968,Z1758,Z1758⟩,⟨(R Z2850 u63 63),(R Z6837 u116 116),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4867 u63 63) u127 127),(R Z7815 u116 116),(R u7 Z335 7)⟩,⟨Z1023,(R Z5485 u91 91),Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z6180,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3103,(R (R Z6996 u28 28) u104 104),Z3103,Z3103⟩⟩,⟨⟨(R Z515 u43 43),Z4989,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1205 u20 20),(R (R Z5616 u63 63) u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u36 Z2257 36),(R Z6442 u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,⟨Z3447,(R Z7248 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z652,Z5241,Z652,Z652⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5779 u117 117),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2515 57),(R Z6704 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨(R (R Z4045 u63 63) u127 127),(R Z7470 u99 99),(R (R Z4045 u63 63) u127 127),(R (R Z4045 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4750 u63 63) u127 127),(R Z7738 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z856 65),Z5397,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u36 Z1826 36),Z6016,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z6861 u116 116),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨Z387,(R (R Z4897 u63 63) u127 127),(R (R Z7846 u104 104) u116 116),Z387⟩,⟨(R (R Z1075 u69 69) u117 117),(R (R Z5503 u91 91) u117 117),(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨Z2044,Z6236,Z2044,Z2044⟩,⟨(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z7043 u28 28),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩⟩,⟨⟨Z564,Z5037,Z564,Z564⟩,⟨Z1232,(R (R Z5646 u63 63) u127 127),Z1232,Z1232⟩,⟨Z2295,(R Z6496 u28 28),Z2295,Z2295⟩,⟨Z3519,(R Z7290 u116 116),Z3519,Z3519⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5286,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1582,(R (R Z5827 u63 63) u127 127),Z1582,Z1582⟩,⟨(R Z2607 u116 116),(R Z6738 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z4262,(R (R Z7529 u28 28) u116 116),Z4262,Z4262⟩⟩⟩,⟨⟨⟨Z268,Z4797,(R (R Z7760 u28 28) u104 104),Z268⟩,⟨(R u84 Z904 84),Z5415,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1885,Z6060,Z1885,Z1885⟩,⟨(R u121 Z2949 121),Z6892,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z452,(R Z4937 u91 91),Z452,Z452⟩,⟨Z1121,Z5549,Z1121,Z1121⟩,⟨(R u121 Z2128 121),Z6304,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,Z7084,Z3325,Z3325⟩⟩,⟨⟨Z586,Z5054,Z586,Z586⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z5733,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2423 u43 43),(R Z6554 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3651,(R Z7372 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z5306 u63 63) u127 127),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,(R Z5843 u117 117),Z1640,Z1640⟩,⟨(R (R Z2662 u99 99) u116 116),Z6771,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,⟨Z4463,(R Z7596 u28 28),Z4463,Z4463⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4551 u63 63) u127 127),(R (R Z7616 u99 99) u116 116),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),(R (R Z5311 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1651,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1651,Z1651⟩,⟨Z2668,Z6780,Z2668,Z2668⟩⟩,⟨⟨Z287,(R Z4811 u91 91),(R Z7765 u28 28),Z287⟩,⟨Z909,(R Z5423 u91 91),Z909,Z909⟩,⟨Z1899,(R Z6084 u104 104),Z1899,Z1899⟩,⟨(R u121 Z2954 121),Z6903,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z460,Z4947,Z460,Z460⟩,⟨(R Z1128 u94 94),(R (R Z5565 u63 63) u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R (R Z2160 u58 58) u170 170),Z6328,(R (R Z2160 u58 58) u170 170),(R (R Z2160 u58 58) u170 170)⟩,⟨Z3355,Z7107,Z3355,Z3355⟩⟩,⟨⟨Z591,Z5197,Z591,Z591⟩,⟨(R Z1336 u94 94),Z5738,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2431,Z6572,Z2431,Z2431⟩,⟨Z3670,(R (R Z7390 u104 104) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4667,(R Z7667 u99 99),(R u65 Z33 65)⟩,⟨Z790,Z5341,Z790,Z790⟩,⟨Z1718,(R (R (R Z5865 u63 63) u117 117) u127 127),Z1718,Z1718⟩,⟨(R u126 Z2812 126),(R Z6811 u99 99),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u71 Z320 71),Z4854,(R (R Z7798 u99 99) u104 104),(R u71 Z320 71)⟩,⟨(R u84 Z1004 84),(R Z5462 u91 91),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1957,Z6136,Z1957,Z1957⟩,⟨(R u57 Z3020 57),Z6965,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z485,Z4972,Z485,Z485⟩,⟨(R u71 Z1167 71),Z5601,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z6396 u116 116),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3417,(R Z7164 u104 104),Z3417,Z3417⟩⟩,⟨⟨Z631,(R (R Z5218 u91 91) u117 117),Z631,Z631⟩,⟨Z1436,Z5768,Z1436,Z1436⟩,⟨Z2487,(R Z6656 u104 104),Z2487,Z2487⟩,⟨(R Z3915 u91 91),Z7453,(R Z3915 u91 91),(R Z3915 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4731 u63 63) u127 127),(R (R Z7716 u99 99) u116 116),(R u65 Z67 65)⟩,⟨(R u1 Z814 1),Z5377,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1763,Z5984,Z1763,Z1763⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z6844 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),Z4883,(R (R Z7823 u99 99) u104 104),(R u7 Z340 7)⟩,⟨Z1044,(R Z5491 u91 91),Z1044,Z1044⟩,⟨(R u7 Z1995 7),(R Z6196 u28 28),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R Z3119 u116 116),(R Z7004 u104 104),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z540 u91 91),(R Z5008 u117 117),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u84 Z1215 84),Z5633,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u36 Z2262 36),(R Z6456 u28 28),(R u36 Z2262 36),(R u36 Z2262 36)⟩,⟨Z3472,(R Z7263 u116 116),Z3472,Z3472⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5264 u117 117),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1495 u94 94),(R Z5784 u117 117),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 Z2547 121),Z6715,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z4098,(R (R Z7481 u104 104) u116 116),Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4779,(R (R Z7743 u28 28) u104 104),(R u84 Z181 84)⟩,⟨Z882,Z5403,Z882,Z882⟩,⟨(R u36 Z1831 36),Z6030,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z6866 u99 99),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4902 u63 63) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1088,(R (R (R Z5508 u63 63) u91 91) u127 127),Z1088,Z1088⟩,⟨(R u57 Z2089 57),(R Z6256 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3305 126),Z7060,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z575,Z5042,Z575,Z575⟩,⟨(R u57 Z1248 57),(R (R Z5651 u63 63) u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),Z6520,(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3545,Z7308,Z3545,Z3545⟩⟩,⟨⟨(R u7 Z713 7),Z5293,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z5832 u117 117),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2613,Z6750,Z2613,Z2613⟩,⟨Z4303,(R (R Z7547 u99 99) u104 104),Z4303,Z4303⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4567,(R Z7633 u28 28),(R u1 Z15 1)⟩,⟨Z770,(R Z5319 u91 91),Z770,Z770⟩,⟨(R Z1655 u94 94),(R Z5853 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u36 Z2674 36),(R Z6786 u99 99),(R u36 Z2674 36),(R u36 Z2674 36)⟩⟩,⟨⟨Z291,Z4827,Z7772,Z291⟩,⟨(R Z938 u20 20),(R (R (R Z5430 u63 63) u91 91) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R Z1921 u69 69) u117 117),Z6100,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2958 121),Z6923,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z470,(R (R Z4951 u63 63) u127 127),Z470,Z470⟩,⟨(R u7 Z1137 7),Z5575,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2166,(R Z6344 u116 116),Z2166,Z2166⟩,⟨Z3375,(R Z7128 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z595,Z5202,Z595,Z595⟩,⟨(R Z1340 u94 94),(R Z5743 u117 117),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u107 Z2440 107),Z6592,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3756,Z7428,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4683,Z7675,(R u1 Z37 1)⟩,⟨Z798,Z5350,Z798,Z798⟩,⟨Z1729,(R Z5869 u117 117),Z1729,Z1729⟩,⟨(R u126 Z2818 126),Z6821,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4858 u63 63) u127 127),(R Z7803 u104 104),(R u71 Z328 71)⟩,⟨(R u84 Z1013 84),(R Z5468 u91 91),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1972 u104 104) u110 110),Z6158,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6976,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z489,(R (R Z4978 u63 63) u127 127),Z489,Z489⟩,⟨(R u71 Z1174 71),Z5606,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 (R Z2240 u99 99) 107),(R Z6412 u28 28),(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3427,(R Z7197 u104 104),Z3427,Z3427⟩⟩,⟨⟨Z641,Z5222,Z641,Z641⟩,⟨(R u84 Z1440 84),Z5772,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6672,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨Z4010,(R Z7461 u99 99),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4741,Z7729,(R u65 Z71 65)⟩,⟨(R u65 Z843 65),(R (R Z5381 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1819 36),Z5996,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2884,(R Z6851 u104 104),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4888 u63 63) u127 127),(R (R Z7830 u99 99) u116 116),(R u7 Z344 7)⟩,⟨Z1051,(R (R Z5495 u91 91) u117 117),Z1051,Z1051⟩,⟨(R u71 Z2019 71),Z6212,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z7020 u99 99) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z550,Z5016,Z550,Z550⟩,⟨(R u84 Z1221 84),(R (R Z5637 u63 63) u127 127),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u107 Z2274 107),Z6472,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3495,Z7271,Z3495,Z3495⟩⟩,⟨⟨Z679,Z5271,Z679,Z679⟩,⟨Z1499,(R (R Z5788 u63 63) u127 127),Z1499,Z1499⟩,⟨Z2576,Z6720,Z2576,Z2576⟩,⟨(R (R Z4118 u63 63) u127 127),(R Z7507 u104 104),(R (R Z4118 u63 63) u127 127),(R (R Z4118 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4784 u91 91),(R (R (R Z7749 u28 28) u99 99) u104 104),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z892 84),(R (R Z5407 u63 63) u127 127),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u36 Z1835 36),Z6044,(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u57 Z2939 57),(R Z6874 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4927,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R Z5520 u63 63) u127 127),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u121 Z2115 121),(R Z6276 u104 104),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,Z7074,Z3318,Z3318⟩⟩,⟨⟨Z579,(R (R Z5046 u63 63) u127 127),Z579,Z579⟩,⟨(R u121 Z1271 121),(R Z5713 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2342 u110 110),Z6532,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3550,(R Z7338 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5297 u63 63) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R Z5836 u63 63) u127 127),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2626,(R Z6759 u104 104),Z2626,Z2626⟩,⟨(R (R Z4311 u63 63) u127 127),(R (R Z7559 u104 104) u116 116),(R (R Z4311 u63 63) u127 127),(R (R Z4311 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4586 u63 63) u127 127),(R (R Z7647 u28 28) u104 104),(R u65 Z21 65)⟩,⟨Z778,(R (R Z5323 u91 91) u117 117),Z778,Z778⟩,⟨(R u1 Z1672 1),(R Z5857 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u36 Z2683 36),Z6793,(R u36 Z2683 36),(R u36 Z2683 36)⟩⟩,⟨⟨(R Z295 u69 69),Z4833,(R Z7778 u99 99),(R Z295 u69 69)⟩,⟨(R u84 Z947 84),(R Z5441 u91 91),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1925,Z6116,Z1925,Z1925⟩,⟨(R u121 Z2962 121),Z6931,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z477,(R Z4960 u91 91),Z477,Z477⟩,⟨(R u7 Z1145 7),(R (R Z5580 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2185 u110 110),Z6356,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3384,(R Z7133 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z599,Z5206,Z599,Z599⟩,⟨Z1358,(R Z5748 u117 117),Z1358,Z1358⟩,⟨Z2461,(R Z6622 u116 116),Z2461,Z2461⟩,⟨Z3822,(R Z7445 u28 28),Z3822,Z3822⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4702,(R (R Z7690 u28 28) u99 99),(R u1 Z42 1)⟩,⟨Z804,Z5367,Z804,Z804⟩,⟨Z1755,Z5956,Z1755,Z1755⟩,⟨Z2828,Z6831,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z332 71),(R Z4864 u117 117),(R (R Z7810 u104 104) u116 116),(R u71 Z332 71)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R (R Z5472 u63 63) u91 91) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1977,Z6168,Z1977,Z1977⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z6986,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z493,Z4986,Z493,Z493⟩,⟨Z1197,Z5612,Z1197,Z1197⟩,⟨Z2254,(R Z6432 u104 104),Z2254,Z2254⟩,⟨Z3443,Z7204,Z3443,Z3443⟩⟩,⟨⟨(R Z649 u69 69),(R Z5231 u117 117),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1461,Z5776,Z1461,Z1461⟩,⟨Z2507,(R Z6688 u104 104),Z2507,Z2507⟩,⟨Z4038,(R Z7466 u116 116),Z4038,Z4038⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4747 u117 117),(R Z7735 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z851 65),Z5394,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u36 Z1823 36),Z6008,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),(R Z6858 u104 104),(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z365 71),Z4892,(R Z7838 u116 116),(R u71 Z365 71)⟩,⟨(R (R Z1072 u69 69) u117 117),(R (R Z5499 u91 91) u117 117),(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u36 Z2036 36),(R Z6226 u116 116),(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u126 Z3200 126),(R (R Z7029 u104 104) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z557,(R (R Z5020 u63 63) u127 127),Z557,Z557⟩,⟨(R u84 Z1226 84),(R (R Z5642 u63 63) u127 127),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2284,(R Z6486 u116 116),Z2284,Z2284⟩,⟨Z3503,(R (R Z7276 u99 99) u116 116),Z3503,Z3503⟩⟩,⟨⟨(R Z699 u94 94),Z5275,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1574,Z5823,Z1574,Z1574⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z6729 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,⟨(R Z4239 u117 117),(R Z7522 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩⟩,⟨⟨⟨Z259,Z4794,(R (R Z7753 u28 28) u99 99),Z259⟩,⟨(R u84 Z901 84),(R Z5412 u117 117),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1871,Z6054,Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R Z6881 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z440,(R Z4933 u117 117),Z440,Z440⟩,⟨Z1112,Z5544,Z1112,Z1112⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6292,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3322,Z7079,Z3322,Z3322⟩⟩,⟨⟨Z583,(R Z5051 u117 117),Z583,Z583⟩,⟨Z1288,Z5730,Z1288,Z1288⟩,⟨Z2401,(R Z6548 u28 28),Z2401,Z2401⟩,⟨Z3644,(R (R Z7357 u28 28) u104 104),Z3644,Z3644⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z5302 u63 63) u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1637,Z5840,Z1637,Z1637⟩,⟨Z2657,Z6765,Z2657,Z2657⟩,⟨(R (R Z4419 u63 63) u127 127),(R (R Z7592 u28 28) u104 104),(R (R Z4419 u63 63) u127 127),(R (R Z4419 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4647 u63 63) u127 127),(R Z7655 u104 104),(R u65 Z26 65)⟩,⟨Z783,Z5334,Z783,Z783⟩,⟨(R u65 Z1703 65),(R (R Z5861 u63 63) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),Z6798,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4837 u63 63) u127 127),(R (R Z7789 u104 104) u116 116),(R u7 Z302 7)⟩,⟨(R u84 Z998 84),(R Z5458 u91 91),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),Z6128,(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6939 u99 99),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z481,(R Z4964 u91 91),Z481,Z481⟩,⟨(R u71 Z1158 71),Z5584,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2221 107),Z6368,(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨Z3390,(R Z7143 u116 116),Z3390,Z3390⟩⟩,⟨⟨Z621,(R Z5214 u91 91),Z621,Z621⟩,⟨(R u84 Z1431 84),(R (R Z5752 u63 63) u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z6644 u99 99),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,⟨Z3854,(R Z7449 u28 28),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4719 u63 63) u117 117) u127 127),(R Z7698 u99 99),(R u65 Z63 65)⟩,⟨Z808,Z5371,Z808,Z808⟩,⟨(R Z1759 u100 100),Z5970,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2857,(R Z6839 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z336 7),Z4877,(R Z7817 u116 116),(R u7 Z336 7)⟩,⟨Z1025,(R (R (R Z5487 u63 63) u91 91) u127 127),Z1025,Z1025⟩,⟨(R u7 Z1987 7),Z6184,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3104,(R Z6997 u28 28),Z3104,Z3104⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4990 u63 63) u127 127),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1207 u20 20),Z5625,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2258,(R Z6444 u116 116),Z2258,Z2258⟩,⟨Z3449,(R (R Z7252 u28 28) u104 104),Z3449,Z3449⟩⟩,⟨⟨Z653,(R Z5243 u117 117),Z653,Z653⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z5780,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2518 57),Z6708,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨(R (R Z4046 u63 63) u127 127),(R Z7471 u99 99),(R (R Z4046 u63 63) u127 127),(R (R Z4046 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4771,(R (R Z7739 u28 28) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z859,Z5398,Z859,Z859⟩,⟨(R u36 Z1827 36),Z6020,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2908,Z6862,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z389 1),(R Z4898 u117 117),(R (R Z7848 u104 104) u116 116),(R u1 Z389 1)⟩,⟨Z1076,(R (R Z5504 u91 91) u117 117),Z1076,Z1076⟩,⟨(R u36 Z2047 36),Z6240,(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨(R u126 Z3301 126),(R Z7048 u104 104),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u140 140),(R Z5038 u117 117),(R (R Z569 u28 28) u140 140),(R (R Z569 u28 28) u140 140)⟩,⟨Z1235,(R Z5647 u117 117),Z1235,Z1235⟩,⟨Z2310,Z6500,Z2310,Z2310⟩,⟨Z3521,(R Z7292 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5288 u117 117),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R Z1600 u91 91),(R Z5828 u117 117),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨(R Z2608 u116 116),(R Z6741 u99 99),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z4271,Z7531,Z4271,Z4271⟩⟩⟩,⟨⟨⟨Z269,(R (R Z4798 u63 63) u127 127),(R (R (R Z7761 u28 28) u104 104) u116 116),Z269⟩,⟨(R u84 Z905 84),(R (R Z5416 u63 63) u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1888,(R Z6064 u28 28),Z1888,Z1888⟩,⟨(R u121 Z2950 121),Z6893,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z453,Z4939,Z453,Z453⟩,⟨(R Z1123 u94 94),(R (R Z5550 u63 63) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2145,Z6308,Z2145,Z2145⟩,⟨Z3326,(R Z7085 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z587,(R (R Z5055 u63 63) u127 127),Z587,Z587⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5734 u117 117),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R Z2425 u63 63),(R Z6556 u28 28),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3661,(R Z7375 u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u71 Z742 71),(R Z5307 u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1641,Z5844,Z1641,Z1641⟩,⟨(R (R Z2663 u99 99) u116 116),(R Z6772 u99 99),(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,⟨(R (R Z4467 u63 63) u127 127),Z7597,(R (R Z4467 u63 63) u127 127),(R (R Z4467 u63 63) u127 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4562,(R Z7623 u104 104),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),(R (R Z5312 u63 63) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1652,Z5850,Z1652,Z1652⟩,⟨(R u36 Z2669 36),(R Z6783 u28 28),(R u36 Z2669 36),(R u36 Z2669 36)⟩⟩,⟨⟨Z288,(R (R (R Z4812 u63 63) u91 91) u127 127),(R (R Z7768 u28 28) u116 116),Z288⟩,⟨Z910,(R Z5426 u91 91),Z910,Z910⟩,⟨Z1902,Z6088,Z1902,Z1902⟩,⟨(R u121 Z2955 121),Z6905,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z461,(R Z4948 u117 117),Z461,Z461⟩,⟨Z1129,Z5566,Z1129,Z1129⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),(R Z6332 u104 104),(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3357,Z7112,Z3357,Z3357⟩⟩,⟨⟨Z592,Z5198,Z592,Z592⟩,⟨(R Z1337 u94 94),(R Z5739 u117 117),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u107 Z2432 107),(R Z6576 u99 99),(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3689,(R Z7393 u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R Z4670 u63 63) u127 127),(R (R Z7668 u99 99) u104 104),(R (R u65 Z34 65) u69 69)⟩,⟨Z795,Z5347,Z795,Z795⟩,⟨(R u36 Z1723 36),Z5866,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u126 Z2813 126),(R Z6813 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4855 u117 117),(R Z7799 u99 99),(R u71 Z321 71)⟩,⟨(R u84 Z1007 84),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1960,Z6138,Z1960,Z1960⟩,⟨(R u57 Z3022 57),(R Z6972 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z486,Z4973,Z486,Z486⟩,⟨(R u71 Z1169 71),Z5602,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 (R Z2237 u99 99) 107),Z6400,(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3422,(R (R Z7165 u104 104) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z632,(R Z5219 u91 91),Z632,Z632⟩,⟨(R u84 Z1437 84),Z5769,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2490,Z6664,Z2490,Z2490⟩,⟨Z3947,(R Z7456 u104 104),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4735,(R Z7723 u104 104),(R u65 Z68 65)⟩,⟨(R u1 Z817 1),(R Z5378 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u100 100),Z5988,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2876 u127 127),(R (R Z6846 u28 28) u116 116),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4885 u117 117),(R (R Z7824 u99 99) u104 104),(R u7 Z341 7)⟩,⟨Z1046,(R Z5492 u91 91),Z1046,Z1046⟩,⟨(R u7 Z1996 7),Z6200,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3120,Z7010,Z3120,Z3120⟩⟩,⟨⟨Z546,Z5010,Z546,Z546⟩,⟨Z1217,(R Z5634 u117 117),Z1217,Z1217⟩,⟨(R u107 Z2269 107),Z6460,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3488,(R Z7265 u99 99),Z3488,Z3488⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5266,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1496 u94 94),(R (R (R Z5785 u63 63) u117 117) u127 127),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 Z2548 121),Z6716,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨(R Z4106 u117 117),(R Z7488 u116 116),(R Z4106 u117 117),(R Z4106 u117 117)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4780 u117 117),(R Z7744 u28 28),(R u84 Z184 84)⟩,⟨(R Z885 u20 20),(R Z5404 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u36 Z1832 36),Z6032,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨(R Z2928 u104 104),(R (R Z6867 u99 99) u116 116),(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4903 u63 63) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5513,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2091 57),Z6260,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3306 126),(R Z7061 u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z576,(R Z5043 u117 117),Z576,Z576⟩,⟨(R u57 Z1254 57),(R (R Z5652 u63 63) u127 127),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2334,Z6524,Z2334,Z2334⟩,⟨Z3546,Z7335,Z3546,Z3546⟩⟩,⟨⟨(R u7 Z714 7),(R Z5294 u117 117),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z5833 u117 117),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2619,(R Z6754 u28 28),Z2619,Z2619⟩,⟨Z4305,(R Z7549 u99 99),Z4305,Z4305⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4574 u117 117),(R Z7636 u99 99),(R u1 Z17 1)⟩,⟨Z771,(R Z5320 u91 91),Z771,Z771⟩,⟨(R Z1656 u94 94),Z5854,(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2677,(R Z6788 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z292,Z4828,(R Z7774 u116 116),Z292⟩,⟨(R Z940 u20 20),(R Z5436 u91 91),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6108,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2959 121),Z6924,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z472,(R Z4955 u91 91),Z472,Z472⟩,⟨(R u7 Z1139 7),(R (R Z5576 u63 63) u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2171,Z6348,Z2171,Z2171⟩,⟨Z3376,(R Z7129 u28 28),Z3376,Z3376⟩⟩,⟨⟨Z596,Z5203,Z596,Z596⟩,⟨Z1352,Z5744,Z1352,Z1352⟩,⟨(R Z2451 u127 127),(R Z6596 u116 116),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3757,Z7435,Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4689 u63 63) u127 127),(R (R Z7680 u104 104) u116 116),(R u1 Z38 1)⟩,⟨Z799,(R (R Z5351 u63 63) u127 127),Z799,Z799⟩,⟨Z1743,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1743,Z1743⟩,⟨(R Z2821 u117 117),(R Z6822 u99 99),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u71 Z329 71),Z4861,(R Z7806 u116 116),(R u71 Z329 71)⟩,⟨(R u84 Z1017 84),(R (R Z5469 u91 91) u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6160,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6977 u104 104),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z490,Z4981,Z490,Z490⟩,⟨(R u71 Z1175 71),(R (R Z5607 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 (R Z2241 u99 99) 107),Z6416,(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3428,Z7198,Z3428,Z3428⟩⟩,⟨⟨Z644,Z5224,Z644,Z644⟩,⟨(R Z1443 u91 91),(R (R Z5773 u63 63) u127 127),(R Z1443 u91 91),(R Z1443 u91 91)⟩,⟨(R Z2503 u110 110),(R Z6680 u104 104),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z4022,(R Z7463 u104 104),Z4022,Z4022⟩⟩⟩,⟨⟨⟨Z88,Z4744,(R Z7732 u116 116),Z88⟩,⟨(R u65 Z845 65),Z5390,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1820 36),Z6000,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨Z2885,(R Z6854 u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z361 71),Z4889,(R (R Z7832 u99 99) u116 116),(R u71 Z361 71)⟩,⟨Z1054,(R Z5496 u91 91),Z1054,Z1054⟩,⟨(R u71 Z2023 71),(R Z6216 u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z7022 u104 104),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z551,(R Z5017 u117 117),Z551,Z551⟩,⟨Z1223,Z5638,Z1223,Z1223⟩,⟨(R u107 Z2275 107),(R Z6476 u104 104),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3498,(R (R Z7273 u99 99) u104 104),Z3498,Z3498⟩⟩,⟨⟨Z680,Z5272,Z680,Z680⟩,⟨Z1553,Z5817,Z1553,Z1553⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z6724 u99 99),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,⟨(R (R Z4119 u63 63) u127 127),Z7509,(R (R Z4119 u63 63) u127 127),(R (R Z4119 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4789,(R (R Z7750 u28 28) u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z894 84),(R Z5408 u117 117),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1836 36),Z6046,(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R u57 Z2940 57),(R Z6875 u104 104),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4930,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1103,Z5532,Z1103,Z1103⟩,⟨(R u121 Z2117 121),Z6280,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,(R Z7075 u99 99),Z3319,Z3319⟩⟩,⟨⟨Z580,(R Z5047 u117 117),Z580,Z580⟩,⟨(R u121 Z1279 121),Z5714,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2344 u110 110),(R Z6536 u28 28),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3610,(R Z7351 u116 116),Z3610,Z3610⟩⟩,⟨⟨(R u7 Z722 7),Z5298,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R Z5837 u63 63) u127 127),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2631,Z6760,Z2631,Z2631⟩,⟨(R Z4313 u91 91),(R Z7562 u116 116),(R Z4313 u91 91),(R Z4313 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4642,(R Z7648 u28 28),(R u65 Z22 65)⟩,⟨Z779,(R Z5324 u91 91),Z779,Z779⟩,⟨(R u65 Z1692 65),(R Z5858 u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2731,Z6794,Z2731,Z2731⟩⟩,⟨⟨(R Z296 u69 69),(R Z4834 u117 117),(R (R Z7780 u99 99) u116 116),(R Z296 u69 69)⟩,⟨(R u84 Z950 84),(R (R (R Z5442 u63 63) u91 91) u127 127),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1928,Z6118,Z1928,Z1928⟩,⟨(R u121 Z2963 121),(R Z6936 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z478,(R Z4961 u91 91),Z478,Z478⟩,⟨(R u7 Z1146 7),(R Z5581 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2187 u110 110),Z6358,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3385,(R Z7134 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z609,(R (R Z5207 u63 63) u127 127),Z609,Z609⟩,⟨Z1360,(R (R (R Z5749 u63 63) u117 117) u127 127),Z1360,Z1360⟩,⟨Z2463,(R Z6632 u99 99),Z2463,Z2463⟩,⟨Z3823,(R (R Z7446 u28 28) u99 99),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4707 u63 63) u127 127),(R (R Z7692 u28 28) u104 104),(R u1 Z43 1)⟩,⟨Z805,Z5368,Z805,Z805⟩,⟨Z1756,Z5960,Z1756,Z1756⟩,⟨Z2829,(R Z6832 u99 99),Z2829,Z2829⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4865,Z7812,(R u71 (R Z333 u69 69) 71)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5481 u91 91),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u7 Z1981 7),Z6172,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R Z6990 u116 116),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z499,(R Z4987 u117 117),Z499,Z499⟩,⟨Z1198,(R Z5613 u117 117),Z1198,Z1198⟩,⟨Z2255,Z6436,Z2255,Z2255⟩,⟨Z3445,(R Z7205 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z5234 u63 63) u127 127),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z5777,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2509 57),(R Z6694 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z4042,Z7467,Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4748,(R (R Z7736 u28 28) u104 104),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z853 65),Z5395,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u36 Z1824 36),(R Z6010 u104 104),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z6859,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4893 u63 63) u127 127),(R (R Z7844 u104 104) u116 116),(R u71 Z366 71)⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z5500 u91 91),(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u36 Z2041 36),(R Z6228 u116 116),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 Z3201 126),(R Z7032 u116 116),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z559,(R Z5032 u117 117),Z559,Z559⟩,⟨(R u84 Z1227 84),(R Z5643 u117 117),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2287,(R Z6488 u116 116),Z2287,Z2287⟩,⟨Z3505,(R Z7283 u104 104),Z3505,Z3505⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5276 u63 63) u127 127),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1579 u63 63),(R Z5824 u117 117),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2596,Z6732,Z2596,Z2596⟩,⟨Z4243,(R (R Z7526 u28 28) u104 104),Z4243,Z4243⟩⟩⟩,⟨⟨⟨Z265,(R Z4795 u117 117),(R Z7755 u28 28),Z265⟩,⟨(R u84 Z902 84),(R Z5413 u117 117),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1879,Z6056,Z1879,Z1879⟩,⟨(R u57 Z2947 57),(R Z6883 u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z446,Z4935,Z446,Z446⟩,⟨Z1114,Z5546,Z1114,Z1114⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6296,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3323,(R Z7080 u116 116),Z3323,Z3323⟩⟩,⟨⟨Z584,(R Z5052 u117 117),Z584,Z584⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z5731 u63 63) u127 127),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2403,(R (R Z6550 u28 28) u104 104),Z2403,Z2403⟩,⟨Z3645,(R Z7358 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u71 Z736 71),(R Z5303 u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1638,Z5841,Z1638,Z1638⟩,⟨(R (R Z2660 u99 99) u116 116),Z6766,(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,⟨Z4447,(R Z7593 u28 28),Z4447,Z4447⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4651,(R Z7658 u116 116),(R u65 Z27 65)⟩,⟨Z785,(R Z5336 u117 117),Z785,Z785⟩,⟨(R u65 Z1704 65),(R (R Z5862 u63 63) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6801 u104 104),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z308 7),Z4849,(R Z7792 u116 116),(R u7 Z308 7)⟩,⟨(R u84 Z999 84),(R Z5459 u91 91),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6130 u28 28),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6940,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z482,(R (R (R Z4965 u63 63) u91 91) u127 127),Z482,Z482⟩,⟨(R u71 Z1161 71),(R (R Z5586 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2222 107),Z6380,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3412,(R Z7150 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z623,(R Z5215 u91 91),Z623,Z623⟩,⟨Z1432,(R Z5764 u117 117),Z1432,Z1432⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z6646 u99 99) u116 116),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,⟨Z3866,(R Z7450 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4722,(R Z7705 u99 99),(R u65 Z64 65)⟩,⟨Z809,(R (R Z5372 u63 63) u127 127),Z809,Z809⟩,⟨(R Z1760 u100 100),Z5972,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2858,(R Z6840 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z337 7),Z4880,(R (R Z7818 u99 99) u104 104),(R u7 Z337 7)⟩,⟨Z1027,(R Z5488 u91 91),Z1027,Z1027⟩,⟨(R u7 Z1990 7),Z6188,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3107,(R (R Z6999 u28 28) u116 116),Z3107,Z3107⟩⟩,⟨⟨(R Z519 u43 43),Z5005,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1209 84),(R Z5628 u117 117),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u36 Z2259 36),Z6448,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3469,(R Z7253 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z654,Z5245,Z654,Z654⟩,⟨Z1485,Z5781,Z1485,Z1485⟩,⟨(R u121 Z2535 121),(R Z6710 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z4058,(R (R Z7472 u99 99) u116 116),Z4058,Z4058⟩⟩⟩,⟨⟨⟨Z141,Z4774,(R Z7740 u28 28),Z141⟩,⟨Z864,(R Z5399 u117 117),Z864,Z864⟩,⟨(R u36 Z1828 36),(R Z6022 u116 116),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2913,(R Z6863 u99 99),Z2913,Z2913⟩⟩,⟨⟨(R u1 Z392 1),(R Z4899 u117 117),(R Z7851 u116 116),(R u1 Z392 1)⟩,⟨Z1077,(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),Z1077,Z1077⟩,⟨(R u36 Z2048 36),Z6244,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R u126 Z3302 126),Z7049,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z572 u28 28) u140 140),Z5039,(R (R Z572 u28 28) u140 140),(R (R Z572 u28 28) u140 140)⟩,⟨(R u57 Z1239 57),(R Z5648 u117 117),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2313,(R Z6508 u99 99),Z2313,Z2313⟩,⟨Z3522,Z7298,Z3522,Z3522⟩⟩,⟨⟨Z705,Z5290,Z705,Z705⟩,⟨(R (R Z1601 u91 91) u127 127),Z5829,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨(R Z2610 u116 116),(R Z6743 u104 104),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z4286,(R Z7534 u104 104),Z4286,Z4286⟩⟩⟩,⟨⟨⟨Z270,(R Z4803 u91 91),(R (R Z7762 u28 28) u104 104),Z270⟩,⟨(R u84 Z906 84),(R (R Z5417 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1893,Z6068,Z1893,Z1893⟩,⟨(R u121 Z2951 121),(R Z6894 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z456,Z4942,Z456,Z456⟩,⟨(R Z1124 u94 94),Z5559,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2151,(R Z6312 u28 28),Z2151,Z2151⟩,⟨Z3351,(R Z7090 u104 104),Z3351,Z3351⟩⟩,⟨⟨Z588,(R (R Z5056 u63 63) u127 127),Z588,Z588⟩,⟨Z1317,Z5735,Z1317,Z1317⟩,⟨(R (R Z2427 u43 43) u63 63),(R Z6560 u28 28),(R (R Z2427 u43 43) u63 63),(R (R Z2427 u43 43) u63 63)⟩,⟨Z3663,(R (R Z7378 u99 99) u104 104),Z3663,Z3663⟩⟩,⟨⟨(R u71 Z745 71),(R Z5308 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1642,(R (R Z5846 u63 63) u127 127),Z1642,Z1642⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z6774 u104 104),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,⟨(R Z4539 u117 117),(R Z7605 u99 99),(R Z4539 u117 117),(R Z4539 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4563,(R Z7628 u116 116),(R u1 Z7 1)⟩,⟨Z754,(R Z5316 u91 91),Z754,Z754⟩,⟨(R Z1653 u94 94),(R (R Z5851 u63 63) u127 127),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2671,Z6784,Z2671,Z2671⟩⟩,⟨⟨Z289,Z4824,(R Z7769 u99 99),Z289⟩,⟨Z915,(R (R Z5427 u91 91) u117 117),Z915,Z915⟩,⟨(R Z1919 u69 69),Z6092,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2956 121),Z6906,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z467,Z4949,Z467,Z467⟩,⟨(R u7 Z1132 7),(R (R Z5571 u63 63) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6340,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3372,(R Z7118 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z593,Z5200,Z593,Z593⟩,⟨Z1338,Z5741,Z1338,Z1338⟩,⟨(R u107 Z2434 107),Z6580,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3752,Z7399,Z3752,Z3752⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4671 u63 63) u127 127),(R (R Z7671 u99 99) u116 116),Z35⟩,⟨Z796,(R Z5348 u117 117),Z796,Z796⟩,⟨(R u36 Z1724 36),(R (R Z5867 u63 63) u127 127),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u126 Z2815 126),(R Z6816 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4856,(R Z7800 u99 99),(R u71 Z322 71)⟩,⟨(R u84 Z1008 84),(R Z5466 u91 91),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1969,(R Z6142 u99 99),Z1969,Z1969⟩,⟨(R u57 Z3033 57),Z6974,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z487,(R Z4975 u117 117),Z487,Z487⟩,⟨(R u71 Z1171 71),(R Z5604 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2238 107),Z6404,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3424,(R Z7172 u116 116),Z3424,Z3424⟩⟩,⟨⟨Z635,(R Z5220 u91 91),Z635,Z635⟩,⟨(R u84 Z1438 84),(R Z5770 u117 117),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2499,(R Z6666 u116 116),Z2499,Z2499⟩,⟨Z3998,Z7457,Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4736 u91 91),(R (R Z7725 u104 104) u116 116),(R u65 Z69 65)⟩,⟨(R u1 Z823 1),Z5379,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1771 36),(R Z5990 u28 28),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6848,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),Z4886,(R (R (R Z7825 u99 99) u104 104) u116 116),(R u7 Z342 7)⟩,⟨Z1049,(R (R (R Z5493 u63 63) u91 91) u127 127),Z1049,Z1049⟩,⟨(R u7 Z1997 7),Z6204,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3121 u116 116),(R Z7016 u99 99),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z547,(R (R Z5011 u63 63) u127 127),Z547,Z547⟩,⟨(R u84 Z1219 84),Z5635,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u107 Z2271 107),Z6464,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3489,(R Z7267 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5267 u63 63) u127 127),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1497 u94 94),Z5786,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2556 u117 117),Z6717,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z4114,(R Z7491 u28 28),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4782,(R Z7745 u28 28),(R Z189 u100 100)⟩,⟨(R Z887 u20 20),Z5405,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u36 Z1833 36),Z6036,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z6869 u104 104),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z422 65),Z4921,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),(R Z5517 u117 117),(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u57 Z2093 57),(R Z6268 u99 99),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3315 u127 127),(R Z7072 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z577,Z5044,Z577,Z577⟩,⟨(R u121 Z1268 121),Z5710,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2336,(R Z6526 u116 116),Z2336,Z2336⟩,⟨Z3547,(R Z7336 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u7 Z716 7),Z5295,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1606,Z1606⟩,⟨Z2620,Z6756,Z2620,Z2620⟩,⟨Z4307,(R (R Z7550 u99 99) u116 116),Z4307,Z4307⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4582,(R Z7641 u116 116),(R u1 Z18 1)⟩,⟨Z774,(R Z5321 u91 91),Z774,Z774⟩,⟨(R Z1658 u94 94),Z5855,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u36 Z2678 36),Z6789,(R u36 Z2678 36),(R u36 Z2678 36)⟩⟩,⟨⟨Z293,Z4831,(R Z7776 u99 99),Z293⟩,⟨Z943,(R Z5437 u91 91),Z943,Z943⟩,⟨(R (R Z1923 u69 69) u117 117),Z6112,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2960 121),(R Z6925 u99 99),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z473,(R Z4956 u91 91),Z473,Z473⟩,⟨(R u7 Z1141 7),(R Z5577 u117 117),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2177,Z6352,Z2177,Z2177⟩,⟨Z3378,(R Z7131 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z597,(R Z5204 u117 117),Z597,Z597⟩,⟨Z1353,(R (R Z5746 u63 63) u127 127),Z1353,Z1353⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,⟨Z3820,(R Z7442 u116 116),Z3820,Z3820⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4691 u63 63) u127 127),(R Z7683 u116 116),(R u1 Z40 1)⟩,⟨Z800,Z5363,Z800,Z800⟩,⟨Z1744,(R (R (R Z5871 u63 63) u117 117) u127 127),Z1744,Z1744⟩,⟨Z2825,Z6823,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z330 71),Z4862,(R Z7808 u104 104),(R u71 Z330 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5470 u91 91),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R Z1975 u110 110),(R Z6162 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3071,(R Z6980 u116 116),Z3071,Z3071⟩⟩,⟨⟨Z491,Z4983,Z491,Z491⟩,⟨Z1182,Z5609,Z1182,Z1182⟩,⟨Z2242,(R Z6424 u99 99),Z2242,Z2242⟩,⟨Z3430,(R Z7200 u116 116),Z3430,Z3430⟩⟩,⟨⟨(R Z646 u69 69),Z5227,(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1447,Z5774,Z1447,Z1447⟩,⟨(R (R Z2504 u104 104) u110 110),(R (R Z6682 u104 104) u116 116),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨Z4026,Z7464,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4745,(R Z7733 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z847 65),Z5391,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1821 36),(R Z6002 u99 99),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2888,(R Z6856 u99 99),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z362 71),(R Z4890 u117 117),(R Z7834 u104 104),(R u71 Z362 71)⟩,⟨Z1060,(R Z5497 u91 91),Z1060,Z1060⟩,⟨(R u36 Z2031 36),Z6220,(R u36 Z2031 36),(R u36 Z2031 36)⟩,⟨(R u126 Z3195 126),(R Z7025 u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z553,Z5018,Z553,Z553⟩,⟨Z1224,(R Z5639 u117 117),Z1224,Z1224⟩,⟨(R u107 Z2278 107),Z6480,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3500,(R Z7274 u99 99),Z3500,Z3500⟩⟩,⟨⟨Z683,(R Z5273 u117 117),Z683,Z683⟩,⟨Z1554,(R Z5819 u117 117),Z1554,Z1554⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6725,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,⟨Z4203,(R Z7510 u116 116),Z4203,Z4203⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4792,(R (R Z7751 u28 28) u99 99),(R u7 (R u1 Z207 1) 7)⟩,⟨Z897,Z5409,Z897,Z897⟩,⟨(R u36 Z1837 36),Z6048,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u57 Z2941 57),(R (R Z6876 u104 104) u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4931,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1105,Z5534,Z1105,Z1105⟩,⟨(R u121 Z2119 121),Z6284,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,(R Z7077 u104 104),Z3320,Z3320⟩⟩,⟨⟨Z581,Z5048,Z581,Z581⟩,⟨(R u121 Z1280 121),Z5715,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2345 u110 110),(R (R Z6542 u28 28) u99 99),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3611,(R Z7353 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u7 Z723 7),(R Z5299 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5838,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨Z2632,(R Z6762 u116 116),Z2632,Z2632⟩,⟨(R Z4338 u91 91),(R Z7566 u116 116),(R Z4338 u91 91),(R Z4338 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4643,(R (R Z7650 u28 28) u116 116),(R u65 Z23 65)⟩,⟨Z780,(R Z5325 u91 91),Z780,Z780⟩,⟨(R u65 Z1694 65),(R (R (R Z5859 u63 63) u117 117) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2735,Z6795,Z2735,Z2735⟩⟩,⟨⟨(R Z297 u69 69),Z4835,(R Z7785 u116 116),(R Z297 u69 69)⟩,⟨(R Z969 u91 91),(R Z5454 u91 91),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1937,Z6124,Z1937,Z1937⟩,⟨(R u121 Z2964 121),Z6937,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z479,(R (R Z4962 u91 91) u117 117),Z479,Z479⟩,⟨(R u7 Z1148 7),(R Z5582 u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2188 u110 110),Z6360,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3386,(R (R Z7135 u28 28) u116 116),Z3386,Z3386⟩⟩,⟨⟨Z615,(R Z5211 u91 91),Z615,Z615⟩,⟨(R (R Z1363 u28 28) u155 155),Z5750,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨Z2472,(R (R Z6634 u99 99) u104 104),Z2472,Z2472⟩,⟨Z3824,(R Z7447 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4711 u117 117),(R Z7693 u28 28),(R u1 Z44 1)⟩,⟨Z806,(R Z5369 u117 117),Z806,Z806⟩,⟨Z1757,Z5964,Z1757,Z1757⟩,⟨Z2848,(R Z6834 u104 104),Z2848,Z2848⟩⟩,⟨⟨Z334,Z4866,(R Z7813 u116 116),Z334⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5483 u91 91),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u7 Z1984 7),Z6176,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z6992 u28 28),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z514,Z4988,Z514,Z514⟩,⟨(R Z1203 u20 20),Z5615,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u36 Z2256 36),Z6440,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3446,Z7227,Z3446,Z3446⟩⟩,⟨⟨(R Z651 u69 69),Z5240,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R Z5778 u63 63) u127 127),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u57 Z2512 57),Z6700,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z4043,(R (R Z7469 u99 99) u104 104),Z4043,Z4043⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4749,(R Z7737 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z854 65),(R (R Z5396 u63 63) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1825 36),(R Z6012 u104 104),(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),Z6860,(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z368 71),Z4895,(R Z7845 u104 104),(R u71 Z368 71)⟩,⟨(R (R Z1074 u69 69) u117 117),(R (R (R Z5502 u63 63) u91 91) u127 127),(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u36 Z2042 36),Z6232,(R u36 Z2042 36),(R u36 Z2042 36)⟩,⟨(R u126 Z3204 126),(R Z7036 u116 116),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z561,Z5036,Z561,Z561⟩,⟨Z1228,Z5644,Z1228,Z1228⟩,⟨(R Z2294 u100 100),Z6492,(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3517,(R (R Z7285 u104 104) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5285,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1581,Z5826,Z1581,Z1581⟩,⟨Z2605,Z6733,Z2605,Z2605⟩,⟨(R (R Z4251 u63 63) u127 127),(R Z7527 u28 28),(R (R Z4251 u63 63) u127 127),(R (R Z4251 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨Z267,Z4796,(R (R Z7759 u28 28) u104 104),Z267⟩,⟨(R u84 Z903 84),(R (R (R Z5414 u63 63) u117 117) u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1883,Z6058,Z1883,Z1883⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),Z6888,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z450,(R (R Z4936 u63 63) u127 127),Z450,Z450⟩,⟨Z1118,(R Z5547 u117 117),Z1118,Z1118⟩,⟨(R u121 Z2126 121),Z6300,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3324,Z7083,Z3324,Z3324⟩⟩,⟨⟨Z585,(R (R (R Z5053 u63 63) u117 117) u127 127),Z585,Z585⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),Z5732,(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2405,(R (R Z6552 u28 28) u104 104),Z2405,Z2405⟩,⟨Z3647,(R Z7370 u99 99),Z3647,Z3647⟩⟩,⟨⟨(R u71 Z739 71),Z5304,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1639,(R (R Z5842 u63 63) u127 127),Z1639,Z1639⟩,⟨(R Z2661 u116 116),Z6770,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z4462,(R (R Z7595 u28 28) u116 116),Z4462,Z4462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4662,Z7659,(R u65 Z31 65)⟩,⟨Z787,Z5338,Z787,Z787⟩,⟨(R Z1706 u99 99),(R Z5863 u117 117),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6804 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u7 Z317 7),Z4852,Z7793,(R u7 Z317 7)⟩,⟨(R u84 Z1001 84),(R (R Z5460 u91 91) u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),(R Z6132 u28 28),(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6953,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z483,Z4968,Z483,Z483⟩,⟨(R u71 Z1163 71),Z5598,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2225 107),Z6392,(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3413,(R (R Z7153 u99 99) u104 104),Z3413,Z3413⟩⟩,⟨⟨Z628,(R Z5216 u91 91),Z628,Z628⟩,⟨(R u84 Z1434 84),Z5766,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R Z6648 u99 99) u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,⟨Z3868,(R (R Z7451 u28 28) u116 116),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4727 u63 63) u127 127),(R Z7707 u104 104),(R u65 Z65 65)⟩,⟨Z810,Z5375,Z810,Z810⟩,⟨(R Z1761 u100 100),Z5976,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R Z6841 u28 28) u99 99),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z338 7),Z4881,(R Z7820 u99 99),(R u7 Z338 7)⟩,⟨Z1032,(R Z5489 u91 91),Z1032,Z1032⟩,⟨(R u7 Z1992 7),Z6192,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3116,Z7001,Z3116,Z3116⟩⟩,⟨⟨(R u107 Z523 107),Z5006,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1212,(R (R Z5631 u63 63) u127 127),Z1212,Z1212⟩,⟨(R u36 Z2260 36),Z6450,(R u36 Z2260 36),(R u36 Z2260 36)⟩,⟨Z3470,(R (R Z7255 u28 28) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z657,(R (R Z5246 u63 63) u127 127),Z657,Z657⟩,⟨Z1487,(R (R Z5782 u63 63) u127 127),Z1487,Z1487⟩,⟨(R u121 Z2541 121),(R Z6712 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z4069,(R Z7479 u104 104),Z4069,Z4069⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4777,(R (R Z7741 u28 28) u99 99),(R Z162 u20 20)⟩,⟨Z871,Z5401,Z871,Z871⟩,⟨(R u36 Z1829 36),(R Z6024 u116 116),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R (R Z2925 u104 104) u116 116),(R (R Z6864 u99 99) u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4900 u63 63) u117 117) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1079,(R Z5506 u91 91),Z1079,Z1079⟩,⟨Z2054,Z6248,Z2054,Z2054⟩,⟨(R u126 Z3303 126),(R Z7051 u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z573,Z5040,Z573,Z573⟩,⟨(R u57 Z1242 57),(R (R (R Z5649 u63 63) u117 117) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),Z6512,(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3524,Z7299,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5291 u63 63) u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1602 u91 91) u127 127),Z5830,(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2611,Z6744,Z2611,Z2611⟩,⟨Z4291,(R Z7539 u99 99),Z4291,Z4291⟩⟩⟩,⟨⟨⟨Z284,(R Z4807 u91 91),(R Z7763 u28 28),Z284⟩,⟨Z907,(R Z5418 u91 91),Z907,Z907⟩,⟨Z1894,(R Z6076 u99 99),Z1894,Z1894⟩,⟨(R u121 Z2952 121),(R Z6896 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z457,Z4945,Z457,Z457⟩,⟨(R Z1126 u94 94),(R Z5562 u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6316,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨Z3352,(R Z7093 u116 116),Z3352,Z3352⟩⟩,⟨⟨Z589,(R Z5193 u91 91),Z589,Z589⟩,⟨Z1322,Z5736,Z1322,Z1322⟩,⟨(R u107 Z2428 107),(R (R Z6562 u28 28) u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3666,(R (R Z7381 u99 99) u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1649,(R Z5847 u117 117),Z1649,Z1649⟩,⟨(R Z2665 u99 99),(R Z6777 u116 116),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z4542,(R Z7607 u104 104),Z4542,Z4542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39660 ok39660)
